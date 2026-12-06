module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.Excision
public import Papers.arxiv_2511_15086.Defs
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import PaperLib.Analysis.PositiveTrace

/-!
# Pure State Dichotomy and Compact $C^*$-Algebras

Formalization of Proposition 3.2 and the pure state dichotomy on
$\mathcal{K}(H) \subseteq A \subseteq \mathcal{B}(H)$ (Section 4, items (i)–(iii)) from
Daptari, Igarashi, Nakamura, and Tanaka (`arXiv:2511.15086`).
## Main declarations
- `Papers.«arxiv-2511.15086».IsUltraweaklyContinuousOnUnitization`,
  `Papers.«arxiv-2511.15086».IsSingularOnUnitization`.
- `Papers.«arxiv-2511.15086».exists_vector_state_of_ultraweak_continuous`,
  `Papers.«arxiv-2511.15086».vanish_compactTwoSidedIdeal_of_singular`,
  `Papers.«arxiv-2511.15086».pure_state_dichotomy_compactOperators_le`.
- `Papers.«arxiv-2511.15086».bjEquivQuasiStrong_of_algebra`,
  `Papers.«arxiv-2511.15086».bjEquivQuasiStrong_compactOperators`.
- Shared Hilbert helpers `Papers.«arxiv-2511.15086».inner_self_rankOne_self` and
  `Papers.«arxiv-2511.15086».isSelfAdjoint_sum` reused in `CompactAndDichotomy`.
## Source correspondence
- `main.tex` (`arXiv:2511.15086`):
  - Section 3 (Proposition 3.2):
    `bjEquivQuasiStrong_of_algebra`, `bjEquivQuasiStrong_compactOperators`.
  - Section 4 (items (i)–(iii)):
    `IsUltraweaklyContinuousOnUnitization`, `IsSingularOnUnitization`,
    `exists_vector_state_of_ultraweak_continuous`, `vanish_compactTwoSidedIdeal_of_singular`,
    `pure_state_dichotomy_compactOperators_le`.
-/
public section
open Filter InnerProductSpace MulOpposite Set Topology Unitization
open TauCeti (ContinuousLinearMapUltraweak)
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace
universe u
namespace Papers.arxiv_2511_15086
/-- Abbreviation for the closed two-sided ideal of compact operators $\mathcal{K}(H)$. -/
noncomputable abbrev KIdeal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ContinuousLinearMap.compactTwoSidedIdeal ℂ H
/-- Abbreviation for $\mathcal{K}(H)$ viewed as a non-unital $*$-subalgebra of $\mathcal{B}(H)$. -/
noncomputable abbrev CompactIdealSub (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) :=
  (KIdeal H).toNonUnitalStarSubalgebra
lemma weakDual_add {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ρ : WeakDual ℂ A) (x y : A) : ρ (x + y) = ρ x + ρ y := (WeakDual.toStrongDual ρ).map_add x y
lemma weakDual_sub {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ρ : WeakDual ℂ A) (x y : A) : ρ (x - y) = ρ x - ρ y := (WeakDual.toStrongDual ρ).map_sub x y
lemma weakDual_smul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ρ : WeakDual ℂ A) (c : ℂ) (x : A) : ρ (c • x) = c * ρ x :=
  (WeakDual.toStrongDual ρ).map_smul c x
private lemma weakDual_sum {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (ρ : WeakDual ℂ A) (s : Finset ι) (f : ι → A) : ρ (∑ i ∈ s, f i) = ∑ i ∈ s, ρ (f i) :=
  map_sum (WeakDual.toStrongDual ρ) f s
/-- Construct an element of `WeakDual ℂ A` from a bounded linear functional `f : A →ₗ[ℂ] ℂ`. -/
@[expose] noncomputable def mkWeakDualOfBound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A →ₗ[ℂ] ℂ) (C : ℝ) (hf : ∀ x : A, ‖f x‖ ≤ C * ‖x‖) : WeakDual ℂ A :=
  StrongDual.toWeakDual (LinearMap.mkContinuous f C hf)
@[simp] lemma mkWeakDualOfBound_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A →ₗ[ℂ] ℂ) (C : ℝ) (hf : ∀ x : A, ‖f x‖ ≤ C * ‖x‖) (x : A) :
    mkWeakDualOfBound f C hf x = f x := rfl
private noncomputable def mkWeakDualOfCont {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A →ₗ[ℂ] ℂ) (hf : Continuous f) : WeakDual ℂ A := StrongDual.toWeakDual ⟨f, hf⟩
section HilbertHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
/-- Normalize a vector `v : H` by `‖v‖⁻¹`. -/
@[expose, nolint defsWithUnderscore] noncomputable def unitize (v : H) : H := ((‖v‖ : ℂ)⁻¹) • v
omit [CompleteSpace H] in
lemma unitize_def (v : H) : unitize v = ((‖v‖ : ℂ)⁻¹) • v := rfl
omit [CompleteSpace H] in
lemma norm_unitize {v : H} (hv : v ≠ 0) : ‖unitize v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [unitize_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
    inv_mul_cancel₀ hp.ne']
omit [CompleteSpace H] in
private lemma inner_rankOne_apply (w u v x : H) : ⟪w, rankOne ℂ u v x⟫_ℂ = ⟪v, x⟫_ℂ * ⟪w, u⟫_ℂ := by
  rw [rankOne_apply, inner_smul_right]
omit [CompleteSpace H] in
lemma inner_self_rankOne_self (x u : H) : ⟪x, rankOne ℂ u u x⟫_ℂ = ((‖⟪u, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_rankOne_apply, ← inner_conj_symm x u, Complex.mul_conj', Complex.ofReal_pow]
omit [CompleteSpace H] in
lemma norm_add_sq_complex (a b : H) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := by
  have h1 : ((‖a + b‖ : ℂ) ^ 2) = ⟪a + b, a + b⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; rfl
  have hexp : ⟪a + b, a + b⟫_ℂ =
      ((‖a‖ : ℂ) ^ 2) + ⟪a, b⟫_ℂ + starRingEnd ℂ ⟪a, b⟫_ℂ + ((‖b‖ : ℂ) ^ 2) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm b a]; ac_rfl
  have hre := congrArg Complex.re (h1.trans hexp)
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
  linarith
lemma clm_nonneg_of_re_inner_nonneg {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T)
    (h : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  refine fun x ↦ ⟨hsa.isSymmetric.coe_re_inner_apply_self x, ?_⟩
  change 0 ≤ (⟪T x, x⟫_ℂ).re; rw [← inner_conj_symm, Complex.conj_re]; exact h x
lemma norm_le_one_of_nonneg_le_one_clm {T : H →L[ℂ] H} (hT_nn : 0 ≤ T) (hT_le : T ≤ 1) :
    ‖T‖ ≤ 1 := by
  rw [← hT_nn.isSelfAdjoint.numericalRadius_eq_opNorm,
    ContinuousLinearMap.numericalRadius_le_iff zero_le_one]; intro x hx
  have hnn := Complex.nonneg_iff.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hT_nn).inner_nonneg_right x)
  have hle1 := Complex.nonneg_iff.mp
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT_le)).inner_nonneg_right x)
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
    inner_self_eq_norm_sq_to_K, hx, sub_nonneg] at hle1
  rw [show ⟪x, T x⟫_ℂ = ((⟪x, T x⟫_ℂ).re : ℂ) from Complex.ext rfl hnn.2.symm,
    Complex.norm_real, Real.norm_of_nonneg hnn.1]; simpa using hle1.1
lemma inner_star_mul_self_apply (T : H →L[ℂ] H) (x : H) :
    ⟪x, (star T * T) x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
lemma inner_self_conj_mul_apply {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y)
    (X : H →L[ℂ] H) (x : H) : ⟪x, (Y * X * Y) x⟫_ℂ = ⟪Y x, X (Y x)⟫_ℂ := by
  simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hY.star_eq]
omit [CompleteSpace H] in
lemma hasSum_inner_of_hasSum_rankOne {ι : Type*} {R : H →L[ℂ] H} {u : ι → H} {ev : ι → ℝ}
    (hsum : HasSum (fun r : ι ↦ (ev r : ℂ) • rankOne ℂ (u r) (u r)) R) (x : H) :
    HasSum (fun r : ι ↦ ev r * ‖⟪u r, x⟫_ℂ‖ ^ 2) (⟪x, R x⟫_ℂ).re := by
  refine (((hsum.mapL (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ x)).mapL
    Complex.reCLM).congr_fun fun r ↦ ?_
  change ((ev r * ‖⟪u r, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ).re =
    (⟪x, ((ev r : ℂ) • rankOne ℂ (u r) (u r)) x⟫_ℂ).re
  rw [smul_apply, inner_smul_right, inner_self_rankOne_self, Complex.ofReal_mul]
omit [CompleteSpace H] in
lemma orthonormal_tsum_inner_sq_le {ι : Type*} {u : ι → H} (hu : Orthonormal ℂ u) (x : H) :
    Summable (fun r : ι ↦ ‖⟪u r, x⟫_ℂ‖ ^ 2) ∧ ∑' r : ι, ‖⟪u r, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; simp [summable_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 : ∀ s : Finset ι, ∑ r ∈ s, ‖⟪u r, unitize x⟫_ℂ‖ ^ 2 ≤ 1 := fun s ↦ by
      simpa [norm_unitize hx0] using hu.sum_inner_products_le (unitize x) (s := s)
    have hscale (r : ι) : ‖⟪u r, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 * ‖⟪u r, unitize x⟫_ℂ‖ ^ 2 := by
      simp only [unitize_def, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hx_pos.le, mul_pow, inv_pow]; field_simp [hx_pos.ne']
    refine ⟨((summable_of_sum_le (fun _ ↦ sq_nonneg _) h1).mul_left (‖x‖ ^ 2)).congr
      fun r ↦ (hscale r).symm, ?_⟩
    rw [tsum_congr hscale, tsum_mul_left]
    nlinarith [sq_nonneg ‖x‖, Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h1]
/-- The vector functional $T \mapsto \langle \zeta, T\zeta \rangle$ restricted to a
non-unital $*$-subalgebra $A \subseteq \mathcal{B}(H)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def vectorState
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ζ : H) : WeakDual ℂ A :=
  mkWeakDualOfBound
    { toFun := fun T ↦ ⟪ζ, (T : H →L[ℂ] H) ζ⟫_ℂ, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp } (‖ζ‖ * ‖ζ‖) fun T ↦ (norm_inner_le_norm _ _).trans (by
    rw [mul_assoc, AddSubgroupClass.coe_norm]
    exact (mul_le_mul_of_nonneg_left ((T : H →L[ℂ] H).le_opNorm ζ) (norm_nonneg ζ)).trans_eq
      (by ring))
@[simp] lemma vectorState_apply (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (ζ : H) (T : A) :
    vectorState A ζ T = ⟪ζ, (T : H →L[ℂ] H) ζ⟫_ℂ := rfl
lemma vectorState_mem_stateSpace (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (A : Set (H →L[ℂ] H))] {ζ : H} (hζ : ‖ζ‖ = 1)
    {E : A} (hE_norm : ‖E‖ ≤ 1) (hE_val : vectorState A ζ E = 1) :
    vectorState A ζ ∈ TauCeti.stateSpace A := by
  refine TauCeti.mem_stateSpace_iff.mpr ⟨fun T hT ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (show (0 : H →L[ℂ] H) ≤ (T : H →L[ℂ] H) from hT)).inner_nonneg_right ζ,
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, vectorState_apply]
      exact (norm_inner_le_norm _ _).trans (by
        rw [hζ, one_mul]; exact ((T : H →L[ℂ] H).le_opNorm ζ).trans_eq (by
          rw [hζ, mul_one, AddSubgroupClass.coe_norm]))) ?_⟩
  have hle := (WeakDual.toStrongDual (vectorState A ζ)).le_opNorm E
  rw [WeakDual.toStrongDual_apply, hE_val, norm_one] at hle
  nlinarith [norm_nonneg (WeakDual.toStrongDual (vectorState A ζ))]
end HilbertHelpers
lemma isSelfAdjoint_sum {α R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (s : Finset α) (f : α → R) (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq
lemma conj_nonneg_of_nonneg {R : Type*} [NonUnitalCStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {X Y : R} (hX : 0 ≤ X) (hY : IsSelfAdjoint Y) : 0 ≤ Y * X * Y := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  rw [show Y * (star S * S) * Y = star (S * Y) * (S * Y) by
    rw [star_mul, hY.star_eq]; noncomm_ring]; exact star_mul_self_nonneg _
section StarAlgEquivState
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
/-- Push forward a weak-$*$ functional $\rho \in A^*$ along an isometric $*$-isomorphism
$e : A \simeq^{\star} B$. -/
@[expose, nolint defsWithUnderscore] noncomputable def stateMapStarAlgEquiv
    (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a : A, ‖e a‖ = ‖a‖) (ρ : WeakDual ℂ A) : WeakDual ℂ B :=
  mkWeakDualOfBound
    { toFun := fun b ↦ ρ (e.symm b), map_add' := fun _ _ ↦ by rw [map_add, weakDual_add],
      map_smul' := fun _ _ ↦ by rw [map_smul, RingHom.id_apply, weakDual_smul]; rfl }
    ‖WeakDual.toStrongDual ρ‖ fun b ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := (WeakDual.toStrongDual ρ).le_opNorm (e.symm b)
      rwa [WeakDual.toStrongDual_apply, ← he (e.symm b), e.apply_symm_apply] at h1
@[simp] lemma stateMapStarAlgEquiv_apply (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a : A, ‖e a‖ = ‖a‖)
    (ρ : WeakDual ℂ A) (b : B) : stateMapStarAlgEquiv e he ρ b = ρ (e.symm b) := rfl
variable [PartialOrder A] [PartialOrder B]
lemma stateMapStarAlgEquiv_mem_stateSpace
    (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a : A, ‖e a‖ = ‖a‖) (he_nn : ∀ a : A, 0 ≤ e a ↔ 0 ≤ a)
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ TauCeti.stateSpace A) :
    stateMapStarAlgEquiv e he ρ ∈ TauCeti.stateSpace B := by
  refine TauCeti.mem_stateSpace_iff.mpr ⟨fun b hb ↦
    TauCeti.map_nonneg_of_mem_stateSpace hρ ((he_nn _).mp (by rwa [e.apply_symm_apply])),
    le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ ?_) ?_⟩
  · rw [one_mul, WeakDual.toStrongDual_apply, stateMapStarAlgEquiv_apply]
    exact (TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans_eq
      (by rw [← he (e.symm b), e.apply_symm_apply])
  · rw [← TauCeti.norm_toStrongDual_of_mem_stateSpace hρ]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
    rw [WeakDual.toStrongDual_apply, show ρ a = stateMapStarAlgEquiv e he ρ (e a) by simp, ← he a]
    exact (WeakDual.toStrongDual (stateMapStarAlgEquiv e he ρ)).le_opNorm (e a)
lemma stateMapStarAlgEquiv_pure
    (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a : A, ‖e a‖ = ‖a‖) (he_nn : ∀ a : A, 0 ≤ e a ↔ 0 ≤ a)
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    stateMapStarAlgEquiv e he ρ ∈ extremePoints ℝ (TauCeti.stateSpace B) := by
  refine ⟨stateMapStarAlgEquiv_mem_stateSpace e he he_nn hρ.1,
    fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  have he_symm (b : B) : ‖e.symm b‖ = ‖b‖ := by rw [← he (e.symm b), e.apply_symm_apply]
  have he_symm_nn (b : B) : 0 ≤ e.symm b ↔ 0 ≤ b := by rw [← he_nn (e.symm b), e.apply_symm_apply]
  have h1 := hρ.2 (stateMapStarAlgEquiv_mem_stateSpace e.symm he_symm he_symm_nn hψ₁)
    (stateMapStarAlgEquiv_mem_stateSpace e.symm he_symm he_symm_nn hψ₂)
    ⟨s, t, hs, ht, hst, DFunLike.ext _ _ fun a ↦ by
      have ha := DFunLike.congr_fun hcomb (e a)
      change (s • WeakDual.toStrongDual ψ₁ + t • WeakDual.toStrongDual ψ₂) (e a) =
        stateMapStarAlgEquiv e he ρ (e a) at ha
      change (s • WeakDual.toStrongDual (stateMapStarAlgEquiv e.symm he_symm ψ₁) +
        t • WeakDual.toStrongDual (stateMapStarAlgEquiv e.symm he_symm ψ₂)) a = ρ a
      rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply] at ha ⊢
      simpa [stateMapStarAlgEquiv_apply, StarAlgEquiv.symm_symm, e.symm_apply_apply] using ha⟩
  exact DFunLike.ext _ _ fun b ↦ by
    simpa [stateMapStarAlgEquiv_apply] using DFunLike.congr_fun h1 (e.symm b)
lemma bjEquivQuasiStrong_of_starAlgEquiv [StarOrderedRing A] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a : A, ‖e a‖ = ‖a‖) (he_nn : ∀ a : A, 0 ≤ e a ↔ 0 ≤ a)
    (hA : BJEquivQuasiStrong A A) : BJEquivQuasiStrong B B := by
  have he_symm (b : B) : ‖e.symm b‖ = ‖b‖ := by rw [← he (e.symm b), e.apply_symm_apply]
  intro X Y; refine ⟨quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames, fun hXY ↦ ?_⟩
  obtain ⟨ρ_A, hρA_pure, hρA_XX, hρA_XY⟩ := (hA (e.symm X) (e.symm Y)).mpr fun c ↦ by
    rw [he_symm, ← map_smul, ← map_add, he_symm]; exact hXY c
  refine ⟨stateMapStarAlgEquiv e he ρ_A, stateMapStarAlgEquiv_pure e he he_nn hρA_pure, ?_, ?_⟩
  · change ρ_A (e.symm (cstarInner B X X)) = _
    rw [cstarInner_self_apply, map_mul, map_star, ← cstarInner_self_apply, hρA_XX, he_symm]
  · change ρ_A (e.symm (cstarInner B X Y)) = 0
    rw [cstarInner_self_apply, map_mul, map_star, ← cstarInner_self_apply, hρA_XY]
end StarAlgEquivState
/-! ### Section 1: Pure State Dichotomy on $\mathcal{K}(H) \subseteq A \subseteq \mathcal{B}(H)$ -/
section PureStateDichotomy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def unitizationToCLM (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) :
    Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun a := a.fst • (1 : H →L[ℂ] H) + (a.snd : H →L[ℂ] H); map_one' := by simp
  map_mul' a b := by
    ext x; simp only [fst_mul, snd_mul, add_mul, mul_add, add_apply, smul_apply,
      one_apply_eq_self, AddMemClass.coe_add, MulMemClass.coe_mul, SetLike.val_smul,
      mul_apply_eq_comp, map_smul, smul_smul]; rw [mul_comm b.toProd.1 a.toProd.1]; abel
  map_zero' := by simp
  map_add' a b := by simp only [fst_add, snd_add, add_smul, AddMemClass.coe_add]; abel_nf
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by simp only [fst_star, snd_star, star_add, star_smul, star_one,
    StarMemClass.coe_star]
@[simp] private lemma unitizationToCLM_apply (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (a : Unitization ℂ A) :
    unitizationToCLM A a = a.fst • (1 : H →L[ℂ] H) + (a.snd : H →L[ℂ] H) := rfl
/-- A continuous linear functional `φ` on `Unitization ℂ A` is **ultraweakly continuous on `A⁺¹`**
if it is the pullback of an ultraweakly continuous linear functional on `H →L[ℂ] H` along the
canonical unital representation `a ↦ a.fst • 1 + a.snd`. -/
@[expose, nolint defsWithUnderscore] def IsUltraweaklyContinuousOnUnitization
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (φ : WeakDual ℂ (Unitization ℂ A)) : Prop :=
  ∃ Φ : WeakDual ℂ (ContinuousLinearMapUltraweak ℂ H H), ∀ a : Unitization ℂ A,
    φ a = Φ (ContinuousLinearMapUltraweak.ofCLM (a.fst • (1 : H →L[ℂ] H) + (a.snd : H →L[ℂ] H)))
/-- Definitional unfolding of `IsUltraweaklyContinuousOnUnitization`. -/
theorem isUltraweaklyContinuousOnUnitization_def
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) (φ : WeakDual ℂ (Unitization ℂ A)) :
    IsUltraweaklyContinuousOnUnitization A φ =
      (∃ Φ : WeakDual ℂ (ContinuousLinearMapUltraweak ℂ H H), ∀ a : Unitization ℂ A, φ a =
        Φ (ContinuousLinearMapUltraweak.ofCLM (a.fst • (1 : H →L[ℂ] H) + (a.snd : H →L[ℂ] H)))) :=
  rfl
/-- Characterization of `IsUltraweaklyContinuousOnUnitization`. -/
@[simp, grind =] theorem isUltraweaklyContinuousOnUnitization_iff
    {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} {φ : WeakDual ℂ (Unitization ℂ A)} :
    IsUltraweaklyContinuousOnUnitization A φ ↔
      ∃ Φ : WeakDual ℂ (ContinuousLinearMapUltraweak ℂ H H), ∀ a : Unitization ℂ A, φ a =
        Φ (ContinuousLinearMapUltraweak.ofCLM (a.fst • (1 : H →L[ℂ] H) + (a.snd : H →L[ℂ] H))) :=
  Iff.rfl
/-- A state `ρ` of a $C^*$-algebra `A ⊆ H →L[ℂ] H` is **singular on `A⁺¹`** if its unitization
extension `CStarAlgebra.unitizationExtend ρ` dominates no nonzero ultraweakly continuous positive
functional on `A⁺¹`: whenever `ψ` is ultraweakly continuous on `A⁺¹`, positive, and satisfies
`(ψ x).re ≤ (CStarAlgebra.unitizationExtend ρ x).re` for all `0 ≤ x`, we have `ψ = 0`. -/
@[expose, nolint defsWithUnderscore] def IsSingularOnUnitization
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (ρ : WeakDual ℂ A) : Prop :=
  ∀ (ψ : WeakDual ℂ (Unitization ℂ A)), IsUltraweaklyContinuousOnUnitization A ψ →
    (∀ x : Unitization ℂ A, 0 ≤ x → 0 ≤ ψ x) →
    (∀ x : Unitization ℂ A, 0 ≤ x → (ψ x).re ≤ (CStarAlgebra.unitizationExtend ρ x).re) → ψ = 0
/-- Definitional unfolding of `IsSingularOnUnitization`. -/
theorem isSingularOnUnitization_def
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (ρ : WeakDual ℂ A) :
    IsSingularOnUnitization A ρ = (∀ (ψ : WeakDual ℂ (Unitization ℂ A)),
      IsUltraweaklyContinuousOnUnitization A ψ → (∀ x : Unitization ℂ A, 0 ≤ x → 0 ≤ ψ x) →
      (∀ x : Unitization ℂ A, 0 ≤ x → (ψ x).re ≤ (CStarAlgebra.unitizationExtend ρ x).re) →
      ψ = 0) := rfl
/-- Characterization of `IsSingularOnUnitization`. -/
@[simp, grind =] theorem isSingularOnUnitization_iff
    {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (A : Set (H →L[ℂ] H))]
    {ρ : WeakDual ℂ A} :
    IsSingularOnUnitization A ρ ↔ ∀ (ψ : WeakDual ℂ (Unitization ℂ A)),
      IsUltraweaklyContinuousOnUnitization A ψ → (∀ x : Unitization ℂ A, 0 ≤ x → 0 ≤ ψ x) →
      (∀ x : Unitization ℂ A, 0 ≤ x → (ψ x).re ≤ (CStarAlgebra.unitizationExtend ρ x).re) →
      ψ = 0 := Iff.rfl

omit [CompleteSpace H] in
private lemma hasFiniteRange_rankOne (u v : H) :
    ((rankOne ℂ u v : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  have : FiniteDimensional ℂ (Submodule.span ℂ ({u} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton u)
  exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le (by
    rintro _ ⟨x, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨⟪v, x⟫_ℂ, rankOne_apply u v x⟩))

omit [CompleteSpace H] in
lemma rankOne_mem_compactTwoSidedIdeal (u v : H) : rankOne ℂ u v ∈ KIdeal H :=
  ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
    (hasFiniteRange_rankOne u v).isCompactOperator
/-- View `rankOne ℂ u v` as an element of `CompactIdealSub H`. -/
@[expose] noncomputable def rankOneCompact (u v : H) : CompactIdealSub H := ⟨rankOne ℂ u v,
  (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr (rankOne_mem_compactTwoSidedIdeal u v)⟩
attribute [nolint defsWithUnderscore] KIdeal CompactIdealSub mkWeakDualOfBound rankOneCompact
@[simp] lemma coe_rankOneCompact (u v : H) : (rankOneCompact u v : H →L[ℂ] H) = rankOne ℂ u v := rfl
private lemma exists_finset_rankOne_eq_of_hasFiniteRange {R : H →L[ℂ] H}
    (hR : (R : H →ₗ[ℂ] H).HasFiniteRange) :
    ∃ (n : ℕ) (u v : Fin n → H), R = ∑ i : Fin n, rankOne ℂ (u i) (v i) := by
  let W : Submodule ℂ H := LinearMap.range (R : H →ₗ[ℂ] H)
  have hW_fd : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional _).mp hR
  have : CompleteSpace W := (Submodule.isComplete_of_finiteDimensional W).completeSpace_coe
  let b := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, fun i ↦ (b i : H), fun i ↦ R.adjoint (b i : H), ?_⟩; ext x
  have hexp : (⟨R x, ⟨x, rfl⟩⟩ : W) = ∑ i, ⟪b i, (⟨R x, ⟨x, rfl⟩⟩ : W)⟫_ℂ • b i := by
    conv_lhs => rw [← b.sum_repr ⟨R x, ⟨x, rfl⟩⟩]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [b.repr_apply_apply]
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, sum_apply,
    rankOne_apply, ContinuousLinearMap.adjoint_inner_left] using
    congrArg (Subtype.val : W → H) hexp
private lemma state_eq_zero_of_vanish_finiteRange
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (KIdeal H : Set (H →L[ℂ] H)) ⊆ A)
    {ρ : WeakDual ℂ A} (hρ_bound : ∀ T : A, ‖ρ T‖ ≤ ‖T‖)
    (hfin : ∀ R : H →L[ℂ] H, (R : H →ₗ[ℂ] H).HasFiniteRange → ∀ hR : R ∈ A, ρ ⟨R, hR⟩ = 0) :
    ∀ K : H →L[ℂ] H, IsCompactOperator K → ∀ hK : K ∈ A, ρ ⟨K, hK⟩ = 0 := by
  intro K hK hKA_mem
  have hK_clos : K ∈ closure {R : H →L[ℂ] H | (R : H →ₗ[ℂ] H).HasFiniteRange} := by
    rw [← ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange H]
    exact ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  obtain ⟨R, hR_fin, hdist⟩ := Metric.mem_closure_iff.mp hK_clos ε hε; have hR_mem : R ∈ A :=
    hKA (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hR_fin.isCompactOperator)
  rw [show ρ ⟨K, hKA_mem⟩ = ρ (⟨K, hKA_mem⟩ - ⟨R, hR_mem⟩) by
    rw [weakDual_sub, hfin R hR_fin hR_mem, sub_zero]]
  exact (hρ_bound _).trans ((dist_eq_norm K R).symm.trans_le hdist.le)

lemma rankOne_self_isSelfAdjoint (ξ : H) : IsSelfAdjoint (rankOne ℂ ξ ξ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]; intro u v; simp [rankOne_apply]
omit [CompleteSpace H] in
lemma rankOne_self_idempotent {ξ : H} (hξ : ‖ξ‖ = 1) :
    rankOne ℂ ξ ξ * rankOne ℂ ξ ξ = rankOne ℂ ξ ξ := by
  ext v; simp [mul_apply_eq_comp, rankOne_apply, hξ]
omit [CompleteSpace H] in
lemma rankOne_self_norm_and_apply {ξ : H} (hξ : ‖ξ‖ = 1) :
    ‖rankOne ℂ ξ ξ‖ = 1 ∧ rankOne ℂ ξ ξ ξ = ξ :=
  ⟨by rw [norm_rankOne, hξ, mul_one],
   by rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hξ]; norm_num⟩
private lemma rankOne_self_nonneg (ξ : H) : (0 : H →L[ℂ] H) ≤ rankOne ℂ ξ ξ :=
  clm_nonneg_of_re_inner_nonneg (rankOne_self_isSelfAdjoint ξ) fun v ↦ by
    rw [inner_self_rankOne_self, Complex.ofReal_re]; exact sq_nonneg _
private lemma rankOne_self_le_one {ξ : H} (hξ : ‖ξ‖ = 1) : rankOne ℂ ξ ξ ≤ (1 : H →L[ℂ] H) := by
  rw [← sub_nonneg]
  refine clm_nonneg_of_re_inner_nonneg ((IsSelfAdjoint.one _).sub (rankOne_self_isSelfAdjoint ξ))
    fun v ↦ ?_
  have hcs : ‖⟪ξ, v⟫_ℂ‖ ≤ ‖v‖ := by simpa [hξ] using norm_inner_le_norm (𝕜 := ℂ) ξ v
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, inner_self_eq_norm_sq_to_K,
    inner_self_rankOne_self, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.sub_re, Complex.ofReal_re, sub_nonneg]
  nlinarith [norm_nonneg ⟪ξ, v⟫_ℂ, norm_nonneg v]
private noncomputable def stateCompactStrongDual (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) (u : H) : StrongDual ℂ H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ρ (rankOneCompact v u),
      map_add' := fun v₁ v₂ ↦ by
        rw [show rankOneCompact (v₁ + v₂) u = rankOneCompact v₁ u + rankOneCompact v₂ u from
          Subtype.ext (by ext x; simp [rankOne_apply]), weakDual_add],
      map_smul' := fun c v ↦ by
        rw [show rankOneCompact (c • v) u = c • rankOneCompact v u from
          Subtype.ext (by ext x; simp [rankOne_apply, smul_smul]),
          RingHom.id_apply, weakDual_smul]; rfl }
    ‖u‖ fun v ↦ (TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans_eq
      (by rw [AddSubgroupClass.coe_norm, coe_rankOneCompact, norm_rankOne, mul_comm])
@[simp] private lemma stateCompactStrongDual_apply (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) (u v : H) :
    stateCompactStrongDual ρ hρ u v = ρ (rankOneCompact v u) := rfl
private noncomputable def stateCompactDensityOp (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (toDual ℂ H).symm (stateCompactStrongDual ρ hρ u),
      map_add' := fun u₁ u₂ ↦ by
        rw [← map_add]; congr 1; refine ContinuousLinearMap.ext fun v ↦ ?_
        rw [stateCompactStrongDual_apply, add_apply, stateCompactStrongDual_apply,
          stateCompactStrongDual_apply, ← weakDual_add]
        exact congrArg ρ (Subtype.ext (by ext x; simp [rankOne_apply])),
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, show stateCompactStrongDual ρ hρ (c • u) =
            star c • stateCompactStrongDual ρ hρ u from ContinuousLinearMap.ext fun v ↦ by
          rw [stateCompactStrongDual_apply, smul_apply, stateCompactStrongDual_apply,
            smul_eq_mul, ← weakDual_smul]
          exact congrArg ρ (Subtype.ext (by ext x; simp [rankOne_apply, smul_smul, mul_comm])),
          LinearIsometryEquiv.map_smulₛₗ]; simp }
    1 fun u ↦ by
      change ‖(toDual ℂ H).symm (stateCompactStrongDual ρ hρ u)‖ ≤ 1 * ‖u‖
      rw [one_mul, (toDual ℂ H).symm.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦
        (TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans_eq
          (by rw [AddSubgroupClass.coe_norm, coe_rankOneCompact, norm_rankOne, mul_comm])
private lemma inner_stateCompactDensityOp_apply (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) (u v : H) :
    ⟪stateCompactDensityOp ρ hρ u, v⟫_ℂ = ρ (rankOneCompact v u) := by
  dsimp [stateCompactDensityOp]; rw [toDual_symm_apply, stateCompactStrongDual_apply]
private lemma stateCompactDensityOp_nonneg (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) :
    (0 : H →L[ℂ] H) ≤ stateCompactDensityOp ρ hρ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro u; rw [inner_stateCompactDensityOp_apply]
  have hnn := Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hρ
    (Subtype.coe_le_coe.mp (show ((0 : CompactIdealSub H) : H →L[ℂ] H) ≤
      (rankOneCompact u u : H →L[ℂ] H) from rankOne_self_nonneg u)))
  exact ⟨Complex.ext rfl hnn.2, hnn.1⟩
private lemma stateCompactDensityOp_isCompactOperator (ρ : WeakDual ℂ (CompactIdealSub H))
    (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) :
    IsCompactOperator (stateCompactDensityOp ρ hρ) := by
  let R := stateCompactDensityOp ρ hρ; have hR_nn : 0 ≤ R := stateCompactDensityOp_nonneg ρ hρ
  have hR_pos : R.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hR_nn
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hsum_b : Summable fun i : w ↦ RCLike.re ⟪b i, R (b i)⟫_ℂ := by
    refine summable_of_sum_le (c := 1) (fun i ↦ hR_pos.re_inner_self_nonneg (b i)) fun s ↦ ?_
    let P_s : CompactIdealSub H := ∑ i ∈ s, rankOneCompact (b i) (b i)
    have hPs_coe : (P_s : H →L[ℂ] H) = ∑ i ∈ s, rankOne ℂ (b i) (b i) := by
      dsimp [P_s]; induction s using Finset.cons_induction_on <;> simp [*]
    have hPs_sa : IsSelfAdjoint (P_s : H →L[ℂ] H) :=
      hPs_coe ▸ isSelfAdjoint_sum s _ fun i _ ↦ rankOne_self_isSelfAdjoint (b i)
    have hPs_norm : ‖P_s‖ ≤ 1 := by
      rw [AddSubgroupClass.coe_norm, ← hPs_sa.numericalRadius_eq_opNorm,
        ContinuousLinearMap.numericalRadius_le_iff zero_le_one]
      intro x hx
      rw [show ⟪x, (P_s : H →L[ℂ] H) x⟫_ℂ = ∑ i ∈ s, ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) by
          simp only [hPs_coe, sum_apply, inner_sum, inner_self_rankOne_self],
        ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simpa [hx] using b.orthonormal.sum_inner_products_le x (s := s)
    have hsum_eq : (∑ i ∈ s, RCLike.re ⟪b i, R (b i)⟫_ℂ : ℂ) = ρ P_s :=
      (Finset.sum_congr rfl fun i _ ↦ by
        have hnn_i := Complex.nonneg_iff.mp (hR_pos.inner_nonneg_right (b i))
        rw [show ((RCLike.re ⟪b i, R (b i)⟫_ℂ : ℝ) : ℂ) = ⟪b i, R (b i)⟫_ℂ from
            Complex.ext rfl hnn_i.2, show ⟪b i, R (b i)⟫_ℂ = ⟪R (b i), b i⟫_ℂ by
            rw [← inner_conj_symm (R (b i)) (b i), Complex.conj_eq_iff_im.mpr hnn_i.2.symm],
          inner_stateCompactDensityOp_apply]).trans
        (weakDual_sum ρ s fun i ↦ rankOneCompact (b i) (b i)).symm
    have hn := TauCeti.norm_apply_le_of_mem_stateSpace hρ P_s
    rw [← hsum_eq, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hR_pos.re_inner_self_nonneg (b _))] at hn
    exact hn.trans hPs_norm
  exact ContinuousLinearMap.isCompactOperator_of_nonneg_of_le_traceClass hR_nn le_rfl
    ((hR_pos.summable_re_inner_iff_mem_traceClass b).mp hsum_b)
private lemma exists_vectorState_le_of_mem_stateSpace_compactIdealSub
    {ρ : WeakDual ℂ (CompactIdealSub H)} (hρ : ρ ∈ TauCeti.stateSpace (CompactIdealSub H)) :
    ∃ (ζ : H) (c : ℝ), ‖ζ‖ = 1 ∧ 0 < c ∧ c ≤ 1 ∧
      vectorState (CompactIdealSub H) ζ ∈ TauCeti.stateSpace (CompactIdealSub H) ∧
      ∀ k : CompactIdealSub H, 0 ≤ k → (c : ℂ) * vectorState (CompactIdealSub H) ζ k ≤ ρ k := by
  let R := stateCompactDensityOp ρ hρ; have hR_nn : 0 ≤ R := stateCompactDensityOp_nonneg ρ hρ
  obtain ⟨ι, u, ev, _, hu_ortho, hev_pos, _, _, _, hR_hasSum, _, _⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg
      hR_nn (stateCompactDensityOp_isCompactOperator ρ hρ)
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    have hvan := state_eq_zero_of_vanish_finiteRange (CompactIdealSub H)
      (fun _ hx ↦ (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr hx)
      (TauCeti.norm_apply_le_of_mem_stateSpace hρ) fun S hS hS_mem ↦ by
        obtain ⟨n, a, b, rfl⟩ := exists_finset_rankOne_eq_of_hasFiniteRange hS
        rw [show (⟨∑ i : Fin n, rankOne ℂ (a i) (b i), hS_mem⟩ : CompactIdealSub H) =
          ∑ i : Fin n, rankOneCompact (a i) (b i) from Subtype.ext (by simp), weakDual_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← inner_stateCompactDensityOp_apply ρ hρ (b i) (a i)]
        change ⟪R (b i), a i⟫_ℂ = 0; rw [hR0, zero_apply, inner_zero_left]
    have hnorm1 := TauCeti.norm_toStrongDual_of_mem_stateSpace hρ
    rw [show WeakDual.toStrongDual ρ = 0 from ContinuousLinearMap.ext fun k ↦
      hvan k.1 (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp
        ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2)) k.2, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hι_ne : Nonempty ι := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty; exact hR_ne (hR_hasSum.unique hasSum_empty)
  obtain ⟨r₀⟩ := hι_ne; let ζ : H := u r₀; have hζ : ‖ζ‖ = 1 := hu_ortho.1 r₀
  let c : ℝ := ev r₀; have hc_pos : 0 < c := hev_pos r₀
  let ω₀ : WeakDual ℂ (CompactIdealSub H) := vectorState (CompactIdealSub H) ζ
  have hEζ_norm : ‖rankOneCompact ζ ζ‖ = 1 := by
    rw [AddSubgroupClass.coe_norm, coe_rankOneCompact]; exact (rankOne_self_norm_and_apply hζ).1
  have hω₀_Eζ : ω₀ (rankOneCompact ζ ζ) = 1 := by
    rw [vectorState_apply, coe_rankOneCompact, (rankOne_self_norm_and_apply hζ).2,
      inner_self_eq_norm_sq_to_K, hζ]; norm_num
  have hω₀_mem := vectorState_mem_stateSpace (CompactIdealSub H) hζ hEζ_norm.le hω₀_Eζ
  have hω₀_pos (k : CompactIdealSub H) (hk : 0 ≤ k) : 0 ≤ ω₀ k :=
    TauCeti.map_nonneg_of_mem_stateSpace hω₀_mem hk
  have hdom : ∀ k : CompactIdealSub H, 0 ≤ k → (c : ℂ) * ω₀ k ≤ ρ k := fun k hk ↦ by
    let S : H →L[ℂ] H := CFC.sqrt (k : H →L[ℂ] H)
    have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hS_mul : S * S = (k : H →L[ℂ] H) := CFC.sqrt_mul_sqrt_self _ (Subtype.coe_le_coe.mpr hk)
    by_cases hSζ : S ζ = 0
    · rw [show ω₀ k = 0 by
        rw [vectorState_apply, ← hS_mul, mul_apply_eq_comp, hSζ, map_zero, inner_zero_right],
        mul_zero]; exact TauCeti.map_nonneg_of_mem_stateSpace hρ hk
    · let e : H := unitize (S ζ); let w : H := S e
      have hrank_le : (rankOneCompact w w : H →L[ℂ] H) ≤ (k : H →L[ℂ] H) := by
        rw [coe_rankOneCompact]; have hrank_eq : S * rankOne ℂ e e * S = rankOne ℂ w w := by
          ext v; simp only [mul_apply_eq_comp, rankOne_apply, map_smul, w,
            ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hS_sa.star_eq]
        rw [← hrank_eq, ← hS_mul, ← sub_nonneg,
          show S * S - S * rankOne ℂ e e * S = S * (1 - rankOne ℂ e e) * S by noncomm_ring]
        exact conj_nonneg_of_nonneg (sub_nonneg.mpr (rankOne_self_le_one (norm_unitize hSζ))) hS_sa
      have hρ_le : ρ (rankOneCompact w w) ≤ ρ k := by
        rw [← sub_nonneg, ← weakDual_sub]
        exact TauCeti.map_nonneg_of_mem_stateSpace hρ
          (Subtype.coe_le_coe.mp (sub_nonneg.mpr hrank_le))
      have hR_inner : c * ‖⟪ζ, w⟫_ℂ‖ ^ 2 ≤ (⟪R w, w⟫_ℂ).re := by
        have hre_w := hasSum_inner_of_hasSum_rankOne hR_hasSum w
        rw [← inner_conj_symm w (R w), Complex.conj_re] at hre_w
        exact le_hasSum hre_w r₀ fun r _ ↦ mul_nonneg (hev_pos r).le (sq_nonneg _)
      have hSS : ⟪ζ, S (S ζ)⟫_ℂ = ⟪S ζ, S ζ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hS_sa.star_eq]
      have hinner_zw : ‖⟪ζ, w⟫_ℂ‖ ^ 2 = (ω₀ k).re := by
        have hzw : ⟪ζ, w⟫_ℂ = (‖S ζ‖ : ℂ) := by
          have hne : ((‖S ζ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hSζ)
          dsimp [w, e]; rw [unitize_def, map_smul, inner_smul_right, hSS,
            inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, sq, ← mul_assoc,
            inv_mul_cancel₀ hne, one_mul]
        have hω₀k_eq : ω₀ k = ((‖S ζ‖ ^ 2 : ℝ) : ℂ) := by
          rw [vectorState_apply, ← hS_mul, mul_apply_eq_comp, hSS, inner_self_eq_norm_sq_to_K]
          push_cast; rfl
        rw [hzw, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hω₀k_eq, Complex.ofReal_re]
      rw [← inner_stateCompactDensityOp_apply ρ hρ w w] at hρ_le; rw [← sub_nonneg]
      refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
      · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, sub_nonneg, ← hinner_zw]
        exact hR_inner.trans (sub_nonneg.mp (Complex.nonneg_iff.mp (sub_nonneg.mpr hρ_le)).1)
      · rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, ← (Complex.nonneg_iff.mp (hω₀_pos k hk)).2, mul_zero, sub_zero]
        exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hρ hk)).2
  have hc_le_one : c ≤ 1 := by
    have h1 := hdom (rankOneCompact ζ ζ) (Subtype.coe_le_coe.mp (rankOne_self_nonneg ζ))
    rw [hω₀_Eζ, mul_one] at h1
    exact (by simpa using (Complex.nonneg_iff.mp (sub_nonneg.mpr h1)).1 :
      c ≤ (ρ (rankOneCompact ζ ζ)).re).trans ((Complex.re_le_norm _).trans
        ((TauCeti.norm_apply_le_of_mem_stateSpace hρ _).trans_eq hEζ_norm))
  exact ⟨ζ, c, hζ, hc_pos, hc_le_one, hω₀_mem, hdom⟩
private lemma pure_state_compactTwoSidedIdeal_eq_vector_state
    {ρ : WeakDual ℂ (CompactIdealSub H)}
    (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace (CompactIdealSub H))) :
    ∃ ζ : H, ‖ζ‖ = 1 ∧ ∀ k : CompactIdealSub H, ρ k = ⟪ζ, (k : H →L[ℂ] H) ζ⟫_ℂ := by
  obtain ⟨ζ, c, hζ, hc_pos, hc_le_one, hω₀_mem, hdom⟩ :=
    exists_vectorState_le_of_mem_stateSpace_compactIdealSub hρ.1
  let ω₀ := vectorState (CompactIdealSub H) ζ
  have hω₀_pos (k : CompactIdealSub H) (hk : 0 ≤ k) : 0 ≤ ω₀ k :=
    TauCeti.map_nonneg_of_mem_stateSpace hω₀_mem hk
  have hne := (CStarAlgebra.increasingApproximateUnit (CompactIdealSub H)).neBot
  have hlim_ρ : Tendsto (fun e : CompactIdealSub H ↦ ρ e)
      (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (1 : ℂ)) := by
    simpa [TauCeti.norm_toStrongDual_of_mem_stateSpace hρ.1] using
      WeakDual.tendsto_approximateUnit_norm_of_map_nonneg
        fun _ ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hρ.1 ha
  have hlim_ω₀ : Tendsto (fun e : CompactIdealSub H ↦ ω₀ e)
      (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (1 : ℂ)) := by
    have h := WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hω₀_pos
    rwa [show ‖WeakDual.toStrongDual ω₀‖ = 1 from
      TauCeti.norm_toStrongDual_of_mem_stateSpace hω₀_mem, Complex.ofReal_one] at h
  have hρ_eq_ω₀ : ρ = ω₀ := by
    rcases eq_or_lt_of_le hc_le_one with hc1 | hc_lt1
    · have hdiff_pos : ∀ k : CompactIdealSub H, 0 ≤ k → 0 ≤ (ρ - ω₀) k := fun k hk ↦ by
        have h1 := hdom k hk; rw [hc1, Complex.ofReal_one, one_mul] at h1; exact sub_nonneg.mpr h1
      have hdiff_lim : Tendsto (fun e : CompactIdealSub H ↦ (ρ - ω₀) e)
          (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (0 : ℂ)) :=
        (by simpa using hlim_ρ.sub hlim_ω₀ : Tendsto _ _ (𝓝 (0 : ℂ))).congr fun e ↦ by
          change ρ e - ω₀ e = (WeakDual.toStrongDual (ρ - ω₀)) e; rw [map_sub, sub_apply]; rfl
      have hsd_zero : WeakDual.toStrongDual (ρ - ω₀) = 0 := norm_eq_zero.mp (Complex.ofReal_inj.mp
        (tendsto_nhds_unique (WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hdiff_pos)
          hdiff_lim))
      exact sub_eq_zero.mp (DFunLike.ext _ _ fun k ↦ DFunLike.congr_fun hsd_zero k)
    · have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
      let ψ : WeakDual ℂ (CompactIdealSub H) := ((1 - c)⁻¹ : ℝ) • (ρ - c • ω₀)
      have hψ_pos : ∀ k : CompactIdealSub H, 0 ≤ k → 0 ≤ ψ k := fun k hk ↦ by
        change 0 ≤ ((1 - c)⁻¹ : ℝ) • (ρ - c • ω₀) k; rw [Complex.real_smul]
        exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr h1c_pos.le))
          (sub_nonneg.mpr (hdom k hk))
      have hlim_ψ : Tendsto (fun e : CompactIdealSub H ↦ ψ e)
          (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (1 : ℂ)) := by
        have h1 := (tendsto_const_nhds (x := ((1 - c)⁻¹ : ℂ))).mul
          (hlim_ρ.sub ((tendsto_const_nhds (x := (c : ℂ))).mul hlim_ω₀))
        have hval : ((1 - c)⁻¹ : ℂ) * (1 - (c : ℂ) * 1) = 1 := by
          field_simp [show (1 - (c : ℂ)) ≠ 0 by exact_mod_cast h1c_pos.ne']
        rw [hval] at h1; exact h1.congr fun e ↦ by
          change (1 - (c : ℂ))⁻¹ * (ρ e - (c : ℂ) * ω₀ e) =
            (((1 - c)⁻¹ : ℝ) • (WeakDual.toStrongDual ρ - c • WeakDual.toStrongDual ω₀)) e
          simp [smul_apply, sub_apply, WeakDual.toStrongDual_apply, Complex.real_smul]
      have hψ_norm : ‖WeakDual.toStrongDual ψ‖ = 1 := Complex.ofReal_inj.mp (tendsto_nhds_unique
        (WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hψ_pos) hlim_ψ)
      exact (hρ.2 hω₀_mem (TauCeti.mem_stateSpace_iff.mpr ⟨hψ_pos, hψ_norm⟩)
        ⟨c, 1 - c, hc_pos, h1c_pos, add_sub_cancel c 1, by
          dsimp [ψ]; rw [smul_smul, mul_inv_cancel₀ h1c_pos.ne', one_smul, add_sub_cancel]⟩).symm
  exact ⟨ζ, hζ, fun k ↦ (DFunLike.congr_fun hρ_eq_ω₀ k).trans (vectorState_apply _ _ _)⟩
private lemma pure_of_isIrreducible_vectorState
    {B K : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hπ_irr : π.IsIrreducible) {ξ : K} (hξ : ‖ξ‖ = 1)
    {ρ_B : WeakDual ℂ B} (hρB_state : ρ_B ∈ TauCeti.stateSpace B)
    (hinner_B : ∀ b : B, ⟪ξ, π b ξ⟫_ℂ = ρ_B b) :
    ρ_B ∈ extremePoints ℝ (TauCeti.stateSpace B) := by
  let π₁ : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun w ↦ w.fst • (1 : K →L[ℂ] K) + π w.snd, map_one' := by simp,
      map_mul' := fun a b ↦ by
        simp only [fst_mul, snd_mul, add_mul, mul_add, smul_add, smul_smul, mul_smul_comm,
          smul_mul_assoc, one_mul, mul_one, map_add, map_mul, map_smul]
        rw [mul_comm b.toProd.1 a.toProd.1]; abel, map_zero' := by simp,
      map_add' := fun a b ↦ by simp only [fst_add, snd_add, add_smul, map_add]; abel,
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one], map_star' := fun a ↦ by
        simp only [fst_star, snd_star, star_add, star_smul, star_one, map_star] }
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hξ)
  have hcyc₁ : DenseRange (fun w : Unitization ℂ B ↦ π₁ w ξ) :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hπ_irr).2 ξ
      hξ_ne).mono (by rintro _ ⟨b, rfl⟩; exact ⟨(b : Unitization ℂ B), by simp [π₁]⟩)
  obtain ⟨ωB, _, hωB_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp
    (CStarAlgebra.unitizationExtend_mem_stateSpace hρB_state)
  have hωB_one : ωB 1 = 1 :=
    (DFunLike.congr_fun hωB_eq 1).trans (CStarAlgebra.unitizationExtend_one ρ_B)
  have hinner₁ (w : Unitization ℂ B) : ⟪ξ, π₁ w ξ⟫_ℂ = ωB w := by
    have hev : ωB w = CStarAlgebra.unitizationExtend ρ_B w := DFunLike.congr_fun hωB_eq w
    change ⟪ξ, (w.fst • (1 : K →L[ℂ] K) + π w.snd) ξ⟫_ℂ = ωB w
    rw [hev, CStarAlgebra.unitizationExtend_apply, add_apply, smul_apply, one_apply_eq_self,
      inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ, hinner_B]; simp
  let U : ωB.GNS ≃ₗᵢ[ℂ] K := ωB.gnsEquiv π₁.toNonUnitalStarAlgHom ξ hcyc₁ hinner₁
  have hωB_irr : ωB.gnsStarAlgHom.IsIrreducible := by
    change ωB.gnsStarAlgHom.toNonUnitalStarAlgHom.IsIrreducible
    rw [NonUnitalStarAlgHom.isIrreducible_iff] at hπ_irr ⊢
    refine ⟨fun h0 ↦ hπ_irr.1 ?_, fun W hW_closed hW_inv ↦ ?_⟩
    · ext b v; have h2 := DFunLike.congr_fun h0 (b : Unitization ℂ B)
      have h3 := ωB.gnsEquiv_intertwines_unital π₁ ξ hcyc₁ hinner₁ (b : Unitization ℂ B) (U.symm v)
      change U (ωB.gnsStarAlgHom.toNonUnitalStarAlgHom (b : Unitization ℂ B) (U.symm v)) =
        π₁ (b : Unitization ℂ B) (U (U.symm v)) at h3
      rw [h2, NonUnitalStarAlgHom.zero_apply, zero_apply, map_zero, U.apply_symm_apply] at h3
      simpa [π₁] using h3.symm
    · let W' : Submodule ℂ K := W.map U.toLinearEquiv.toLinearMap
      have hW'_inv_B : π.IsInvariantSubspace W' := fun b y ⟨v, hv, huv⟩ ↦
        ⟨ωB.gnsStarAlgHom (b : Unitization ℂ B) v, hW_inv _ v hv, by
          have h3 := ωB.gnsEquiv_intertwines_unital π₁ ξ hcyc₁ hinner₁ (b : Unitization ℂ B) v
          change U (ωB.gnsStarAlgHom (b : Unitization ℂ B) v) = π₁ (b : Unitization ℂ B) (U v) at h3
          change U (ωB.gnsStarAlgHom (b : Unitization ℂ B) v) = π b y
          rw [h3]; simp only [π₁, StarAlgHom.coe_mk, fst_inr, zero_smul, snd_inr, zero_add]
          exact congrArg (π b) huv⟩
      rcases hπ_irr.2 W' (U.toHomeomorph.isClosedMap (W : Set ωB.GNS) hW_closed) hW'_inv_B with
        hbot | htop
      · left; ext v; simp only [Submodule.mem_bot]
        refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ W.zero_mem⟩; have hv' : U v ∈ W' := ⟨v, hv, rfl⟩
        rw [hbot, Submodule.mem_bot] at hv'; exact U.injective (hv'.trans (map_zero U).symm)
      · right; ext v; simp only [Submodule.mem_top, iff_true]
        rcases (htop ▸ Submodule.mem_top : U v ∈ W') with ⟨u, hu, huv⟩
        exact U.injective huv ▸ hu
  have hφ₁ : CStarAlgebra.unitizationExtend ρ_B ∈
      extremePoints ℝ (TauCeti.stateSpace (Unitization ℂ B)) :=
    hωB_eq ▸ (PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible
      hωB_one).mpr hωB_irr
  refine ⟨hρB_state, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  have h1 := hφ₁.2 (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₁)
    (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₂)
    ⟨s, t, hs, ht, hst, DFunLike.ext _ _ fun w ↦ by
      have hwA : (s : ℂ) * ψ₁ w.snd + (t : ℂ) * ψ₂ w.snd = ρ_B w.snd := by
        have h0 := DFunLike.congr_fun hcomb w.snd
        change (s • WeakDual.toStrongDual ψ₁ + t • WeakDual.toStrongDual ψ₂) w.snd = ρ_B w.snd at h0
        rwa [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
          WeakDual.toStrongDual_apply, Complex.real_smul, Complex.real_smul] at h0
      have hst_c : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      change (s • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₁) +
        t • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₂)) w =
        (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ρ_B)) w
      rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        CStarAlgebra.unitizationExtend_apply, CStarAlgebra.unitizationExtend_apply,
        CStarAlgebra.unitizationExtend_apply, Complex.real_smul, Complex.real_smul]
      linear_combination hwA + w.fst * hst_c⟩
  exact DFunLike.ext _ _ fun a ↦ by
    simpa [CStarAlgebra.unitizationExtend_inr] using DFunLike.congr_fun h1 (a : Unitization ℂ B)
private lemma gns_unitization_data {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [StarOrderedRing (Unitization ℂ B)]
    {ρ : WeakDual ℂ B} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace B)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (ξ : K),
      ‖ξ‖ = 1 ∧ π.IsIrreducible ∧ ∀ b : B, ⟪ξ, π b ξ⟫_ℂ = ρ b := by
  obtain ⟨ω, _, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp
    (CStarAlgebra.unitizationExtend_mem_stateSpace hρ.1)
  have hω_one : ω 1 = 1 := (DFunLike.congr_fun hω_eq 1).trans (CStarAlgebra.unitizationExtend_one ρ)
  have hω_irr : ω.gnsStarAlgHom.IsIrreducible :=
    (PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible hω_one).mp (by
      rw [PositiveLinearMap.toWeakDual_def, hω_eq]
      exact CStarAlgebra.unitizationExtend_mem_extremePoints_stateSpace hρ)
  let π : B →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) :=
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ B)
  have hξ_norm : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector hω_one
  have hinner (b : B) : ⟪ω.gnsVector, π b ω.gnsVector⟫_ℂ = ρ b := by
    have h1 := PositiveLinearMap.inner_gnsStarAlgHom_gnsVector ω 1 (b : Unitization ℂ B)
    rw [map_one, one_apply_eq_self, star_one, one_mul] at h1
    exact h1.trans ((DFunLike.congr_fun hω_eq (b : Unitization ℂ B)).trans
      (CStarAlgebra.unitizationExtend_inr ρ b))
  refine ⟨ω.GNS, inferInstance, inferInstance, inferInstance, π, ω.gnsVector, hξ_norm,
    ⟨fun h0 ↦ ?_, fun W hW_closed hW_inv ↦ hω_irr.2 W hW_closed fun w v hv ↦ ?_⟩, hinner⟩
  · have hn := TauCeti.norm_toStrongDual_of_mem_stateSpace hρ.1
    rw [show WeakDual.toStrongDual ρ = 0 from ContinuousLinearMap.ext fun b ↦ by
      rw [WeakDual.toStrongDual_apply, ← hinner b, h0]; simp, norm_zero] at hn
    exact zero_ne_one hn
  · change ω.gnsStarAlgHom w v ∈ W
    rw [show w = w.fst • (1 : B⁺¹) + (w.snd : B⁺¹) from Unitization.ext (by simp) (by simp),
      map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self]
    exact W.add_mem (W.smul_mem _ hv) (hW_inv w.snd v hv)

/-- **Clause (iii) — Pure state dichotomy on $\mathcal{K}(H) \subseteq A \subseteq
  \mathcal{B}(H)$**:
every pure state `ρ` of a norm-closed $C^*$-algebra `A ⊆ H →L[ℂ] H` containing
`ContinuousLinearMap.compactTwoSidedIdeal ℂ H` is either a vector state on `A` or vanishes
identically on `ContinuousLinearMap.compactTwoSidedIdeal ℂ H`. -/
theorem pure_state_dichotomy_compactOperators_le
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ A)
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A)) :
    (∃ ζ : H, ‖ζ‖ = 1 ∧ ∀ T : A, ρ T = ⟪ζ, (T : H →L[ℂ] H) ζ⟫_ℂ) ∨
      (∀ K : H →L[ℂ] H, IsCompactOperator K → ∀ hK : K ∈ A, ρ ⟨K, hK⟩ = 0) := by
  let ι_KA : CompactIdealSub H →⋆ₙₐ[ℂ] A :=
    { toFun := fun k ↦ ⟨k.1, hKA ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2)⟩,
      map_smul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let ρ_K : WeakDual ℂ (CompactIdealSub H) := TauCeti.pullbackFunctional (CompactIdealSub H) ι_KA ρ
  by_cases hρK0 : ρ_K = 0
  · refine Or.inr fun T hT hTA ↦ ?_
    have hk_eq : (⟨T, hTA⟩ : A) = ι_KA ⟨T, (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr
        (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hT)⟩ := rfl
    rw [hk_eq, ← TauCeti.pullbackFunctional_apply]; exact DFunLike.congr_fun hρK0 _
  · left
    obtain ⟨H_ρ, _, _, _, π, ξ_ρ, hξ_norm, hirr, hinner_A⟩ :=
      @gns_unitization_data A _ _ _ (CStarAlgebra.spectralOrderedRing _) _ hρ
    let π_K : CompactIdealSub H →⋆ₙₐ[ℂ] (H_ρ →L[ℂ] H_ρ) := π.comp ι_KA
    have hinner_K (k : CompactIdealSub H) : ⟪ξ_ρ, π_K k ξ_ρ⟫_ℂ = ρ_K k :=
      (hinner_A (ι_KA k)).trans (TauCeti.pullbackFunctional_apply ι_KA ρ k).symm
    have hπK_ne : π_K ≠ 0 := fun h0 ↦ hρK0 (DFunLike.ext _ _ fun k ↦ by
      rw [← hinner_K k, h0]; simp; rfl)
    have hmul_K (a : A) (k : CompactIdealSub H) (w : H_ρ) :
        ∃ k' : CompactIdealSub H, π a (π_K k w) = π_K k' w := by
      refine ⟨⟨(a : H →L[ℂ] H) * (k : H →L[ℂ] H), (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr
        ((KIdeal H).mul_mem_left _ _ ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2))⟩, ?_⟩
      change π a (π (ι_KA k) w) = π (a * ι_KA k) w; rw [map_mul, mul_apply_eq_comp]
    let W₀ := (Submodule.span ℂ {v : H_ρ | ∃ (k : CompactIdealSub H) (w : H_ρ),
      π_K k w = v}).topologicalClosure
    have hW₀_inv : π.IsInvariantSubspace W₀ := fun a v hv ↦ by
      have hclosed : IsClosed (W₀.comap (π a).toLinearMap : Set H_ρ) :=
        (Submodule.isClosed_topologicalClosure _).preimage (π a).continuous
      have hle : W₀ ≤ W₀.comap (π a).toLinearMap :=
        Submodule.topologicalClosure_minimal _
          (Submodule.span_le.mpr (by
            rintro _ ⟨k, w, rfl⟩; obtain ⟨k', hk'⟩ := hmul_K a k w
            exact subset_closure (Submodule.subset_span ⟨k', w, hk'.symm⟩)))
          hclosed
      exact hle hv
    have hW₀_ne : W₀ ≠ ⊥ := fun hbot ↦ hπK_ne (by
      ext k w; have hmem : π_K k w ∈ W₀ := subset_closure (Submodule.subset_span ⟨k, w, rfl⟩)
      rw [hbot, Submodule.mem_bot] at hmem; simpa using hmem)
    have hW₀_top : W₀ = ⊤ :=
      (hirr.2 W₀ (Submodule.isClosed_topologicalClosure _) hW₀_inv).resolve_left hW₀_ne
    have hπK_nondeg : π_K.IsNondegenerate := by
      rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense,
        Submodule.dense_iff_topologicalClosure_eq_top]
      exact eq_top_iff.mpr fun w _ ↦
        Submodule.topologicalClosure_mono (Submodule.span_mono
          (s := {v : H_ρ | ∃ (k : CompactIdealSub H) (w : H_ρ), π_K k w = v}) (by
            rintro _ ⟨k, w', rfl⟩; exact Set.mem_iUnion.mpr ⟨k, ⟨w', rfl⟩⟩))
          (by change w ∈ W₀; rw [hW₀_top]; exact Submodule.mem_top)
    have hl := CStarAlgebra.increasingApproximateUnit (CompactIdealSub H); have hne := hl.neBot
    have hπK_irr : π_K.IsIrreducible := ⟨hπK_ne, fun W hW_closed hW_inv ↦
      hirr.2 W hW_closed fun a w hw ↦ hW_closed.mem_of_tendsto (((π a).continuous.tendsto w).comp
        ((π_K.isNondegenerate_iff_tendsto hl.eventually_norm hl.tendsto_mul_right).mp
          hπK_nondeg w))
        (Eventually.of_forall fun e ↦ by
          dsimp only [Function.comp_apply]
          obtain ⟨k', hk'⟩ := hmul_K a e w; rw [hk']; exact hW_inv k' w hw)⟩
    have htend_ξ :=
      (π_K.isNondegenerate_iff_tendsto hl.eventually_norm hl.tendsto_mul_right).mp hπK_nondeg ξ_ρ
    have hlim_ρK_e : Tendsto (fun e : CompactIdealSub H ↦ ρ_K e)
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (1 : ℂ)) := by
      have h1 := ((innerSL ℂ ξ_ρ).continuous.tendsto ξ_ρ).comp htend_ξ
      change Tendsto (fun e : CompactIdealSub H ↦ ⟪ξ_ρ, π_K e ξ_ρ⟫_ℂ)
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 ⟪ξ_ρ, ξ_ρ⟫_ℂ) at h1
      rw [inner_self_eq_norm_sq_to_K, hξ_norm] at h1; norm_num at h1
      exact h1.congr fun e ↦ hinner_K e
    have hρK_pos : ∀ k : CompactIdealSub H, 0 ≤ k → 0 ≤ ρ_K k := fun k hk ↦ by
      rw [TauCeti.pullbackFunctional_apply]
      exact TauCeti.map_nonneg_of_mem_stateSpace hρ.1 (Subtype.coe_le_coe.mp hk)
    have hρK_norm : ‖WeakDual.toStrongDual ρ_K‖ = 1 := Complex.ofReal_inj.mp (tendsto_nhds_unique
      (WeakDual.tendsto_approximateUnit_norm_of_map_nonneg hρK_pos) hlim_ρK_e)
    obtain ⟨ζ, hζ, hρK_vec⟩ := pure_state_compactTwoSidedIdeal_eq_vector_state
      (pure_of_isIrreducible_vectorState hπK_irr hξ_norm
        (TauCeti.mem_stateSpace_iff.mpr ⟨hρK_pos, hρK_norm⟩) hinner_K)
    refine ⟨ζ, hζ, fun T ↦ ?_⟩
    have hEζ_ζ : (rankOneCompact ζ ζ : H →L[ℂ] H) ζ = ζ := by
      rw [coe_rankOneCompact]; exact (rankOne_self_norm_and_apply hζ).2
    have htend_eζ : Tendsto (fun e : CompactIdealSub H ↦ (e : H →L[ℂ] H) ζ)
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 ζ) := by
      have heval := (((ContinuousLinearMap.apply ℂ H ζ).continuous.comp
        continuous_subtype_val).tendsto (rankOneCompact ζ ζ)).comp
        (hl.tendsto_mul_right (rankOneCompact ζ ζ))
      change Tendsto (fun e : CompactIdealSub H ↦
          (e : H →L[ℂ] H) ((rankOneCompact ζ ζ : H →L[ℂ] H) ζ))
        (CStarAlgebra.approximateUnit (CompactIdealSub H))
        (𝓝 ((rankOneCompact ζ ζ : H →L[ℂ] H) ζ)) at heval
      rwa [hEζ_ζ] at heval
    have hlim1 : Tendsto (fun e : CompactIdealSub H ↦ ρ (T * ι_KA e))
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 (ρ T)) := by
      have h1 := (((innerSL ℂ ξ_ρ).comp (π T)).continuous.tendsto ξ_ρ).comp htend_ξ
      change Tendsto (fun e ↦ ⟪ξ_ρ, π T (π_K e ξ_ρ)⟫_ℂ)
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 ⟪ξ_ρ, π T ξ_ρ⟫_ℂ) at h1
      rw [hinner_A T] at h1; exact h1.congr fun e ↦ by
        rw [← hinner_A (T * ι_KA e), map_mul, mul_apply_eq_comp]; rfl
    have hlim2 : Tendsto (fun e : CompactIdealSub H ↦ ρ (T * ι_KA e))
        (CStarAlgebra.approximateUnit (CompactIdealSub H)) (𝓝 ⟪ζ, (T : H →L[ℂ] H) ζ⟫_ℂ) := by
      have h1 := (((innerSL ℂ ζ).comp (T : H →L[ℂ] H)).continuous.tendsto ζ).comp htend_eζ
      refine h1.congr fun e ↦ ?_
      have heq : T * ι_KA e = ι_KA ⟨(T : H →L[ℂ] H) * (e : H →L[ℂ] H),
          (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr ((KIdeal H).mul_mem_left _ _
            ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp e.2))⟩ := rfl
      rw [heq, ← TauCeti.pullbackFunctional_apply, hρK_vec]; rfl
    exact tendsto_nhds_unique hlim1 hlim2
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma summable_lp_norm_mul (p : lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2) :
    Summable fun n : ℕ ↦ ‖p.2 n‖ * ‖p.1 n‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : Summable fun n : ℕ ↦ ‖p.2 n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp p.2).summable h2
  have hp1 : Summable fun n : ℕ ↦ ‖p.1 n‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using (lp.memℓp p.1).summable h2
  exact ((hp2.add hp1).div_const 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    nlinarith [sq_nonneg (‖p.2 n‖ - ‖p.1 n‖)]
omit [CompleteSpace H] in
private lemma exists_ultraweak_finiteRange_near_one
    (U : Set (ContinuousLinearMapUltraweak ℂ H H)) (hU_open : IsOpen U)
    (h1U : ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H) ∈ U) :
    ∃ R : H →L[ℂ] H, (R : H →ₗ[ℂ] H).HasFiniteRange ∧ ContinuousLinearMapUltraweak.ofCLM R ∈ U := by
  classical
  rw [ContinuousLinearMapUltraweak.isInducing_inducingFn.isOpen_iff] at hU_open
  rcases hU_open with ⟨V, hV_open, hVU⟩
  have h1V : ContinuousLinearMapUltraweak.inducingFn ℂ H H
      (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H)) ∈ V := by
    change ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H) ∈
      ContinuousLinearMapUltraweak.inducingFn ℂ H H ⁻¹' V; rwa [hVU]
  obtain ⟨S, u, hu, hSV⟩ := isOpen_pi_iff.mp hV_open _ h1V
  choose δ hδ_pos hδ_sub using fun p (hp : p ∈ S) ↦ Metric.isOpen_iff.mp (hu p hp).1 _ (hu p hp).2
  have hN_ex : ∀ p (hp : p ∈ S), ∃ N : ℕ,
      2 * (∑' n : {n : ℕ // n ∉ Finset.range N}, ‖p.2 n‖ * ‖p.1 n‖) < δ p hp := fun p hp ↦ by
    let tot : ℝ := ∑' n : ℕ, ‖p.2 n‖ * ‖p.1 n‖
    have ht_lim : Tendsto
        (fun N : ℕ ↦ 2 * (tot - ∑ n ∈ Finset.range N, ‖p.2 n‖ * ‖p.1 n‖)) atTop (𝓝 0) := by
      simpa [tot] using (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := tot)).sub
        (HasSum.tendsto_sum_nat (summable_lp_norm_mul p).hasSum))
    have ht_tail : Tendsto
        (fun N : ℕ ↦ 2 * ∑' n : {n : ℕ // n ∉ Finset.range N}, ‖p.2 n‖ * ‖p.1 n‖)
        atTop (𝓝 0) := ht_lim.congr fun N ↦ by
      have hsp := (summable_lp_norm_mul p).sum_add_tsum_compl (s := Finset.range N)
      change _ + ∑' (n : {n : ℕ // n ∉ Finset.range N}), _ = _ at hsp; linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht_tail).2 _ (hδ_pos p hp))
    exact ⟨N, hN N le_rfl⟩
  choose N_fun hN_lt using hN_ex; let N₀ : ℕ := S.attach.sup fun p ↦ N_fun p.1 p.2
  let W : Submodule ℂ H := Submodule.span ℂ ((⋃ p ∈ S, (Finset.range N₀ : Set ℕ).image p.1) ∪
      (⋃ p ∈ S, (Finset.range N₀ : Set ℕ).image p.2))
  have hW_fd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    ((S.finite_toSet.biUnion fun _ _ ↦ (Finset.finite_toSet _).image _).union
      (S.finite_toSet.biUnion fun _ _ ↦ (Finset.finite_toSet _).image _))
  have : CompleteSpace W := (Submodule.isComplete_of_finiteDimensional W).completeSpace_coe
  refine ⟨W.starProjection, ?_, ?_⟩
  · rw [LinearMap.hasFiniteRange_iff_range]
    change (LinearMap.range (W.starProjection : H →ₗ[ℂ] H)).FG
    rw [Submodule.range_starProjection]; exact (Submodule.fg_iff_finiteDimensional W).mpr hW_fd
  · rw [← hVU, Set.mem_preimage]; refine hSV fun p hp ↦ hδ_sub p hp ?_
    rw [Metric.mem_ball, dist_eq_norm, ContinuousLinearMapUltraweak.inducingFn_apply,
      ContinuousLinearMapUltraweak.inducingFn_apply, lp.inner_ampliation_apply,
      lp.inner_ampliation_apply]; dsimp only
    have hsum1 : Summable fun n : ℕ ↦ ⟪p.2 n, W.starProjection (p.1 n)⟫_ℂ :=
      Summable.of_norm ((summable_lp_norm_mul p).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (W.norm_starProjection_apply_le (p.1 n)) (norm_nonneg _)))
    have hsum2 : Summable fun n : ℕ ↦ ⟪p.2 n, (1 : H →L[ℂ] H) (p.1 n)⟫_ℂ :=
      Summable.of_norm ((summable_lp_norm_mul p).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ by rw [one_apply_eq_self]; exact norm_inner_le_norm _ _)
    rw [← hsum1.tsum_sub hsum2, ← (hsum1.sub hsum2).sum_add_tsum_compl (s := Finset.range N₀)]
    have hhead : ∑ n ∈ Finset.range N₀,
        (⟪p.2 n, W.starProjection (p.1 n)⟫_ℂ - ⟪p.2 n, (1 : H →L[ℂ] H) (p.1 n)⟫_ℂ) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span
          (Or.inl (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
            ⟨hp, Set.mem_image_of_mem _ hn⟩⟩))),
          one_apply_eq_self, sub_self]
    rw [hhead, zero_add]; have hterm_le (n : {n : ℕ // n ∉ Finset.range N₀}) :
        ‖⟪p.2 n, W.starProjection (p.1 n)⟫_ℂ - ⟪p.2 n, (1 : H →L[ℂ] H) (p.1 n)⟫_ℂ‖ ≤
          2 * (‖p.2 n‖ * ‖p.1 n‖) :=
      (norm_sub_le _ _).trans (by
        have h1 := (norm_inner_le_norm (𝕜 := ℂ) (p.2 n) (W.starProjection (p.1 n))).trans
          (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le (p.1 n)) (norm_nonneg _))
        have h2 := norm_inner_le_norm (𝕜 := ℂ) (p.2 n) ((1 : H →L[ℂ] H) (p.1 n))
        rw [one_apply_eq_self] at h2 ⊢; linarith)
    have htail_le : ‖∑' n : {n : ℕ // n ∉ Finset.range N₀},
        (⟪p.2 n, W.starProjection (p.1 n)⟫_ℂ - ⟪p.2 n, (1 : H →L[ℂ] H) (p.1 n)⟫_ℂ)‖ ≤
        2 * ∑' n : {n : ℕ // n ∉ Finset.range N₀}, ‖p.2 n‖ * ‖p.1 n‖ :=
      (norm_tsum_le_tsum_norm ((hsum1.sub hsum2).subtype _).norm).trans
        ((Summable.tsum_le_tsum hterm_le ((hsum1.sub hsum2).subtype _).norm
          (((summable_lp_norm_mul p).subtype _).mul_left 2)).trans_eq tsum_mul_left)
    have hcomp_le : ∑' n : {n : ℕ // n ∉ Finset.range N₀}, ‖p.2 n‖ * ‖p.1 n‖ ≤
        ∑' n : {n : ℕ // n ∉ Finset.range (N_fun p hp)}, ‖p.2 n‖ * ‖p.1 n‖ := by
      have hs1 := (summable_lp_norm_mul p).sum_add_tsum_compl (s := Finset.range N₀)
      have hs2 := (summable_lp_norm_mul p).sum_add_tsum_compl (s := Finset.range (N_fun p hp))
      change _ + ∑' (n : {n : ℕ // n ∉ Finset.range N₀}), _ = _ at hs1
      change _ + ∑' (n : {n : ℕ // n ∉ Finset.range (N_fun p hp)}), _ = _ at hs2
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : ℕ ↦ ‖p.2 i‖ * ‖p.1 i‖)
        (Finset.range_mono (Finset.le_sup (f := fun q : {q // q ∈ S} ↦ N_fun q.1 q.2)
          (Finset.mem_attach S ⟨p, hp⟩))) fun _ _ _ ↦ by positivity
      linarith
    exact htail_le.trans_lt (by linarith [hN_lt p hp])
/-- **Clause (i) of the pure state dichotomy**: if `ρ` is a pure state of a norm-closed
$C^*$-algebra `A ⊆ H →L[ℂ] H` containing `ContinuousLinearMap.compactTwoSidedIdeal ℂ H` and
`CStarAlgebra.unitizationExtend ρ` is ultraweakly continuous on `A⁺¹`, then `ρ` is a vector
state on `A`. -/
theorem exists_vector_state_of_ultraweak_continuous
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ A)
    {ρ : WeakDual ℂ A} (hρ : ρ ∈ extremePoints ℝ (TauCeti.stateSpace A))
    (huw : IsUltraweaklyContinuousOnUnitization A (CStarAlgebra.unitizationExtend ρ)) :
    ∃ ζ : H, ‖ζ‖ = 1 ∧ ∀ T : A, ρ T = ⟪ζ, (T : H →L[ℂ] H) ζ⟫_ℂ := by
  rcases pure_state_dichotomy_compactOperators_le A hKA hρ with hvec | hvan
  · exact hvec
  · exfalso; obtain ⟨Φ, hΦ⟩ := huw
    have hΦ_fin : ∀ R : H →L[ℂ] H, (R : H →ₗ[ℂ] H).HasFiniteRange →
        Φ (ContinuousLinearMapUltraweak.ofCLM R) = 0 := fun R hR ↦ by
      have hR_A : R ∈ A :=
        hKA (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hR.isCompactOperator)
      have h1 := hΦ ((⟨R, hR_A⟩ : A) : Unitization ℂ A)
      rw [CStarAlgebra.unitizationExtend_inr, hvan R hR.isCompactOperator hR_A] at h1
      simpa using h1.symm
    have hΦ_one : Φ (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H)) = 0 := by
      by_contra hne0
      let r : ℝ := ‖Φ (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H))‖ / 2
      obtain ⟨R, hR_fin, hR_in⟩ := exists_ultraweak_finiteRange_near_one
        (Φ ⁻¹' Metric.ball (Φ (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H))) r)
        (Metric.isOpen_ball.preimage (WeakDual.toStrongDual Φ).continuous)
        (Metric.mem_ball_self (half_pos (norm_pos_iff.mpr hne0)))
      have hdist : dist (Φ (ContinuousLinearMapUltraweak.ofCLM R))
          (Φ (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H))) < r := hR_in
      rw [hΦ_fin R hR_fin, dist_zero_left] at hdist; dsimp [r] at hdist
      linarith [norm_nonneg (Φ (ContinuousLinearMapUltraweak.ofCLM (1 : H →L[ℂ] H)))]
    have h1 := hΦ (1 : Unitization ℂ A); rw [CStarAlgebra.unitizationExtend_one] at h1
    simp only [fst_one, one_smul, snd_one, ZeroMemClass.coe_zero, add_zero, hΦ_one] at h1
    exact one_ne_zero h1

private lemma sub_proj_conj_nonneg_unitization {B : Type*} [NonUnitalCStarAlgebra B]
    {x S E : Unitization ℂ B}
    (hS_sa : IsSelfAdjoint S) (hS_mul : S * S = x) (hE_sa : star E = E) (hE_idem : E * E = E) :
    0 ≤ x - S * E * S := by
  rw [show x - S * E * S = star ((1 - E) * S) * ((1 - E) * S) by
    rw [star_mul, star_sub, star_one, hE_sa, hS_sa.star_eq, ← hS_mul]
    calc S * S - S * E * S = S * (1 - E - E + E * E) * S := by rw [hE_idem]; noncomm_ring
      _ = (S * (1 - E)) * ((1 - E) * S) := by noncomm_ring]
  exact star_mul_self_nonneg _

private lemma vectorState_re_le_unitizationExtend
    {A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (KIdeal H : Set (H →L[ℂ] H)) ⊆ A)
    {ρ : WeakDual ℂ A} (hρ_state : ρ ∈ TauCeti.stateSpace A) {ζ : H} {c : ℝ}
    (hdom : ∀ k : CompactIdealSub H, 0 ≤ k →
      (c : ℂ) * ⟪ζ, (k : H →L[ℂ] H) ζ⟫_ℂ ≤
        ρ ⟨k.1, hKA ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2)⟩)
    {x : A⁺¹} (hx : 0 ≤ x) :
    ((c : ℂ) * ⟪ζ, unitizationToCLM A x ζ⟫_ℂ).re ≤ (CStarAlgebra.unitizationExtend ρ x).re := by
  let φ := CStarAlgebra.unitizationExtend ρ
  have hφ_state := CStarAlgebra.unitizationExtend_mem_stateSpace hρ_state
  obtain ⟨S, hS_sa, hS_mul⟩ : ∃ S : A⁺¹, IsSelfAdjoint S ∧ S * S = x :=
    ⟨CFC.sqrt x, (CFC.sqrt_nonneg x).isSelfAdjoint, CFC.sqrt_mul_sqrt_self x hx⟩
  let T := unitizationToCLM A S; have hT_sa : IsSelfAdjoint T := hS_sa.map (unitizationToCLM A)
  have hψ_val : (c : ℂ) * ⟪ζ, unitizationToCLM A x ζ⟫_ℂ = (c : ℂ) * ((‖T ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hS_mul, map_mul]; change (c : ℂ) * ⟪ζ, (T * T) ζ⟫_ℂ = _
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  by_cases hTζ : T ζ = 0
  · rw [hψ_val, hTζ, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, mul_zero,
      Complex.zero_re]
    exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ_state hx)).1
  · let e : H := unitize (T ζ); have he : ‖e‖ = 1 := norm_unitize hTζ
    let E : A⁺¹ := ((⟨rankOne ℂ e e, hKA (rankOne_mem_compactTwoSidedIdeal e e)⟩ : A) : A⁺¹)
    have hE_sa : star E = E := by
      rw [← inr_star]; congr 1; exact Subtype.ext (rankOne_self_isSelfAdjoint e)
    have hE_idem : E * E = E := by
      rw [← inr_mul]; congr 1; exact Subtype.ext (rankOne_self_idempotent he)
    have hdiff_nn := sub_proj_conj_nonneg_unitization hS_sa hS_mul hE_sa hE_idem
    have hSES_eq : S * E * S = ((⟨rankOne ℂ (T e) (T e),
        hKA (rankOne_mem_compactTwoSidedIdeal (T e) (T e))⟩ : A) : A⁺¹) := by
      have hfst : (S * E * S).fst = 0 := by simp [E]
      have hsnd : ((S * E * S).snd : H →L[ℂ] H) = rankOne ℂ (T e) (T e) := by
        have h1 : unitizationToCLM A (S * E * S) = ((S * E * S).snd : H →L[ℂ] H) := by
          rw [unitizationToCLM_apply, hfst, zero_smul, zero_add]
        have hE_clm : unitizationToCLM A E = rankOne ℂ e e := by
          rw [unitizationToCLM_apply, fst_inr, zero_smul, zero_add, snd_inr]
        rw [← h1, map_mul, map_mul, hE_clm]; change T * rankOne ℂ e e * T = rankOne ℂ (T e) (T e)
        ext v; simp only [mul_apply_eq_comp, rankOne_apply, map_smul,
          ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq]
      exact Unitization.ext hfst (Subtype.ext hsnd)
    have hTeζ : ⟪ζ, rankOne ℂ (T e) (T e) ζ⟫_ℂ = ((‖T ζ‖ ^ 2 : ℝ) : ℂ) := by
      have he_inn : ⟪T e, ζ⟫_ℂ = (‖T ζ‖ : ℂ) := by
        have hne0 : ((‖T ζ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hTζ)
        dsimp [e]; rw [← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq, unitize_def, inner_smul_left,
          Complex.conj_inv, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, sq, ← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
      rw [inner_self_rankOne_self, he_inn, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_pow]
    have hdom_x : (c : ℂ) * ⟪ζ, unitizationToCLM A x ζ⟫_ℂ ≤ φ x := by
      have hle1 := hdom (rankOneCompact (T e) (T e)) (Subtype.coe_le_coe.mp (rankOne_self_nonneg _))
      have h1 : (c : ℂ) * ⟪ζ, unitizationToCLM A x ζ⟫_ℂ =
          (c : ℂ) * ⟪ζ, (rankOneCompact (T e) (T e) : H →L[ℂ] H) ζ⟫_ℂ := by
        rw [coe_rankOneCompact, hTeζ, hψ_val]
      have h2 : φ (S * E * S) = ρ ⟨rankOne ℂ (T e) (T e),
          hKA (rankOne_mem_compactTwoSidedIdeal (T e) (T e))⟩ := by
        rw [hSES_eq]; exact CStarAlgebra.unitizationExtend_inr ρ _
      have h3 : φ (S * E * S) ≤ φ x := sub_nonneg.mp (by
        rw [← weakDual_sub]; exact TauCeti.map_nonneg_of_mem_stateSpace hφ_state hdiff_nn)
      rw [h1]; exact hle1.trans (h2 ▸ h3)
    have hsub := (Complex.nonneg_iff.mp (sub_nonneg.mpr hdom_x)).1
    rwa [Complex.sub_re, sub_nonneg] at hsub
/-- **Clause (ii) of the pure state dichotomy**: if `ρ` is a state of a norm-closed
$C^*$-algebra `A ⊆ H →L[ℂ] H` containing `ContinuousLinearMap.compactTwoSidedIdeal ℂ H` and
`ρ` is singular on `A⁺¹`, then `ρ` vanishes identically on
`ContinuousLinearMap.compactTwoSidedIdeal ℂ H`. -/
theorem vanish_compactTwoSidedIdeal_of_singular
    (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (A : Set (H →L[ℂ] H))]
    (hKA : (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ A)
    {ρ : WeakDual ℂ A} (hρ_state : ρ ∈ TauCeti.stateSpace A) (hsing : IsSingularOnUnitization A ρ) :
    ∀ K : H →L[ℂ] H, IsCompactOperator K → ∀ hK : K ∈ A, ρ ⟨K, hK⟩ = 0 := by
  by_contra! hne; obtain ⟨K₀, hK₀_cpt, _, hK₀_ne⟩ := hne
  let j : CompactIdealSub H →⋆ₙₐ[ℂ] A :=
    { toFun := fun k ↦ ⟨k.1, hKA ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp k.2)⟩
      map_smul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let ρ_K := TauCeti.pullbackFunctional (CompactIdealSub H) j ρ
  have hρK_ne : WeakDual.toStrongDual ρ_K ≠ 0 := fun h0 ↦ hK₀_ne <| by
    simpa [ρ_K, j] using DFunLike.congr_fun h0 ⟨K₀, (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr
      (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hK₀_cpt)⟩
  let r : ℝ := ‖WeakDual.toStrongDual ρ_K‖; have hr_pos : 0 < r := norm_pos_iff.mpr hρK_ne
  let σ : WeakDual ℂ (CompactIdealSub H) := (r⁻¹ : ℝ) • ρ_K
  have hσ_mem : σ ∈ TauCeti.stateSpace (CompactIdealSub H) := TauCeti.mem_stateSpace_iff.mpr
    ⟨fun k hk ↦ by
      change 0 ≤ ((r⁻¹ : ℝ) • WeakDual.toStrongDual ρ_K) k
      rw [smul_apply, Complex.real_smul, WeakDual.toStrongDual_apply,
        TauCeti.pullbackFunctional_apply]
      exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hr_pos.le))
        (TauCeti.map_nonneg_of_mem_stateSpace hρ_state (Subtype.coe_le_coe.mp hk)),
    by change ‖(r⁻¹ : ℝ) • WeakDual.toStrongDual ρ_K‖ = 1
       rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']⟩
  obtain ⟨ζ, c', hζ, hc'_pos, _, _, hdom'⟩ :=
    exists_vectorState_le_of_mem_stateSpace_compactIdealSub hσ_mem
  let c : ℝ := r * c'; have hc_pos : 0 < c := mul_pos hr_pos hc'_pos
  have hdom : ∀ k : CompactIdealSub H, 0 ≤ k → (c : ℂ) * ⟪ζ, (k : H →L[ℂ] H) ζ⟫_ℂ ≤ ρ (j k) :=
    fun k hk ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hdom' k hk) (Complex.zero_le_real.mpr hr_pos.le)
      have hσk : (r : ℂ) * σ k = ρ (j k) := by
        change (r : ℂ) * ((r⁻¹ : ℝ) • WeakDual.toStrongDual ρ_K) k = ρ (j k)
        rw [smul_apply, Complex.real_smul, WeakDual.toStrongDual_apply,
          TauCeti.pullbackFunctional_apply, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul]
      rw [hσk, ← mul_assoc, ← Complex.ofReal_mul] at h1; exact h1
  let ψ : WeakDual ℂ A⁺¹ := mkWeakDualOfCont
    { toFun := fun x ↦ (c : ℂ) * ⟪ζ, unitizationToCLM A x ζ⟫_ℂ,
      map_add' := fun _ _ ↦ by rw [map_add, add_apply, inner_add_right, mul_add],
      map_smul' := fun _ _ ↦ by rw [map_smul, smul_apply, inner_smul_right]; simp; ring }
    (continuous_const.mul (((innerSL ℂ ζ).comp (ContinuousLinearMap.apply ℂ H ζ)).continuous.comp
      ((Unitization.continuous_fst.smul continuous_const).add
        (continuous_subtype_val.comp Unitization.continuous_snd))))
  have hψ_uw : IsUltraweaklyContinuousOnUnitization A ψ :=
    ⟨{ toFun := fun T : ContinuousLinearMapUltraweak ℂ H H ↦ (c : ℂ) * ⟪ζ, T.toCLM ζ⟫_ℂ,
       map_add' := fun S T ↦ by
         change (c : ℂ) * ⟪ζ, (S.toCLM + T.toCLM) ζ⟫_ℂ = _
         rw [add_apply, inner_add_right, mul_add],
       map_smul' := fun z T ↦ by
         change (c : ℂ) * ⟪ζ, (z • T.toCLM) ζ⟫_ℂ = _; rw [smul_apply, inner_smul_right]; simp; ring,
       cont := continuous_const.mul ((ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
         (lp.single 2 (0 : ℕ) ζ) (lp.single 2 (0 : ℕ) ζ)).congr (g := fun T ↦ ⟪ζ, T.toCLM ζ⟫_ℂ)
         fun T ↦ by simp [lp.inner_single_left]) }, fun _ ↦ rfl⟩
  have hψ_pos : ∀ x : A⁺¹, 0 ≤ x → 0 ≤ ψ x := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact mul_nonneg (Complex.zero_le_real.mpr hc_pos.le)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp
        (by rw [map_mul, map_star]; exact star_mul_self_nonneg _)).inner_nonneg_right ζ)
  have hψ1 := DFunLike.congr_fun (hsing ψ hψ_uw hψ_pos fun x hx ↦
    vectorState_re_le_unitizationExtend hKA hρ_state hdom hx) (1 : A⁺¹)
  change (c : ℂ) * ⟪ζ, unitizationToCLM A 1 ζ⟫_ℂ = 0 at hψ1
  rw [unitizationToCLM_apply, fst_one, snd_one, one_smul, ZeroMemClass.coe_zero, add_zero,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, hζ, RCLike.ofReal_one, one_pow, mul_one] at hψ1
  exact hc_pos.ne' (Complex.ofReal_eq_zero.mp hψ1)
end PureStateDichotomy
/-! ### Section 3: Proposition 3.2 -/
section AlgebraToModule
/-- **Proposition 3.2 (first part)**: if quasi-strong and ordinary Birkhoff–James orthogonality
coincide on a $C^*$-algebra `A`, then they coincide on every right Hilbert `A`-module `M`. -/
theorem bjEquivQuasiStrong_of_algebra
    {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]
    (hA : BJEquivQuasiStrong A A) : BJEquivQuasiStrong A M := fun x y ↦
  (quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner x y).trans
    ((hA (cstarInner A x x) (cstarInner A x y)).trans
      (birkhoffJamesOrthogonal_iff_cstarInner x y).symm)
section HilbertAlgebraHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def compactIdealSubIncl : CompactIdealSub H →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun := Subtype.val; map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_star' _ := rfl
private lemma compactIdealSubIncl_isIrreducible {η : H} (hη : ‖η‖ = 1) :
    (compactIdealSubIncl (H := H)).IsIrreducible := by
  have hη_ne : η ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hη)
  refine ⟨fun h0 ↦ rankOne_ne_zero (𝕜 := ℂ) hη_ne hη_ne ?_, fun W _ hW_inv ↦ ?_⟩
  · simpa [compactIdealSubIncl, coe_rankOneCompact] using
      DFunLike.congr_fun h0 (rankOneCompact η η)
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right; obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [eq_top_iff]; intro u _; let R : CompactIdealSub H :=
        ⟨((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • rankOne ℂ u v, (KIdeal H).mem_toNonUnitalStarSubalgebra.mpr
          ((KIdeal H).smul_mem_of_isClosed _ (rankOne_mem_compactTwoSidedIdeal u v))⟩
      have hRv : compactIdealSubIncl R v = u := by
        change (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • rankOne ℂ u v) v = u
        rw [smul_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, smul_smul]
        have hne : ((‖v‖ : ℂ) ^ 2) ≠ 0 :=
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
        rw [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, inv_mul_cancel₀ hne, one_smul]
      rw [← hRv]; exact hW_inv R v hvW
private lemma vector_state_mem_extremePoints_compactTwoSidedIdeal {η : H} (hη : ‖η‖ = 1) :
    vectorState (CompactIdealSub H) η ∈
      extremePoints ℝ (TauCeti.stateSpace (CompactIdealSub H)) :=
  pure_of_isIrreducible_vectorState (compactIdealSubIncl_isIrreducible hη) hη
    (vectorState_mem_stateSpace (CompactIdealSub H) hη
      (by rw [AddSubgroupClass.coe_norm, coe_rankOneCompact]
          exact (rankOne_self_norm_and_apply hη).1.le)
      (by rw [vectorState_apply, coe_rankOneCompact, (rankOne_self_norm_and_apply hη).2,
            inner_self_eq_norm_sq_to_K, hη]; norm_num))
    fun _ ↦ (vectorState_apply _ _ _).symm
omit [CompleteSpace H] in
private lemma inner_self_clm_unitize (Q : H →L[ℂ] H) {v : H} (hv : v ≠ 0) :
    ⟪v, Q v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪unitize v, Q (unitize v)⟫_ℂ := by
  have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  simp only [unitize_def, inner_smul_left, inner_smul_right, map_smul, Complex.conj_inv,
    Complex.conj_ofReal]; push_cast; field_simp [hne]
private lemma exists_unit_vector_birkhoffJames_compact
    {T S : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_cpt : IsCompactOperator T)
    (hBJ : ∀ c : ℂ, ‖T‖ ≤ ‖T + c • S‖) :
    ∃ η : H, ‖η‖ = 1 ∧ ‖T η‖ = ‖T‖ ∧ ⟪η, (star T * S) η⟫_ℂ = 0 := by
  have hT_norm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  let P : H →L[ℂ] H := star T * T; have hP_nn : 0 ≤ P := star_mul_self_nonneg T
  have hP_sa : IsSelfAdjoint P := hP_nn.isSelfAdjoint
  have hP_pos : P.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hP_nn
  have hP_cpt : IsCompactOperator P := ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp
    ((KIdeal H).mul_mem_left _ _ (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hT_cpt))
  have hP_norm : ‖P‖ = ‖T‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  have hP_norm_pos : 0 < ‖P‖ := by rw [hP_norm]; positivity
  obtain ⟨ι, u, ev, _, hu_ortho, hev_pos, hev_null, hev_eig, _, hP_hasSum, _, _⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg hP_nn hP_cpt
  have hι_ne : Nonempty ι := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    rw [hP_hasSum.unique hasSum_empty, norm_zero] at hP_norm_pos; exact lt_irrefl 0 hP_norm_pos
  have hev_le_norm (r : ι) : ev r ≤ ‖P‖ := by
    simpa [hev_eig r, norm_smul, Real.norm_of_nonneg (hev_pos r).le, hu_ortho.1 r] using
      P.le_opNorm (u r)
  have hnorm_Px (x : H) : ‖⟪x, P x⟫_ℂ‖ = (⟪x, P x⟫_ℂ).re := by
    have hPx_nn := Complex.nonneg_iff.mp (hP_pos.inner_nonneg_right x)
    rw [show ⟪x, P x⟫_ℂ = ((⟪x, P x⟫_ℂ).re : ℂ) from
      Complex.ext rfl (hPx_nn.2.symm.trans (Complex.ofReal_im _).symm),
      Complex.norm_real, Real.norm_of_nonneg hPx_nn.1, Complex.ofReal_re]
  have htsum_bound (c₀ : ℝ) (hc₀ : ∀ r : ι, ev r ≤ c₀) (x : H) :
      (⟪x, P x⟫_ℂ).re ≤ c₀ * ‖x‖ ^ 2 := by
    obtain ⟨hs_x, ht_x⟩ := orthonormal_tsum_inner_sq_le hu_ortho x
    have h1 : (⟪x, P x⟫_ℂ).re ≤ c₀ * ∑' r : ι, ‖⟪u r, x⟫_ℂ‖ ^ 2 := by
      rw [← (hasSum_inner_of_hasSum_rankOne hP_hasSum x).tsum_eq, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun r ↦ mul_le_mul_of_nonneg_right (hc₀ r) (sq_nonneg _))
        (hasSum_inner_of_hasSum_rankOne hP_hasSum x).summable (hs_x.mul_left _)
    exact h1.trans (mul_le_mul_of_nonneg_left ht_x ((hev_pos hι_ne.some).le.trans (hc₀ hι_ne.some)))
  let F : Set ι := {r : ι | ‖P‖ / 2 ≤ ev r}; have hF_fin : F.Finite :=
    (Filter.eventually_cofinite.mp ((tendsto_order.mp hev_null).2 (‖P‖ / 2)
      (half_pos hP_norm_pos))).subset fun _ hr ↦ not_lt.mpr hr
  have hF_ne : F.Nonempty := by
    by_contra hF_empty; rw [Set.not_nonempty_iff_eq_empty] at hF_empty
    obtain ⟨z, ⟨_, hw_mem, rfl⟩, hz_gt⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image _ ⟨⟪u hι_ne.some, P (u hι_ne.some)⟫_ℂ,
        P.inner_apply_self_mem_numericalRange (hu_ortho.1 hι_ne.some)⟩)
      (by rw [hP_sa.numericalRadius_eq_opNorm]; linarith : ‖P‖ / 2 < P.numericalRadius)
    rcases (P.mem_numericalRange_iff).mp hw_mem with ⟨x, hx, rfl⟩
    have := htsum_bound (‖P‖ / 2) (fun r ↦ le_of_not_gt fun hgt ↦ by
      have : r ∈ F := hgt.le; rwa [hF_empty] at this) x
    rw [hx, one_pow, mul_one, hnorm_Px] at *; linarith
  obtain ⟨r_max, hr_max_mem, hr_max_ge⟩ :=
    Finset.exists_max_image hF_fin.toFinset ev (hF_fin.toFinset_nonempty.mpr hF_ne)
  have hr_max_all : ∀ r : ι, ev r ≤ ev r_max := fun r ↦ by
    by_cases hr : r ∈ hF_fin.toFinset
    · exact hr_max_ge r hr
    · have h1 : ev r < ‖P‖ / 2 := not_le.mp (hF_fin.mem_toFinset.not.mp hr)
      exact h1.le.trans (show ‖P‖ / 2 ≤ ev r_max from hF_fin.mem_toFinset.mp hr_max_mem)
  have hr_max_eq : ev r_max = ‖P‖ := by
    refine le_antisymm (hev_le_norm r_max) ?_; rw [← hP_sa.numericalRadius_eq_opNorm]
    refine (ContinuousLinearMap.numericalRadius_le_iff (hev_pos r_max).le).mpr fun x hx ↦ ?_
    rw [hnorm_Px]; simpa [hx] using htsum_bound (ev r_max) hr_max_all x
  let I_max : Set ι := {r : ι | ev r = ‖P‖}
  have : Finite I_max := (Set.Finite.subset hF_fin fun r hr ↦ by
    dsimp [I_max, F] at hr ⊢; linarith).to_subtype
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range fun r : I_max ↦ u r.1)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace W := (Submodule.isComplete_of_finiteDimensional W).completeSpace_coe
  let w_max : W := ⟨u r_max, Submodule.subset_span ⟨⟨r_max, hr_max_eq⟩, rfl⟩⟩
  have hW_eig : ∀ w : W, P (w : H) = (‖P‖ : ℂ) • (w : H) := by
    rintro ⟨_, hw_mem⟩; induction hw_mem using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨r, rfl⟩; dsimp only; rw [hev_eig r.1, r.2]; rfl
    | zero => simp
    | add _ _ _ _ ihx ihy => simp [map_add, ihx, ihy, smul_add]
    | smul a _ _ ihx => simp [map_smul, ihx, smul_comm a]
  have hinner_P (z : H) : ‖T z‖ ^ 2 = (⟪z, P z⟫_ℂ).re :=
    (congrArg Complex.re (inner_star_mul_self_apply T z)).symm.trans (Complex.ofReal_re _)
  have hTW_norm (w : W) : ‖T (w : H)‖ ^ 2 = ‖T‖ ^ 2 * ‖w‖ ^ 2 := by
    simp only [hinner_P (w : H), hW_eig w, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hP_norm, Submodule.norm_coe]
  let F_sub : Set ι := {r : ι | r ∉ I_max ∧ ‖P‖ / 2 ≤ ev r}
  have hF_sub_fin : F_sub.Finite := hF_fin.subset fun _ h ↦ h.2
  obtain ⟨M_perp, hM_nn, hM_lt, hM_bound⟩ :
      ∃ M_perp : ℝ, 0 ≤ M_perp ∧ M_perp < ‖P‖ ∧ ∀ r : ι, r ∉ I_max → ev r ≤ M_perp := by
    rcases F_sub.eq_empty_or_nonempty with hemp | hne
    · exact ⟨‖P‖ / 2, by positivity, by linarith,
        fun r hr ↦ not_lt.mp fun hgt ↦ hemp.subset ⟨hr, hgt.le⟩⟩
    · obtain ⟨r₁, hr₁_mem, hr₁_ge⟩ :=
        Finset.exists_max_image hF_sub_fin.toFinset ev (hF_sub_fin.toFinset_nonempty.mpr hne)
      have hr₁_sub : r₁ ∈ F_sub := hF_sub_fin.mem_toFinset.mp hr₁_mem
      refine ⟨ev r₁, (hev_pos r₁).le, lt_of_le_of_ne (hev_le_norm r₁) hr₁_sub.1, fun r hr ↦ ?_⟩
      by_cases hrF : r ∈ F_sub
      · exact hr₁_ge r (hF_sub_fin.mem_toFinset.mpr hrF)
      · have hlt : ev r < ‖P‖ / 2 := not_le.mp fun hge ↦ hrF ⟨hr, hge⟩; linarith [hr₁_sub.2]
  have hTy_bound (y : Wᗮ) : ‖T (y : H)‖ ^ 2 ≤ M_perp * ‖y‖ ^ 2 := by
    rw [hinner_P (y : H)]; obtain ⟨hs_y, ht_y⟩ := orthonormal_tsum_inner_sq_le hu_ortho (y : H)
    have htsum_le : (⟪(y : H), P (y : H)⟫_ℂ).re ≤ ∑' r : ι, M_perp * ‖⟪u r, (y : H)⟫_ℂ‖ ^ 2 := by
      rw [← (hasSum_inner_of_hasSum_rankOne hP_hasSum (y : H)).tsum_eq]
      refine Summable.tsum_le_tsum (fun r ↦ ?_)
        (hasSum_inner_of_hasSum_rankOne hP_hasSum (y : H)).summable (hs_y.mul_left _)
      by_cases hrI : r ∈ I_max
      · simp [y.2 (u r) (Submodule.subset_span ⟨⟨r, hrI⟩, rfl⟩)]
      · exact mul_le_mul_of_nonneg_right (hM_bound r hrI) (sq_nonneg _)
    rw [tsum_mul_left] at htsum_le; rw [Submodule.norm_coe] at ht_y
    exact htsum_le.trans (mul_le_mul_of_nonneg_left ht_y hM_nn)
  let Q_W : W →L[ℂ] W := W.starProjection.codRestrict W (fun x ↦ W.starProjection_apply_mem x)
    |>.comp ((star T * S).comp W.subtypeL)
  have hQW_inner (w : W) : ⟪w, Q_W w⟫_ℂ = ⟪(w : H), (star T * S) (w : H)⟫_ℂ := by
    change ⟪(w : H), W.starProjection ((star T * S) (w : H))⟫_ℂ = _
    have horth := (Submodule.mem_orthogonal' _ _).mp
      (W.sub_starProjection_mem_orthogonal ((star T * S) (w : H))) (w : H) w.2
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [← inner_conj_symm (w : H) (W.starProjection _), ← horth, inner_conj_symm]
  have hzero_mem_W : (0 : ℂ) ∈ Q_W.numericalRange := by
    by_contra hnot0
    obtain ⟨z₀, ⟨t₀, ht₀_sph, rfl⟩, hz₀_min⟩ :=
      ((isCompact_sphere (0 : W) 1).image (continuous_id.inner Q_W.continuous)).exists_isMinOn
        ⟨⟪w_max, Q_W w_max⟫_ℂ, ⟨w_max, by simp [show ‖w_max‖ = 1 from hu_ortho.1 r_max], rfl⟩⟩
        continuous_norm.continuousOn
    have hz₀_nr := Q_W.inner_apply_self_mem_numericalRange (by simpa using ht₀_sph)
    have hz₀_sq_pos : 0 < ‖⟪t₀, Q_W t₀⟫_ℂ‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hnot0 (h0 ▸ hz₀_nr))
    have hsep_num : ∀ z ∈ Q_W.numericalRange,
        ‖⟪t₀, Q_W t₀⟫_ℂ‖ ^ 2 ≤ (star ⟪t₀, Q_W t₀⟫_ℂ * z).re := by
      intro z hz; have hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖⟪t₀, Q_W t₀⟫_ℂ‖ ^ 2 ≤ ‖(1 - t) • ⟪t₀, Q_W t₀⟫_ℂ + t • z‖ ^ 2 := fun t ht ↦ by
        have hmem_nr := Q_W.convex_numericalRange hz₀_nr hz
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
        rcases (Q_W.mem_numericalRange_iff).mp hmem_nr with ⟨v, hv_le, hv_eq⟩
        have hv_ne : v ≠ 0 :=
          fun h0 ↦ hnot0 (by rw [← hv_eq, h0, inner_zero_left] at hmem_nr; exact hmem_nr)
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          ((hz₀_min ⟨unitize v, by simp [norm_unitize hv_ne], rfl⟩).trans ?_)
        dsimp only [id_eq]
        rw [← hv_eq, inner_self_clm_unitize Q_W hv_ne, hv_le, one_pow, Complex.ofReal_one, one_mul]
      by_contra hlt; push Not at hlt; let d : ℂ := z - ⟪t₀, Q_W t₀⟫_ℂ
      have hre_neg : (star ⟪t₀, Q_W t₀⟫_ℂ * d).re < 0 := by
        have h1 : star ⟪t₀, Q_W t₀⟫_ℂ * d =
            star ⟪t₀, Q_W t₀⟫_ℂ * z - ((‖⟪t₀, Q_W t₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          dsimp [d]; rw [mul_sub, RCLike.conj_mul]; push_cast; rfl
        rw [h1, Complex.sub_re, Complex.ofReal_re]; linarith
      let s₀ : ℝ := min 1 (-(star ⟪t₀, Q_W t₀⟫_ℂ * d).re / (‖d‖ ^ 2 + 1))
      have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (div_pos (neg_pos.mpr hre_neg) (by positivity))
      have hq := hquad s₀ ⟨hs₀_pos.le, min_le_left _ _⟩
      rw [show (1 - s₀) • ⟪t₀, Q_W t₀⟫_ℂ + s₀ • z =
            ⟪t₀, Q_W t₀⟫_ℂ + (s₀ : ℂ) • d by
          simp only [d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
            smul_eq_mul]; ring,
        norm_add_sq_complex, inner_smul_right,
        show ⟪⟪t₀, Q_W t₀⟫_ℂ, d⟫_ℂ = star ⟪t₀, Q_W t₀⟫_ℂ * d by
          rw [RCLike.inner_apply, mul_comm, Complex.star_def],
        Complex.re_ofReal_mul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs₀_pos.le] at hq
      have hmul_le := (le_div_iff₀ (show 0 < ‖d‖ ^ 2 + 1 by positivity)).mp
        (min_le_right 1 (-(star ⟪t₀, Q_W t₀⟫_ℂ * d).re / (‖d‖ ^ 2 + 1)))
      nlinarith [sq_nonneg ‖d‖]
    let z₀ : ℂ := ⟪t₀, Q_W t₀⟫_ℂ; have hsep_w (w : W) :
        ‖w‖ ^ 2 * ‖z₀‖ ^ 2 ≤ (star z₀ * ⟪(w : H), (star T * S) (w : H)⟫_ℂ).re := by
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have h1 := hsep_num ⟪unitize w, Q_W (unitize w)⟫_ℂ
          (Q_W.inner_apply_self_mem_numericalRange (norm_unitize hw0))
        rw [hQW_inner (unitize w)] at h1
        have hscale : ⟪(w : H), (star T * S) (w : H)⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) *
            ⟪((unitize w : W) : H), (star T * S) ((unitize w : W) : H)⟫_ℂ := by
          simpa [unitize_def] using inner_self_clm_unitize (star T * S)
            (fun h ↦ hw0 (Subtype.ext h))
        rw [hscale, ← mul_assoc, mul_comm (star z₀), mul_assoc, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)
    let α : ℝ := ‖P‖ - M_perp; have hα_pos : 0 < α := sub_pos.mpr hM_lt
    let M₁ : ℝ := 6 * ‖z₀‖ * ‖T‖ * ‖S‖; let M₂ : ℝ := ‖z₀‖ ^ 2 * ‖S‖ ^ 2
    let r : ℝ := min (min 1 (α / (4 * ‖z₀‖ ^ 2))) (‖z₀‖ ^ 2 / (M₁ ^ 2 / (2 * α) + M₂ + 1))
    have hr_pos : 0 < r := lt_min (lt_min zero_lt_one (div_pos hα_pos (by positivity)))
      (div_pos hz₀_sq_pos (by positivity))
    have hr_α : 2 * r * ‖z₀‖ ^ 2 ≤ α / 2 := by
      have h1 : r ≤ α / (4 * ‖z₀‖ ^ 2) := (min_le_left _ _).trans (min_le_right _ _)
      linarith [(le_div_iff₀ (show 0 < 4 * ‖z₀‖ ^ 2 by positivity)).mp h1]
    have hr_quad : (M₁ ^ 2 / (2 * α) + M₂) * r ^ 2 ≤ r * ‖z₀‖ ^ 2 := by
      have h1 : r ≤ ‖z₀‖ ^ 2 / (M₁ ^ 2 / (2 * α) + M₂ + 1) := min_le_right _ _
      have h2 := (le_div_iff₀ (show 0 < M₁ ^ 2 / (2 * α) + M₂ + 1 by positivity)).mp h1
      nlinarith [sq_nonneg r]
    let c : ℂ := -((r : ℂ) * star z₀); have hc_norm : ‖c‖ = r * ‖z₀‖ := by
      dsimp [c]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_conj]
    have hsq_bound (x : H) : ‖(T + c • S) x‖ ^ 2 ≤ (‖T‖ ^ 2 - r * ‖z₀‖ ^ 2) * ‖x‖ ^ 2 := by
      let w : W := W.starProjection.codRestrict W (fun z ↦ W.starProjection_apply_mem z) x
      let y : Wᗮ := ⟨x - (w : H), W.sub_starProjection_mem_orthogonal x⟩
      have hx_split : x = (w : H) + (y : H) := (add_sub_cancel (w : H) x).symm
      have hwy_orth : ⟪(w : H), (y : H)⟫_ℂ = 0 := y.2 (w : H) w.2
      have hwy_sq : ‖(w : H)‖ ^ 2 + ‖(y : H)‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 := norm_add_sq_complex (w : H) (y : H)
        rw [hwy_orth, Complex.zero_re, mul_zero, add_zero, ← hx_split] at h1; exact h1.symm
      have hw_le : ‖(w : H)‖ ≤ ‖x‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(y : H)‖])
      have hy_le : ‖(y : H)‖ ≤ ‖x‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(w : H)‖])
      have hTx_sq : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 - α * ‖(y : H)‖ ^ 2 := by
        have hTwTy_orth : ⟪T (w : H), T (y : H)⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            ← mul_apply_eq_comp]; change ⟪P (w : H), (y : H)⟫_ℂ = 0
          rw [hW_eig w, inner_smul_left, hwy_orth, mul_zero]
        have hpy := norm_add_sq_complex (T (w : H)) (T (y : H))
        rw [hTwTy_orth, Complex.zero_re, mul_zero, add_zero, ← map_add, ← hx_split] at hpy
        have h1 := hTW_norm w; have h2 := hTy_bound y
        rw [← Submodule.norm_coe w] at h1; rw [← Submodule.norm_coe y] at h2
        dsimp [α]; nlinarith [sq_nonneg ‖(y : H)‖]
      have hcross_bound : 2 * (c * ⟪T x, S x⟫_ℂ).re ≤
          -2 * r * ‖z₀‖ ^ 2 * ‖(w : H)‖ ^ 2 + M₁ * r * ‖x‖ * ‖(y : H)‖ := by
        have h1 : ⟪T x, S x⟫_ℂ = ⟪(w : H), (star T * S) (w : H)⟫_ℂ +
            (⟪T (w : H), S (y : H)⟫_ℂ + ⟪T (y : H), S (w : H)⟫_ℂ + ⟪T (y : H), S (y : H)⟫_ℂ) := by
          rw [hx_split, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
            mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]; ring
        have hre_split : (c * ⟪T x, S x⟫_ℂ).re =
            -(r * (star z₀ * ⟪(w : H), (star T * S) (w : H)⟫_ℂ).re) +
            (c * (⟪T (w : H), S (y : H)⟫_ℂ + ⟪T (y : H), S (w : H)⟫_ℂ +
              ⟪T (y : H), S (y : H)⟫_ℂ)).re := by
          rw [show c * ⟪T x, S x⟫_ℂ = -((r : ℂ) * (star z₀ * ⟪(w : H), (star T * S) (w : H)⟫_ℂ)) +
            c * (⟪T (w : H), S (y : H)⟫_ℂ + ⟪T (y : H), S (w : H)⟫_ℂ + ⟪T (y : H), S (y : H)⟫_ℂ)
            by rw [h1]; dsimp [c]; ring, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul]
        have hrem : (c * (⟪T (w : H), S (y : H)⟫_ℂ + ⟪T (y : H), S (w : H)⟫_ℂ +
            ⟪T (y : H), S (y : H)⟫_ℂ)).re ≤ 3 * ‖z₀‖ * ‖T‖ * ‖S‖ * r * ‖x‖ * ‖(y : H)‖ :=
          calc _ ≤ ‖c‖ * ‖⟪T (w : H), S (y : H)⟫_ℂ + ⟪T (y : H), S (w : H)⟫_ℂ +
                  ⟪T (y : H), S (y : H)⟫_ℂ‖ := (Complex.re_le_norm _).trans_eq (norm_mul _ _)
            _ ≤ ‖c‖ * (‖⟪T (w : H), S (y : H)⟫_ℂ‖ + ‖⟪T (y : H), S (w : H)⟫_ℂ‖ +
                  ‖⟪T (y : H), S (y : H)⟫_ℂ‖) := by
                gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
            _ ≤ ‖c‖ * (‖T (w : H)‖ * ‖S (y : H)‖ + ‖T (y : H)‖ * ‖S (w : H)‖ +
                  ‖T (y : H)‖ * ‖S (y : H)‖) := by gcongr <;> exact norm_inner_le_norm _ _
            _ ≤ (r * ‖z₀‖) * ((‖T‖ * ‖x‖) * (‖S‖ * ‖(y : H)‖) +
                  (‖T‖ * ‖(y : H)‖) * (‖S‖ * ‖x‖) + (‖T‖ * ‖(y : H)‖) * (‖S‖ * ‖x‖)) := by
                rw [← hc_norm]; gcongr
                · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
                · exact S.le_opNorm _
                · exact T.le_opNorm _
                · exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
                · exact T.le_opNorm _
                · exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _))
            _ = 3 * ‖z₀‖ * ‖T‖ * ‖S‖ * r * ‖x‖ * ‖(y : H)‖ := by ring
        have hw_sep := mul_le_mul_of_nonneg_left (hsep_w w) hr_pos.le
        rw [← Submodule.norm_coe w] at hw_sep; dsimp [M₁]; linarith
      have hcSx_le : ‖(c • S) x‖ ^ 2 ≤ M₂ * r ^ 2 * ‖x‖ ^ 2 := by
        rw [smul_apply, norm_smul, hc_norm]
        have h1 : r * ‖z₀‖ * ‖S x‖ ≤ r * ‖z₀‖ * (‖S‖ * ‖x‖) := by gcongr; exact S.le_opNorm x
        have h2 : (r * ‖z₀‖ * (‖S‖ * ‖x‖)) ^ 2 = M₂ * r ^ 2 * ‖x‖ ^ 2 := by dsimp [M₂]; ring
        exact ((sq_le_sq₀ (by positivity) (by positivity)).mpr h1).trans_eq h2
      have h_amgm : M₁ * r * ‖x‖ * ‖(y : H)‖ ≤
          (α / 2) * ‖(y : H)‖ ^ 2 + (M₁ ^ 2 / (2 * α)) * r ^ 2 * ‖x‖ ^ 2 := by
        have h1 : 0 ≤ (α * ‖(y : H)‖ - M₁ * r * ‖x‖) ^ 2 / (2 * α) := by positivity
        linarith [show (α * ‖(y : H)‖ - M₁ * r * ‖x‖) ^ 2 / (2 * α) =
          (α / 2) * ‖(y : H)‖ ^ 2 + (M₁ ^ 2 / (2 * α)) * r ^ 2 * ‖x‖ ^ 2 -
          M₁ * r * ‖x‖ * ‖(y : H)‖ by field_simp [hα_pos.ne']; ring]
      have hexp := norm_add_sq_complex (T x) ((c • S) x); rw [smul_apply, inner_smul_right] at hexp
      calc ‖(T + c • S) x‖ ^ 2 = ‖T x‖ ^ 2 + 2 * (c * ⟪T x, S x⟫_ℂ).re + ‖(c • S) x‖ ^ 2 := by
            rw [add_apply, smul_apply, hexp]
        _ ≤ (‖T‖ ^ 2 * ‖x‖ ^ 2 - α * ‖(y : H)‖ ^ 2) +
            (-2 * r * ‖z₀‖ ^ 2 * ‖(w : H)‖ ^ 2 + M₁ * r * ‖x‖ * ‖(y : H)‖) +
            M₂ * r ^ 2 * ‖x‖ ^ 2 := add_le_add (add_le_add hTx_sq hcross_bound) hcSx_le
        _ ≤ (‖T‖ ^ 2 - r * ‖z₀‖ ^ 2) * ‖x‖ ^ 2 := by
            linarith [show -2 * r * ‖z₀‖ ^ 2 * ‖(w : H)‖ ^ 2 = -2 * r * ‖z₀‖ ^ 2 * ‖x‖ ^ 2 +
              2 * r * ‖z₀‖ ^ 2 * ‖(y : H)‖ ^ 2 by linear_combination -2 * r * ‖z₀‖ ^ 2 * hwy_sq,
              mul_le_mul_of_nonneg_right hr_α (sq_nonneg ‖(y : H)‖), h_amgm,
              mul_le_mul_of_nonneg_right hr_quad (sq_nonneg ‖x‖)]
    have hBJ_sq : ‖T‖ ^ 2 ≤ ‖T + c • S‖ ^ 2 :=
      (sq_le_sq₀ hT_norm_pos.le (norm_nonneg _)).mpr (hBJ c)
    have hpos_sub : 0 ≤ ‖T‖ ^ 2 - r * ‖z₀‖ ^ 2 := by
      have : α ≤ ‖T‖ ^ 2 := by dsimp [α]; linarith [hP_norm, hM_nn]
      linarith
    have h_op : ‖T + c • S‖ ≤ √(‖T‖ ^ 2 - r * ‖z₀‖ ^ 2) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
          ← Real.sqrt_mul hpos_sub]; exact Real.sqrt_le_sqrt (hsq_bound x)
    nlinarith [norm_nonneg (T + c • S), Real.sqrt_nonneg (‖T‖ ^ 2 - r * ‖z₀‖ ^ 2),
      Real.sq_sqrt hpos_sub, hr_pos, hz₀_sq_pos]
  obtain ⟨η_W, hη_W, hQW_zero⟩ := Q_W.mem_numericalRange_iff.mp hzero_mem_W
  refine ⟨(η_W : H), hη_W, ?_, by rwa [← hQW_inner]⟩
  nlinarith [norm_nonneg (T (η_W : H)), hT_norm_pos,
    show ‖T (η_W : H)‖ ^ 2 = ‖T‖ ^ 2 by rw [hTW_norm η_W, hη_W, one_pow, mul_one]]
end HilbertAlgebraHelpers
lemma compactIdealSub_bjEquivQuasiStrong
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    BJEquivQuasiStrong (CompactIdealSub H) (CompactIdealSub H) := by
  have : Nontrivial (CompactIdealSub H) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact ⟨rankOneCompact v v, 0, fun h0 ↦ rankOne_ne_zero (𝕜 := ℂ) hv hv
      (by simpa [coe_rankOneCompact] using congrArg Subtype.val h0)⟩
  refine fun A B ↦ ⟨quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames, fun hBJ ↦ ?_⟩
  by_cases hA0 : A = 0
  · subst hA0; obtain ⟨ρ, hρ⟩ := extremePoints_stateSpace_nonempty (A := CompactIdealSub H)
    exact ⟨ρ, hρ, by simp, by simp⟩
  · obtain ⟨η, hη, hAη_norm, hη_AS⟩ := exists_unit_vector_birkhoffJames_compact
      (fun h ↦ hA0 (Subtype.ext h)) (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp
        ((KIdeal H).mem_toNonUnitalStarSubalgebra.mp A.2)) fun c ↦ hBJ c
    refine ⟨vectorState (CompactIdealSub H) η,
      vector_state_mem_extremePoints_compactTwoSidedIdeal hη, ?_, hη_AS⟩
    rw [vectorState_apply, cstarInner_self_apply]
    change ⟪η, (star (A : H →L[ℂ] H) * (A : H →L[ℂ] H)) η⟫_ℂ = _
    rw [inner_star_mul_self_apply, hAη_norm]; simp
/-- **Proposition 3.2 (second part)**: quasi-strong and ordinary Birkhoff–James orthogonality
coincide on every right Hilbert `K(H)`-module `M` (for a nonzero complex Hilbert space `H`). -/
theorem bjEquivQuasiStrong_compactOperators
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [SMul (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)ᵐᵒᵖ M]
    [CStarModule (ContinuousLinearMap.compactTwoSidedIdeal ℂ H)ᵐᵒᵖ M] :
    BJEquivQuasiStrong (ContinuousLinearMap.compactTwoSidedIdeal ℂ H) M := by
  let eK := (KIdeal H).toNonUnitalStarSubalgebraEquiv.symm
  have heK_coe (a : CompactIdealSub H) : ((eK a : KIdeal H) : H →L[ℂ] H) = (a : H →L[ℂ] H) :=
    TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_symm_apply _ a
  have : StarOrderedRing (KIdeal H) := StarOrderedRing.of_nonneg_iff'
    (fun {a b} h z ↦ show z + a ≤ z + b from add_le_add_right (α := H →L[ℂ] H) h (z : H →L[ℂ] H))
    fun k ↦ ⟨fun hk ↦ by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (show (0 : CompactIdealSub H) ≤
        eK.symm k by
          change (0 : H →L[ℂ] H) ≤ ((KIdeal H).toNonUnitalStarSubalgebraEquiv k : H →L[ℂ] H)
          rw [TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_apply]; exact hk)
      refine ⟨eK s, Subtype.ext ?_⟩
      change (k : H →L[ℂ] H) = star (eK s : H →L[ℂ] H) * (eK s : H →L[ℂ] H); rw [heK_coe]
      exact (TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_apply _ k).symm.trans
        (congrArg Subtype.val hs),
      fun ⟨s, hs⟩ ↦ by rw [hs]; exact star_mul_self_nonneg (s : H →L[ℂ] H)⟩
  exact bjEquivQuasiStrong_of_algebra (M := M) (bjEquivQuasiStrong_of_starAlgEquiv eK
    (fun a ↦ by change ‖((eK a : KIdeal H) : H →L[ℂ] H)‖ = ‖(a : H →L[ℂ] H)‖; rw [heK_coe])
    (fun a ↦ by change (0 : H →L[ℂ] H) ≤ ((eK a : KIdeal H) : H →L[ℂ] H) ↔
        (0 : H →L[ℂ] H) ≤ (a : H →L[ℂ] H); rw [heK_coe]) (compactIdealSub_bjEquivQuasiStrong H))
end AlgebraToModule
end Papers.arxiv_2511_15086

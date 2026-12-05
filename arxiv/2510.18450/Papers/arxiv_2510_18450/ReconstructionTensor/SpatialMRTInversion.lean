module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.InjectivityFull.SpatialMRT

/-!
# Constructive Spherical Inversion of the Spatial Momentum Ray Transform

This module provides a constructive inversion operator `reconstructSpatialMRT` recovering a
smooth compactly supported symmetric spatial `m`-tensor field `g` on `SpaceVec n` (`2 ≤ n`)
from its top spherical spatial Momentum Ray Transform `spatialMRT m m g · ω` restricted solely
to unit directions `ω ∈ Metric.sphere (0 : SpaceVec n) 1`:

- `tensorAssemble`: assembles a spatial `(m + 1)`-tensor from its `n` coordinate slices.
- `reconstructSpatial0`: Fourier-slice inversion on orthogonal hyperplanes for `m = 0`.
- `spatialMomentLower`, `spatialHomogLift`, `spatialSliceMRTData`: degree-`0` spherical extension
  and rank-reduction step recovering `spatialMRT m m (tensorSlice (g ·) p)` on the unit sphere.
- `reconstructSpatialMRT_eq` and `reconstructSpatialMRT_eq_of_eqOn_sphere`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace Topology

section TensorAssembly

/-- Assemble a spatial `(m + 1)`-tensor from its `n` coordinate slices `S : Fin n → SpaceVec n
[×m]→L[ℝ] ℂ`, satisfying `T v = ∑ p, v (Fin.last m) p * S p (Fin.init v)`. -/
def tensorAssemble {n m : ℕ} (S : Fin n → (SpaceVec n) [×m]→L[ℝ] ℂ) :
    (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ where
  toFun v := ∑ p : Fin n, (v (Fin.last m) p : ℂ) * S p (Fin.init v)
  map_update_add' v i x y := by
    classical
    by_cases hi : i = Fin.last m
    · subst hi
      have hinit : ∀ w, Fin.init (Function.update v (Fin.last m) w) = Fin.init v := fun w ↦ by
        funext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
      simp only [hinit, Function.update_self, PiLp.add_apply, Complex.ofReal_add, add_mul,
        Finset.sum_add_distrib]
    · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hlast : ∀ w, Function.update v j₀.castSucc w (Fin.last m) = v (Fin.last m) :=
        fun w ↦ Function.update_of_ne (Fin.castSucc_ne_last j₀).symm _ _
      have hinit : ∀ w, Fin.init (Function.update v j₀.castSucc w) =
          Function.update (Fin.init v) j₀ w := fun w ↦ by
        funext k; dsimp only [Fin.init]
        by_cases hk : k = j₀
        · subst hk; simp
        · rw [Function.update_of_ne (by simpa [Fin.castSucc_inj] using hk),
            Function.update_of_ne hk]; rfl
      simp only [hlast, hinit, ContinuousMultilinearMap.map_update_add, mul_add,
        Finset.sum_add_distrib]
  map_update_smul' v i a x := by
    classical
    by_cases hi : i = Fin.last m
    · subst hi
      have hinit : ∀ w, Fin.init (Function.update v (Fin.last m) w) = Fin.init v := fun w ↦ by
        funext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
      simp only [hinit, Function.update_self, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.real_smul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hlast : ∀ w, Function.update v j₀.castSucc w (Fin.last m) = v (Fin.last m) :=
        fun w ↦ Function.update_of_ne (Fin.castSucc_ne_last j₀).symm _ _
      have hinit : ∀ w, Fin.init (Function.update v j₀.castSucc w) =
          Function.update (Fin.init v) j₀ w := fun w ↦ by
        funext k; dsimp only [Fin.init]
        by_cases hk : k = j₀
        · subst hk; simp
        · rw [Function.update_of_ne (by simpa [Fin.castSucc_inj] using hk),
            Function.update_of_ne hk]; rfl
      simp only [hlast, hinit, ContinuousMultilinearMap.map_update_smul, Complex.real_smul,
        RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]
  cont := by
    show Continuous (fun v : Fin (m + 1) → SpaceVec n ↦
      ∑ p : Fin n, (v (Fin.last m) p : ℂ) * S p (Fin.init v))
    refine continuous_finsetSum _ fun p _ ↦ Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ p).comp (continuous_apply (Fin.last m)))
    · exact (S p).cont.comp (continuous_pi fun j ↦ continuous_apply j.castSucc)

/-- Function-level unfolding of `tensorAssemble`. -/
lemma tensorAssemble_def {n m : ℕ} (S : Fin n → (SpaceVec n) [×m]→L[ℝ] ℂ) :
    (tensorAssemble S : (Fin (m + 1) → SpaceVec n) → ℂ) =
      fun (v : Fin (m + 1) → SpaceVec n) ↦
        ∑ p : Fin n, (v (Fin.last m) p : ℂ) * S p (Fin.init v) := by rfl

@[simp]
theorem tensorAssemble_apply {n m : ℕ} (S : Fin n → (SpaceVec n) [×m]→L[ℝ] ℂ)
    (v : Fin (m + 1) → SpaceVec n) :
    tensorAssemble S v = ∑ p : Fin n, (v (Fin.last m) p : ℂ) * S p (Fin.init v) := by rfl

/-- Reassembling a spatial `(m + 1)`-tensor from all its coordinate slices `tensorSlice T p`
recovers `T`. -/
theorem tensorAssemble_tensorSlice {n m : ℕ} (T : (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ) :
    tensorAssemble (fun p ↦ tensorSlice T p) = T := by
  ext v
  rw [tensorAssemble_apply]
  let L : SpaceVec n →L[ℝ] ℂ := T.toContinuousLinearMap v (Fin.last m)
  have hL : ∀ w : SpaceVec n, T (Function.update v (Fin.last m) w) = L w := fun _ ↦ rfl
  have hsnoc : ∀ w : SpaceVec n,
      Fin.snoc (Fin.init v) w = Function.update v (Fin.last m) w := fun w ↦
    funext (Fin.lastCases (by simp) fun j ↦ by
      rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j)]; rfl)
  have hterm : ∀ p : Fin n,
      (v (Fin.last m) p : ℂ) * tensorSlice T p (Fin.init v) =
        L (v (Fin.last m) p • EuclideanSpace.single p (1 : ℝ)) := fun p ↦ by
    rw [tensorSlice_apply, hsnoc, hL, map_smul, Complex.real_smul]
  have hsum_vec : v (Fin.last m) =
      ∑ p : Fin n, v (Fin.last m) p • EuclideanSpace.single p (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  simp_rw [hterm]
  rw [← map_sum, ← hsum_vec, ← hL, Function.update_eq_self]

end TensorAssembly

section BaseScalarInversion

private lemma exists_unit_orth_space {n : ℕ} (hn : 2 ≤ n) (ζ : SpaceVec n) :
    ∃ ω : SpaceVec n, ‖ω‖ = 1 ∧ ⟪ζ, ω⟫_ℝ = 0 := by
  by_cases hζ : ζ = 0
  · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp, by simp [hζ]⟩
  · have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ζ)
    rw [finrank_span_singleton (K := ℝ) hζ, finrank_euclideanSpace_fin] at hsum
    have hnt : Nontrivial ↥(ℝ ∙ ζ)ᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨y, hy_ne⟩ := exists_ne (0 : ↥(ℝ ∙ ζ)ᗮ)
    refine ⟨‖y.1‖⁻¹ • y.1, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hy_ne (Subtype.ext h0))]
    · rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero]

/-- Reconstructed spatial Fourier transform `unnormFourier (g · ![]) ζ` from `M = spatialMRT 0 0 g`
on `SpaceVec n × Metric.sphere 0 1` (`2 ≤ n`). -/
def reconstructSpatialFourier0 (n : ℕ) (M : SpaceVec n → SpaceVec n → ℂ) (ζ : SpaceVec n) : ℂ :=
  if h : 2 ≤ n then
    let ω := (exists_unit_orth_space h ζ).choose
    ∫ l : ↥(orthogonalHyperplane ω), Complex.exp (-Complex.I * (⟪l.1, ζ⟫_ℝ : ℂ)) * M l.1 ω
  else 0

/-- Constructive base-case (`m = 0`) inversion of `spatialMRT 0 0` from unit-sphere data. -/
def reconstructSpatial0 (n : ℕ) (M : SpaceVec n → SpaceVec n → ℂ) (x : SpaceVec n) :
    (SpaceVec n) [×0]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ SpaceVec n)
    (((2 * Real.pi) ^ (Module.finrank ℝ (SpaceVec n)) : ℝ)⁻¹ •
      ∫ ζ : SpaceVec n,
        Complex.exp (Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • reconstructSpatialFourier0 n M ζ)

private theorem reconstructSpatialFourier0_eq_of_eqOn_sphere {n : ℕ}
    {M₁ M₂ : SpaceVec n → SpaceVec n → ℂ}
    (heq : ∀ (y : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1, M₁ y ω = M₂ y ω)
    (ζ : SpaceVec n) :
    reconstructSpatialFourier0 n M₁ ζ = reconstructSpatialFourier0 n M₂ ζ := by
  by_cases h : 2 ≤ n
  · simp only [reconstructSpatialFourier0, dite_eq_left h]
    let ω := (exists_unit_orth_space h ζ).choose
    have hω_mem : ω ∈ Metric.sphere (0 : SpaceVec n) 1 := by
      simpa using (exists_unit_orth_space h ζ).choose_spec.1
    congr 1 with l
    rw [heq l.1 ω hω_mem]
  · simp only [reconstructSpatialFourier0, dite_eq_right h]

theorem reconstructSpatial0_eq_of_eqOn_sphere {n : ℕ}
    {M₁ M₂ : SpaceVec n → SpaceVec n → ℂ}
    (heq : ∀ (y : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1, M₁ y ω = M₂ y ω)
    (x : SpaceVec n) :
    reconstructSpatial0 n M₁ x = reconstructSpatial0 n M₂ x := by
  simp only [reconstructSpatial0, reconstructSpatialFourier0_eq_of_eqOn_sphere heq]

theorem reconstructSpatial0_eq {n : ℕ} (hn : 2 ≤ n)
    {g : SpaceVec n → (SpaceVec n) [×0]→L[ℝ] ℂ} (hg : IsSmoothCompactSpatialTensor n 0 g)
    (x : SpaceVec n) :
    reconstructSpatial0 n (spatialMRT 0 0 g) x = g x := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ SpaceVec n) ℂ ![]
  let h : SpaceVec n → ℂ := fun y ↦ g y ![]
  have hfun : h = L ∘ g := rfl
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := hfun ▸ L.contDiff.comp hg.contDiff
  have hh_cont : Continuous h := hh_cd.continuous
  have hh_cpt : HasCompactSupport h := hfun ▸ hg.hasCompactSupport.comp_left L.map_zero
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hF_int : Integrable (unnormFourier h) volume := integrable_unnormFourier hh_cd hh_cpt
  have hfour : ∀ ζ : SpaceVec n,
      reconstructSpatialFourier0 n (spatialMRT 0 0 g) ζ = unnormFourier h ζ := fun ζ ↦ by
    simp only [reconstructSpatialFourier0, dite_eq_left hn]
    have hspec := (exists_unit_orth_space hn ζ).choose_spec
    exact (spatialMRT_zero_fourier_slice hg hspec.1 hspec.2).symm
  dsimp only [reconstructSpatial0]
  simp_rw [hfour]
  rw [fourierInv_unnormFourier_eq hh_cont hh_int hF_int x]
  ext v
  rw [ContinuousMultilinearMap.constOfIsEmpty_apply, show v = ![] from Subsingleton.elim v ![]]

end BaseScalarInversion

section RecursiveSpatialInversion

/-- Degree-`m` moment extraction at `‖ω‖ = 1` from `M = spatialMRT (m + 1) (m + 1) g`:
`(-((m + 1 : ℂ)))⁻¹ * fderiv ℝ (fun y ↦ M y ω) x ω`. -/
def spatialMomentLower (m : ℕ) {n : ℕ} (M : SpaceVec n → SpaceVec n → ℂ)
    (x ω : SpaceVec n) : ℂ :=
  (-((m + 1 : ℂ)))⁻¹ * fderiv ℝ (fun y ↦ M y ω) x ω

/-- Degree-`0` homogeneous extension of spherical data `F : SpaceVec n → SpaceVec n → ℂ`
from `Metric.sphere 0 1` to `ℝ^n \ {0}`. -/
def spatialHomogLift {n : ℕ} (F : SpaceVec n → SpaceVec n → ℂ) (x η : SpaceVec n) : ℂ :=
  if η = 0 then 0 else F x (‖η‖⁻¹ • η)

/-- Rank-reduction step reconstructing `spatialMRT m m (tensorSlice (g ·) p)` on `Metric.sphere 0 1`
from `M = spatialMRT (m + 1) (m + 1) g` on `Metric.sphere 0 1`. -/
def spatialSliceMRTData (m : ℕ) {n : ℕ} (M : SpaceVec n → SpaceVec n → ℂ) (p : Fin n)
    (x ω : SpaceVec n) : ℂ :=
  ((m + 1 : ℂ))⁻¹ *
    (fderiv ℝ (fun η ↦ spatialHomogLift (spatialMomentLower m M) x η) ω
        (EuclideanSpace.single p (1 : ℝ)) -
      fderiv ℝ (fun y ↦ M y ω) x (EuclideanSpace.single p (1 : ℝ)))

private lemma spatialSliceMRTData_eq_of_eqOn_sphere (m : ℕ) {n : ℕ}
    {M₁ M₂ : SpaceVec n → SpaceVec n → ℂ}
    (heq : ∀ (y : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1, M₁ y ω = M₂ y ω)
    (p : Fin n) (x : SpaceVec n) {ω : SpaceVec n} (hω : ω ∈ Metric.sphere (0 : SpaceVec n) 1) :
    spatialSliceMRTData m M₁ p x ω = spatialSliceMRTData m M₂ p x ω := by
  have hlow : ∀ (y : SpaceVec n), ∀ ω' ∈ Metric.sphere (0 : SpaceVec n) 1,
      spatialMomentLower m M₁ y ω' = spatialMomentLower m M₂ y ω' := fun y ω' hω' ↦ by
    have hfun : (fun z ↦ M₁ z ω') = fun z ↦ M₂ z ω' := funext fun z ↦ heq z ω' hω'
    simp only [spatialMomentLower, hfun]
  have hhom : (fun η ↦ spatialHomogLift (spatialMomentLower m M₁) x η) =
      fun η ↦ spatialHomogLift (spatialMomentLower m M₂) x η := by
    ext η; dsimp only [spatialHomogLift]
    split_ifs with h0
    · rfl
    · have hunit : ‖η‖⁻¹ • η ∈ Metric.sphere (0 : SpaceVec n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      exact hlow x _ hunit
  have hfunω : (fun y ↦ M₁ y ω) = fun y ↦ M₂ y ω := funext fun y ↦ heq y ω hω
  simp only [spatialSliceMRTData, hhom, hfunω]

private lemma spatialSliceMRTData_eq_spatialMRT {n m : ℕ}
    {g : SpaceVec n → (SpaceVec n) [×(m + 1)]→L[ℝ] ℂ}
    (hg : IsSmoothCompactSpatialTensor n (m + 1) g) (p : Fin n) (x : SpaceVec n)
    {ω : SpaceVec n} (hω : ω ∈ Metric.sphere (0 : SpaceVec n) 1) :
    spatialSliceMRTData m (spatialMRT (m + 1) (m + 1) g) p x ω =
      spatialMRT m m (fun y ↦ tensorSlice (g y) p) x ω := by
  have hω_norm : ‖ω‖ = 1 := by simpa using hω
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  have hm1_ne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hlow : ∀ (y : SpaceVec n), ∀ ω' ∈ Metric.sphere (0 : SpaceVec n) 1,
      spatialMomentLower m (spatialMRT (m + 1) (m + 1) g) y ω' =
        spatialMRT (m + 1) m g y ω' := fun y ω' hω' ↦ by
    have hω'_ne : ω' ≠ 0 := by rintro rfl; simp at hω'
    have hderiv := iteratedDirectionalDeriv_spatialMRT (p := 1) (k := m + 1) (by omega) hg y hω'_ne
    simp only [Function.iterate_one, dirDeriv_apply, pow_one, Nat.descFactorial_one,
      Nat.add_sub_cancel] at hderiv
    dsimp only [spatialMomentLower]
    rw [hderiv]; push_cast; field_simp [hm1_ne]
  have hhom_eq : ∀ η : SpaceVec n, η ≠ 0 →
      spatialHomogLift (spatialMomentLower m (spatialMRT (m + 1) (m + 1) g)) x η =
        spatialMRT (m + 1) m g x η := fun η hη ↦ by
    have hr : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hunit : ‖η‖⁻¹ • η ∈ Metric.sphere (0 : SpaceVec n) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hr.ne']
    rw [spatialHomogLift, ite_eq_right hη, hlow x _ hunit]
    have hsmul := spatialMRT_homog_smul (n := n) (m := m + 1) (k := m) (g := g)
      (x := x) (ω := ‖η‖⁻¹ • η) hr
    have hrC : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, div_self (pow_ne_zero (m + 1) hrC),
      one_mul] at hsmul
    exact hsmul.symm
  have hev : (fun η ↦ spatialHomogLift (spatialMomentLower m (spatialMRT (m + 1) (m + 1) g)) x η)
      =ᶠ[𝓝 ω] fun η ↦ spatialMRT (m + 1) m g x η :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hω_ne) hhom_eq
  dsimp only [spatialSliceMRTData]
  rw [hev.fderiv_eq, ← spatialMRT_rank_reducer m hg p x hω_ne]
  field_simp [hm1_ne]

/-- Constructive full-sphere inversion of `spatialMRT m m` on `SpaceVec n` (`2 ≤ n`), reading
only values `M x ω` at `ω ∈ Metric.sphere (0 : SpaceVec n) 1`. -/
def reconstructSpatialMRT (n : ℕ) :
    (m : ℕ) → (SpaceVec n → SpaceVec n → ℂ) → SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ
  | 0, M, x => reconstructSpatial0 n M x
  | m + 1, M, x => tensorAssemble fun p ↦ reconstructSpatialMRT n m (spatialSliceMRTData m M p) x

/-- `reconstructSpatialMRT` depends only on the values of `M` on
`SpaceVec n × Metric.sphere 0 1`. -/
theorem reconstructSpatialMRT_eq_of_eqOn_sphere (n : ℕ) :
    ∀ (m : ℕ) {M₁ M₂ : SpaceVec n → SpaceVec n → ℂ},
      (∀ (y : SpaceVec n), ∀ ω ∈ Metric.sphere (0 : SpaceVec n) 1, M₁ y ω = M₂ y ω) →
      ∀ x : SpaceVec n, reconstructSpatialMRT n m M₁ x = reconstructSpatialMRT n m M₂ x
  | 0, _, _, heq, x => reconstructSpatial0_eq_of_eqOn_sphere heq x
  | m + 1, _, _, heq, x => by
    simp only [reconstructSpatialMRT]
    congr 1; funext p
    exact reconstructSpatialMRT_eq_of_eqOn_sphere n m
      (fun y ω hω ↦ spatialSliceMRTData_eq_of_eqOn_sphere m heq p y hω) x

/-- Full constructive recovery of a smooth compactly supported symmetric spatial `m`-tensor field
`g` from its top spherical spatial MRT `spatialMRT m m g · ω` on `Metric.sphere 0 1` (`2 ≤ n`). -/
theorem reconstructSpatialMRT_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) {g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ},
      IsSmoothCompactSpatialTensor n m g →
      ∀ x : SpaceVec n, reconstructSpatialMRT n m (spatialMRT m m g) x = g x
  | 0, _, hg, x => reconstructSpatial0_eq hn hg x
  | m + 1, g, hg, x => by
    simp only [reconstructSpatialMRT]
    have hslice : ∀ p : Fin n,
        reconstructSpatialMRT n m (spatialSliceMRTData m (spatialMRT (m + 1) (m + 1) g) p) x =
          tensorSlice (g x) p := fun p ↦ by
      rw [reconstructSpatialMRT_eq_of_eqOn_sphere n m
        (fun y ω hω ↦ spatialSliceMRTData_eq_spatialMRT hg p y hω) x]
      exact reconstructSpatialMRT_eq hn m (hg.tensorSlice p) x
    simp_rw [hslice]
    exact tensorAssemble_tensorSlice (g x)

end RecursiveSpatialInversion

end Papers.arxiv_2510_18450

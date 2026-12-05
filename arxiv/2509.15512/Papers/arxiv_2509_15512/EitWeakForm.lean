module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Complete Electrode Model (CEM) Weak Formulation and Sobolev Coercivity

Formalization of the Complete Electrode Model (CEM) forward problem from Section 4.1 (lines
690–726) of D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo, *Spotlight inversion by
orthogonal projections*, `arXiv:2509.15512` (`ProjectionPaperRevision.tex`).

Main declarations (`namespace Papers.«arxiv-2509.15512»`): `groundedSpace` and dimension/witness
lemmas; abstract `cemRealInnerBilin`, `cemElectrodeGap`, `cemBilin`, `cemCurrentFunctional`,
`cemBilin_self_pos`, `isCoercive_cemBilin_of_finiteDimensional`, `existsUnique_cemWeakSolution`;
infinite-dimensional `cemConductivityBilin`, `cemSobolevElectrodeGap`, `cemSobolevBilin`,
`isCoercive_cemSobolevBilin`, `existsUnique_cemSobolevWeakSolution`; and the 2D unit-ball witness
`cemSobolev_unitBall_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Grounded Electrode Space `ℝ^L_0` -/

section GroundedSpace

/-- Grounded electrode subspace `ℝ^L_0 = { U ∈ ℝ^L | ∑ ℓ, U ℓ = 0 }`. -/
noncomputable def groundedSpace (L : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin L)) :=
  LinearMap.ker (∑ ℓ : Fin L, (EuclideanSpace.proj (𝕜 := ℝ) ℓ).toLinearMap)

/-- Definitional formula for `groundedSpace`. -/
theorem groundedSpace_def (L : ℕ) : groundedSpace L =
    LinearMap.ker (∑ ℓ : Fin L, (EuclideanSpace.proj (𝕜 := ℝ) ℓ).toLinearMap) := rfl

/-- Membership characterization: `U ∈ groundedSpace L ↔ ∑ ℓ, U ℓ = 0`. -/
@[simp, grind =]
theorem mem_groundedSpace_iff {L : ℕ} {U : EuclideanSpace ℝ (Fin L)} :
    U ∈ groundedSpace L ↔ ∑ ℓ : Fin L, U ℓ = 0 := by
  simp [groundedSpace_def, LinearMap.mem_ker, LinearMap.sum_apply]

/-- For `L = 0`, `groundedSpace 0 = ⊥`. -/
theorem groundedSpace_zero_eq_bot : groundedSpace 0 = ⊥ := Subsingleton.elim _ _

/-- For `L = 1`, `groundedSpace 1 = ⊥`. -/
theorem groundedSpace_one_eq_bot : groundedSpace 1 = ⊥ := by
  rw [eq_bot_iff]; intro U hU; rw [mem_groundedSpace_iff, Fin.sum_univ_one] at hU
  rw [Submodule.mem_bot]; ext ℓ; fin_cases ℓ; exact hU

/-- For `1 ≤ L`, `Module.finrank ℝ (groundedSpace L) = L - 1`. -/
theorem finrank_groundedSpace {L : ℕ} (hL : 1 ≤ L) :
    Module.finrank ℝ (groundedSpace L) = L - 1 := by
  let f : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ :=
    ∑ ℓ : Fin L, (EuclideanSpace.proj (𝕜 := ℝ) ℓ).toLinearMap
  have hf_surj : Function.Surjective f := fun r ↦
    ⟨EuclideanSpace.single ⟨0, hL⟩ r, by simp [f, LinearMap.sum_apply, EuclideanSpace.single]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrn
  rw [show LinearMap.ker f = groundedSpace L from rfl] at hrn; omega

/-- Positive membership witness: `(1, -1) ∈ groundedSpace 2`. -/
theorem mem_groundedSpace_fin_two_witness :
    (WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ)) ∈ groundedSpace 2 := by
  rw [mem_groundedSpace_iff, Fin.sum_univ_two]; norm_num

/-- Negative membership witness: `(1, 1) ∉ groundedSpace 2`. -/
theorem not_mem_groundedSpace_fin_two_witness :
    (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) ∉ groundedSpace 2 := by
  rw [mem_groundedSpace_iff, Fin.sum_univ_two]; norm_num

end GroundedSpace

/-! ### 2. Abstract CEM Bilinear Form and Lax–Milgram Well-Posedness -/

section CemForm

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real inner product on `E` bundled as `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def cemRealInnerBilin : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

/-- Evaluation formula for `cemRealInnerBilin`. -/
@[simp, grind =]
theorem cemRealInnerBilin_apply (x y : E) : cemRealInnerBilin E x y = ⟪x, y⟫ :=
  innerSL_apply_apply ℝ x y

variable {E} {V : Type*} {L : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Continuous linear map extracting `T ℓ u - U ℓ • c ℓ` on `WithLp 2 (V × ↥(groundedSpace L))`. -/
noncomputable def cemElectrodeGap (T : Fin L → V →L[ℝ] E) (c : Fin L → E) (ℓ : Fin L) :
    WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] E :=
  (T ℓ).comp (WithLp.fstL 2 ℝ V ↥(groundedSpace L)) -
    ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).comp
      ((groundedSpace L).subtypeL.comp (WithLp.sndL 2 ℝ V ↥(groundedSpace L)))).smulRight (c ℓ)

/-- Evaluation formula for `cemElectrodeGap`. -/
@[simp, grind =]
theorem cemElectrodeGap_apply (T : Fin L → V →L[ℝ] E) (c : Fin L → E) (ℓ : Fin L)
    (w : WithLp 2 (V × ↥(groundedSpace L))) : cemElectrodeGap T c ℓ w =
      T ℓ (WithLp.ofLp w).1 - ((WithLp.ofLp w).2 : EuclideanSpace ℝ (Fin L)) ℓ • c ℓ := rfl

/-- Abstract CEM bilinear form `B_Ω u v + ∑ ℓ, (z ℓ)⁻¹ * ⟪T ℓ u - U ℓ • c ℓ, ...⟫_ℝ`. -/
noncomputable def cemBilin (B_Ω : V →L[ℝ] V →L[ℝ] ℝ) (z : Fin L → ℝ)
    (T : Fin L → V →L[ℝ] E) (c : Fin L → E) :
    WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] WithLp 2 (V × ↥(groundedSpace L)) →L[ℝ] ℝ :=
  B_Ω.bilinearComp
      (WithLp.fstL 2 ℝ V ↥(groundedSpace L)) (WithLp.fstL 2 ℝ V ↥(groundedSpace L)) +
    ∑ ℓ : Fin L, (z ℓ)⁻¹ •
      ((cemRealInnerBilin E).bilinearComp (cemElectrodeGap T c ℓ) (cemElectrodeGap T c ℓ))

/-- Evaluation formula for `cemBilin`. -/
@[simp, grind =]
theorem cemBilin_apply (B_Ω : V →L[ℝ] V →L[ℝ] ℝ) (z : Fin L → ℝ)
    (T : Fin L → V →L[ℝ] E) (c : Fin L → E) (w₁ w₂ : WithLp 2 (V × ↥(groundedSpace L))) :
    cemBilin B_Ω z T c w₁ w₂ =
      B_Ω (WithLp.ofLp w₁).1 (WithLp.ofLp w₂).1 + ∑ ℓ : Fin L, (z ℓ)⁻¹ *
        ⟪T ℓ (WithLp.ofLp w₁).1 - ((WithLp.ofLp w₁).2 : EuclideanSpace ℝ (Fin L)) ℓ • c ℓ,
          T ℓ (WithLp.ofLp w₂).1 - ((WithLp.ofLp w₂).2 : EuclideanSpace ℝ (Fin L)) ℓ • c ℓ⟫ := by
  simp only [cemBilin, add_apply, ContinuousLinearMap.bilinearComp_apply, WithLp.fstL_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, cemRealInnerBilin_apply,
    cemElectrodeGap_apply]; rfl

/-- Symmetry of `cemBilin` whenever `B_Ω` is symmetric. -/
theorem cemBilin_symm {B_Ω : V →L[ℝ] V →L[ℝ] ℝ} (z : Fin L → ℝ)
    (T : Fin L → V →L[ℝ] E) (c : Fin L → E) (hsym : ∀ u v, B_Ω u v = B_Ω v u)
    (w₁ w₂ : WithLp 2 (V × ↥(groundedSpace L))) :
    cemBilin B_Ω z T c w₁ w₂ = cemBilin B_Ω z T c w₂ w₁ := by
  simp only [cemBilin_apply, hsym (WithLp.ofLp w₁).1 (WithLp.ofLp w₂).1]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm]

end CemForm

section CemCurrent

variable (V : Type*) {L : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Electrode current forcing functional `(v, V) ↦ ⟪I, V⟫_ℝ = ∑ ℓ, I ℓ * V ℓ`. -/
noncomputable def cemCurrentFunctional (I : ↥(groundedSpace L)) :
    StrongDual ℝ (WithLp 2 (V × ↥(groundedSpace L))) :=
  (InnerProductSpace.toDual ℝ ↥(groundedSpace L) I).comp (WithLp.sndL 2 ℝ V ↥(groundedSpace L))

/-- Evaluation formula for `cemCurrentFunctional` as `∑ ℓ, I ℓ * V ℓ`. -/
@[simp, grind =]
theorem cemCurrentFunctional_apply (I : ↥(groundedSpace L))
    (w : WithLp 2 (V × ↥(groundedSpace L))) :
    cemCurrentFunctional V I w = ∑ ℓ : Fin L, (I : EuclideanSpace ℝ (Fin L)) ℓ *
        ((WithLp.ofLp w).2 : EuclideanSpace ℝ (Fin L)) ℓ := by
  simp only [cemCurrentFunctional, ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
    InnerProductSpace.toDual_apply_apply, Submodule.coe_inner,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _

/-- Inner-product evaluation formula `cemCurrentFunctional V I w = ⟪I, w.2⟫_ℝ`. -/
theorem cemCurrentFunctional_apply_eq_inner (I : ↥(groundedSpace L))
    (w : WithLp 2 (V × ↥(groundedSpace L))) :
    cemCurrentFunctional V I w = ⟪I, (WithLp.ofLp w).2⟫ := rfl

end CemCurrent

section CemCoercivity

variable {V E : Type*} {L : ℕ}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positivity of `cemBilin B_Ω z T c w w` for nonzero `w = (u, U) ∈ V × ℝ^L_0`. -/
theorem cemBilin_self_pos {B_Ω : V →L[ℝ] V →L[ℝ] ℝ} {z : Fin L → ℝ}
    {T : Fin L → V →L[ℝ] E} {c : Fin L → E}
    (hL : 1 ≤ L) (hz : ∀ ℓ, 0 < z ℓ) (hc : ∀ ℓ, c ℓ ≠ 0) (hB_nonneg : ∀ u, 0 ≤ B_Ω u u)
    (hconst : ∀ u, B_Ω u u = 0 → ∃ α : ℝ, ∀ ℓ, T ℓ u = α • c ℓ)
    (hzero : ∀ u, B_Ω u u = 0 → (∀ ℓ, T ℓ u = 0) → u = 0)
    {w : WithLp 2 (V × ↥(groundedSpace L))} (hw : w ≠ 0) : 0 < cemBilin B_Ω z T c w w := by
  set u := (WithLp.ofLp w).1; set U := (WithLp.ofLp w).2
  let g : Fin L → E := fun ℓ ↦ T ℓ u - (U : EuclideanSpace ℝ (Fin L)) ℓ • c ℓ
  have hterm : ∀ ℓ, 0 ≤ (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 :=
    fun ℓ ↦ mul_nonneg (inv_nonneg.mpr (hz ℓ).le) (sq_nonneg _)
  have hsum_nonneg := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hterm ℓ
  have hval : cemBilin B_Ω z T c w w = B_Ω u u + ∑ ℓ, (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 := by
    simp only [cemBilin_apply, u, U, g, real_inner_self_eq_norm_sq]
  rw [hval]; by_contra hle; push Not at hle
  have hBu : B_Ω u u = 0 := by linarith [hB_nonneg u, hsum_nonneg]
  have hsum0 : ∑ ℓ, (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 = 0 := by linarith [hB_nonneg u, hsum_nonneg]
  have hgap : ∀ ℓ, T ℓ u = (U : EuclideanSpace ℝ (Fin L)) ℓ • c ℓ := fun ℓ ↦ by
    have hℓ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).mp hsum0 ℓ (Finset.mem_univ ℓ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hℓ).resolve_left (inv_ne_zero (hz ℓ).ne'))))
  obtain ⟨α, hα⟩ := hconst u hBu
  have hU_eq : ∀ ℓ, (U : EuclideanSpace ℝ (Fin L)) ℓ = α := fun ℓ ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, (hgap ℓ).symm.trans (hα ℓ), sub_self] :
      ((U : EuclideanSpace ℝ (Fin L)) ℓ - α) • c ℓ = 0)).resolve_right (hc ℓ))
  have hLα : (L : ℝ) * α = 0 := by simpa [hU_eq] using mem_groundedSpace_iff.mp U.2
  have hα0 : α = 0 := (mul_eq_zero.mp hLα).resolve_left (Nat.cast_pos.mpr (by omega)).ne'
  exact hw (WithLp.ofLp_injective 2 (Prod.ext (hzero u hBu fun ℓ ↦ by simp [hα ℓ, hα0])
    (Subtype.ext (by ext ℓ; rw [hU_eq ℓ, hα0]; rfl))))

/-- **Coercivity of the CEM bilinear form on finite-dimensional spaces** via compactness of the
unit sphere. -/
theorem isCoercive_cemBilin_of_finiteDimensional [FiniteDimensional ℝ V]
    {B_Ω : V →L[ℝ] V →L[ℝ] ℝ} {z : Fin L → ℝ} {T : Fin L → V →L[ℝ] E} {c : Fin L → E}
    (hL : 1 ≤ L) (hz : ∀ ℓ, 0 < z ℓ) (hc : ∀ ℓ, c ℓ ≠ 0) (hB_nonneg : ∀ u, 0 ≤ B_Ω u u)
    (hconst : ∀ u, B_Ω u u = 0 → ∃ α : ℝ, ∀ ℓ, T ℓ u = α • c ℓ)
    (hzero : ∀ u, B_Ω u u = 0 → (∀ ℓ, T ℓ u = 0) → u = 0) :
    IsCoercive (cemBilin B_Ω z T c) := by
  let W := WithLp 2 (V × ↥(groundedSpace L))
  have : FiniteDimensional ℝ W :=
    (WithLp.linearEquiv 2 ℝ (V × ↥(groundedSpace L))).symm.finiteDimensional
  by_cases hnt : Nontrivial W
  · have hsph : ∀ y : W, y ≠ 0 → ‖y‖⁻¹ • y ∈ Metric.sphere (0 : W) 1 := fun y hy ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have hS_ne : (Metric.sphere (0 : W) 1).Nonempty :=
      let ⟨x, hx⟩ := exists_ne (0 : W); ⟨‖x‖⁻¹ • x, hsph x hx⟩
    have hcont : Continuous (fun w : W ↦ cemBilin B_Ω z T c w w) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((cemBilin B_Ω z T c).continuous.prodMk continuous_id)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere (0 : W) 1).exists_isMinOn hS_ne hcont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw₀_mem; norm_num at hw₀_mem
    refine ⟨cemBilin B_Ω z T c w₀ w₀, cemBilin_self_pos hL hz hc hB_nonneg hconst hzero hw₀_ne,
      fun w ↦ ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hmin : cemBilin B_Ω z T c w₀ w₀ ≤ cemBilin B_Ω z T c (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) :=
        hw₀_min (hsph w hw)
      have hscale : cemBilin B_Ω z T c (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) =
          (‖w‖ * ‖w‖)⁻¹ * cemBilin B_Ω z T c w w := by
        simp only [map_smul, smul_apply, smul_eq_mul]; rw [mul_inv]; ring
      rw [hscale] at hmin
      have hsq : 0 < ‖w‖ * ‖w‖ := mul_pos hnp hnp
      have hmul := mul_le_mul_of_nonneg_right hmin hsq.le
      rw [inv_mul_eq_div, div_mul_cancel₀ _ hsq.ne'] at hmul; linarith
  · refine ⟨1, one_pos, fun w ↦ ?_⟩
    have := not_nontrivial_iff_subsingleton.mp hnt; simp [Subsingleton.elim w 0]

/-- **Lax–Milgram well-posedness of the CEM weak formulation** for any coercive CEM form. -/
theorem existsUnique_cemWeakSolution [CompleteSpace V]
    {B_Ω : V →L[ℝ] V →L[ℝ] ℝ} {z : Fin L → ℝ} {T : Fin L → V →L[ℝ] E} {c : Fin L → E}
    (hcoer : IsCoercive (cemBilin B_Ω z T c)) (I : ↥(groundedSpace L)) :
    ∃! w : WithLp 2 (V × ↥(groundedSpace L)),
      ∀ v : WithLp 2 (V × ↥(groundedSpace L)), cemBilin B_Ω z T c w v =
        ∑ ℓ : Fin L, (I : EuclideanSpace ℝ (Fin L)) ℓ *
          ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin L)) ℓ := by
  simpa only [cemCurrentFunctional_apply] using
    hcoer.existsUnique_forall_eq (cemCurrentFunctional V I)

end CemCoercivity

/-! ### 3. Infinite-Dimensional Sobolev CEM Formulation and Coercivity -/

section SobolevConductivity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abs_le_max_of_mem {σ_min σ_max x : ℝ} (hx : σ_min ≤ x ∧ x ≤ σ_max) :
    |x| ≤ max |σ_min| |σ_max| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left |σ_min| |σ_max|)).trans ((neg_abs_le σ_min).trans hx.1),
    hx.2.trans ((le_abs_self σ_max).trans (le_max_right _ _))⟩

private lemma integrable_conductivity_inner
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {σ_min σ_max : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hσ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      σ_min ≤ σ x ∧ σ x ≤ σ_max) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left (max |σ_min| |σ_max|)
    hσ_meas ?_ (L2.integrable_inner (W1p.gradient u) (W1p.gradient v))
  filter_upwards [hσ_bd] with x hx; rw [Real.norm_eq_abs]; exact abs_le_max_of_mem hx

private lemma integral_norm_mul_norm_le_l2 {E : Type*} [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp E 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fn : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let gn : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hnorm : ∀ h : Lp E 2 μ, ‖(Lp.memLp h).norm.toLp (fun x ↦ ‖h x‖)‖ = ‖h‖ := fun h ↦ by
    rw [Lp.norm_def, Lp.norm_def, (eLpNorm_congr_ae (MemLp.coeFn_toLp (Lp.memLp h).norm)).trans
      (eLpNorm_norm h (Lp.aestronglyMeasurable h))]
  have hint : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ⟪fn, gn⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp f).norm,
      MemLp.coeFn_toLp (Lp.memLp g).norm] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint, ← hnorm f, ← hnorm g]; exact real_inner_le_norm fn gn

section
variable (σ : EuclideanSpace ℝ (Fin d) → ℝ) {σ_min σ_max : ℝ}
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hσ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    σ_min ≤ σ x ∧ σ x ≤ σ_max)
include hσ_meas hσ_bd

/-- Weighted conductivity bilinear form `∫_Ω σ ⟪∇u, ∇v⟫` on `W^{1,2}(Ω)`. -/
noncomputable def cemConductivityBilin : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun u v : W1p volume Ω 2 ↦ ∫ x, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (fun u₁ u₂ v ↦ by
        rw [← integral_add (integrable_conductivity_inner hσ_meas hσ_bd u₁ v)
          (integrable_conductivity_inner hσ_meas hσ_bd u₂ v)]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_add (W1p.gradient u₁) (W1p.gradient u₂)] with x hx
          rw [W1p.gradient_add, hx, Pi.add_apply, inner_add_left, mul_add]))
      (fun c u v ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx
          rw [← W1p.gradientL_apply (u := c • u), map_smul, W1p.gradientL_apply, hx, Pi.smul_apply,
            real_inner_smul_left, mul_left_comm]))
      (fun u v₁ v₂ ↦ by
        rw [← integral_add (integrable_conductivity_inner hσ_meas hσ_bd u v₁)
          (integrable_conductivity_inner hσ_meas hσ_bd u v₂)]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_add (W1p.gradient v₁) (W1p.gradient v₂)] with x hx
          rw [W1p.gradient_add, hx, Pi.add_apply, inner_add_right, mul_add]))
      (fun c u v ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (by
          filter_upwards [Lp.coeFn_smul c (W1p.gradient v)] with x hx
          rw [← W1p.gradientL_apply (u := c • v), map_smul, W1p.gradientL_apply, hx, Pi.smul_apply,
            real_inner_smul_right, mul_left_comm])))
    (max |σ_min| |σ_max|) fun u v ↦ by
      rw [LinearMap.mk₂_apply]
      let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
      have hpt : ∀ᵐ x ∂μ, ‖σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
          max |σ_min| |σ_max| * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
        filter_upwards [hσ_bd] with x hx; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_le_max_of_mem hx) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      calc ‖∫ x, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ‖
          ≤ ∫ x, ‖σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, max |σ_min| |σ_max| * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) ∂μ :=
            integral_mono_ae (integrable_conductivity_inner hσ_meas hσ_bd u v).norm
              (((Lp.memLp (W1p.gradient u)).norm.integrable_mul
                (Lp.memLp (W1p.gradient v)).norm).const_mul _) hpt
        _ ≤ max |σ_min| |σ_max| * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) := by
            rw [integral_const_mul]; gcongr
            exact integral_norm_mul_norm_le_l2 (W1p.gradient u) (W1p.gradient v)
        _ ≤ max |σ_min| |σ_max| * ‖u‖ * ‖v‖ := by
            rw [mul_assoc]; gcongr; exacts [W1p.norm_gradient_le u, W1p.norm_gradient_le v]

/-- Evaluation formula for `cemConductivityBilin`. -/
@[simp, grind =]
theorem cemConductivityBilin_apply (u v : W1p volume Ω 2) :
    cemConductivityBilin σ hσ_meas hσ_bd u v =
      ∫ x, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [cemConductivityBilin, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- Symmetry of `cemConductivityBilin`. -/
theorem cemConductivityBilin_symm (u v : W1p volume Ω 2) :
    cemConductivityBilin σ hσ_meas hσ_bd u v = cemConductivityBilin σ hσ_meas hσ_bd v u := by
  simp only [cemConductivityBilin_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm])

/-- Elliptic lower bound `σ_min * ‖W1p.gradient u‖ ^ 2 ≤ cemConductivityBilin σ ... u u`. -/
theorem mul_norm_gradient_sq_le_cemConductivityBilin (u : W1p volume Ω 2) :
    σ_min * ‖W1p.gradient u‖ ^ 2 ≤ cemConductivityBilin σ hσ_meas hσ_bd u u := by
  rw [cemConductivityBilin_apply, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
    ← integral_const_mul]
  have hint_sq : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simp_rw [sq]
    exact (Lp.memLp (W1p.gradient u)).norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm
  refine integral_mono_ae (hint_sq.const_mul σ_min)
    (integrable_conductivity_inner hσ_meas hσ_bd u u) ?_
  filter_upwards [hσ_bd] with x hx; rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
end

/-- For `σ ≡ 1`, `cemConductivityBilin` coincides with `TauCeti.PDE.dirichletEnergyForm`. -/
theorem cemConductivityBilin_one_eq_dirichletEnergyForm :
    cemConductivityBilin (Ω := Ω) (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) = dirichletEnergyForm Ω := by
  ext u v; simp [cemConductivityBilin_apply, dirichletEnergyForm_apply, L2.inner_def]

end SobolevConductivity

section SobolevCem

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Continuous boundary electrode gap `partialBoundaryTraceL hd hΩ (E ℓ) u - U_ℓ • c_E ℓ`. -/
noncomputable def cemSobolevElectrodeGap {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : Fin L) : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)) →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E ℓ)) :=
  (partialBoundaryTraceL hd hΩ (E ℓ)).comp (WithLp.fstL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L)) -
    ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).comp
      ((groundedSpace L).subtypeL.comp
        (WithLp.sndL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L)))).smulRight
      (partialBoundaryTraceL hd hΩ (E ℓ)
        (constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top 1))

/-- Evaluation formula for `cemSobolevElectrodeGap`. -/
@[simp, grind =]
theorem cemSobolevElectrodeGap_apply {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (ℓ : Fin L) (w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    cemSobolevElectrodeGap hd hΩ E ℓ w =
      partialBoundaryTraceL hd hΩ (E ℓ) (WithLp.ofLp w).1 -
        ((WithLp.ofLp w).2 : EuclideanSpace ℝ (Fin L)) ℓ • partialBoundaryTraceL hd hΩ (E ℓ)
          (constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top 1) := rfl

private lemma partialBoundaryTraceL_constW1p_ne_zero {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    partialBoundaryTraceL hd hΩ Γ
        (constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top 1) ≠ 0 := by
  intro h0
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] 0 := by
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ Γ (constW1p hfin 1),
      ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin 1),
      Lp.eq_zero_iff_ae_eq_zero.mp h0] with x hx1 hx2 hx3
    rw [← hx2, ← hx1, hx3]
  refine hΓ.ne' ?_; rw [← Measure.restrict_apply_univ Γ]
  simpa only [Pi.zero_apply, one_ne_zero, not_false_eq_true, Set.ofPred_true] using ae_iff.mp hae

section
variable (σ : EuclideanSpace ℝ (Fin d) → ℝ) {σ_min σ_max : ℝ}
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hσ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    σ_min ≤ σ x ∧ σ x ≤ σ_max)
include hσ_meas hσ_bd

/-- Infinite-dimensional Sobolev CEM continuous bilinear form on `W^{1,2}(Ω) × ℝ^L_0`. -/
noncomputable def cemSobolevBilin {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (z : Fin L → ℝ) : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)) →L[ℝ]
      WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)) →L[ℝ] ℝ :=
  (cemConductivityBilin σ hσ_meas hσ_bd).bilinearComp
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L))
      (WithLp.fstL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L)) +
    ∑ ℓ : Fin L, (z ℓ)⁻¹ • ((cemRealInnerBilin _).bilinearComp
      (cemSobolevElectrodeGap hd hΩ E ℓ) (cemSobolevElectrodeGap hd hΩ E ℓ))

/-- Evaluation formula for `cemSobolevBilin`. -/
@[simp, grind =]
theorem cemSobolevBilin_apply {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (w₁ w₂ : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w₁ w₂ =
      ∫ x, σ x * ⟪W1p.gradient (WithLp.ofLp w₁).1 x, W1p.gradient (WithLp.ofLp w₂).1 x⟫_ℝ
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ⟪partialBoundaryTraceL hd hΩ (E ℓ) (WithLp.ofLp w₁).1 -
              ((WithLp.ofLp w₁).2 : EuclideanSpace ℝ (Fin L)) ℓ • partialBoundaryTraceL hd hΩ (E ℓ)
                (constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top 1),
            partialBoundaryTraceL hd hΩ (E ℓ) (WithLp.ofLp w₂).1 -
              ((WithLp.ofLp w₂).2 : EuclideanSpace ℝ (Fin L)) ℓ • partialBoundaryTraceL hd hΩ (E ℓ)
                (constW1p (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top 1)⟫_ℝ := by
  simp only [cemSobolevBilin, add_apply, ContinuousLinearMap.bilinearComp_apply, WithLp.fstL_apply,
    cemConductivityBilin_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    cemRealInnerBilin_apply, cemSobolevElectrodeGap_apply]; rfl

/-- Symmetry of `cemSobolevBilin`. -/
theorem cemSobolevBilin_symm {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (w₁ w₂ : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w₁ w₂ =
      cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w₂ w₁ := by
  simp only [cemSobolevBilin_apply,
    ← cemConductivityBilin_apply σ hσ_meas hσ_bd (WithLp.ofLp w₁).1 (WithLp.ofLp w₂).1,
    ← cemConductivityBilin_apply σ hσ_meas hσ_bd (WithLp.ofLp w₂).1 (WithLp.ofLp w₁).1,
    cemConductivityBilin_symm]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm]

private lemma cemSobolevBilin_self_ge {L : ℕ} (hL : 1 ≤ L)
    (E : Fin L → Set (EuclideanSpace ℝ (Fin d))) (z : Fin L → ℝ)
    (w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    min σ_min (Finset.univ.inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun ℓ ↦ (z ℓ)⁻¹) *
        (‖W1p.gradient w.fst‖ ^ 2 + ∑ ℓ, ‖cemSobolevElectrodeGap hd hΩ E ℓ w‖ ^ 2) ≤
      cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w := by
  have hval : cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w =
      cemConductivityBilin σ hσ_meas hσ_bd w.fst w.fst +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ * ‖cemSobolevElectrodeGap hd hΩ E ℓ w‖ ^ 2 := by
    simp only [cemSobolevBilin, add_apply, ContinuousLinearMap.bilinearComp_apply,
      WithLp.fstL_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      cemRealInnerBilin_apply, real_inner_self_eq_norm_sq]
  rw [hval, mul_add, Finset.mul_sum]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (mul_norm_gradient_sq_le_cemConductivityBilin σ hσ_meas hσ_bd w.fst))
    (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ ℓ))) (sq_nonneg _))
end

private noncomputable def cemSobolevNormOp {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        (∀ ℓ : Fin L, Lp ℝ 2 ((euclideanSurfaceMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E ℓ))) :=
  ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
    (WithLp.fstL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L))).prod
    (ContinuousLinearMap.pi fun ℓ ↦ cemSobolevElectrodeGap hd hΩ E ℓ)

private lemma cemSobolevNormOp_apply {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    cemSobolevNormOp hd hΩ E w =
      (W1p.gradient w.fst, fun ℓ ↦ cemSobolevElectrodeGap hd hΩ E ℓ w) := by
  dsimp only [cemSobolevNormOp]; refine Prod.ext ?_ rfl
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, W1p.gradientL_apply]

private lemma cemSobolev_compactEstimate {L : ℕ} (E : Fin L → Set (EuclideanSpace ℝ (Fin d))) :
    ∃ K : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)) →L[ℝ]
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × ↥(groundedSpace L),
      IsCompactOperator K ∧
        ∀ w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)),
          ‖w‖ ≤ 1 * ‖cemSobolevNormOp hd hΩ E w‖ + ‖K w‖ := by
  let W := WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))
  let V_val := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let K₁ : W →L[ℝ] V_val := (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
    (WithLp.fstL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L))
  let K₂ : W →L[ℝ] ↥(groundedSpace L) := WithLp.sndL 2 ℝ (W1p volume Ω 2) ↥(groundedSpace L)
  let K : W →L[ℝ] V_val × ↥(groundedSpace L) := (2 : ℝ) • (K₁.prod K₂)
  have hK₁ : IsCompactOperator K₁ :=
    (isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ).comp_clm _
  have hK₂ : IsCompactOperator K₂ :=
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance :
      IsCompactOperator (_root_.id : ↥(groundedSpace L) → ↥(groundedSpace L))).comp_clm K₂
  have hK : IsCompactOperator K := by
    have hprod : (K₁.prod K₂ : W → V_val × ↥(groundedSpace L)) =
        (ContinuousLinearMap.inl ℝ V_val ↥(groundedSpace L) ∘ K₁) +
          (ContinuousLinearMap.inr ℝ V_val ↥(groundedSpace L) ∘ K₂) :=
      funext fun _ ↦ Prod.ext (add_zero _).symm (zero_add _).symm
    have hsum : IsCompactOperator (K₁.prod K₂ : W → V_val × ↥(groundedSpace L)) :=
      hprod ▸ (hK₁.clm_comp _).add (hK₂.clm_comp _)
    simpa only [K, FunLike.coe_smul] using hsum.smul (2 : ℝ)
  have hval_w : ∀ w : W, K₁ w = W1p.value w.fst := fun w ↦ by
    dsimp only [K₁]; rw [ContinuousLinearMap.comp_apply, WithLp.fstL_apply, W1p.valueL_apply]
  refine ⟨K, hK, fun w ↦ ?_⟩
  let u := w.fst; let U := w.snd
  have hw_le : ‖w‖ ≤ ‖u‖ + ‖U‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg u, norm_nonneg U]
  have hu_le := W1p.norm_le_norm_value_add_norm_gradient u
  have hgrad_le : ‖W1p.gradient u‖ ≤ ‖cemSobolevNormOp hd hΩ E w‖ := by
    rw [cemSobolevNormOp_apply, Prod.norm_def]; exact le_max_left _ _
  have hval_le : ‖W1p.value u‖ ≤ ‖K₁.prod K₂ w‖ := by
    rw [Prod.norm_def, ContinuousLinearMap.prod_apply, hval_w]; exact le_max_left _ _
  have hU_le : ‖U‖ ≤ ‖K₁.prod K₂ w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hK_eq : ‖K w‖ = 2 * ‖K₁.prod K₂ w‖ := by
    change ‖(2 : ℝ) • K₁.prod K₂ w‖ = _; rw [norm_smul, Real.norm_of_nonneg two_pos.le]
  linarith

private lemma cemSobolevNormOp_norm_sq_le {L : ℕ} (hL : 1 ≤ L)
    (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))) :
    ‖cemSobolevNormOp hd hΩ E w‖ ^ 2 ≤
      ‖W1p.gradient w.fst‖ ^ 2 + ∑ ℓ, ‖cemSobolevElectrodeGap hd hΩ E ℓ w‖ ^ 2 := by
  have hneL : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let g : ∀ ℓ : Fin L, _ := fun ℓ ↦ cemSobolevElectrodeGap hd hΩ E ℓ w
  have hg_sq : ‖g‖ ^ 2 ≤ ∑ ℓ, ‖g ℓ‖ ^ 2 := by
    obtain ⟨ℓ₀, -, hℓ₀⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) hneL (fun ℓ ↦ ‖g ℓ‖₊)
    have hgn : ‖g‖ = ‖g ℓ₀‖ := by rw [Pi.norm_def, hℓ₀]; rfl
    rw [hgn]; exact Finset.single_le_sum (f := fun ℓ ↦ ‖g ℓ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ₀)
  rw [cemSobolevNormOp_apply, Prod.norm_def]
  change (max ‖W1p.gradient w.fst‖ ‖g‖) ^ 2 ≤ _
  rcases le_total ‖W1p.gradient w.fst‖ ‖g‖ with hle | hle
  · rw [max_eq_right hle]; exact hg_sq.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

section
variable (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (σ : EuclideanSpace ℝ (Fin d) → ℝ) {σ_min σ_max : ℝ}
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  (hσ_min : 0 < σ_min)
  (hσ_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    σ_min ≤ σ x ∧ σ x ≤ σ_max)
  {L : ℕ} (hL : 1 ≤ L) (E : Fin L → Set (EuclideanSpace ℝ (Fin d)))
  (hE : ∀ ℓ, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E ℓ))
  (z : Fin L → ℝ) (hz : ∀ ℓ, 0 < z ℓ)
include hconn hσ_meas hσ_min hσ_bd hL hE hz

/-- Strict positivity of `cemSobolevBilin ... w w` for nonzero `w = (u, U)`. -/
theorem cemSobolevBilin_self_pos {w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L))}
    (hw : w ≠ 0) : 0 < cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w := by
  let u := (WithLp.ofLp w).1; let U := (WithLp.ofLp w).2
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let cE : ∀ ℓ : Fin L, _ := fun ℓ ↦ partialBoundaryTraceL hd hΩ (E ℓ) (constW1p hfin 1)
  let g : ∀ ℓ : Fin L, _ := fun ℓ ↦
    partialBoundaryTraceL hd hΩ (E ℓ) u - (U : EuclideanSpace ℝ (Fin L)) ℓ • cE ℓ
  have hB_nonneg : 0 ≤ cemConductivityBilin σ hσ_meas hσ_bd u u :=
    (mul_nonneg hσ_min.le (sq_nonneg _)).trans
      (mul_norm_gradient_sq_le_cemConductivityBilin σ hσ_meas hσ_bd u)
  have hterm : ∀ ℓ, 0 ≤ (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 :=
    fun ℓ ↦ mul_nonneg (inv_nonneg.mpr (hz ℓ).le) (sq_nonneg _)
  have hsum_nonneg := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hterm ℓ
  have hval : cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w =
      cemConductivityBilin σ hσ_meas hσ_bd u u + ∑ ℓ, (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 := by
    rw [cemSobolevBilin_apply, ← cemConductivityBilin_apply σ hσ_meas hσ_bd u u]
    simp only [real_inner_self_eq_norm_sq, u, U, cE, g]
  rw [hval]; by_contra hle; push Not at hle
  have hBu : cemConductivityBilin σ hσ_meas hσ_bd u u = 0 := by linarith
  have hsum0 : ∑ ℓ, (z ℓ)⁻¹ * ‖g ℓ‖ ^ 2 = 0 := by linarith
  have hgrad0 : ‖W1p.gradient u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    ((mul_norm_gradient_sq_le_cemConductivityBilin σ hσ_meas hσ_bd u).trans_eq hBu) hσ_min
  have hgrad : W1p.gradient u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgrad0 (sq_nonneg _)))
  obtain ⟨α, hα⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have hu_eq : u = α • constW1p hfin 1 := W1p.ext_value <| Lp.ext <| by
    filter_upwards [hα, W1p.value_smul_ae α (constW1p hfin 1), value_constW1p_ae hfin 1] with
      x h1 h2 h3; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
  have hgap : ∀ ℓ, partialBoundaryTraceL hd hΩ (E ℓ) u =
      (U : EuclideanSpace ℝ (Fin L)) ℓ • cE ℓ := fun ℓ ↦ by
    have hℓ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).mp hsum0 ℓ (Finset.mem_univ ℓ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hℓ).resolve_left (inv_ne_zero (hz ℓ).ne'))))
  have hU_eq : ∀ ℓ, (U : EuclideanSpace ℝ (Fin L)) ℓ = α := fun ℓ ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hgap ℓ, hu_eq, map_smul, sub_self] :
      ((U : EuclideanSpace ℝ (Fin L)) ℓ - α) • cE ℓ = 0)).resolve_right
      (partialBoundaryTraceL_constW1p_ne_zero hd hΩ (hE ℓ)))
  have hLα : (L : ℝ) * α = 0 := by simpa [hU_eq] using mem_groundedSpace_iff.mp U.2
  have hα0 : α = 0 := (mul_eq_zero.mp hLα).resolve_left (Nat.cast_pos.mpr (by omega)).ne'
  exact hw (WithLp.ofLp_injective 2 (Prod.ext (by change u = 0; rw [hu_eq, hα0, zero_smul])
    (Subtype.ext (by ext ℓ; rw [hU_eq ℓ, hα0]; rfl))))

private lemma cemSobolev_disjoint_ker : Disjoint (cemSobolevNormOp hd hΩ E).ker
    (⊤ : Submodule ℝ (WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)))) := by
  rw [Submodule.disjoint_def]; intro w hw _; by_contra hw0
  have hT0 : cemSobolevNormOp hd hΩ E w = 0 := LinearMap.mem_ker.mp hw
  have hgrad0 : W1p.gradient w.fst = 0 := by
    have h1 := congrArg Prod.fst hT0; rwa [cemSobolevNormOp_apply, Prod.fst_zero] at h1
  have hgap0 : ∀ ℓ, cemSobolevElectrodeGap hd hΩ E ℓ w = 0 := fun ℓ ↦ by
    have h2 := congrFun (congrArg Prod.snd hT0) ℓ; rwa [cemSobolevNormOp_apply, Prod.snd_zero] at h2
  have hae0 : (fun x ↦ σ x *
      ⟪W1p.gradient (WithLp.ofLp w).1 x, W1p.gradient (WithLp.ofLp w).1 x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    filter_upwards [hgrad0 ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    change σ x * ⟪W1p.gradient w.fst x, W1p.gradient w.fst x⟫_ℝ = 0; simp [hx]
  have hbil0 : cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w = 0 := by
    rw [cemSobolevBilin_apply, integral_congr_ae hae0]
    simp only [Pi.zero_apply, integral_zero, zero_add]
    exact Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [← cemSobolevElectrodeGap_apply hd hΩ E ℓ w, hgap0 ℓ, inner_zero_left, mul_zero]
  exact (cemSobolevBilin_self_pos hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz hw0).ne' hbil0

private lemma cemSobolevNormOp_bounded_below :
    ∃ c : ℝ, 0 < c ∧ ∀ w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)),
      c * ‖w‖ ≤ ‖cemSobolevNormOp hd hΩ E w‖ := by
  obtain ⟨K, hK, hbound⟩ := cemSobolev_compactEstimate hd hΩ E
  have hdisj := cemSobolev_disjoint_ker hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz
  obtain ⟨c, hc, hlin⟩ := (cemSobolevNormOp hd hΩ E).exists_pos_mul_norm_le_of_compact_estimate
    hK hbound isClosed_univ hdisj
  exact ⟨c, hc, fun w ↦ hlin w Submodule.mem_top⟩

/-- **Infinite-dimensional Sobolev CEM coercivity** via Rellich–Kondrachov and Peetre's estimate. -/
theorem isCoercive_cemSobolevBilin :
    IsCoercive (cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z) := by
  obtain ⟨c, hc, hlin⟩ :=
    cemSobolevNormOp_bounded_below hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z hz
  have hneL : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let α := min σ_min (Finset.univ.inf' hneL fun ℓ ↦ (z ℓ)⁻¹)
  have hα_pos : 0 < α :=
    lt_min hσ_min ((Finset.lt_inf'_iff hneL).mpr fun ℓ _ ↦ inv_pos.mpr (hz ℓ))
  refine ⟨α * c ^ 2, mul_pos hα_pos (sq_pos_of_pos hc), fun w ↦ ?_⟩
  calc α * c ^ 2 * ‖w‖ * ‖w‖
      = α * (c * ‖w‖) ^ 2 := by ring
    _ ≤ α * ‖cemSobolevNormOp hd hΩ E w‖ ^ 2 := by gcongr; exact hlin w
    _ ≤ α * (‖W1p.gradient w.fst‖ ^ 2 + ∑ ℓ, ‖cemSobolevElectrodeGap hd hΩ E ℓ w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (cemSobolevNormOp_norm_sq_le hd hΩ hL E w) hα_pos.le
    _ ≤ cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w w :=
        cemSobolevBilin_self_ge hd hΩ σ hσ_meas hσ_bd hL E z w

/-- **Infinite-dimensional Sobolev CEM Lax–Milgram well-posedness** for Kirchhoff current `I`. -/
theorem existsUnique_cemSobolevWeakSolution (I : ↥(groundedSpace L)) :
    ∃! w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)),
      ∀ v : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace L)),
        cemSobolevBilin hd hΩ σ hσ_meas hσ_bd E z w v = ∑ ℓ : Fin L,
          (I : EuclideanSpace ℝ (Fin L)) ℓ * ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin L)) ℓ := by
  simpa only [cemCurrentFunctional_apply] using
    (isCoercive_cemSobolevBilin hd hΩ hconn σ hσ_meas hσ_min hσ_bd hL E hE z
      hz).existsUnique_forall_eq (cemCurrentFunctional (W1p volume Ω 2) I)
end

end SobolevCem

/-! ### 4. Concrete Infinite-Dimensional Unit-Ball CEM Witness -/

section UnitBallWitness

/-- **Concrete infinite-dimensional 2D unit-ball CEM witness**: on `Ω = B(0, 1) ⊆ ℝ²` with
antipodal semicircle electrodes `E₀ = {x | 0 < x 0}` and `E₁ = {x | x 0 < 0}`, `σ ≡ 1`, `z ≡ 1`,
and `I = (1, -1)`, both electrodes have positive surface measure, `cemSobolevBilin` is coercive,
and a unique weak solution exists. -/
theorem cemSobolev_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
        one_pos 0).isBoundedLipschitzDomain
    let E : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun ℓ ↦ if ℓ = 0 then {x | 0 < x 0} else {x | x 0 < 0}
    let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let z : Fin 2 → ℝ := fun _ ↦ 1
    let I : ↥(groundedSpace 2) :=
      ⟨WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ), mem_groundedSpace_fin_two_witness⟩
    (∀ ℓ : Fin 2, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (E ℓ)) ∧
      IsCoercive (cemSobolevBilin zero_lt_two hLip σ aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) E z) ∧
      ∃! w : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace 2)),
        ∀ v : WithLp 2 (W1p volume Ω 2 × ↥(groundedSpace 2)),
          cemSobolevBilin zero_lt_two hLip σ aestronglyMeasurable_const
            (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) E z w v =
            ∑ ℓ : Fin 2, (I : EuclideanSpace ℝ (Fin 2)) ℓ *
              ((WithLp.ofLp v).2 : EuclideanSpace ℝ (Fin 2)) ℓ := by
  intro Ω hLip E σ z I
  have hconn := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  let E₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  let E₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
  have hfr_eq : frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) = sphere 0 1 :=
    frontier_ball 0 one_ne_zero
  have hfr_pos : 0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (sphere 0 1) := by
    have hpos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hLip ⟨0, mem_ball_self one_pos⟩
    rwa [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      hfr_eq] at hpos
  have hS₀_null : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (sphere 0 1 ∩ S₀) = 0 := by
    have hsub : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ S₀ ⊆
        {WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ), WithLp.toLp 2 (![0, -1] : Fin 2 → ℝ)} := by
      rintro x ⟨hxS, hx0⟩
      have hsq : x 1 ^ 2 = 1 := by
        have hn : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hxS, one_pow]
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, show x 0 = 0 from hx0,
          Real.norm_eq_abs, sq_abs] using hn
      rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> [left; right] <;>
        exact PiLp.ext fun i ↦ by fin_cases i <;> simp [show x 0 = 0 from hx0, h1]
    have hfin := ((Set.finite_singleton _).insert _).subset hsub
    have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one
    exact (Measure.euclideanHausdorffMeasure_eq_zero_iff (d := 1)).mpr
      (by simpa using hfin.measure_zero (μH[(1 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))))
  have hsymm_eq : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (sphere 0 1 ∩ E₁) =
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (sphere 0 1 ∩ E₀) := by
    have himg : (- ·) '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ E₀) = sphere 0 1 ∩ E₁ := by
      ext x; constructor
      · rintro ⟨y, ⟨hyS, hy0⟩, rfl⟩
        exact ⟨by simpa [mem_sphere_zero_iff_norm, norm_neg] using hyS,
          by change (-y) 0 < 0; rw [PiLp.neg_apply]; exact neg_lt_zero.mpr hy0⟩
      · rintro ⟨hxS, hx1⟩
        exact ⟨-x, ⟨by simpa [mem_sphere_zero_iff_norm, norm_neg] using hxS,
          by change 0 < (-x) 0; rw [PiLp.neg_apply]; exact neg_pos.mpr hx1⟩, neg_neg x⟩
    rw [← himg, isometry_neg.euclideanHausdorffMeasure_image]
  have hE₀_pos : 0 < (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (sphere 0 1 ∩ E₀) := by
    rw [pos_iff_ne_zero]; intro h0
    have hcov : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        (sphere 0 1 ∩ E₀) ∪ (sphere 0 1 ∩ E₁) ∪ (sphere 0 1 ∩ S₀) := fun x hx ↦ by
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      exacts [Or.inl (Or.inr ⟨hx, hlt⟩), Or.inr ⟨hx, heq⟩, Or.inl (Or.inl ⟨hx, hgt⟩)]
    exact hfr_pos.ne' (measure_mono_null hcov
      (measure_union_null (measure_union_null h0 (hsymm_eq.trans h0)) hS₀_null))
  have hE_pos : ∀ ℓ : Fin 2,
      0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) (E ℓ) := fun ℓ ↦ by
    have hm : MeasurableSet (E ℓ) := by
      fin_cases ℓ
      · exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
      · exact (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
    rw [euclideanSurfaceMeasure_apply _ hm, hfr_eq, inter_comm]
    fin_cases ℓ; exacts [hE₀_pos, by simpa [E, E₁, hsymm_eq] using hE₀_pos]
  exact ⟨hE_pos,
    isCoercive_cemSobolevBilin zero_lt_two hLip hconn σ aestronglyMeasurable_const one_pos
      (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) (by omega) E hE_pos z (fun _ ↦ one_pos),
    existsUnique_cemSobolevWeakSolution zero_lt_two hLip hconn σ aestronglyMeasurable_const one_pos
      (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) (by omega) E hE_pos z (fun _ ↦ one_pos) I⟩

end UnitBallWitness

end Papers.arxiv_2509_15512

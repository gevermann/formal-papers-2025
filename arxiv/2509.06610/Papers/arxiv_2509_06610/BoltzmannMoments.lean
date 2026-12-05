module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Maxwell-Molecule Boltzmann Production Terms and Polynomial Degree Closure

Section 4.3 (`\label{subsec:weak-consistency}`, Eq. (20) `\label{eq:production-term}`,
Theorem 4.2 `\label{theorem:prod-terms}`) of Montanaro–Netterdon–Torrilhon–Gorji
(`arXiv:2509.06610`), covering `O(3)` spherical integrals, exact stress and heat-flux
production terms, and polynomial degree closure for Maxwell molecules.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### 1. O(3)-Invariance of `sphereSurfaceMeasure 3` and Exact Spherical Integrals -/

section SphericalIntegrals

/-- Total unnormalized surface mass `M₀ = (sphereSurfaceMeasure 3).real Set.univ > 0`. -/
noncomputable def sphereSurfaceMass : ℝ := (sphereSurfaceMeasure 3).real Set.univ
theorem sphereSurfaceMass_def :
    sphereSurfaceMass = (sphereSurfaceMeasure 3).real Set.univ := by rfl

/-- Positivity of `sphereSurfaceMass`. -/
theorem sphereSurfaceMass_pos : 0 < sphereSurfaceMass := by
  rw [sphereSurfaceMass_def, Measure.real_def]
  exact ENNReal.toReal_pos (sphereSurfaceMeasure_univ_pos (by norm_num : 0 < 3)).ne'
    (measure_ne_top _ _)

/-- Any linear isometry equivalence on `ℝ³` preserves `sphereSurfaceMeasure 3`. -/
theorem measurePreserving_sphereSurfaceMeasure
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving T (sphereSurfaceMeasure 3) (sphereSurfaceMeasure 3) := by
  have hT : Measurable T := T.continuous.measurable
  have hr : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hpre : T ⁻¹' puncturedUnitBall 3 = puncturedUnitBall 3 := by
    ext x; simp only [Set.mem_preimage, mem_puncturedUnitBall, norm_map]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hx ↦ h2 (hx ▸ map_zero T)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun hx ↦ h2 (T.injective (hx.trans (map_zero T).symm))⟩⟩
  have hrest : (volume.restrict (puncturedUnitBall 3)).map T =
      volume.restrict (puncturedUnitBall 3) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hT hs, Measure.restrict_apply (hT hs), Measure.restrict_apply hs]
    conv_lhs => rw [← hpre, ← Set.preimage_inter]
    exact T.measurePreserving.measure_preimage
      (hs.inter (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet).nullMeasurableSet
  have hcomm : (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘
      (fun x ↦ ‖x‖⁻¹ • x) = (fun x ↦ ‖x‖⁻¹ • x) ∘ T := by
    ext x; simp only [Function.comp_apply, map_smul, norm_map]
  refine ⟨hT, ?_⟩; conv_lhs => rw [sphereSurfaceMeasure_def]
  rw [Measure.map_smul, Measure.map_map hT hr, hcomm, ← Measure.map_map hr hT, hrest,
    ← sphereSurfaceMeasure_def]
  exact hT.aemeasurable

/-- Change of variables for Bochner integrals on `sphereSurfaceMeasure 3` under `O(3)`. -/
theorem integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin 3) → E) :
    (∫ ω, g (T ω) ∂sphereSurfaceMeasure 3) = ∫ ω, g ω ∂sphereSurfaceMeasure 3 :=
  (measurePreserving_sphereSurfaceMeasure T).integral_comp T.toHomeomorph.measurableEmbedding g

private def sphereSignFlip (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ω := WithLp.toLp 2 fun j ↦ if j = i then -ω j else ω j
  invFun ω := WithLp.toLp 2 fun j ↦ if j = i then -ω j else ω j
  map_add' _ _ := by ext j; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv _ := by ext j; dsimp only; split_ifs <;> ring
  right_inv _ := by ext j; dsimp only; split_ifs <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change (if j = i then -x j else x j) ^ 2 = x j ^ 2; split_ifs <;> ring

private def sphereCoordSwap (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ω := WithLp.toLp 2 fun j ↦ ω (σ j)
  invFun ω := WithLp.toLp 2 fun j ↦ ω (σ.symm j)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  left_inv _ := by ext j; simp
  right_inv _ := by ext j; simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.real_norm_sq_eq]; exact Equiv.sum_comp σ fun j ↦ x j ^ 2

private noncomputable def sphereRot45 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun ω ↦ WithLp.toLp 2
    fun k : Fin 3 ↦ if k = 0 then (ω 0 + ω 1) / √2 else if k = 1 then (ω 0 - ω 1) / √2 else ω 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    ext k; fin_cases k
    · change ((x 0 + x 1) / √2 + (x 0 - x 1) / √2) / √2 = x 0
      rw [show ((x 0 + x 1) / √2 + (x 0 - x 1) / √2) / √2 = 2 * x 0 / √2 ^ 2 by ring, h2]; ring
    · change ((x 0 + x 1) / √2 - (x 0 - x 1) / √2) / √2 = x 1
      rw [show ((x 0 + x 1) / √2 - (x 0 - x 1) / √2) / √2 = 2 * x 1 / √2 ^ 2 by ring, h2]; ring
    · rfl
  { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv
    map_add' := fun _ _ ↦ by ext j; simp only [f, PiLp.add_apply]; split_ifs <;> ring
    map_smul' := fun _ _ ↦ by
      ext j; simp only [f, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [f, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change ((x 0 + x 1) / √2) ^ 2 + ((x 0 - x 1) / √2) ^ 2 + x 2 ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      rw [show ((x 0 + x 1) / √2) ^ 2 + ((x 0 - x 1) / √2) ^ 2 =
        2 * (x 0 ^ 2 + x 1 ^ 2) / √2 ^ 2 by ring, h2]; ring }

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg
private lemma integrable_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg
private lemma integral_add' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg
private lemma integral_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := integral_sub hf hg
private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : (∫ x, (((a x + b x) + c x) + d x) ∂μ) =
      (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) + (∫ x, d x ∂μ) := by
  rw [integral_add' (integrable_add' (integrable_add' ha hb) hc) hd,
    integral_add' (integrable_add' ha hb) hc, integral_add' ha hb]

private lemma integral_sphere_of_neg_comp
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ∀ ω, g (T ω) = -g ω) :
    (∫ ω, g ω ∂sphereSurfaceMeasure 3) = 0 := by
  have h := integral_comp_linearIsometryEquiv_sphereSurfaceMeasure T g
  simp_rw [hg, integral_neg] at h; linarith

private lemma integrable_sphere_of_norm_bound {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ ω, ‖ω‖ = 1 → |g ω| ≤ C) :
    Integrable g (sphereSurfaceMeasure 3) := by
  refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
  simpa [Real.norm_eq_abs] using hC ω hω

private lemma abs_coord_le_one (ω : EuclideanSpace ℝ (Fin 3)) (hω : ‖ω‖ = 1) (j : Fin 3) :
    |ω j| ≤ 1 := by simpa [Real.norm_eq_abs, hω] using PiLp.norm_apply_le ω j

private lemma integrable_sphere_coord_pow (i : Fin 3) (k : ℕ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω i ^ k) (sphereSurfaceMeasure 3) :=
  integrable_sphere_of_norm_bound (by fun_prop) (C := 1) fun ω hω ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_coord_le_one ω hω i)

private lemma integrable_sphere_coord_four (a b c d : Fin 3) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω a * ω b * ω c * ω d)
      (sphereSurfaceMeasure 3) :=
  integrable_sphere_of_norm_bound (by fun_prop) (C := 1) fun ω hω ↦ by
    have hb := abs_coord_le_one ω hω; simp only [abs_mul]
    nlinarith [hb a, hb b, hb c, hb d, abs_nonneg (ω a), abs_nonneg (ω b),
      abs_nonneg (ω c), abs_nonneg (ω d),
      mul_le_mul (hb a) (hb b) (abs_nonneg _) zero_le_one,
      mul_le_mul (hb c) (hb d) (abs_nonneg _) zero_le_one,
      mul_nonneg (abs_nonneg (ω a)) (abs_nonneg (ω b)),
      mul_nonneg (abs_nonneg (ω c)) (abs_nonneg (ω d))]

/-- Second-moment integral of each coordinate over `sphereSurfaceMeasure 3`: `M₀ / 3`. -/
theorem integral_sphere_coord_sq (i : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 2 ∂sphereSurfaceMeasure 3) =
      sphereSurfaceMass / 3 := by
  have hswap : ∀ j : Fin 3, (∫ ω : EuclideanSpace ℝ (Fin 3), ω j ^ 2 ∂sphereSurfaceMeasure 3) =
      ∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 2 ∂sphereSurfaceMeasure 3 := fun j ↦ by
    simpa [sphereCoordSwap] using integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
      (sphereCoordSwap (Equiv.swap i j)) (fun ω ↦ ω i ^ 2)
  have hsum : (∑ j : Fin 3, ∫ ω : EuclideanSpace ℝ (Fin 3), ω j ^ 2 ∂sphereSurfaceMeasure 3) =
      sphereSurfaceMass := by
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ integrable_sphere_coord_pow j 2)]
    have hae : (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ∑ j : Fin 3, ω j ^ 2) =ᵐ[
        sphereSurfaceMeasure 3] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
      rw [← EuclideanSpace.real_norm_sq_eq, hω, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, ← sphereSurfaceMass_def]
  simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum; linarith

/-- Second-moment cross-coordinate integral over `sphereSurfaceMeasure 3`. -/
theorem integral_sphere_coord_mul (i j : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω i * ω j ∂sphereSurfaceMeasure 3) =
      if i = j then sphereSurfaceMass / 3 else 0 := by
  split_ifs with hij
  · subst hij; simpa [sq] using integral_sphere_coord_sq i
  · exact integral_sphere_of_neg_comp (sphereSignFlip i) fun ω ↦ by
      simp [sphereSignFlip, Ne.symm hij]

private def pairPerm (i j : Fin 3) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 1 j else if j = 0 then (Equiv.swap 0 1).trans (Equiv.swap 1 i)
  else if i = 1 then (Equiv.swap 1 2).trans (Equiv.swap 0 1) else Equiv.swap 0 2

private lemma integral_sphere_coord_four_zero_one :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω 0 ^ 4 ∂sphereSurfaceMeasure 3) =
        sphereSurfaceMass / 5 ∧
      (∫ ω : EuclideanSpace ℝ (Fin 3), ω 0 ^ 2 * ω 1 ^ 2 ∂sphereSurfaceMeasure 3) =
        sphereSurfaceMass / 15 := by
  set a := ∫ ω : EuclideanSpace ℝ (Fin 3), ω 0 ^ 4 ∂sphereSurfaceMeasure 3
  set b := ∫ ω : EuclideanSpace ℝ (Fin 3), ω 0 ^ 2 * ω 1 ^ 2 ∂sphereSurfaceMeasure 3
  have ha_eq : ∀ i : Fin 3, (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 4 ∂sphereSurfaceMeasure 3) =
      a := by
    intro i
    simpa [sphereCoordSwap] using integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
      (sphereCoordSwap (Equiv.swap 0 i)) (fun ω ↦ ω 0 ^ 4)
  have hb_eq : ∀ {i j : Fin 3}, i ≠ j →
      (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 2 * ω j ^ 2 ∂sphereSurfaceMeasure 3) = b := by
    intro i j hij
    have hp0 : pairPerm i j 0 = i := by revert i j hij; decide
    have hp1 : pairPerm i j 1 = j := by revert i j hij; decide
    simpa [sphereCoordSwap, hp0, hp1] using integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
      (sphereCoordSwap (pairPerm i j)) (fun ω ↦ ω 0 ^ 2 * ω 1 ^ 2)
  have hrot := integral_comp_linearIsometryEquiv_sphereSurfaceMeasure sphereRot45 (fun ω ↦ ω 0 ^ 4)
  have h2 : √2 ^ 4 = 4 := by
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have hc01 : (∫ ω : EuclideanSpace ℝ (Fin 3), ω 0 ^ 3 * ω 1 ∂sphereSurfaceMeasure 3) = 0 :=
    integral_sphere_of_neg_comp (sphereSignFlip 1) fun ω ↦ by simp [sphereSignFlip]
  have hc10 : (∫ ω : EuclideanSpace ℝ (Fin 3), ω 1 ^ 3 * ω 0 ∂sphereSurfaceMeasure 3) = 0 :=
    integral_sphere_of_neg_comp (sphereSignFlip 0) fun ω ↦ by simp [sphereSignFlip]
  have hi01 : Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (1 / 4 : ℝ) * (ω 0 ^ 4 + ω 1 ^ 4))
      (sphereSurfaceMeasure 3) := (integrable_add'
    (integrable_sphere_coord_pow 0 4) (integrable_sphere_coord_pow 1 4)).const_mul _
  have hi2 : Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (3 / 2 : ℝ) * (ω 0 ^ 2 * ω 1 ^ 2))
      (sphereSurfaceMeasure 3) := by
    simpa [sq, mul_assoc] using (integrable_sphere_coord_four 0 0 1 1).const_mul (3 / 2 : ℝ)
  have hi3 : Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 0 ^ 3 * ω 1)
      (sphereSurfaceMeasure 3) := by
    simpa [pow_succ, mul_assoc] using integrable_sphere_coord_four 0 0 0 1
  have hi4 : Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 1 ^ 3 * ω 0)
      (sphereSurfaceMeasure 3) := by
    simpa [pow_succ, mul_assoc] using integrable_sphere_coord_four 1 1 1 0
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (sphereRot45 ω 0) ^ 4) =
      fun ω ↦ (((1 / 4 : ℝ) * (ω 0 ^ 4 + ω 1 ^ 4) + (3 / 2 : ℝ) * (ω 0 ^ 2 * ω 1 ^ 2)) +
        ω 0 ^ 3 * ω 1) + ω 1 ^ 3 * ω 0 from funext fun ω ↦ by
          change ((ω 0 + ω 1) / √2) ^ 4 = _; rw [div_pow, h2]; ring,
    integral_add4 hi01 hi2 hi3 hi4, integral_const_mul,
    integral_add' (integrable_sphere_coord_pow 0 4) (integrable_sphere_coord_pow 1 4),
    integral_const_mul, hc01, hc10, ha_eq 1] at hrot
  have hsum_all : (∫ ω : EuclideanSpace ℝ (Fin 3), (∑ i : Fin 3, ω i ^ 2) ^ 2
      ∂sphereSurfaceMeasure 3) = sphereSurfaceMass := by
    have hae : (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (∑ i : Fin 3, ω i ^ 2) ^ 2) =ᵐ[
        sphereSurfaceMeasure 3] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
      rw [← EuclideanSpace.real_norm_sq_eq, hω, one_pow, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, ← sphereSurfaceMass_def]
  have hii : ∀ i j : Fin 3, Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω i ^ 2 * ω j ^ 2)
      (sphereSurfaceMeasure 3) := fun i j ↦ by
    simpa [sq, mul_assoc] using integrable_sphere_coord_four i i j j
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (∑ i : Fin 3, ω i ^ 2) ^ 2) =
      fun ω ↦ ∑ i : Fin 3, ∑ j : Fin 3, ω i ^ 2 * ω j ^ 2 from funext fun ω ↦ by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hii i j] at hsum_all
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hii _ j, Fin.sum_univ_three] at hsum_all
  have ha_sq : ∀ i : Fin 3,
      (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 2 * ω i ^ 2 ∂sphereSurfaceMeasure 3) = a :=
    fun i ↦ by convert ha_eq i using 2; ext ω; ring
  rw [ha_sq 0, ha_sq 1, ha_sq 2, hb_eq (by decide : (0 : Fin 3) ≠ 2),
    hb_eq (by decide : (1 : Fin 3) ≠ 2), hb_eq (by decide : (2 : Fin 3) ≠ 0),
    hb_eq (by decide : (2 : Fin 3) ≠ 1), hb_eq (by decide : (1 : Fin 3) ≠ 0)] at hsum_all
  change ((1 / 4 : ℝ) * (a + a) + (3 / 2 : ℝ) * b + 0) + 0 = a at hrot
  constructor <;> linarith

/-- Fourth-power coordinate integral over `sphereSurfaceMeasure 3`: `M₀ / 5`. -/
theorem integral_sphere_coord_pow_four (i : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 4 ∂sphereSurfaceMeasure 3) =
      sphereSurfaceMass / 5 := by
  simpa [sphereCoordSwap] using (integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
    (sphereCoordSwap (Equiv.swap 0 i)) (fun ω ↦ ω 0 ^ 4)).trans
    integral_sphere_coord_four_zero_one.1

/-- Mixed quadratic-pair integral over `sphereSurfaceMeasure 3` for `i ≠ j`: `M₀ / 15`. -/
theorem integral_sphere_coord_sq_mul_sq {i j : Fin 3} (hij : i ≠ j) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω i ^ 2 * ω j ^ 2 ∂sphereSurfaceMeasure 3) =
      sphereSurfaceMass / 15 := by
  have hp0 : pairPerm i j 0 = i := by revert i j hij; decide
  have hp1 : pairPerm i j 1 = j := by revert i j hij; decide
  simpa [sphereCoordSwap, hp0, hp1] using (integral_comp_linearIsometryEquiv_sphereSurfaceMeasure
    (sphereCoordSwap (pairPerm i j)) (fun ω ↦ ω 0 ^ 2 * ω 1 ^ 2)).trans
    integral_sphere_coord_four_zero_one.2

/-- Exact four-index tensor integral over `sphereSurfaceMeasure 3`:
`(M₀ / 15) * (δ_{ab}δ_{cd} + δ_{ac}δ_{bd} + δ_{ad}δ_{bc})`. -/
theorem integral_sphere_coord_four_mul (a b c d : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω a * ω b * ω c * ω d ∂sphereSurfaceMeasure 3) =
      (sphereSurfaceMass / 15) *
        ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
  have hpair : ∀ x y z w : Fin 3, x = y → z = w →
      (∫ ω : EuclideanSpace ℝ (Fin 3), ω x * ω y * ω z * ω w ∂sphereSurfaceMeasure 3) =
        if x = z then sphereSurfaceMass / 5 else sphereSurfaceMass / 15 := by
    rintro x y z w rfl rfl; split_ifs with hxz
    · subst hxz; simpa [pow_succ, mul_assoc] using integral_sphere_coord_pow_four x
    · simpa [sq, mul_assoc] using integral_sphere_coord_sq_mul_sq hxz
  by_cases h1 : a = b ∧ c = d
  · rw [hpair a b c d h1.1 h1.2]; obtain ⟨rfl, rfl⟩ := h1; by_cases hxz : a = c <;> simp [hxz]; ring
  · by_cases h2 : a = c ∧ b = d
    · rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω a * ω b * ω c * ω d) =
          fun ω ↦ ω a * ω c * ω b * ω d from funext fun ω ↦ by ring,
        hpair a c b d h2.1 h2.2]; obtain ⟨rfl, rfl⟩ := h2; by_cases hxz : a = b <;> simp [hxz]; ring
    · by_cases h3 : a = d ∧ b = c
      · rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω a * ω b * ω c * ω d) =
            fun ω ↦ ω a * ω d * ω b * ω c from funext fun ω ↦ by ring,
          hpair a d b c h3.1 h3.2]; obtain ⟨rfl, rfl⟩ := h3
        by_cases hxz : a = b <;> simp [hxz]; ring
      · have hk : ∃ k : Fin 3, ((if a = k then 1 else 0) + (if b = k then 1 else 0) +
            (if c = k then 1 else 0) + (if d = k then 1 else 0)) % 2 = 1 := by
          revert a b c d h1 h2 h3; decide
        obtain ⟨k, hk⟩ := hk
        rw [integral_sphere_of_neg_comp (sphereSignFlip k) fun ω ↦ by
          simp only [sphereSignFlip]; change (if a = k then -ω a else ω a) *
            (if b = k then -ω b else ω b) * (if c = k then -ω c else ω c) *
            (if d = k then -ω d else ω d) = -(ω a * ω b * ω c * ω d)
          by_cases ha : a = k <;> by_cases hb : b = k <;> by_cases hc : c = k <;>
            by_cases hd : d = k
          all_goals simp [ha, hb, hc, hd] at hk ⊢]
        have hite (p q r s : Fin 3) (h : ¬(p = q ∧ r = s)) :
            (if p = q then (1 : ℝ) else 0) * (if r = s then 1 else 0) = 0 := by
          by_cases hpq : p = q <;> by_cases hrs : r = s <;> simp [hpq, hrs] at h ⊢
        rw [hite a b c d h1, hite a c b d h2, hite a d b c h3]; ring

private lemma inner_eq_sum_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]

private lemma integrable_sphere_inner_mul (z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ z ω * ω k)
      (sphereSurfaceMeasure 3) :=
  integrable_sphere_of_norm_bound (by fun_prop) (C := ‖z‖) fun ω hω ↦ by
    rw [abs_mul]
    calc |inner ℝ z ω| * |ω k| ≤ (‖z‖ * ‖ω‖) * 1 := by
          gcongr
          · exact abs_real_inner_le_norm z ω
          · exact abs_coord_le_one ω hω k
      _ = ‖z‖ := by rw [hω, mul_one, mul_one]

private lemma integral_sphere_inner_mul (z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), inner ℝ z ω * ω k ∂sphereSurfaceMeasure 3) =
      (sphereSurfaceMass / 3) * z k := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ z ω * ω k) =
      fun ω ↦ ∑ a : Fin 3, z a * (ω a * ω k) from funext fun ω ↦ by
        rw [inner_eq_sum_coords, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
    integral_finsetSum Finset.univ fun a _ ↦ (integrable_sphere_of_norm_bound (by fun_prop)
      (C := 1) fun ω hω ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_coord_le_one ω hω a) (abs_coord_le_one ω hω k)
          (abs_nonneg _) zero_le_one |>.trans_eq (mul_one 1)).const_mul (z a)]
  simp_rw [integral_const_mul, integral_sphere_coord_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma integral_sphere_inner_sq (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), inner ℝ u ω ^ 2 ∂sphereSurfaceMeasure 3) =
      (sphereSurfaceMass / 3) * ‖u‖ ^ 2 := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u ω ^ 2) =
      fun ω ↦ ∑ a : Fin 3, u a * (inner ℝ u ω * ω a) from funext fun ω ↦ by
        rw [sq, inner_eq_sum_coords, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
    integral_finsetSum Finset.univ fun a _ ↦ (integrable_sphere_inner_mul u a).const_mul (u a)]
  simp_rw [integral_const_mul, integral_sphere_inner_mul, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma integral_sphere_inner_inner_mul (u v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), inner ℝ u ω * inner ℝ v ω * ω i * ω j
        ∂sphereSurfaceMeasure 3) =
      (sphereSurfaceMass / 15) * (inner ℝ u v * (if i = j then 1 else 0) +
        u i * v j + u j * v i) := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ u ω * inner ℝ v ω * ω i * ω j) =
      fun ω ↦ ∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) * (ω a * ω b * ω i * ω j) from
        funext fun ω ↦ by
          simp only [inner_eq_sum_coords]; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring,
    integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (integrable_sphere_coord_four a b i j).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun b _ ↦
    (integrable_sphere_coord_four _ b i j).const_mul _,
    integral_const_mul, integral_sphere_coord_four_mul]
  rw [inner_eq_sum_coords]
  simp_rw [mul_left_comm (u _ * v _) (sphereSurfaceMass / 15), ← Finset.mul_sum]
  congr 1; by_cases hij : i = j <;> simp [hij, mul_add, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ]

private lemma integral_sphere_inner_inner_inner_mul (u v w : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    (∫ ω : EuclideanSpace ℝ (Fin 3), ω i * inner ℝ u ω * inner ℝ v ω * inner ℝ w ω
        ∂sphereSurfaceMeasure 3) =
      (sphereSurfaceMass / 15) * (u i * inner ℝ v w + v i * inner ℝ u w + w i * inner ℝ u v) := by
  rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω i * inner ℝ u ω * inner ℝ v ω * inner ℝ w ω) =
      fun ω ↦ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (u a * v b * w c) * (ω i * ω a * ω b * ω c) from funext fun ω ↦ by
        simp only [inner_eq_sum_coords, Fin.sum_univ_three]; ring,
    integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦ (integrable_sphere_coord_four i a b c).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
    (integrable_sphere_coord_four i _ b c).const_mul _,
    integral_finsetSum Finset.univ fun c _ ↦ (integrable_sphere_coord_four i _ _ c).const_mul _,
    integral_const_mul, integral_sphere_coord_four_mul]
  simp_rw [inner_eq_sum_coords, mul_left_comm (u _ * v _ * w _) (sphereSurfaceMass / 15),
    ← Finset.mul_sum]
  congr 1; fin_cases i <;> dsimp <;> simp [Fin.sum_univ_three] <;> ring

end SphericalIntegrals

/-! ### 2. Maxwell-Molecule Boltzmann Production Terms and Polynomial Closure -/

section MaxwellProduction

/-- Scaled Maxwell-molecule Boltzmann collision operator `κ * Q(f, f)(v)` with unit kernel `1`. -/
noncomputable def maxwellBoltzmannOp (κ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  κ * boltzmannCollisionOp (constBoltzmannKernel 3) f v
theorem maxwellBoltzmannOp_def (κ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    maxwellBoltzmannOp κ f = fun v ↦ κ * boltzmannCollisionOp (constBoltzmannKernel 3) f v := by
  rfl
@[simp, grind =] theorem maxwellBoltzmannOp_apply (κ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmannOp κ f v = κ * boltzmannCollisionOp (constBoltzmannKernel 3) f v := by rfl

/-- Boltzmann moment production pairing `∫ v, P v * maxwellBoltzmannOp κ f v`. -/
noncomputable def boltzmannProduction (κ : ℝ) (P f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, P v * maxwellBoltzmannOp κ f v
theorem boltzmannProduction_def (κ : ℝ) (P f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boltzmannProduction κ P f = ∫ v, P v * maxwellBoltzmannOp κ f v := by rfl

private lemma norm_pow_le_one_add_pow {m D : ℕ} (hm : m ≤ D) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ m ≤ 1 + ‖v‖ ^ D := by
  rcases le_or_gt ‖v‖ 1 with hv | hv
  · exact (pow_le_one₀ (norm_nonneg v) hv).trans (by linarith [pow_nonneg (norm_nonneg v) D])
  · exact (pow_le_pow_right₀ hv.le hm).trans (by linarith)

private lemma norm_sub_pow_le (m : ℕ) (v U : EuclideanSpace ℝ (Fin 3)) :
    ‖v - U‖ ^ m ≤ (2 : ℝ) ^ m * (1 + ‖U‖ ^ m) * (1 + ‖v‖ ^ m) := by
  have hm : ‖v - U‖ ≤ 2 * max ‖v‖ ‖U‖ := by
    calc ‖v - U‖ ≤ ‖v‖ + ‖U‖ := norm_sub_le v U
      _ ≤ max ‖v‖ ‖U‖ + max ‖v‖ ‖U‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖v‖ ‖U‖ := by ring
  calc ‖v - U‖ ^ m ≤ (2 * max ‖v‖ ‖U‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hm m
    _ = (2 : ℝ) ^ m * (max ‖v‖ ‖U‖) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (‖v‖ ^ m + ‖U‖ ^ m) := by
        gcongr; rcases le_total ‖v‖ ‖U‖ with h | h <;> simp [h]
    _ ≤ (2 : ℝ) ^ m * ((1 + ‖U‖ ^ m) * (1 + ‖v‖ ^ m)) := by
        gcongr; nlinarith [pow_nonneg (norm_nonneg v) m, pow_nonneg (norm_nonneg U) m]
    _ = (2 : ℝ) ^ m * (1 + ‖U‖ ^ m) * (1 + ‖v‖ ^ m) := by ring

private lemma integrable_of_moment_bound {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {D : ℕ}
    (hg : Measurable g) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |g v| ≤ C * (1 + ‖v‖ ^ D) * |f v|) : Integrable g := by
  refine (hf_int.const_mul C).mono' hg.aestronglyMeasurable ?_
  filter_upwards with v; rw [Real.norm_eq_abs]; exact (hC v).trans_eq (by ring)

private lemma integrable_prod_sphere_weight {f : EuclideanSpace ℝ (Fin 3) → ℝ} (D : ℕ)
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|)) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        EuclideanSpace ℝ (Fin 3) ↦
      ((1 + ‖q.1.1‖) ^ D * |f q.1.1|) * ((1 + ‖q.1.2‖) ^ D * |f q.1.2|))
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
  have hg : Integrable (fun v ↦ (1 + ‖v‖) ^ D * |f v|) := by
    refine (hf_int.const_mul (2 ^ D)).mono'
      ((((continuous_const.add continuous_norm).pow D).measurable.mul
        (continuous_abs.measurable.comp hf)).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have hle : (1 + ‖v‖) ^ D ≤ (2 : ℝ) ^ D * (1 + ‖v‖ ^ D) := by
      rcases le_or_gt ‖v‖ 1 with hv | hv
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) D).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg v) D]))
      · calc (1 + ‖v‖) ^ D ≤ (2 * ‖v‖) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
          _ = (2 : ℝ) ^ D * ‖v‖ ^ D := mul_pow 2 ‖v‖ D
          _ ≤ (2 : ℝ) ^ D * (1 + ‖v‖ ^ D) := by gcongr; linarith
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_eq (by ring)
  simpa only [mul_one] using (hg.mul_prod hg).mul_prod (integrable_const (1 : ℝ))

private lemma abs_phi_bound {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {D : ℕ} {C : ℝ}
    (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) {v : EuclideanSpace ℝ (Fin 3)} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : ‖v‖ ≤ A + B) :
    |φ v| ≤ 2 * C * ((1 + A) ^ D * (1 + B) ^ D) := by
  have hC0 : 0 ≤ C := by
    nlinarith [(abs_nonneg (φ 0)).trans (hC 0),
      pow_nonneg (norm_nonneg (0 : EuclideanSpace ℝ (Fin 3))) D]
  have h1 : 1 + ‖v‖ ≤ (1 + A) * (1 + B) := by nlinarith [norm_nonneg v]
  have h2 : 1 + ‖v‖ ^ D ≤ 2 * (1 + ‖v‖) ^ D := by
    have := one_le_pow₀ (n := D) (by linarith [norm_nonneg v] : (1 : ℝ) ≤ 1 + ‖v‖)
    have := pow_le_pow_left₀ (norm_nonneg v) (by linarith : ‖v‖ ≤ 1 + ‖v‖) D
    linarith
  calc |φ v| ≤ C * (1 + ‖v‖ ^ D) := hC v
    _ ≤ C * (2 * (1 + ‖v‖) ^ D) := mul_le_mul_of_nonneg_left h2 hC0
    _ ≤ C * (2 * ((1 + A) * (1 + B)) ^ D) := by gcongr
    _ = 2 * C * ((1 + A) ^ D * (1 + B) ^ D) := by rw [mul_pow]; ring

/-- Joint integrability of the Boltzmann loss integrand for `constBoltzmannKernel 3`. -/
theorem integrable_boltzmannLossIntegrand_const {f φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (D : ℕ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) :
    Integrable (boltzmannLossIntegrand (constBoltzmannKernel 3) f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
  refine ((integrable_prod_sphere_weight D hf hf_int).const_mul (2 * C)).mono'
    (measurable_boltzmannLossIntegrand measurable_const hf hφ).aestronglyMeasurable ?_
  filter_upwards with q
  simp only [boltzmannLossIntegrand_apply, constBoltzmannKernel_apply, one_mul, Real.norm_eq_abs,
    abs_mul]
  have h1 := abs_phi_bound hC (norm_nonneg q.1.1) (norm_nonneg q.1.2)
    (le_add_of_nonneg_right (norm_nonneg q.1.2))
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

/-- Joint integrability of the Boltzmann gain integrand for `constBoltzmannKernel 3`. -/
theorem integrable_boltzmannGainIntegrand_const {f φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (D : ℕ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) :
    Integrable (boltzmannGainIntegrand (constBoltzmannKernel 3) f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (1 + ‖v‖) ^ D * |f v|
  have hc1 : Continuous (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hc2 : Continuous (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦ elasticPostVelStar q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hgm : Measurable g := ((continuous_const.add continuous_norm).pow D).measurable.mul
    (continuous_abs.measurable.comp hf)
  have hma : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦
      g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) :=
    ((hgm.comp hc1.measurable).mul (hgm.comp hc2.measurable)).aestronglyMeasurable
  have hbase := integrable_prod_sphere_weight D hf hf_int
  have hbase' := (integrable_prod_iff' hbase.aestronglyMeasurable).mp hbase
  have hpost : Integrable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦
      g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
    rw [integrable_prod_iff' hma]
    refine ⟨?_, hbase'.2.congr ?_⟩
    · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3), hbase'.1] with ω hω hω_int
      exact ((measurePreserving_elasticCollisionEquiv ω hω).integrable_comp_emb
        (elasticCollisionEquiv ω hω).toHomeomorph.measurableEmbedding).mpr hω_int
    · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
      exact (integral_elasticPostVel_eq hω (fun u uStar ↦ ‖g u * g uStar‖)).symm
  refine (hpost.const_mul (2 * C)).mono'
    (measurable_boltzmannGainIntegrand measurable_const hf hφ).aestronglyMeasurable ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := 3))] with q hω
  simp only [boltzmannGainIntegrand_apply, constBoltzmannKernel_apply, one_mul, Real.norm_eq_abs,
    abs_mul]
  have hsq := norm_sq_elasticPostVel_add_norm_sq q.1.1 q.1.2 hω
  have hvn : ‖q.1.1‖ ≤
      ‖elasticPostVel q.1.1 q.1.2 q.2‖ + ‖elasticPostVelStar q.1.1 q.1.2 q.2‖ := by
    nlinarith [sq_nonneg ‖q.1.2‖, norm_nonneg q.1.1,
      norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2),
      norm_nonneg (elasticPostVelStar q.1.1 q.1.2 q.2)]
  have h1 := abs_phi_bound hC (norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2))
    (norm_nonneg (elasticPostVelStar q.1.1 q.1.2 q.2)) hvn
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

private lemma integrable_postTest_const {f φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (D : ℕ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        EuclideanSpace ℝ (Fin 3) ↦ f q.1.1 * f q.1.2 * φ (elasticPostVel q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
  have hcm : Continuous (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦ elasticPostVel q.1.1 q.1.2 q.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  refine ((integrable_prod_sphere_weight D hf hf_int).const_mul (2 * C)).mono'
    ((((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)).mul
      (hφ.comp hcm.measurable)).aestronglyMeasurable) ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := 3))] with q hω
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hsq := norm_sq_elasticPostVel_add_norm_sq q.1.1 q.1.2 hω
  have hvn : ‖elasticPostVel q.1.1 q.1.2 q.2‖ ≤ ‖q.1.1‖ + ‖q.1.2‖ := by
    nlinarith [sq_nonneg ‖elasticPostVelStar q.1.1 q.1.2 q.2‖,
      norm_nonneg (elasticPostVel q.1.1 q.1.2 q.2), norm_nonneg q.1.1, norm_nonneg q.1.2]
  have h1 := abs_phi_bound hC (norm_nonneg q.1.1) (norm_nonneg q.1.2) hvn
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

private lemma gainOp_mul_eq_integral (f φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (∫ vStar, ∫ ω, boltzmannGainIntegrand (constBoltzmannKernel 3) f φ ((v, vStar), ω)
        ∂sphereSurfaceMeasure 3) = boltzmannGainOp (constBoltzmannKernel 3) f v * φ v := by
  simp only [boltzmannGainOp_apply, boltzmannGainIntegrand_apply]; rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_mul_const (φ v) _)

private lemma lossOp_mul_eq_integral (f φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (∫ vStar, ∫ ω, boltzmannLossIntegrand (constBoltzmannKernel 3) f φ ((v, vStar), ω)
        ∂sphereSurfaceMeasure 3) = boltzmannLossOp (constBoltzmannKernel 3) f v * φ v := by
  simp only [boltzmannLossOp_apply, boltzmannAngularIntegral_apply, boltzmannLossIntegrand_apply]
  have h1 : ∀ vStar : EuclideanSpace ℝ (Fin 3),
      (∫ ω, constBoltzmannKernel 3 (v - vStar) ω * f v * f vStar * φ v
        ∂sphereSurfaceMeasure 3) = f v * ((∫ ω, constBoltzmannKernel 3 (v - vStar) ω
        ∂sphereSurfaceMeasure 3) * f vStar) * φ v := fun vStar ↦ by
    rw [show (fun ω ↦ constBoltzmannKernel 3 (v - vStar) ω * f v * f vStar * φ v) =
      fun ω ↦ constBoltzmannKernel 3 (v - vStar) ω * (f v * f vStar * φ v) by ext ω; ring,
      integral_mul_const]; ring
  simp_rw [h1, integral_mul_const, integral_const_mul]

private lemma integrable_maxwell_mul (κ : ℝ) {f φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hφ : Measurable φ) (D : ℕ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) :
    Integrable (fun v ↦ φ v * maxwellBoltzmannOp κ f v) := by
  have hG := (integrable_boltzmannGainIntegrand_const hf hφ D hf_int hC).integral_prod_left
    |>.integral_prod_left.congr (Filter.Eventually.of_forall (gainOp_mul_eq_integral f φ))
  have hL := (integrable_boltzmannLossIntegrand_const hf hφ D hf_int hC).integral_prod_left
    |>.integral_prod_left.congr (Filter.Eventually.of_forall (lossOp_mul_eq_integral f φ))
  refine ((hG.sub hL).const_mul κ).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; simp only [Pi.sub_apply, maxwellBoltzmannOp_apply, boltzmannCollisionOp_apply]; ring

/-- Weak Maxwell-molecule collision pairing rewritten with inner sphere integral first. -/
theorem boltzmannProduction_eq_integral_sphere (κ : ℝ)
    {f φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Measurable f) (hφ : Measurable φ) (D : ℕ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    {C : ℝ} (hC : ∀ v, |φ v| ≤ C * (1 + ‖v‖ ^ D)) :
    boltzmannProduction κ φ f = κ * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 * f p.2 *
        (∫ ω, (φ (elasticPostVel p.1 p.2 ω) - φ p.1) ∂sphereSurfaceMeasure 3) := by
  have hGain := integrable_boltzmannGainIntegrand_const hf hφ D hf_int hC
  have hLoss := integrable_boltzmannLossIntegrand_const hf hφ D hf_int hC
  have hPost := integrable_postTest_const hf hφ D hf_int hC
  have hLHS : (∫ v, boltzmannCollisionOp (constBoltzmannKernel 3) f v * φ v) =
      (∫ q, boltzmannGainIntegrand (constBoltzmannKernel 3) f φ q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure 3))) -
      (∫ q, boltzmannLossIntegrand (constBoltzmannKernel 3) f φ q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure 3))) := by
    simp_rw [boltzmannCollisionOp_apply, sub_mul]
    rw [integral_sub (hGain.integral_prod_left.integral_prod_left.congr
        (Filter.Eventually.of_forall (gainOp_mul_eq_integral f φ)))
      (hLoss.integral_prod_left.integral_prod_left.congr
        (Filter.Eventually.of_forall (lossOp_mul_eq_integral f φ))),
      integral_prod _ hGain, integral_prod _ hGain.integral_prod_left,
      integral_prod _ hLoss, integral_prod _ hLoss.integral_prod_left]
    simp_rw [gainOp_mul_eq_integral, lossOp_mul_eq_integral]
  have hGain_cov : (∫ q, boltzmannGainIntegrand (constBoltzmannKernel 3) f φ q
      ∂((volume.prod volume).prod (sphereSurfaceMeasure 3))) =
      ∫ q, f q.1.1 * f q.1.2 * φ (elasticPostVel q.1.1 q.1.2 q.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure 3)) := by
    rw [integral_prod_symm _ hGain, integral_prod_symm _ hPost]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
    have hinv := integral_elasticPostVel_eq hω
      (fun u uStar ↦ f u * f uStar * φ (elasticPostVel u uStar ω))
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans hinv
    simp only [boltzmannGainIntegrand_apply, constBoltzmannKernel_apply, one_mul]
    rw [elasticPostVel_involutive p.1 p.2 hω]
  have hLoss' : Integrable (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      EuclideanSpace ℝ (Fin 3) ↦ f q.1.1 * f q.1.2 * φ q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure 3)) :=
    hLoss.congr (Filter.Eventually.of_forall fun q ↦ by simp [boltzmannLossIntegrand_apply])
  have hLoss_eq : (∫ q, boltzmannLossIntegrand (constBoltzmannKernel 3) f φ q
      ∂((volume.prod volume).prod (sphereSurfaceMeasure 3))) =
      ∫ q, f q.1.1 * f q.1.2 * φ q.1.1
        ∂((volume.prod volume).prod (sphereSurfaceMeasure 3)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [boltzmannLossIntegrand_apply])
  rw [boltzmannProduction_def, show (fun v ↦ φ v * maxwellBoltzmannOp κ f v) =
      fun v ↦ κ * (boltzmannCollisionOp (constBoltzmannKernel 3) f v * φ v) from
      funext fun v ↦ by simp only [maxwellBoltzmannOp_apply]; ring,
    integral_const_mul, hLHS, hGain_cov, hLoss_eq, ← integral_sub' hPost hLoss']
  congr 1; rw [integral_prod _ (integrable_sub' hPost hLoss')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; simp_rw [← mul_sub, integral_const_mul]

private lemma boltzmannProduction_eq_zero_of (κ : ℝ) {f φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h0 : (∫ v, boltzmannCollisionOp (constBoltzmannKernel 3) f v * φ v) = 0) :
    boltzmannProduction κ φ f = 0 := by
  rw [boltzmannProduction_def, show (fun v ↦ φ v * maxwellBoltzmannOp κ f v) =
    fun v ↦ κ * (boltzmannCollisionOp (constBoltzmannKernel 3) f v * φ v) from
    funext fun v ↦ by simp only [maxwellBoltzmannOp_apply]; ring, integral_const_mul, h0, mul_zero]

/-- Maxwell-molecule mass production vanishes: `∫ c * Q(f, f)(v) dv = 0`. -/
theorem boltzmannProduction_const (κ c : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 0) * |f v|)) :
    boltzmannProduction κ (fun _ ↦ c) f = 0 :=
  have hC : ∀ v : EuclideanSpace ℝ (Fin 3), |c| ≤ |c| * (1 + ‖v‖ ^ 0) := fun v ↦ by
    rw [pow_zero]; linarith [abs_nonneg c]
  boltzmannProduction_eq_zero_of κ (integral_boltzmannCollisionOp_mul_const
    (isBoltzmannCollisionKernel_constBoltzmannKernel 3) hf c
    (integrable_boltzmannGainIntegrand_const hf measurable_const 0 hf_int hC)
    (integrable_boltzmannLossIntegrand_const hf measurable_const 0 hf_int hC))

/-- Maxwell-molecule momentum production vanishes: `∫ v_i Q(f, f)(v) dv = 0`. -/
theorem boltzmannProduction_coord (κ : ℝ) (i : Fin 3) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 1) * |f v|)) :
    boltzmannProduction κ (fun v ↦ v i) f = 0 :=
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) := by fun_prop
  have hC : ∀ v : EuclideanSpace ℝ (Fin 3), |v i| ≤ 1 * (1 + ‖v‖ ^ 1) := fun v ↦ by
    rw [pow_one, one_mul]; linarith [PiLp.norm_apply_le v i, Real.norm_eq_abs (v i)]
  boltzmannProduction_eq_zero_of κ (integral_boltzmannCollisionOp_mul_coord
    (isBoltzmannCollisionKernel_constBoltzmannKernel 3) hf i
    (integrable_boltzmannGainIntegrand_const hf hφ 1 hf_int hC)
    (integrable_boltzmannLossIntegrand_const hf hφ 1 hf_int hC))

/-- Maxwell-molecule kinetic-energy production vanishes: `∫ ‖v‖² Q(f, f)(v) dv = 0`. -/
theorem boltzmannProduction_norm_sq (κ : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * |f v|)) :
    boltzmannProduction κ (fun v ↦ ‖v‖ ^ 2) f = 0 :=
  have hφ : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hC : ∀ v : EuclideanSpace ℝ (Fin 3), |‖v‖ ^ 2| ≤ 1 * (1 + ‖v‖ ^ 2) := fun v ↦ by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]; linarith
  boltzmannProduction_eq_zero_of κ (integral_boltzmannCollisionOp_mul_norm_sq
    (isBoltzmannCollisionKernel_constBoltzmannKernel 3) hf
    (integrable_boltzmannGainIntegrand_const hf hφ 2 hf_int hC)
    (integrable_boltzmannLossIntegrand_const hf hφ 2 hf_int hC))

private lemma integrable_prod_density_mul {f a b : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : Integrable (fun v ↦ a v * f v)) (hb : Integrable (fun v ↦ b v * f v)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * (a p.1 * b p.2)) :=
  (ha.mul_prod hb).congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)

private lemma integral_prod_density_mul {f a b : EuclideanSpace ℝ (Fin 3) → ℝ} :
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 * f p.2 * (a p.1 * b p.2)) = (∫ v, a v * f v) * (∫ v, b v * f v) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * (a p.1 * b p.2)) = fun p ↦ (a p.1 * f p.1) * (b p.2 * f p.2) from
    funext fun p ↦ by ring]
  exact integral_prod_mul (fun v ↦ a v * f v) (fun v ↦ b v * f v)

private lemma integral_prod_density_left {f a : EuclideanSpace ℝ (Fin 3) → ℝ} :
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), f p.1 * f p.2 * a p.1) =
      (∫ v, a v * f v) * ∫ v, f v := by
  simpa only [one_mul, mul_one] using @integral_prod_density_mul f a (fun _ ↦ 1)

private lemma integral_prod_density_right {f b : EuclideanSpace ℝ (Fin 3) → ℝ} :
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), f p.1 * f p.2 * b p.2) =
      (∫ v, f v) * ∫ v, b v * f v := by
  simpa only [one_mul] using @integral_prod_density_mul f (fun _ ↦ 1) b

private lemma integrable_central_bound {f φ : EuclideanSpace ℝ (Fin 3) → ℝ} {m D : ℕ}
    (hm : m ≤ D) (hf : Measurable f) (hφ : Measurable φ)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    (U : EuclideanSpace ℝ (Fin 3)) (hφ_le : ∀ v, |φ v| ≤ ‖v - U‖ ^ m) :
    Integrable (fun v ↦ φ v * f v) := by
  refine integrable_of_moment_bound (hφ.mul hf) hf_int
    (C := (2 : ℝ) ^ m * 2 * (1 + ‖U‖ ^ m)) fun v ↦ ?_
  have h1 := norm_sub_pow_le m v U
  have h2 : 1 + ‖v‖ ^ m ≤ 2 * (1 + ‖v‖ ^ D) := by
    have := norm_pow_le_one_add_pow hm v; linarith [pow_nonneg (norm_nonneg v) D]
  calc |φ v * f v| = |φ v| * |f v| := abs_mul _ _
    _ ≤ ‖v - U‖ ^ m * |f v| := mul_le_mul_of_nonneg_right (hφ_le v) (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ m * (1 + ‖U‖ ^ m)) * (1 + ‖v‖ ^ m) * |f v| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ m * (1 + ‖U‖ ^ m)) * (2 * (1 + ‖v‖ ^ D)) * |f v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _)
    _ = ((2 : ℝ) ^ m * 2 * (1 + ‖U‖ ^ m)) * (1 + ‖v‖ ^ D) * |f v| := by ring

private lemma integrable_central_coord {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) {D : ℕ} (hD : 1 ≤ D)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    (U : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : Integrable (fun v ↦ (v - U) k * f v) :=
  integrable_central_bound hD hf (by fun_prop) hf_int U fun v ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) k

private lemma integrable_central_prod {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) {D : ℕ} (hD : 2 ≤ D)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    (U : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable (fun v ↦ (v - U) i * (v - U) j * f v) :=
  integrable_central_bound hD hf (by fun_prop) hf_int U fun v ↦ by
    have h := fun k ↦ show |(v - U) k| ≤ ‖v - U‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) k
    rw [abs_mul, sq]; exact mul_le_mul (h i) (h j) (abs_nonneg _) (norm_nonneg _)

private lemma integral_central_coord_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) {D : ℕ} (hD : 1 ≤ D)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ D) * |f v|))
    (hρ : gasDensity f ≠ 0) (k : Fin 3) : (∫ v, (v - meanVel f) k * f v) = 0 := by
  have hf0 : Integrable f := integrable_of_moment_bound hf hf_int (C := 1) fun v ↦ by
    have := pow_nonneg (norm_nonneg v) D; nlinarith [abs_nonneg (f v)]
  have hfv : Integrable (fun v ↦ f v • v) := by
    refine (hf_int.const_mul 1).mono' ((hf.smul measurable_id).aestronglyMeasurable) ?_
    filter_upwards with v; rw [one_mul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using norm_pow_le_one_add_pow hD v) (abs_nonneg _)
  have hfl : (fun v ↦ f v • fluctVel (meanVel f) v) = fun v ↦ f v • (v - meanVel f) :=
    funext fun v ↦ by rw [fluctVel_def]
  have hz0 : (∫ v, f v • (v - meanVel f)) = 0 := hfl ▸ integral_fluctVel_smul_eq_zero hρ hf0 hfv
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
    ((hfv.sub (hf0.smul_const (meanVel f))).congr
      (Filter.Eventually.of_forall fun v ↦ (smul_sub (f v) v (meanVel f)).symm))).symm
  have hz : (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ v, f v • (v - meanVel f)) = 0 := by
    rw [hz0, map_zero]
  rw [hproj] at hz
  refine (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)).trans hz
  change (v - meanVel f) k * f v = (EuclideanSpace.proj (𝕜 := ℝ) k) (f v • (v - meanVel f))
  simp [smul_eq_mul, mul_comm]

private lemma integral_prod_density_inner_eq_zero {f a b : EuclideanSpace ℝ (Fin 3) → ℝ}
    (U : EuclideanSpace ℝ (Fin 3))
    (ha : ∀ k : Fin 3, Integrable (fun v ↦ a v * (v - U) k * f v))
    (hb : ∀ k : Fin 3, Integrable (fun v ↦ (v - U) k * b v * f v))
    (h0 : (∀ k, (∫ v, a v * (v - U) k * f v) = 0) ∨
          (∀ k, (∫ v, (v - U) k * b v * f v) = 0)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * (a p.1 * inner ℝ (p.1 - U) (p.2 - U) * b p.2)) ∧
    (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 * f p.2 * (a p.1 * inner ℝ (p.1 - U) (p.2 - U) * b p.2)) = 0 := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * (a p.1 * inner ℝ (p.1 - U) (p.2 - U) * b p.2)) =
      fun p ↦ ∑ k : Fin 3, f p.1 * f p.2 * ((a p.1 * (p.1 - U) k) * ((p.2 - U) k * b p.2)) :=
    funext fun p ↦ by
      rw [inner_eq_sum_coords, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨heq ▸ integrable_finsetSum Finset.univ fun k _ ↦
    integrable_prod_density_mul (ha k) (hb k), ?_⟩
  rw [heq, integral_finsetSum Finset.univ fun k _ ↦ integrable_prod_density_mul (ha k) (hb k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [@integral_prod_density_mul f (fun v ↦ a v * (v - U) k) (fun v ↦ (v - U) k * b v)]
  rcases h0 with h | h
  · rw [h k, zero_mul]
  · rw [h k, mul_zero]

/-- Exact Maxwell-molecule Boltzmann production term for `(v - U)_i (v - U)_j`:
equals `-(2 * κ * M₀ * ρ / 5) * stressTensor f i j`. -/
theorem boltzmann_pressureTensor_production (κ : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * |f v|))
    {ρ : ℝ} (hρ : gasDensity f = ρ) (hρ_ne : ρ ≠ 0) (i j : Fin 3) :
    boltzmannProduction κ (fun v ↦ (v - meanVel f) i * (v - meanVel f) j) f =
      -(2 * κ * sphereSurfaceMass * ρ / 5) * stressTensor f i j := by
  let U := meanVel f
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (v - U) i * (v - U) j
  let cδ : ℝ := if i = j then 1 else 0
  have hC : ∀ v, |φ v| ≤ (4 * (1 + ‖U‖ ^ 2)) * (1 + ‖v‖ ^ 2) := fun v ↦ by
    have h := fun k ↦ show |(v - U) k| ≤ ‖v - U‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) k
    calc |φ v| = |(v - U) i| * |(v - U) j| := abs_mul _ _
      _ ≤ ‖v - U‖ ^ 2 := by rw [sq]; exact mul_le_mul (h i) (h j) (abs_nonneg _) (norm_nonneg _)
      _ ≤ 4 * (1 + ‖U‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
          simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using norm_sub_pow_le 2 v U
  rw [boltzmannProduction_eq_integral_sphere κ hf (by fun_prop) 2 hf_int hC]
  let rhsFn := fun v vStar : EuclideanSpace ℝ (Fin 3) ↦ (sphereSurfaceMass / 15) *
    ((-8 * ((v - U) i * (v - U) j) + 3 * ((v - U) i * (vStar - U) j) +
      3 * ((v - U) j * (vStar - U) i) + 2 * ((vStar - U) i * (vStar - U) j)) +
      cδ * (‖v - U‖ ^ 2 + ‖vStar - U‖ ^ 2 - 2 * inner ℝ (v - U) (vStar - U)))
  have hsphere : ∀ v vStar : EuclideanSpace ℝ (Fin 3),
      (∫ ω, (φ (elasticPostVel v vStar ω) - φ v) ∂sphereSurfaceMeasure 3) = rhsFn v vStar := by
    intro v vStar; let x := v - U; let y := vStar - U; let z := x - y
    have hz : z = v - vStar := sub_sub_sub_cancel_right v vStar U
    have hi := integrable_sphere_inner_mul z
    have h12 : Integrable (fun ω ↦ -(x i * (inner ℝ z ω * ω j) + x j * (inner ℝ z ω * ω i)))
        (sphereSurfaceMeasure 3) :=
      (integrable_add' ((hi j).const_mul (x i)) ((hi i).const_mul (x j))).neg
    have h3 : Integrable (fun ω ↦ inner ℝ z ω * inner ℝ z ω * ω i * ω j)
        (sphereSurfaceMeasure 3) :=
      integrable_sphere_of_norm_bound (by fun_prop) (C := ‖z‖ ^ 2) fun ω hω ↦ by
        simp only [abs_mul]
        have h1 : |inner ℝ z ω| ≤ ‖z‖ := by simpa [hω] using abs_real_inner_le_norm z ω
        have hbi := abs_coord_le_one ω hω i; have hbj := abs_coord_le_one ω hω j
        calc |inner ℝ z ω| * |inner ℝ z ω| * |ω i| * |ω j| ≤ ‖z‖ * ‖z‖ * 1 * 1 := by gcongr
          _ = ‖z‖ ^ 2 := by ring
    rw [show (fun ω ↦ φ (elasticPostVel v vStar ω) - φ v) =
        fun ω ↦ (fun ω ↦ -(x i * (inner ℝ z ω * ω j) + x j * (inner ℝ z ω * ω i))) ω +
          inner ℝ z ω * inner ℝ z ω * ω i * ω j from funext fun ω ↦ by
      have hvec : elasticPostVel v vStar ω - U = x - inner ℝ z ω • ω := by
        simp only [elasticPostVel_apply, hz, x]; abel
      have hsub : ∀ k, (elasticPostVel v vStar ω - U) k = x k - inner ℝ z ω * ω k := fun k ↦ by
        rw [hvec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [φ, hsub]; ring,
      integral_add' h12 h3, integral_neg,
      integral_add' ((hi j).const_mul (x i)) ((hi i).const_mul (x j)),
      integral_const_mul, integral_const_mul, integral_sphere_inner_mul z j,
      integral_sphere_inner_mul z i, integral_sphere_inner_inner_mul z z i j,
      show inner ℝ z z = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y by
        rw [real_inner_self_eq_norm_sq, show z = x - y from rfl, norm_sub_sq_real]; ring]
    change -(x i * ((sphereSurfaceMass / 3) * (x j - y j)) +
        x j * ((sphereSurfaceMass / 3) * (x i - y i))) +
      (sphereSurfaceMass / 15) * ((‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y) * cδ +
        (x i - y i) * (x j - y j) + (x j - y j) * (x i - y i)) = _
    dsimp only [rhsFn, x, y]; ring
  simp_rw [hsphere]
  have hf0 : Integrable f := integrable_of_moment_bound hf hf_int (C := 1) fun v ↦ by
    have := pow_nonneg (norm_nonneg v) 2; nlinarith [abs_nonneg (f v)]
  have hfx := fun k ↦ integrable_central_coord hf (by norm_num) hf_int U k
  have hfxx := integrable_central_prod hf (by norm_num) hf_int U i j
  have hfnorm := integrable_central_bound (le_refl 2) hf (by fun_prop) hf_int U fun v ↦
    (abs_of_nonneg (sq_nonneg _)).le
  have hx0 := fun k ↦ integral_central_coord_eq_zero hf (by norm_num) hf_int (hρ ▸ hρ_ne) k
  obtain ⟨h7, h7_val⟩ := integral_prod_density_inner_eq_zero (a := fun _ ↦ 1) (b := fun _ ↦ 1)
    U (fun k ↦ by simpa only [one_mul] using hfx k) (fun k ↦ by simpa only [mul_one] using hfx k)
    (Or.inl fun k ↦ by simpa only [one_mul] using hx0 k)
  simp only [one_mul, mul_one] at h7 h7_val
  have ha1 := (integrable_prod_density_mul hfxx (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm))).const_mul (-8 : ℝ)
  have ha2 := (integrable_prod_density_mul (hfx i) (hfx j)).const_mul (3 : ℝ)
  have ha3 := (integrable_prod_density_mul (hfx j) (hfx i)).const_mul (3 : ℝ)
  have ha4 := (integrable_prod_density_mul (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm)) hfxx).const_mul (2 : ℝ)
  have ha5 := integrable_prod_density_mul hfnorm (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm))
  have ha6 := integrable_prod_density_mul (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm)) hfnorm
  simp only [mul_one, one_mul] at ha1 ha4 ha5 ha6
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * rhsFn p.1 p.2) = fun p ↦ (sphereSurfaceMass / 15) *
        ((-8 * (f p.1 * f p.2 * ((p.1 - U) i * (p.1 - U) j)) +
          3 * (f p.1 * f p.2 * ((p.1 - U) i * (p.2 - U) j)) +
          3 * (f p.1 * f p.2 * ((p.1 - U) j * (p.2 - U) i)) +
          2 * (f p.1 * f p.2 * ((p.2 - U) i * (p.2 - U) j))) +
         cδ * (f p.1 * f p.2 * ‖p.1 - U‖ ^ 2 + f p.1 * f p.2 * ‖p.2 - U‖ ^ 2 -
           2 * (f p.1 * f p.2 * inner ℝ (p.1 - U) (p.2 - U)))) from funext fun p ↦ by
      simp only [rhsFn]; ring,
    integral_const_mul,
    integral_add' (integrable_add' (integrable_add' (integrable_add' ha1 ha2) ha3) ha4)
      ((integrable_sub' (integrable_add' ha5 ha6) (h7.const_mul 2)).const_mul cδ),
    integral_add4 ha1 ha2 ha3 ha4, integral_const_mul cδ,
    integral_sub' (integrable_add' ha5 ha6) (h7.const_mul 2), integral_add' ha5 ha6,
    integral_const_mul (-8 : ℝ), integral_const_mul (3 : ℝ), integral_const_mul (3 : ℝ),
    integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), h7_val, mul_zero, sub_zero,
    @integral_prod_density_left f (fun v ↦ (v - U) i * (v - U) j),
    @integral_prod_density_right f (fun v ↦ (v - U) i * (v - U) j),
    @integral_prod_density_left f (fun v ↦ ‖v - U‖ ^ 2),
    @integral_prod_density_right f (fun v ↦ ‖v - U‖ ^ 2),
    @integral_prod_density_mul f (fun v ↦ (v - U) i) (fun v ↦ (v - U) j),
    @integral_prod_density_mul f (fun v ↦ (v - U) j) (fun v ↦ (v - U) i)]
  have hρ' : (∫ v, f v) = ρ := (gasDensity_def f).symm.trans hρ
  dsimp only [U] at *; rw [hx0 i, hx0 j, hρ', ← pressureTensor_def,
    show (∫ v, ‖v - meanVel f‖ ^ 2 * f v) = 3 * scalarPressure f by rw [scalarPressure_def]; ring,
    stressTensor_def]
  dsimp only [cδ]; split_ifs <;> ring

/-- Exact Maxwell-molecule Boltzmann stress-tensor production:
`P_σ(f)_{ij} = -(2 * κ * M₀ * ρ / 5) * σ_{ij}` (used in `main.tex:555`). -/
theorem boltzmann_stressTensor_production (κ : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * |f v|))
    {ρ : ℝ} (hρ : gasDensity f = ρ) (hρ_ne : ρ ≠ 0) (i j : Fin 3) :
    boltzmannProduction κ (fun v ↦ (v - meanVel f) i * (v - meanVel f) j -
        (if i = j then ‖v - meanVel f‖ ^ 2 / 3 else 0)) f =
      -(2 * κ * sphereSurfaceMass * ρ / 5) * stressTensor f i j := by
  by_cases hij : i = j
  · subst hij; let U := meanVel f
    have hi_int : ∀ k : Fin 3, Integrable (fun v ↦
        (v - U) k * (v - U) k * maxwellBoltzmannOp κ f v) := fun k ↦
      integrable_maxwell_mul κ hf (by fun_prop) 2 hf_int (C := 4 * (1 + ‖U‖ ^ 2)) fun v ↦ by
        have hb : |(v - U) k| ≤ ‖v - U‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) k
        calc |(v - U) k * (v - U) k| = |(v - U) k| * |(v - U) k| := abs_mul _ _
          _ ≤ ‖v - U‖ ^ 2 := by rw [sq]; exact mul_le_mul hb hb (abs_nonneg _) (norm_nonneg _)
          _ ≤ 4 * (1 + ‖U‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
              simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using norm_sub_pow_le 2 v U
    have hsum_eq : (fun v ↦ ‖v - U‖ ^ 2 / 3 * maxwellBoltzmannOp κ f v) =
        fun v ↦ (1 / 3 : ℝ) * ∑ k : Fin 3, (v - U) k * (v - U) k * maxwellBoltzmannOp κ f v :=
      funext fun v ↦ by
        rw [EuclideanSpace.real_norm_sq_eq, div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul,
          one_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_int : Integrable (fun v ↦ ‖v - U‖ ^ 2 / 3 * maxwellBoltzmannOp κ f v) :=
      hsum_eq ▸ (integrable_finsetSum Finset.univ fun k _ ↦ hi_int k).const_mul _
    have htr : boltzmannProduction κ (fun v ↦ ‖v - U‖ ^ 2 / 3) f = 0 := by
      rw [boltzmannProduction_def, hsum_eq, integral_const_mul,
        integral_finsetSum Finset.univ fun k _ ↦ hi_int k]
      rw [show (∑ k : Fin 3, ∫ v, (v - U) k * (v - U) k * maxwellBoltzmannOp κ f v) =
          ∑ k : Fin 3, boltzmannProduction κ (fun v ↦ (v - U) k * (v - U) k) f from
        Finset.sum_congr rfl fun k _ ↦ rfl]
      simp_rw [show ∀ k : Fin 3, boltzmannProduction κ (fun v ↦ (v - U) k * (v - U) k) f =
          -(2 * κ * sphereSurfaceMass * ρ / 5) * stressTensor f k k from
        fun k ↦ boltzmann_pressureTensor_production κ hf hf_int hρ hρ_ne k k,
        ← Finset.mul_sum, trace_stressTensor_eq_zero fun k ↦
          integrable_central_prod hf (by norm_num) hf_int (meanVel f) k k, mul_zero]
    rw [boltzmannProduction_def, show (fun v ↦ ((v - U) i * (v - U) i -
        (if i = i then ‖v - U‖ ^ 2 / 3 else 0)) * maxwellBoltzmannOp κ f v) =
        fun v ↦ (v - U) i * (v - U) i * maxwellBoltzmannOp κ f v -
          ‖v - U‖ ^ 2 / 3 * maxwellBoltzmannOp κ f v from funext fun v ↦ by simp; ring,
      integral_sub' (hi_int i) hsum_int, ← boltzmannProduction_def, ← boltzmannProduction_def, htr,
      sub_zero]
    exact boltzmann_pressureTensor_production κ hf hf_int hρ hρ_ne i i
  · simpa [hij] using boltzmann_pressureTensor_production κ hf hf_int hρ hρ_ne i j

/-- Exact Maxwell-molecule Boltzmann heat-flux production:
`P_q(f)_i = -(2/3) * (2 * κ * M₀ * ρ / 5) * q_i` (recovering Maxwell Prandtl number `2/3`). -/
theorem boltzmann_heatFlux_production (κ : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Measurable f) (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ 3) * |f v|))
    {ρ : ℝ} (hρ : gasDensity f = ρ) (hρ_ne : ρ ≠ 0) (i : Fin 3) :
    boltzmannProduction κ (fun v ↦ (v - meanVel f) i * ‖v - meanVel f‖ ^ 2 / 2) f =
      -(2 / 3 : ℝ) * (2 * κ * sphereSurfaceMass * ρ / 5) * heatFlux f i := by
  let U := meanVel f
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (v - U) i * ‖v - U‖ ^ 2 / 2
  have hC : ∀ v, |φ v| ≤ (4 * (1 + ‖U‖ ^ 3)) * (1 + ‖v‖ ^ 3) := fun v ↦ by
    have hbi : |(v - U) i| ≤ ‖v - U‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) i
    have hcube : ‖v - U‖ ^ 3 ≤ 8 * (1 + ‖U‖ ^ 3) * (1 + ‖v‖ ^ 3) := by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using norm_sub_pow_le 3 v U
    have hab : |(v - U) i * ‖v - U‖ ^ 2 / 2| = |(v - U) i| * ‖v - U‖ ^ 2 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_nonneg (sq_nonneg ‖v - U‖)]
    rw [hab]; linarith [mul_le_mul_of_nonneg_right hbi (sq_nonneg ‖v - U‖)]
  rw [boltzmannProduction_eq_integral_sphere κ hf (by fun_prop) 3 hf_int hC]
  let rhsFn := fun v vStar : EuclideanSpace ℝ (Fin 3) ↦ (sphereSurfaceMass / 30) *
    ((-7 * ((v - U) i * ‖v - U‖ ^ 2) + 3 * ((vStar - U) i * ‖vStar - U‖ ^ 2) +
      4 * ((v - U) i * ‖vStar - U‖ ^ 2) + 4 * (‖v - U‖ ^ 2 * (vStar - U) i)) -
      2 * ((v - U) i * inner ℝ (v - U) (vStar - U)) -
      2 * (inner ℝ (v - U) (vStar - U) * (vStar - U) i))
  have hsphere : ∀ v vStar : EuclideanSpace ℝ (Fin 3),
      (∫ ω, (φ (elasticPostVel v vStar ω) - φ v) ∂sphereSurfaceMeasure 3) = rhsFn v vStar := by
    intro v vStar; let x := v - U; let y := vStar - U; let z := x - y
    have hz : z = v - vStar := sub_sub_sub_cancel_right v vStar U
    have hi1 : Integrable (fun ω ↦ inner ℝ x ω * inner ℝ z ω) (sphereSurfaceMeasure 3) :=
      integrable_sphere_of_norm_bound (by fun_prop) (C := ‖x‖ * ‖z‖) fun ω hω ↦ by
        rw [abs_mul]; have h := fun u ↦ show |inner ℝ u ω| ≤ ‖u‖ by
          simpa [hω] using abs_real_inner_le_norm u ω
        exact mul_le_mul (h x) (h z) (abs_nonneg _) (norm_nonneg _)
    have hi2 : Integrable (fun ω ↦ inner ℝ z ω ^ 2) (sphereSurfaceMeasure 3) :=
      integrable_sphere_of_norm_bound (by fun_prop) (C := ‖z‖ ^ 2) fun ω hω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [hω] using abs_real_inner_le_norm z ω) 2
    have hi4 : ∀ a b c : EuclideanSpace ℝ (Fin 3), Integrable
        (fun ω ↦ ω i * inner ℝ a ω * inner ℝ b ω * inner ℝ c ω) (sphereSurfaceMeasure 3) :=
      fun a b c ↦ integrable_sphere_of_norm_bound (by fun_prop) (C := ‖a‖ * ‖b‖ * ‖c‖) fun ω hω ↦ by
        simp only [abs_mul]; have h := fun u ↦ show |inner ℝ u ω| ≤ ‖u‖ by
          simpa [hω] using abs_real_inner_le_norm u ω
        calc |ω i| * |inner ℝ a ω| * |inner ℝ b ω| * |inner ℝ c ω|
            ≤ 1 * ‖a‖ * ‖b‖ * ‖c‖ := by have := abs_coord_le_one ω hω i; gcongr <;> exact h _
          _ = ‖a‖ * ‖b‖ * ‖c‖ := by ring
    have hae : (fun ω ↦ φ (elasticPostVel v vStar ω) - φ v) =ᵐ[sphereSurfaceMeasure 3]
        fun ω ↦ (1 / 2 : ℝ) * ((((-2 * x i) * (inner ℝ x ω * inner ℝ z ω) +
          x i * inner ℝ z ω ^ 2) + -(‖x‖ ^ 2) * (inner ℝ z ω * ω i)) +
          2 * (ω i * inner ℝ x ω * inner ℝ z ω * inner ℝ z ω) -
          (ω i * inner ℝ z ω * inner ℝ z ω * inner ℝ z ω)) := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
      have hvec : elasticPostVel v vStar ω - U = x - inner ℝ z ω • ω := by
        simp only [elasticPostVel_apply, hz, x]; abel
      have hn : ‖x - inner ℝ z ω • ω‖ ^ 2 =
          ‖x‖ ^ 2 - 2 * inner ℝ x ω * inner ℝ z ω + inner ℝ z ω ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs, inner_smul_right]
        ring
      have hc : (x - inner ℝ z ω • ω) i = x i - inner ℝ z ω * ω i := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [φ]; rw [hvec, hc, hn]; ring
    have hxz : (∫ ω, inner ℝ x ω * inner ℝ z ω ∂sphereSurfaceMeasure 3) =
        (sphereSurfaceMass / 3) * inner ℝ x z := by
      rw [show (fun ω : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ x ω * inner ℝ z ω) =
          fun ω ↦ ∑ k : Fin 3, x k * (inner ℝ z ω * ω k) from funext fun ω ↦ by
            rw [inner_eq_sum_coords, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        integral_finsetSum Finset.univ fun k _ ↦ (integrable_sphere_inner_mul z k).const_mul (x k)]
      simp_rw [integral_const_mul, integral_sphere_inner_mul, inner_eq_sum_coords, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hs1 := hi1.const_mul (-2 * x i); have hs2 := hi2.const_mul (x i)
    have hs3 := (integrable_sphere_inner_mul z i).const_mul (-(‖x‖ ^ 2))
    have hs4 := (hi4 x z z).const_mul (2 : ℝ); have hs5 := hi4 z z z
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sub' (integrable_add' (integrable_add' (integrable_add' hs1 hs2) hs3) hs4) hs5,
      integral_add4 hs1 hs2 hs3 hs4,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul (2 : ℝ),
      hxz, integral_sphere_inner_sq z, integral_sphere_inner_mul z i,
      integral_sphere_inner_inner_inner_mul x z z i,
      integral_sphere_inner_inner_inner_mul z z z i,
      show inner ℝ x z = ‖x‖ ^ 2 - inner ℝ x y by
        rw [show z = x - y from rfl, inner_sub_right, real_inner_self_eq_norm_sq],
      show inner ℝ z z = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 by
        rw [real_inner_self_eq_norm_sq, show z = x - y from rfl, norm_sub_sq_real],
      show ‖z‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 by
        rw [show z = x - y from rfl, norm_sub_sq_real]]
    dsimp only [rhsFn, x, y, z]; simp only [PiLp.sub_apply]; ring
  simp_rw [hsphere]
  have hf0 : Integrable f := integrable_of_moment_bound hf hf_int (C := 1) fun v ↦ by
    have := pow_nonneg (norm_nonneg v) 3; nlinarith [abs_nonneg (f v)]
  have hfx := fun k ↦ integrable_central_coord hf (by norm_num) hf_int U k
  have hfxx := fun k ↦ integrable_central_prod hf (by norm_num) hf_int U i k
  have hfnorm := integrable_central_bound (by norm_num : 2 ≤ 3) hf (by fun_prop) hf_int U fun v ↦
    (abs_of_nonneg (sq_nonneg _)).le
  have hfxn : Integrable (fun v ↦ (v - U) i * ‖v - U‖ ^ 2 * f v) :=
    integrable_central_bound (le_refl 3) hf (by fun_prop) hf_int U fun v ↦ by
      have hbi : |(v - U) i| ≤ ‖v - U‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - U) i
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - U‖),
        show ‖v - U‖ ^ 3 = ‖v - U‖ * ‖v - U‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hbi (sq_nonneg _)
  have hx0 := fun k ↦ integral_central_coord_eq_zero hf (by norm_num) hf_int (hρ ▸ hρ_ne) k
  obtain ⟨hi5, hval5⟩ := integral_prod_density_inner_eq_zero (a := fun v ↦ (v - U) i)
    (b := fun _ ↦ 1) U hfxx (fun k ↦ by simpa only [mul_one] using hfx k)
    (Or.inr fun k ↦ by simpa only [mul_one] using hx0 k)
  obtain ⟨hi6, hval6⟩ := integral_prod_density_inner_eq_zero (a := fun _ ↦ 1)
    (b := fun v ↦ (v - U) i) U (fun k ↦ by simpa only [one_mul] using hfx k)
    (fun k ↦ (hfxx k).congr (Filter.Eventually.of_forall fun v ↦ by ring))
    (Or.inl fun k ↦ by simpa only [one_mul] using hx0 k)
  simp only [mul_one, one_mul] at hi5 hval5 hi6 hval6
  have ht1 := (integrable_prod_density_mul hfxn (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm))).const_mul (-7 : ℝ)
  have ht2 := (integrable_prod_density_mul (hf0.congr (Filter.Eventually.of_forall fun v ↦
    (one_mul (f v)).symm)) hfxn).const_mul (3 : ℝ)
  have ht3 := (integrable_prod_density_mul (hfx i) hfnorm).const_mul (4 : ℝ)
  have ht4 := (integrable_prod_density_mul hfnorm (hfx i)).const_mul (4 : ℝ)
  simp only [mul_one, one_mul] at ht1 ht2
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * rhsFn p.1 p.2) = fun p ↦ (sphereSurfaceMass / 30) *
        ((-7 * (f p.1 * f p.2 * ((p.1 - U) i * ‖p.1 - U‖ ^ 2)) +
          3 * (f p.1 * f p.2 * ((p.2 - U) i * ‖p.2 - U‖ ^ 2)) +
          4 * (f p.1 * f p.2 * ((p.1 - U) i * ‖p.2 - U‖ ^ 2)) +
          4 * (f p.1 * f p.2 * (‖p.1 - U‖ ^ 2 * (p.2 - U) i))) -
         2 * (f p.1 * f p.2 * ((p.1 - U) i * inner ℝ (p.1 - U) (p.2 - U))) -
         2 * (f p.1 * f p.2 * (inner ℝ (p.1 - U) (p.2 - U) * (p.2 - U) i))) from funext fun p ↦ by
      simp only [rhsFn]; ring,
    integral_const_mul,
    integral_sub' (integrable_sub' (integrable_add' (integrable_add' (integrable_add' ht1 ht2) ht3)
      ht4) (hi5.const_mul 2)) (hi6.const_mul 2),
    integral_sub' (integrable_add' (integrable_add' (integrable_add' ht1 ht2) ht3) ht4)
      (hi5.const_mul 2),
    integral_add4 ht1 ht2 ht3 ht4,
    integral_const_mul (-7 : ℝ), integral_const_mul (3 : ℝ), integral_const_mul (4 : ℝ),
    integral_const_mul (4 : ℝ), integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ),
    hval5, hval6, mul_zero, sub_zero, sub_zero,
    @integral_prod_density_left f (fun v ↦ (v - U) i * ‖v - U‖ ^ 2),
    @integral_prod_density_right f (fun v ↦ (v - U) i * ‖v - U‖ ^ 2),
    @integral_prod_density_mul f (fun v ↦ (v - U) i) (fun v ↦ ‖v - U‖ ^ 2),
    @integral_prod_density_mul f (fun v ↦ ‖v - U‖ ^ 2) (fun v ↦ (v - U) i)]
  have hρ' : (∫ v, f v) = ρ := (gasDensity_def f).symm.trans hρ
  dsimp only [U] at *; rw [hx0 i, hρ', heatFlux_def]; ring

/-- Polynomial shift `P(v') - P(v)` in `(v, v_*)` with coefficients in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def boltzmannShiftPoly (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial (Fin 3) ℝ) :=
  let liftC : ℝ →+* MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial (Fin 3) ℝ) :=
    MvPolynomial.C.comp MvPolynomial.C
  let postCoord : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) (MvPolynomial (Fin 3) ℝ) := fun k ↦
    MvPolynomial.X (Sum.inl k) - ∑ j : Fin 3,
      MvPolynomial.C (MvPolynomial.X j * MvPolynomial.X k) *
        (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))
  MvPolynomial.eval₂ liftC postCoord P -
    MvPolynomial.eval₂ liftC (fun k ↦ MvPolynomial.X (Sum.inl k)) P
theorem boltzmannShiftPoly_def (P : MvPolynomial (Fin 3) ℝ) :
    boltzmannShiftPoly P = MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
      (fun k ↦ MvPolynomial.X (Sum.inl k) - ∑ j : Fin 3,
        MvPolynomial.C (MvPolynomial.X j * MvPolynomial.X k) *
          (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))) P -
      MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
        (fun k ↦ MvPolynomial.X (Sum.inl k)) P := by rfl

/-- Geometric sphere-averaged bilinear coefficient `C_P(α, β)` for Maxwell-molecule polynomial
moment closure (`P_P[f] = κ * ∑_{α, β ∈ I_D^3} C_P(α, β) m_α(f) m_β(f)`). -/
noncomputable def boltzmannPolyCoeff (P : MvPolynomial (Fin 3) ℝ) (α β : Fin 3 → ℕ) : ℝ :=
  ∫ ω : EuclideanSpace ℝ (Fin 3),
    MvPolynomial.eval (ω : Fin 3 → ℝ)
      ((boltzmannShiftPoly P).coeff (Finsupp.equivFunOnFinite.symm (Sum.elim α β)))
    ∂sphereSurfaceMeasure 3
theorem boltzmannPolyCoeff_def (P : MvPolynomial (Fin 3) ℝ) (α β : Fin 3 → ℕ) :
    boltzmannPolyCoeff P α β = ∫ ω : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (ω : Fin 3 → ℝ)
        ((boltzmannShiftPoly P).coeff (Finsupp.equivFunOnFinite.symm (Sum.elim α β)))
      ∂sphereSurfaceMeasure 3 := by rfl

private lemma totalDegree_eval₂_le {σ τ R S : Type*} [CommSemiring R] [CommRing S]
    [Finite σ] (f : R →+* S) (g : σ → MvPolynomial τ S) (P : MvPolynomial σ R)
    (hg : ∀ k, (g k).totalDegree ≤ 1) :
    (MvPolynomial.eval₂ (MvPolynomial.C.comp f) g P).totalDegree ≤ P.totalDegree := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum P.support _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ (fun i ↦ g i ^ d i)).trans ?_
  calc ∑ i : σ, (g i ^ d i).totalDegree
      ≤ ∑ i : σ, d i * (g i).totalDegree := Finset.sum_le_sum fun i _ ↦
          MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i : σ, d i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum_fintype]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd

private lemma abs_prod_pow_le (v : EuclideanSpace ℝ (Fin 3)) (α : Fin 3 → ℕ) :
    |∏ i : Fin 3, v i ^ α i| ≤ ‖v‖ ^ (∑ i : Fin 3, α i) := by
  rw [Finset.abs_prod]; simp_rw [abs_pow]
  calc (∏ i : Fin 3, |v i| ^ α i)
      ≤ ∏ i : Fin 3, ‖v‖ ^ α i := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) _
    _ = ‖v‖ ^ (∑ i : Fin 3, α i) := by rw [Finset.prod_pow_eq_pow_sum]

private lemma mvPolynomial_abs_le (P : MvPolynomial (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    |MvPolynomial.eval (v : Fin 3 → ℝ) P| ≤
      (∑ d ∈ P.support, |P.coeff d|) * (1 + ‖v‖ ^ P.totalDegree) := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  rw [abs_mul]
  have hd_le : (∑ i : Fin 3, d i) ≤ P.totalDegree := by
    rw [← Finsupp.sum_fintype d (fun _ e ↦ e) fun _ ↦ rfl]; exact MvPolynomial.le_totalDegree hd
  exact mul_le_mul_of_nonneg_left
    ((abs_prod_pow_le v d).trans (norm_pow_le_one_add_pow hd_le v)) (abs_nonneg _)

/-- Exact closed-form polynomial moment closure for the Maxwell-molecule Boltzmann operator:
for every `P : MvPolynomial (Fin 3) ℝ`, `boltzmannProduction κ (eval · P) f` is an explicit
finite bilinear combination of velocity moments of total degree `≤ P.totalDegree`. -/
theorem boltzmann_poly_production_closed (κ : ℝ) (P : MvPolynomial (Fin 3) ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun v ↦ (1 + ‖v‖ ^ P.totalDegree) * |f v|)) :
    boltzmannProduction κ (fun v ↦ MvPolynomial.eval (v : Fin 3 → ℝ) P) f =
      κ * ∑ α ∈ multiIndexSet 3 P.totalDegree, ∑ β ∈ multiIndexSet 3 P.totalDegree,
        boltzmannPolyCoeff P α β * velMoment α 0 f * velMoment β 0 f := by
  have hm_poly : ∀ R : MvPolynomial (Fin 3) ℝ,
      Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (v : Fin 3 → ℝ) R) := by
    intro R
    classical
    induction R using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact measurable_const
    | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
    | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.fun_mul (by fun_prop)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ MvPolynomial.eval (v : Fin 3 → ℝ) P
  rw [boltzmannProduction_eq_integral_sphere κ hf (hm_poly P) P.totalDegree hf_int
    (mvPolynomial_abs_le P)]
  congr 1; let Q := boltzmannShiftPoly P
  have heval : ∀ v vStar ω : EuclideanSpace ℝ (Fin 3),
      φ (elasticPostVel v vStar ω) - φ v = ∑ γ ∈ Q.support,
        MvPolynomial.eval (ω : Fin 3 → ℝ) (Q.coeff γ) *
          ((∏ i : Fin 3, v i ^ γ (Sum.inl i)) * (∏ j : Fin 3, vStar j ^ γ (Sum.inr j))) :=
    fun v vStar ω ↦ by
      let evω := MvPolynomial.eval₂Hom (RingHom.id ℝ) (ω : Fin 3 → ℝ)
      let ev := MvPolynomial.eval₂Hom evω (Sum.elim (v : Fin 3 → ℝ) (vStar : Fin 3 → ℝ))
      have hcomp : ev.comp (MvPolynomial.C.comp MvPolynomial.C) = RingHom.id ℝ := by
        ext r; simp [ev, evω]
      have h1 : ev (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
          (fun k ↦ MvPolynomial.X (Sum.inl k) - ∑ j : Fin 3,
            MvPolynomial.C (MvPolynomial.X j * MvPolynomial.X k) *
              (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))) P) =
          φ (elasticPostVel v vStar ω) := by
        rw [MvPolynomial.hom_eval₂, hcomp]; dsimp only [φ, MvPolynomial.eval]; congr 1; funext k
        simp only [ev, evω, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub,
          MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C, map_mul, Sum.elim_inl, Sum.elim_inr]
        rw [elasticPostVel_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          inner_eq_sum_coords, Finset.sum_mul]
        exact congrArg (v k - ·) (Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply]; ring)
      have h2 : ev (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
          (fun k ↦ MvPolynomial.X (Sum.inl k)) P) = φ v := by
        rw [MvPolynomial.hom_eval₂, hcomp]; simp [ev, φ]
      have hev_eq : ev Q = φ (elasticPostVel v vStar ω) - φ v := by
        simpa [Q, boltzmannShiftPoly_def, map_sub] using congr_arg₂ (· - ·) h1 h2
      rw [← hev_eq]; simp only [ev, evω, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [MvPolynomial.eval_eq', RingHom.id_apply, Fintype.prod_sum_type, Sum.elim_inl,
        Sum.elim_inr]
  have hint_coeff : ∀ R : MvPolynomial (Fin 3) ℝ,
      Integrable (fun ω : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (ω : Fin 3 → ℝ) R)
        (sphereSurfaceMeasure 3) := fun R ↦ integrable_sphere_of_norm_bound (hm_poly R)
    (C := ∑ d ∈ R.support, |R.coeff d| * 2) fun ω hω ↦ by
      have h := mvPolynomial_abs_le R ω; rw [hω, one_pow] at h
      calc |MvPolynomial.eval (ω : Fin 3 → ℝ) R| ≤ (∑ d ∈ R.support, |R.coeff d|) * (1 + 1) := h
        _ = ∑ d ∈ R.support, |R.coeff d| * 2 := by rw [Finset.sum_mul]; ring_nf
  have hmom : ∀ {α : Fin 3 → ℕ}, ∑ i : Fin 3, α i ≤ P.totalDegree →
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (∏ i : Fin 3, v i ^ α i) * f v) :=
    fun {α} hα ↦ integrable_of_moment_bound ((Finset.measurable_prod Finset.univ fun i _ ↦
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) ↦ v i ^ α i)).mul hf)
      hf_int (C := 1) fun v ↦ by
        rw [abs_mul, one_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_prod_pow_le v α).trans (norm_pow_le_one_add_pow hα v)) (abs_nonneg _)
  have hQdeg : Q.totalDegree ≤ P.totalDegree := by
    rw [show Q = boltzmannShiftPoly P from rfl, boltzmannShiftPoly_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_eval₂_le _ _ _ fun k ↦ ?_)
      (totalDegree_eval₂_le _ _ _ fun k ↦ (MvPolynomial.totalDegree_X _).le))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X _).le
      ((MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)
  have hdeg : ∀ γ ∈ Q.support, (∑ i : Fin 3, γ (Sum.inl i)) ≤ P.totalDegree ∧
      (∑ j : Fin 3, γ (Sum.inr j)) ≤ P.totalDegree := fun γ hγ ↦ by
    have ht := (MvPolynomial.le_totalDegree hγ).trans hQdeg
    rw [Finsupp.sum_fintype γ (fun _ e ↦ e) fun _ ↦ rfl, Fintype.sum_sum_type] at ht
    exact ⟨le_trans (Nat.le_add_right _ _) ht, le_trans (Nat.le_add_left _ _) ht⟩
  have hsphere : ∀ v vStar : EuclideanSpace ℝ (Fin 3),
      (∫ ω, (φ (elasticPostVel v vStar ω) - φ v) ∂sphereSurfaceMeasure 3) =
        ∑ γ ∈ Q.support, (∫ ω : EuclideanSpace ℝ (Fin 3),
          MvPolynomial.eval (ω : Fin 3 → ℝ) (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
          ((∏ i : Fin 3, v i ^ γ (Sum.inl i)) * (∏ j : Fin 3, vStar j ^ γ (Sum.inr j))) :=
    fun v vStar ↦ by simp_rw [heval v vStar, integral_finsetSum Q.support fun γ _ ↦
      (hint_coeff (Q.coeff γ)).mul_const _, integral_mul_const]
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      f p.1 * f p.2 * (∫ ω, (φ (elasticPostVel p.1 p.2 ω) - φ p.1) ∂sphereSurfaceMeasure 3)) =
      fun p ↦ ∑ γ ∈ Q.support, f p.1 * f p.2 * ((∫ ω : EuclideanSpace ℝ (Fin 3),
        MvPolynomial.eval (ω : Fin 3 → ℝ) (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
        ((∏ i : Fin 3, p.1 i ^ γ (Sum.inl i)) * (∏ j : Fin 3, p.2 j ^ γ (Sum.inr j)))) from
      funext fun p ↦ by rw [hsphere p.1 p.2, Finset.mul_sum],
    integral_finsetSum Q.support fun γ hγ ↦ (integrable_prod_density_mul
      (hmom (hdeg γ hγ).1) (hmom (hdeg γ hγ).2)).const_mul _ |>.congr
        (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)]
  have hterm : ∀ γ ∈ Q.support, (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      f p.1 * f p.2 * ((∫ ω : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval (ω : Fin 3 → ℝ)
        (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
        ((∏ i, p.1 i ^ γ (Sum.inl i)) * (∏ j, p.2 j ^ γ (Sum.inr j))))) =
      (∫ ω : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval (ω : Fin 3 → ℝ)
        (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
        velMoment (fun i ↦ γ (Sum.inl i)) 0 f * velMoment (fun j ↦ γ (Sum.inr j)) 0 f :=
    fun γ _ ↦ by
      rw [show (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          f p.1 * f p.2 * ((∫ ω : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval (ω : Fin 3 → ℝ)
            (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
            ((∏ i, p.1 i ^ γ (Sum.inl i)) * (∏ j, p.2 j ^ γ (Sum.inr j))))) =
          fun p ↦ (∫ ω : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval (ω : Fin 3 → ℝ)
            (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
            (f p.1 * f p.2 * ((∏ i, p.1 i ^ γ (Sum.inl i)) * (∏ j, p.2 j ^ γ (Sum.inr j)))) from
          funext fun p ↦ by ring,
        integral_const_mul, @integral_prod_density_mul f
          (fun v ↦ ∏ i, v i ^ γ (Sum.inl i)) (fun v ↦ ∏ j, v j ^ γ (Sum.inr j)),
        velMoment_def, velMoment_def]
      simp only [pow_zero, mul_one]; ring
  rw [Finset.sum_congr rfl hterm]
  let idxFin := (multiIndexSet 3 P.totalDegree ×ˢ multiIndexSet 3 P.totalDegree).image
    (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ Finsupp.equivFunOnFinite.symm (Sum.elim p.1 p.2))
  have hsub : Q.support ⊆ idxFin := fun γ hγ ↦ Finset.mem_image.mpr
    ⟨(fun i ↦ γ (Sum.inl i), fun j ↦ γ (Sum.inr j)), Finset.mem_product.mpr
      ⟨(mem_multiIndexSet _ _ _).mpr (hdeg γ hγ).1, (mem_multiIndexSet _ _ _).mpr (hdeg γ hγ).2⟩,
      by ext x; cases x <;> simp⟩
  have hzero : ∀ γ ∈ idxFin, γ ∉ Q.support → (∫ ω : EuclideanSpace ℝ (Fin 3),
      MvPolynomial.eval (ω : Fin 3 → ℝ) (Q.coeff γ) ∂sphereSurfaceMeasure 3) *
      velMoment (fun i ↦ γ (Sum.inl i)) 0 f * velMoment (fun j ↦ γ (Sum.inr j)) 0 f = 0 :=
    fun γ _ hnq ↦ by simp only [MvPolynomial.notMem_support_iff.mp hnq, map_zero, integral_zero,
      zero_mul]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hl : (fun i ↦ (Finsupp.equivFunOnFinite.symm (Sum.elim α β)) (Sum.inl i)) = α :=
      funext fun _ ↦ by simp
    have hr : (fun j ↦ (Finsupp.equivFunOnFinite.symm (Sum.elim α β)) (Sum.inr j)) = β :=
      funext fun _ ↦ by simp
    rw [boltzmannPolyCoeff_def, hl, hr]
  · intro p₁ _ p₂ _ hp
    have hfun := congr_arg Finsupp.equivFunOnFinite hp
    simp only [Equiv.apply_symm_apply] at hfun
    exact Prod.ext (funext fun i ↦ congr_fun hfun (Sum.inl i))
      (funext fun i ↦ congr_fun hfun (Sum.inr i))

end MaxwellProduction

end Papers.arxiv_2509_06610

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reduction of Generalized V-Line Transforms to Straight-Line Tensor Ray Transforms

This module formalizes the geometric reduction from generalized V-line transforms
$(\mathcal{L}\mathbf{f}, \mathcal{T}\mathbf{f}, \mathcal{M}^{(k)}\mathbf{f})$ on
$[0, 2\pi) \times [0, 2R]$ to straight-line tensor ray transforms
$(\mathcal{I}\mathbf{f}, \mathcal{J}\mathbf{f}, \mathcal{K}^{(k)}\mathbf{f})$ under standard Lean
axioms:

1. **Diameter-vertex identities ($d = 2R$)**: `mixedVLineTransform_two_mul_radius`,
   `longitudinalVLineTransform_two_mul_radius`, `transverseVLineTransform_two_mul_radius`.
2. **Antipodal broken-ray identities and ray-transform recovery**: `scatterAngle`,
   `scatterOffset`, `integral_inwardRadial_add_pi`, `integral_scatteredDir_add_pi`,
   `mixedRayTransform_scatter_eq`, even- and odd-rank specializations, and
   `mixedRayTransform_determined_by_vlineData`.

## Source correspondence

From `main.tex` (Section 3, equations (10)--(23)):
- Diameter-vertex V-line identities at $d = 2R$: `mixedVLineTransform_two_mul_radius`,
  `longitudinalVLineTransform_two_mul_radius`, `transverseVLineTransform_two_mul_radius`.
- Antipodal radial reduction ($B_1$): `integral_inwardRadial_add_pi`.
- Antipodal scattered-ray reduction ($B_2$) and straight-line recovery for even/odd $m$:
  `scatterAngle`, `scatterOffset`, `integral_scatteredDir_add_pi`, `mixedRayTransform_scatter_eq`,
  `longitudinalRayTransform_scatter_of_even`, `transverseRayTransform_scatter_of_even`,
  `mixedRayTransform_scatter_of_even`, `longitudinalRayTransform_scatter_of_odd`,
  `transverseRayTransform_scatter_of_odd`, `mixedRayTransform_scatter_of_odd`, and
  `mixedRayTransform_determined_by_vlineData`.

## Formalization notes

See `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`, Item 1) for notation and sign
discrepancies in Section 3's transverse and mixed ray-recovery formulas (equations (21)--(23):
`\Tc(\phi+\pi/2, 0)` vs. `\Tc(\phi, 2R)` and the odd-rank sign flip on `\Tc`).
-/

@[expose] public section

namespace Papers.arxiv_2502_05128

section Helpers

lemma card_filter_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)).card = k := by
  refine Eq.trans (Finset.card_bij
    (fun (j : Fin m) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩) (Finset.card_fin k)

lemma continuous_eval_const {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun T : SymmetricTensor m ↦ T w) := by
  let L : SymmetricTensor m →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ T w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbdd : ∃ C : ℝ, ∀ T : SymmetricTensor m, ‖L T‖ ≤ C * ‖T‖ :=
    ⟨∏ j : Fin m, ‖w j‖, fun T ↦ (T.toContinuousMultilinearMap.le_opNorm w).trans_eq (mul_comm _ _)⟩
  exact (L.mkContinuousOfExistsBound hbdd).continuous

lemma continuous_comp_clm {m : ℕ} (idx : Fin m → Fin 2) :
    Continuous (fun T : SymmetricTensor m ↦ T.comp idx) := by
  simp_rw [SymmetricTensor.comp_apply]
  exact continuous_eval_const _

lemma norm_sq_rayLinePoint (ψ p s : ℝ) :
    ‖p • rayUnitNormal ψ + s • rayUnitTangent ψ‖ ^ 2 = p ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rayUnitNormal_zero, rayUnitNormal_one,
    rayUnitTangent_zero, rayUnitTangent_one]
  linear_combination (p ^ 2 + s ^ 2) * Real.cos_sq_add_sin_sq ψ

lemma integrable_line_eval {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (v u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (w : Fin m → EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.Integrable (fun s : ℝ ↦ f (v + s • u) w) := by
  let g : ℝ → ℝ := fun s ↦ f (v + s • u) w
  have hg_cont : Continuous g :=
    (continuous_eval_const w).comp
      (hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨M, hM⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let B : ℝ := max M 0 + ‖v‖
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B))
      fun s hs ↦ ?_
    by_contra hmem
    apply Function.mem_support.mp hs
    have hlt : B < |s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h1 | h2
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl (by linarith))
    have hnorm_gt : M < ‖v + s • u‖ := by
      have htri : ‖s • u‖ - ‖v‖ ≤ ‖v + s • u‖ := by
        have h1 := norm_add_le (v + s • u) (-v)
        simp only [add_neg_cancel_comm, norm_neg] at h1
        linarith
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at htri
      linarith [le_max_left M 0]
    have hnot : v + s • u ∉ tsupport f := fun hm ↦ by
      have hcb := mem_closedBall_zero_iff.mp (hM hm)
      linarith
    dsimp only [g]
    rw [image_eq_zero_of_notMem_tsupport hnot, SymmetricTensor.zero_apply]
  exact hg_cont.integrable_of_hasCompactSupport hg_supp

lemma integrable_rayLine_eval {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (ψ p : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.Integrable (fun s : ℝ ↦ f (p • rayUnitNormal ψ + s • rayUnitTangent ψ) w) :=
  integrable_line_eval hf_cont hf_supp (p • rayUnitNormal ψ) (rayUnitTangent ψ)
    (norm_rayUnitTangent ψ) w

lemma integrable_rayLine_comp {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (ψ p : ℝ) (idx : Fin m → Fin 2) :
    MeasureTheory.Integrable
      (fun s : ℝ ↦ (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).comp idx) := by
  simp_rw [SymmetricTensor.comp_apply]
  exact integrable_rayLine_eval hf_cont hf_supp ψ p _

end Helpers

section DiameterVLineIdentities

private lemma apply_mixedDirVec_neg_right {m : ℕ} (T : SymmetricTensor m)
    (u perp : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : k ≤ m) :
    T (mixedDirVec u (-perp) m k) = (-1 : ℝ) ^ k * T (mixedDirVec u perp m k) := by
  have hvec : mixedDirVec u (-perp) m k =
      fun j : Fin m ↦ (if (j : ℕ) < k then (-1 : ℝ) else 1) • mixedDirVec u perp m k j := by
    ext j i; simp only [mixedDirVec_apply]; split_ifs <;> simp
  rw [hvec, ← SymmetricTensor.coe_toContinuousMultilinearMap T,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    card_filter_lt_eq hk]

private lemma apply_mixedDirVec_neg_left {m : ℕ} (T : SymmetricTensor m)
    (u perp : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : k ≤ m) :
    T (mixedDirVec (-u) perp m k) = (-1 : ℝ) ^ (m - k) * T (mixedDirVec u perp m k) := by
  have hvec : mixedDirVec (-u) perp m k =
      fun j : Fin m ↦ (if (j : ℕ) < k then (1 : ℝ) else -1) • mixedDirVec u perp m k j := by
    ext j i; simp only [mixedDirVec_apply]; split_ifs <;> simp
  rw [hvec, ← SymmetricTensor.coe_toContinuousMultilinearMap T,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun j : Fin m ↦ (j : ℕ) < k)
  rw [card_filter_lt_eq hk, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma apply_mixedDirVec_neg_both {m : ℕ} (T : SymmetricTensor m)
    (u perp : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    T (mixedDirVec (-u) (-perp) m k) = (-1 : ℝ) ^ m * T (mixedDirVec u perp m k) := by
  have hvec : mixedDirVec (-u) (-perp) m k =
      fun j : Fin m ↦ (-1 : ℝ) • mixedDirVec u perp m k j := by
    ext j i; simp only [mixedDirVec_apply]; split_ifs <;> simp
  rw [hvec, ← SymmetricTensor.coe_toContinuousMultilinearMap T,
    ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma rayUnitNormal_add_pi_div_two (φ : ℝ) :
    rayUnitNormal (φ + Real.pi / 2) = -inwardRadialPerp φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma rayUnitTangent_add_pi_div_two (φ : ℝ) :
    rayUnitTangent (φ + Real.pi / 2) = inwardRadial φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma norm_sq_exit_ray (R θ φ s : ℝ) :
    ‖circlePoint R φ + (2 * R) • inwardRadial φ + s • scatteredDir θ φ‖ ^ 2 =
      R ^ 2 + 2 * R * s * Real.cos θ + s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePoint_zero, circlePoint_one,
    inwardRadial_zero, inwardRadial_one, scatteredDir_zero, scatteredDir_one]
  have hcos : Real.cos θ =
      Real.cos (φ + θ) * Real.cos φ + Real.sin (φ + θ) * Real.sin φ := by
    rw [← Real.cos_sub]; ring_nf
  linear_combination
    R ^ 2 * Real.cos_sq_add_sin_sq φ +
      s ^ 2 * Real.cos_sq_add_sin_sq (φ + θ) -
      2 * R * s * hcos

private lemma integral_exit_ray_eq_zero {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (φ : ℝ) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    (∫ s in Set.Ioi (0 : ℝ),
      f (circlePoint R φ + (2 * R) • inwardRadial φ + s • scatteredDir θ φ)
        (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) m k)) = 0 := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  let x : EuclideanSpace ℝ (Fin 2) :=
    circlePoint R φ + (2 * R) • inwardRadial φ + s • scatteredDir θ φ
  have hsq : R ^ 2 < ‖x‖ ^ 2 := by
    dsimp only [x]
    rw [norm_sq_exit_ray]
    have h1 : 0 < 2 * R * s * Real.cos θ := by positivity
    have h2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    linarith
  have hnorm : R < ‖x‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  change f x _ = 0
  rw [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm.le, SymmetricTensor.zero_apply]

/-- At vertex distance $d = 2R$ on the boundary of $\mathbb{D}_R$, the scattered half-line lies
strictly outside $\mathbb{D}_R$ for all $s > 0$, reducing `mixedVLineTransform` at $d = 2R$ to
the central straight-line ray transform `mixedRayTransform` at angle $\phi + \pi / 2$ and offset
$0$. -/
theorem mixedVLineTransform_two_mul_radius {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (φ : ℝ) {k : ℕ} (hk : k ≤ m)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    mixedVLineTransform R θ k f φ (2 * R) =
      (-1 : ℝ) ^ k * mixedRayTransform k f (φ + Real.pi / 2) 0 := by
  rw [mixedVLineTransform_eq_eval, mixedRayTransform_eq_eval,
    integral_exit_ray_eq_zero hR hθ₀ hθ₁ φ k hf, add_zero]
  let ψ : ℝ := φ + Real.pi / 2
  let g : ℝ → ℝ := fun t ↦
    f ((0 : ℝ) • rayUnitNormal ψ + t • rayUnitTangent ψ)
      (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k)
  have hpt : ∀ s : ℝ,
      circlePoint R φ + s • inwardRadial φ =
        (0 : ℝ) • rayUnitNormal ψ + (s - R) • rayUnitTangent ψ := fun s ↦ by
    rw [zero_smul, zero_add, rayUnitTangent_add_pi_div_two]
    ext i; fin_cases i <;> simp <;> ring
  have hdir : ∀ x : EuclideanSpace ℝ (Fin 2),
      f x (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k) =
        (-1 : ℝ) ^ k * f x (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k) := fun x ↦ by
    have h1 : mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k =
        mixedDirVec (rayUnitTangent ψ) (-rayUnitNormal ψ) m k := by
      rw [rayUnitTangent_add_pi_div_two, rayUnitNormal_add_pi_div_two, neg_neg]
    rw [h1]
    exact apply_mixedDirVec_neg_right (f x) (rayUnitTangent ψ) (rayUnitNormal ψ) hk
  have hint1 : (∫ s in (0 : ℝ)..(2 * R),
      f (circlePoint R φ + s • inwardRadial φ)
        (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k)) =
      (-1 : ℝ) ^ k * ∫ s in (0 : ℝ)..(2 * R), g (s - R) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g]
    rw [hpt s, hdir]
  rw [hint1, intervalIntegral.integral_comp_sub_right g R, zero_sub,
    show 2 * R - R = R by ring]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have hge : R ≤ |t| := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  have hnorm : R ≤ ‖(0 : ℝ) • rayUnitNormal ψ + t • rayUnitTangent ψ‖ := by
    rw [zero_smul, zero_add, norm_smul, Real.norm_eq_abs, norm_rayUnitTangent, mul_one]
    exact hge
  dsimp only [g]
  rw [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm, SymmetricTensor.zero_apply]

/-- Diameter-vertex identity for the longitudinal V-line transform:
$\mathcal{L}\mathbf{f}(\phi, 2R) = \mathcal{I}\mathbf{f}(\phi + \pi / 2, 0)$. -/
theorem longitudinalVLineTransform_two_mul_radius {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (φ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    longitudinalVLineTransform R θ f φ (2 * R) =
      longitudinalRayTransform f (φ + Real.pi / 2) 0 := by
  rw [longitudinalVLineTransform_apply, longitudinalRayTransform_apply,
    mixedVLineTransform_two_mul_radius hR hθ₀ hθ₁ φ (Nat.zero_le m) hf, pow_zero, one_mul]

/-- Diameter-vertex identity for the transverse V-line transform:
$\mathcal{T}\mathbf{f}(\phi, 2R) = (-1)^m \mathcal{J}\mathbf{f}(\phi + \pi / 2, 0)$. -/
theorem transverseVLineTransform_two_mul_radius {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (φ : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    transverseVLineTransform R θ f φ (2 * R) =
      (-1 : ℝ) ^ m * transverseRayTransform f (φ + Real.pi / 2) 0 := by
  rw [transverseVLineTransform_apply, transverseRayTransform_apply]
  exact mixedVLineTransform_two_mul_radius hR hθ₀ hθ₁ φ le_rfl hf

end DiameterVLineIdentities

section AntipodalBrokenRayRecovery

/-- Straight-line normal angle $\psi_\phi = \phi + \theta + \pi / 2$ of the scattered ray
emanating from the broken ray $BR(\phi, d)$. -/
noncomputable def scatterAngle (θ φ : ℝ) : ℝ :=
  φ + θ + Real.pi / 2

lemma scatterAngle_def (θ : ℝ) :
    scatterAngle θ = fun φ : ℝ ↦ φ + θ + Real.pi / 2 := rfl

@[simp, grind =]
theorem scatterAngle_apply (θ φ : ℝ) :
    scatterAngle θ φ = φ + θ + Real.pi / 2 := rfl

/-- Signed distance $t_d = (R - d)\sin(\pi + \theta)$ from the origin to the scattered ray of
$BR(\phi, d)$. -/
noncomputable def scatterOffset (R θ d : ℝ) : ℝ :=
  (R - d) * Real.sin (Real.pi + θ)

lemma scatterOffset_def (R θ : ℝ) :
    scatterOffset R θ = fun d : ℝ ↦ (R - d) * Real.sin (Real.pi + θ) := rfl

@[simp, grind =]
theorem scatterOffset_apply (R θ d : ℝ) :
    scatterOffset R θ d = (R - d) * Real.sin (Real.pi + θ) := rfl

theorem scatterOffset_eq_neg_mul_sin (R θ d : ℝ) :
    scatterOffset R θ d = -(R - d) * Real.sin θ := by
  rw [scatterOffset_apply, Real.sin_add, Real.sin_pi, Real.cos_pi]
  ring

/-- Antipodal radial segment reduction ($B_1$ identity): reversing the radial traversal from
$(\phi + \pi, 2R - d)$ maps the interval $[0, 2R - d]$ to $[d, 2R]$ along $(\phi, s)$ up to the
sign $(-1)^m$. -/
theorem integral_inwardRadial_add_pi {m : ℕ} (R φ d : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) :
    (∫ s in (0 : ℝ)..(2 * R - d),
      f (circlePoint R (φ + Real.pi) + s • inwardRadial (φ + Real.pi))
        (mixedDirVec (inwardRadial (φ + Real.pi)) (inwardRadialPerp (φ + Real.pi)) m k)) =
      (-1 : ℝ) ^ m * ∫ s in d..(2 * R),
        f (circlePoint R φ + s • inwardRadial φ)
          (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k) := by
  let g : ℝ → ℝ := fun u ↦
    f (circlePoint R φ + u • inwardRadial φ)
      (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k)
  have hint : (∫ s in (0 : ℝ)..(2 * R - d),
      f (circlePoint R (φ + Real.pi) + s • inwardRadial (φ + Real.pi))
        (mixedDirVec (inwardRadial (φ + Real.pi)) (inwardRadialPerp (φ + Real.pi)) m k)) =
      (-1 : ℝ) ^ m * ∫ s in (0 : ℝ)..(2 * R - d), g (2 * R - s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hpt : circlePoint R (φ + Real.pi) + s • inwardRadial (φ + Real.pi) =
        circlePoint R φ + (2 * R - s) • inwardRadial φ := by
      ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring
    rw [hpt, inwardRadial_add_pi, inwardRadialPerp_add_pi, apply_mixedDirVec_neg_both]
  rw [hint, intervalIntegral.integral_comp_sub_left g (2 * R), sub_zero,
    show 2 * R - (2 * R - d) = d by ring]

private lemma scatteredDir_eq_rayUnitTangent (θ φ : ℝ) :
    scatteredDir θ φ = rayUnitTangent (scatterAngle θ φ) := by
  ext i; fin_cases i <;>
    simp [scatterAngle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma scatteredDirPerp_eq_neg_rayUnitNormal (θ φ : ℝ) :
    scatteredDirPerp θ φ = -rayUnitNormal (scatterAngle θ φ) := by
  ext i; fin_cases i <;>
    simp [scatterAngle, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma scatteringVertex_eq_rayLinePoint (R θ φ d : ℝ) :
    circlePoint R φ + d • inwardRadial φ =
      scatterOffset R θ d • rayUnitNormal (scatterAngle θ φ) +
        ((d - R) * Real.cos θ) • rayUnitTangent (scatterAngle θ φ) := by
  rw [scatterOffset_eq_neg_mul_sin]
  ext i
  fin_cases i
  · change R * Real.cos φ + d * (-Real.cos φ) =
      (-(R - d) * Real.sin θ) * Real.cos (φ + θ + Real.pi / 2) +
        ((d - R) * Real.cos θ) * (-Real.sin (φ + θ + Real.pi / 2))
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hcos : Real.cos φ =
        Real.cos (φ + θ) * Real.cos θ + Real.sin (φ + θ) * Real.sin θ := by
      rw [← Real.cos_sub]; ring_nf
    linear_combination (R - d) * hcos
  · change R * Real.sin φ + d * (-Real.sin φ) =
      (-(R - d) * Real.sin θ) * Real.sin (φ + θ + Real.pi / 2) +
        ((d - R) * Real.cos θ) * Real.cos (φ + θ + Real.pi / 2)
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hsin : Real.sin φ =
        Real.sin (φ + θ) * Real.cos θ - Real.cos (φ + θ) * Real.sin θ := by
      rw [← Real.sin_sub]; ring_nf
    linear_combination (R - d) * hsin

private lemma scatteringVertex_antipodal (R φ d : ℝ) :
    circlePoint R (φ + Real.pi) + (2 * R - d) • inwardRadial (φ + Real.pi) =
      circlePoint R φ + d • inwardRadial φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring

private lemma setIntegral_Ioi_zero_comp_add (s₀ : ℝ) (h : ℝ → ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), h (s₀ + s)) = ∫ t in Set.Ioi s₀, h t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hind : (fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ h (s₀ + s)) s) =
      fun s : ℝ ↦ (Set.Ioi s₀).indicator h (s₀ + s) := by
    ext s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s₀ < s₀ + s by linarith)]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show ¬ (s₀ < s₀ + s) by linarith)]
  rw [hind]
  exact MeasureTheory.integral_add_left_eq_self (fun t ↦ (Set.Ioi s₀).indicator h t) s₀

private lemma setIntegral_Ioi_zero_comp_sub (s₀ : ℝ) (h : ℝ → ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), h (s₀ - s)) = ∫ t in Set.Iio s₀, h t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Iio]
  have hind : (fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun s ↦ h (s₀ - s)) s) =
      fun s : ℝ ↦ (Set.Iio s₀).indicator h (s₀ - s) := by
    ext s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s₀ - s < s₀ by linarith)]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show ¬ (s₀ - s < s₀) by linarith)]
  rw [hind]
  exact MeasureTheory.integral_sub_left_eq_self (fun t ↦ (Set.Iio s₀).indicator h t)
    MeasureTheory.volume s₀

private lemma neg_one_pow_add_sub {m k : ℕ} (hk : k ≤ m) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ k := by
  rw [← pow_add, show m + (m - k) = k + 2 * (m - k) by omega, pow_add, pow_mul]
  norm_num

/-- Antipodal scattered-ray reduction ($B_2$ identity): combining the scattered-ray integrals
from $(\phi, d)$ and $(\phi + \pi, 2R - d)$ reconstructs the full straight-line ray transform
`mixedRayTransform` along $(\psi_\phi, t_d)$ up to $(-1)^k$. -/
theorem integral_scatteredDir_add_pi {m : ℕ} {R : ℝ} (θ φ d : ℝ) {k : ℕ} (hk : k ≤ m)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    (∫ s in Set.Ioi (0 : ℝ),
      f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
        (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) m k)) +
    (-1 : ℝ) ^ m * (∫ s in Set.Ioi (0 : ℝ),
      f (circlePoint R (φ + Real.pi) + (2 * R - d) • inwardRadial (φ + Real.pi) +
          s • scatteredDir θ (φ + Real.pi))
        (mixedDirVec (scatteredDir θ (φ + Real.pi))
          (scatteredDirPerp θ (φ + Real.pi)) m k)) =
      (-1 : ℝ) ^ k * mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d) := by
  let ψ : ℝ := scatterAngle θ φ
  let p : ℝ := scatterOffset R θ d
  let s₀ : ℝ := (d - R) * Real.cos θ
  let h : ℝ → ℝ := fun t ↦
    f (p • rayUnitNormal ψ + t • rayUnitTangent ψ)
      (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k)
  have hA : (∫ s in Set.Ioi (0 : ℝ),
      f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
        (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) m k)) =
      (-1 : ℝ) ^ k * ∫ t in Set.Ioi s₀, h t := by
    have hcongr : (∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) m k)) =
        ∫ s in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * h (s₀ + s) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have hpt : circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ =
          p • rayUnitNormal ψ + (s₀ + s) • rayUnitTangent ψ := by
        rw [scatteringVertex_eq_rayLinePoint R θ φ d, scatteredDir_eq_rayUnitTangent, add_assoc,
          ← add_smul]
      rw [hpt, scatteredDir_eq_rayUnitTangent, scatteredDirPerp_eq_neg_rayUnitNormal]
      exact apply_mixedDirVec_neg_right _ (rayUnitTangent ψ) (rayUnitNormal ψ) hk
    rw [hcongr, MeasureTheory.integral_const_mul, setIntegral_Ioi_zero_comp_add]
  have hB : (∫ s in Set.Ioi (0 : ℝ),
      f (circlePoint R (φ + Real.pi) + (2 * R - d) • inwardRadial (φ + Real.pi) +
          s • scatteredDir θ (φ + Real.pi))
        (mixedDirVec (scatteredDir θ (φ + Real.pi))
          (scatteredDirPerp θ (φ + Real.pi)) m k)) =
      (-1 : ℝ) ^ (m - k) * ∫ t in Set.Iio s₀, h t := by
    have hcongr : (∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R (φ + Real.pi) + (2 * R - d) • inwardRadial (φ + Real.pi) +
            s • scatteredDir θ (φ + Real.pi))
          (mixedDirVec (scatteredDir θ (φ + Real.pi))
            (scatteredDirPerp θ (φ + Real.pi)) m k)) =
        ∫ s in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (m - k) * h (s₀ - s) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have hpt : circlePoint R (φ + Real.pi) + (2 * R - d) • inwardRadial (φ + Real.pi) +
          s • scatteredDir θ (φ + Real.pi) =
          p • rayUnitNormal ψ + (s₀ - s) • rayUnitTangent ψ := by
        rw [scatteringVertex_antipodal, scatteringVertex_eq_rayLinePoint R θ φ d,
          scatteredDir_add_pi, scatteredDir_eq_rayUnitTangent, smul_neg, add_assoc,
          ← sub_eq_add_neg, ← sub_smul]
      rw [hpt, scatteredDir_add_pi, scatteredDirPerp_add_pi, scatteredDir_eq_rayUnitTangent,
        scatteredDirPerp_eq_neg_rayUnitNormal, neg_neg]
      exact apply_mixedDirVec_neg_left _ (rayUnitTangent ψ) (rayUnitNormal ψ) hk
    rw [hcongr, MeasureTheory.integral_const_mul, setIntegral_Ioi_zero_comp_sub]
  have hh_int : MeasureTheory.Integrable h :=
    integrable_rayLine_eval hf.1.continuous hf.2.1 ψ p
      (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k)
  have hdisj : Disjoint (Set.Iio s₀) (Set.Ioi s₀) :=
    Set.disjoint_iff_forall_ne.mpr fun a ha b hb _ ↦ by
      linarith [Set.mem_Iio.mp ha, Set.mem_Ioi.mp hb]
  have hunion : (∫ t in Set.Iio s₀, h t) + (∫ t in Set.Ioi s₀, h t) =
      mixedRayTransform k f ψ p := by
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hh_int.integrableOn hh_int.integrableOn, Set.Iio_union_Ioi,
      MeasureTheory.setIntegral_compl (measurableSet_singleton s₀) hh_int,
      MeasureTheory.integral_singleton, MeasureTheory.Measure.real, Real.volume_singleton,
      ENNReal.toReal_zero, zero_smul, sub_zero, mixedRayTransform_eq_eval]
  rw [hA, hB, ← mul_assoc, neg_one_pow_add_sub hk, ← mul_add, add_comm (∫ t in Set.Ioi s₀, h t),
    hunion]

/-- Universal broken-ray to straight-line ray-transform inversion identity: for any $0 \le k \le m$,
$\mathcal{K}^{(k)}\mathbf{f}(\psi_\phi, t_d)$ is recovered explicitly from
$\mathcal{M}^{(k)}\mathbf{f}$ at $(\phi, d)$, $(\phi + \pi, 2R - d)$, and $(\phi, 2R)$. -/
theorem mixedRayTransform_scatter_eq {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (φ d : ℝ) {k : ℕ} (hk : k ≤ m)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d) =
      (-1 : ℝ) ^ k * (mixedVLineTransform R θ k f φ d +
        (-1 : ℝ) ^ m * mixedVLineTransform R θ k f (φ + Real.pi) (2 * R - d) -
        mixedVLineTransform R θ k f φ (2 * R)) := by
  let g₁ : ℝ → ℝ := fun s ↦
    f (circlePoint R φ + s • inwardRadial φ)
      (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k)
  have hg₁_cont : Continuous g₁ :=
    (continuous_eval_const _).comp
      (hf.1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hB₁ := integral_inwardRadial_add_pi R φ d k f
  have hB₂ := integral_scatteredDir_add_pi θ φ d hk hf
  have htail := integral_exit_ray_eq_zero hR hθ₀ hθ₁ φ k hf
  have hadj : (∫ s in (0 : ℝ)..d, g₁ s) + (∫ s in d..(2 * R), g₁ s) =
      ∫ s in (0 : ℝ)..(2 * R), g₁ s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg₁_cont.intervalIntegrable 0 d) (hg₁_cont.intervalIntegrable d (2 * R))
  have h2R_eq : mixedVLineTransform R θ k f φ (2 * R) = ∫ s in (0 : ℝ)..(2 * R), g₁ s := by
    rw [mixedVLineTransform_eq_eval, htail, add_zero]
  have hsq_m : ∀ x : ℝ, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * x) = x := fun x ↦ by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hcomb : mixedVLineTransform R θ k f φ d +
      (-1 : ℝ) ^ m * mixedVLineTransform R θ k f (φ + Real.pi) (2 * R - d) =
      mixedVLineTransform R θ k f φ (2 * R) +
        (-1 : ℝ) ^ k * mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d) := by
    rw [mixedVLineTransform_eq_eval R θ k f φ d,
      mixedVLineTransform_eq_eval R θ k f (φ + Real.pi) (2 * R - d), hB₁]
    change (∫ s in (0 : ℝ)..d, g₁ s) + _ +
        (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (∫ s in d..(2 * R), g₁ s) + _) = _
    rw [mul_add, hsq_m]
    linarith [hadj, hB₂, h2R_eq]
  have hsq_k : ∀ x : ℝ, (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * x) = x := fun x ↦ by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d)
      = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k *
          mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d)) := (hsq_k _).symm
    _ = (-1 : ℝ) ^ k * (mixedVLineTransform R θ k f φ d +
          (-1 : ℝ) ^ m * mixedVLineTransform R θ k f (φ + Real.pi) (2 * R - d) -
          mixedVLineTransform R θ k f φ (2 * R)) := by
          congr 1; linarith

/-- Even-rank longitudinal ray-transform recovery from longitudinal V-line data. -/
theorem longitudinalRayTransform_scatter_of_even {m : ℕ} (hm : Even m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    longitudinalRayTransform f (scatterAngle θ φ) (scatterOffset R θ d) =
      longitudinalVLineTransform R θ f φ d +
        longitudinalVLineTransform R θ f (φ + Real.pi) (2 * R - d) -
        longitudinalVLineTransform R θ f φ (2 * R) := by
  rw [longitudinalRayTransform_apply,
    mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d (Nat.zero_le m) hf,
    pow_zero, one_mul, hm.neg_one_pow, one_mul]
  rfl

/-- Even-rank transverse ray-transform recovery from transverse V-line data. -/
theorem transverseRayTransform_scatter_of_even {m : ℕ} (hm : Even m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    transverseRayTransform f (scatterAngle θ φ) (scatterOffset R θ d) =
      transverseVLineTransform R θ f φ d +
        transverseVLineTransform R θ f (φ + Real.pi) (2 * R - d) -
        transverseVLineTransform R θ f φ (2 * R) := by
  rw [transverseRayTransform_apply,
    mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d le_rfl hf,
    hm.neg_one_pow, one_mul, one_mul]
  rfl

/-- Even-rank mixed ray-transform recovery from mixed V-line data. -/
theorem mixedRayTransform_scatter_of_even {m : ℕ} (hm : Even m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ) {k : ℕ} (hk : k ≤ m)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d) =
      (-1 : ℝ) ^ k * (mixedVLineTransform R θ k f φ d +
        mixedVLineTransform R θ k f (φ + Real.pi) (2 * R - d) -
        mixedVLineTransform R θ k f φ (2 * R)) := by
  rw [mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d hk hf, hm.neg_one_pow, one_mul]

/-- Odd-rank longitudinal ray-transform recovery from longitudinal V-line data. -/
theorem longitudinalRayTransform_scatter_of_odd {m : ℕ} (hm : Odd m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    longitudinalRayTransform f (scatterAngle θ φ) (scatterOffset R θ d) =
      longitudinalVLineTransform R θ f φ d -
        longitudinalVLineTransform R θ f (φ + Real.pi) (2 * R - d) -
        longitudinalVLineTransform R θ f φ (2 * R) := by
  rw [longitudinalRayTransform_apply,
    mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d (Nat.zero_le m) hf,
    pow_zero, one_mul, hm.neg_one_pow]
  simp only [longitudinalVLineTransform_apply]
  ring

/-- Odd-rank transverse ray-transform recovery from transverse V-line data. -/
theorem transverseRayTransform_scatter_of_odd {m : ℕ} (hm : Odd m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    transverseRayTransform f (scatterAngle θ φ) (scatterOffset R θ d) =
      -transverseVLineTransform R θ f φ d +
        transverseVLineTransform R θ f (φ + Real.pi) (2 * R - d) +
        transverseVLineTransform R θ f φ (2 * R) := by
  rw [transverseRayTransform_apply,
    mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d le_rfl hf, hm.neg_one_pow]
  simp only [transverseVLineTransform_apply]
  ring

/-- Odd-rank mixed ray-transform recovery from mixed V-line data. -/
theorem mixedRayTransform_scatter_of_odd {m : ℕ} (hm : Odd m) {R θ : ℝ}
    (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (φ d : ℝ) {k : ℕ} (hk : k ≤ m)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk R f) :
    mixedRayTransform k f (scatterAngle θ φ) (scatterOffset R θ d) =
      (-1 : ℝ) ^ k * (mixedVLineTransform R θ k f φ d -
        mixedVLineTransform R θ k f (φ + Real.pi) (2 * R - d) -
        mixedVLineTransform R θ k f φ (2 * R)) := by
  rw [mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d hk hf, hm.neg_one_pow]
  ring

theorem scatterAngle_sub_eq (θ ψ : ℝ) :
    scatterAngle θ (ψ - θ - Real.pi / 2) = ψ := by
  rw [scatterAngle_apply]
  ring

theorem scatterOffset_add_div_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (R p : ℝ) :
    scatterOffset R θ (R + p / Real.sin θ) = p := by
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])).ne'
  rw [scatterOffset_eq_neg_mul_sin]
  field_simp [hsin]
  ring

theorem add_div_sin_mem_Ioo {R θ p : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hp : |p| < R * Real.sin θ) :
    R + p / Real.sin θ ∈ Set.Ioo 0 (2 * R) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  rw [abs_lt] at hp
  have h1 : -R < p / Real.sin θ := (lt_div_iff₀ hsin).mpr (by linarith)
  have h2 : p / Real.sin θ < R := (div_lt_iff₀ hsin).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Any straight line at signed distance $|p| \ge r$ from the origin lies outside $\mathbb{D}_r$,
so `mixedRayTransform` vanishes along it when $\mathbf{f}$ is supported in $\mathbb{D}_r$. -/
theorem mixedRayTransform_eq_zero_of_abs_ge {m : ℕ} {r : ℝ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m} (hf : IsSmoothCompactInDisk r f)
    (ψ : ℝ) {p : ℝ} (hp : r ≤ |p|) :
    mixedRayTransform k f ψ p = 0 := by
  rw [mixedRayTransform_eq_eval]
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
  by_cases hr : 0 ≤ r
  · have hsq : r ^ 2 ≤ ‖p • rayUnitNormal ψ + s • rayUnitTangent ψ‖ ^ 2 := by
      rw [norm_sq_rayLinePoint, ← sq_abs p]
      linarith [pow_le_pow_left₀ hr hp 2, sq_nonneg s]
    have hnorm : r ≤ ‖p • rayUnitNormal ψ + s • rayUnitTangent ψ‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    simp [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf hnorm]
  · push Not at hr
    simp [eq_zero_of_norm_ge_of_isSmoothCompactInDisk hf (hr.le.trans (norm_nonneg _))]

/-- Angle reduction modulo $2\pi$ into $[0, 2\pi)$. -/
noncomputable def wrapAngle (α : ℝ) : ℝ :=
  α - (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma wrapAngle_mem_Ico (α : ℝ) : wrapAngle α ∈ Set.Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hle : (⌊α / (2 * Real.pi)⌋ : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
  have hlt : α / (2 * Real.pi) < (⌊α / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ α := (le_div_iff₀ h2pi).mp hle
  have h2 : α < ((⌊α / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt
  change 0 ≤ α - (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ∧
    α - (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) < 2 * Real.pi
  exact ⟨by linarith, by linarith⟩

theorem mixedVLineTransform_add_nat_mul_two_pi {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ : ℝ) (n : ℕ) (d : ℝ) :
    mixedVLineTransform R θ k f (φ + (n : ℝ) * (2 * Real.pi)) d =
      mixedVLineTransform R θ k f φ d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have harg : φ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (φ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, mixedVLineTransform_add_two_pi, ih]

theorem mixedVLineTransform_add_int_mul_two_pi {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ : ℝ) (n : ℤ) (d : ℝ) :
    mixedVLineTransform R θ k f (φ + (n : ℝ) * (2 * Real.pi)) d =
      mixedVLineTransform R θ k f φ d := by
  cases n with
  | ofNat m =>
    simpa using mixedVLineTransform_add_nat_mul_two_pi R θ k f φ m d
  | negSucc m =>
    have harg : φ =
        (φ + ((Int.negSucc m : ℤ) : ℝ) * (2 * Real.pi)) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    conv_rhs => rw [harg]
    exact (mixedVLineTransform_add_nat_mul_two_pi R θ k f _ (m + 1) d).symm

lemma mixedVLineTransform_wrapAngle {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (α d : ℝ) :
    mixedVLineTransform R θ k f (wrapAngle α) d = mixedVLineTransform R θ k f α d := by
  have heq : wrapAngle α + (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = α := sub_add_cancel _ _
  conv_rhs => rw [← heq]
  exact (mixedVLineTransform_add_int_mul_two_pi R θ k f (wrapAngle α) ⌊α / (2 * Real.pi)⌋ d).symm

/-- Knowledge of $\mathcal{M}^{(k)}\mathbf{f}(\phi, d)$ on $[0, 2\pi) \times [0, 2R]$ uniquely
determines the straight-line ray transform $\mathcal{K}^{(k)}\mathbf{f}(\psi, p)$ for all
$(\psi, p) \in \mathbb{R}^2$ whenever $\mathbf{f}$ is supported in $\mathbb{D}_{R \sin \theta}$. -/
theorem mixedRayTransform_determined_by_vlineData {m : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) {k : ℕ} (hk : k ≤ m)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf₁ : IsSmoothCompactInDisk (R * Real.sin θ) f₁)
    (hf₂ : IsSmoothCompactInDisk (R * Real.sin θ) f₂)
    (heq : ∀ φ ∈ Set.Ico 0 (2 * Real.pi), ∀ d ∈ Set.Icc 0 (2 * R),
      mixedVLineTransform R θ k f₁ φ d = mixedVLineTransform R θ k f₂ φ d)
    (ψ p : ℝ) :
    mixedRayTransform k f₁ ψ p = mixedRayTransform k f₂ ψ p := by
  by_cases hp : |p| < R * Real.sin θ
  · have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hdisk1 : IsSmoothCompactInDisk R f₁ :=
      isSmoothCompactInDisk_mono (mul_le_of_le_one_right hR.le hsin_le) hf₁
    have hdisk2 : IsSmoothCompactInDisk R f₂ :=
      isSmoothCompactInDisk_mono (mul_le_of_le_one_right hR.le hsin_le) hf₂
    let φ : ℝ := ψ - θ - Real.pi / 2
    let d : ℝ := R + p / Real.sin θ
    have hd_oo : d ∈ Set.Ioo 0 (2 * R) := add_div_sin_mem_Ioo hθ₀ hθ₁ hp
    have hd_cc : d ∈ Set.Icc 0 (2 * R) := Set.Ioo_subset_Icc_self hd_oo
    have h2Rd_cc : 2 * R - d ∈ Set.Icc 0 (2 * R) := ⟨by linarith [hd_oo.2], by linarith [hd_oo.1]⟩
    have h2R_cc : 2 * R ∈ Set.Icc 0 (2 * R) := ⟨by linarith, le_rfl⟩
    have h1 := mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d hk hdisk1
    have h2 := mixedRayTransform_scatter_eq hR hθ₀ hθ₁ φ d hk hdisk2
    rw [scatterAngle_sub_eq, scatterOffset_add_div_eq hθ₀ hθ₁] at h1 h2
    have hwrap : ∀ α d', d' ∈ Set.Icc 0 (2 * R) →
        mixedVLineTransform R θ k f₁ α d' = mixedVLineTransform R θ k f₂ α d' := fun α d' hd' ↦ by
      rw [← mixedVLineTransform_wrapAngle R θ k f₁ α d',
        ← mixedVLineTransform_wrapAngle R θ k f₂ α d']
      exact heq _ (wrapAngle_mem_Ico α) d' hd'
    rw [h1, h2, hwrap φ d hd_cc, hwrap (φ + Real.pi) (2 * R - d) h2Rd_cc,
      hwrap φ (2 * R) h2R_cc]
  · push Not at hp
    rw [mixedRayTransform_eq_zero_of_abs_ge k hf₁ ψ hp,
      mixedRayTransform_eq_zero_of_abs_ge k hf₂ ψ hp]

end AntipodalBrokenRayRecovery

end Papers.arxiv_2502_05128

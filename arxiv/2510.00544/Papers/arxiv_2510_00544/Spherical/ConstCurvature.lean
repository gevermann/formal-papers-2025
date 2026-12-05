module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Spherical.Symmetry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Examples, Pole-Fixing Rigidity, and Constant-Curvature Classification in $\mathbb{S}^2$

Radial meridian and centered parallel-circle examples of $\alpha$-stationary curves in `Sphere2`,
range of $-r \cot r$ on $(0, \pi)$, pole-fixing rigidity for isometries preserving
$\alpha$-stationary curves, constant-curvature curves $C_{a, \tau}$, and classification of
$\alpha$-stationary constant-curvature curves for $\alpha \ne 0$.

## Main declarations

* `sphCurvature_geodesic_northPole`, `inner_sphNormal_sphRayTangent_geodesic_northPole`,
  `sphGeodesic_through_northPole_stationary`: meridian geodesics through `sphNorthPole` are
  $\alpha$-stationary for all $\alpha$.
* `sphCurvature_circle_northPole`, `inner_sphNormal_sphRayTangent_circle_northPole`,
  `inward_sphCurvature_circle_northPole`, `inner_neg_sphNormal_sphRayTangent_circle_northPole`,
  `sphCircle_centered_northPole_stationary_iff`: centered parallel circles and their
  $\alpha = -r \cot r$ stationarity characterization.
* `range_neg_mul_cot_Ioo`, `sph_eq_northPole_of_maps_stationary_to_stationary_at`,
  `sph_eq_northPole_of_maps_stationary_to_stationary`: range $(-1, \infty)$ of $-r \cot r$ on
  $(0, \pi)$ and pole-fixing rigidity for isometries preserving $\alpha$-stationary curves.
* `sphConstCurvSet`, `sphConstCurvSet_def`, `mem_sphConstCurvSet`, `sphConstCurvNormal`,
  `sphConstCurvNormal_def`, `norm_sphConstCurvNormal`, `inner_sphConstCurvNormal_val`,
  `inner_sphConstCurvNormal_deriv`, `abs_sphCurvature_of_mem_sphConstCurvSet`,
  `sphCurvature_eq_zero_of_mem_sphConstCurvSet_zero`,
  `abs_sphCurvature_pos_of_mem_sphConstCurvSet_ne_zero`, `sphCurvature_of_mem_sphConstCurvSet`,
  `exists_sphConstCurvSet_of_const_curvature`: constant-curvature sets $C_{a, \tau}$ and their
  unit normal and curvature characterization.
* `spherical_constCurvature_stationary_classification`,
  `exists_meridian_or_circle_of_const_curvature_stationary`: classification of $\alpha$-stationary
  constant-curvature curves for $\alpha \ne 0$.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 3.2 (Examples 1–2, range of $-r \cot r$, pole-fixing rigidity, Proposition
  `\label{p-tau-s}` on constant-curvature curves $C_{a, \tau}$, and Proposition `\label{s-ccurv}`
  classifying constant-curvature $\alpha$-stationary curves in $\mathbb{S}^2$).
-/

public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Ambient Euclidean and Calculus Helpers -/

private lemma inner_euc3 (x y : Euc3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]

private lemma norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]; ring

private lemma euc3_eq_basis_sum (a b c : ℝ) :
    (!₂[a, b, c] : Euc3) = a • !₂[1, 0, 0] + b • !₂[0, 1, 0] + c • !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp

private lemma cross_euc3 (a b : Euc3) :
    a.cross b = !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  ext i; rw [EuclideanSpace.ofLp_cross]; fin_cases i <;> simp [crossProduct]

private noncomputable def euc3CoordCLM (i : Fin 3) : Euc3 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma hasDerivAt_cross {f g : ℝ → Euc3} {f' g' : Euc3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s).cross (g s)) (f'.cross (g t) + (f t).cross g') t := by
  have h : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t :=
    fun i ↦ (euc3CoordCLM i).hasFDerivAt.comp_hasDerivAt t hf
  have k : ∀ i : Fin 3, HasDerivAt (fun s ↦ g s i) (g' i) t :=
    fun i ↦ (euc3CoordCLM i).hasFDerivAt.comp_hasDerivAt t hg
  have he3 : ∀ {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' : ℝ},
      HasDerivAt f₀ f₀' t → HasDerivAt f₁ f₁' t → HasDerivAt f₂ f₂' t →
      HasDerivAt (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : Euc3)) !₂[f₀', f₁', f₂'] t :=
    fun {f₀ f₁ f₂ f₀' f₁' f₂'} h₀ h₁ h₂ ↦ by
      rw [show (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : Euc3)) = fun s ↦ f₀ s • (!₂[1, 0, 0] : Euc3) +
          f₁ s • (!₂[0, 1, 0] : Euc3) + f₂ s • (!₂[0, 0, 1] : Euc3) from
        funext fun s ↦ euc3_eq_basis_sum _ _ _]
      exact (((h₀.smul_const (!₂[1, 0, 0] : Euc3)).fun_add
        (h₁.smul_const (!₂[0, 1, 0] : Euc3))).fun_add
        (h₂.smul_const (!₂[0, 0, 1] : Euc3))).congr_deriv (euc3_eq_basis_sum f₀' f₁' f₂').symm
  simp_rw [cross_euc3]
  exact (he3 (((h 1).mul (k 2)).sub ((h 2).mul (k 1))) (((h 2).mul (k 0)).sub ((h 0).mul (k 2)))
    (((h 0).mul (k 1)).sub ((h 1).mul (k 0)))).congr_deriv (by ext i; fin_cases i <;> simp <;> ring)

private lemma contDiffAt_two_continuousAt_deriv {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    ContinuousAt (deriv f) t :=
  ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).continuousAt

private lemma hasDerivAt_and_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨(hf.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma nontrivial_Ioo_of_lt {a b : ℝ} (hab : a < b) : (Set.Ioo a b).Nontrivial :=
  ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩, (a + 2 * b) / 3, ⟨by linarith, by linarith⟩,
    by linarith⟩

private lemma uniqueDiffOn_of_convex_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hI_ne : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hI_ne
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact uniqueDiffOn_convex hI ⟨(x + y) / 2, mem_interior.mpr ⟨Set.Ioo x y,
      Ioo_subset_Icc_self.trans (hI.ordConnected.out hx hy), isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩⟩
  · exact uniqueDiffOn_convex hI ⟨(y + x) / 2, mem_interior.mpr ⟨Set.Ioo y x,
      Ioo_subset_Icc_self.trans (hI.ordConnected.out hy hx), isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩⟩

private lemma deriv_eq_zero_of_const_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hud : UniqueDiffOn ℝ I) {c : E} (hf : ∀ t ∈ I, f t = c)
    {t : ℝ} (ht : t ∈ I) (hdiff : DifferentiableAt ℝ f t) : deriv f t = 0 := by
  have h1 : HasDerivWithinAt f 0 I t :=
    (hasDerivWithinAt_const t I c).congr (fun s hs ↦ hf s hs) (hf t ht)
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hud t ht), h1.derivWithin (hud t ht)]

private lemma isConst_of_hasDerivAt_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : Convex ℝ I) (hf : ∀ t ∈ I, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  rcases eq_or_ne s t with rfl | hne
  · rfl
  · exact (convex_uIcc s t).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦
        (hf x (hI.ordConnected.uIcc_subset hs ht hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [HasFDerivWithinAt.fderivWithin
          (hf x (hI.ordConnected.uIcc_subset hs ht hx)).hasDerivWithinAt
          ((uniqueDiffOn_uIcc hne).uniqueDiffWithinAt hx)]
        simp) left_mem_uIcc right_mem_uIcc

private lemma eq_zero_on_convex_of_eq_zero_on_interior {f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial) (hfc : ContinuousOn f I)
    (hint : ∀ t ∈ interior I, f t = 0) {t : ℝ} (ht : t ∈ I) : f t = 0 := by
  obtain ⟨s, hs, hst⟩ := hI_ne.exists_ne t
  have hsub' : Set.Icc (min s t) (max s t) ⊆ I := by
    rcases le_total s t with h | h
    · simpa [min_eq_left h, max_eq_right h, ← uIcc_of_le h] using hI.ordConnected.uIcc_subset hs ht
    · simpa [min_eq_right h, max_eq_left h, ← uIcc_of_le h] using hI.ordConnected.uIcc_subset ht hs
  have hint_sub : Set.Ioo (min s t) (max s t) ⊆ interior I := by
    rw [← interior_Icc]; exact interior_mono hsub'
  have ht_cl : t ∈ closure (Set.Ioo (min s t) (max s t)) := by
    rw [closure_Ioo (min_lt_max.mpr hst).ne]; exact ⟨min_le_right s t, le_max_right s t⟩
  have hsub_int : Set.Ioo (min s t) (max s t) ⊆ interior I ∩ I :=
    fun x hx ↦ ⟨hint_sub hx, interior_subset (hint_sub hx)⟩
  have hne : (𝓝[interior I ∩ I] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_mono hsub_int ht_cl)
  exact tendsto_nhds_unique ((hfc t ht).mono_left (nhdsWithin_mono t inter_subset_right))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hint x hx.1).symm))

private lemma euc3_orthonormal_expansion {e₀ e₁ e₂ : Euc3}
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (h₀₂ : ⟪e₀, e₂⟫ = 0) (h₁₂ : ⟪e₁, e₂⟫ = 0) (w : Euc3) :
    w = ⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  have h₁₀ : ⟪e₁, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₁
  have h₂₀ : ⟪e₂, e₀⟫ = 0 := (real_inner_comm _ _).trans h₀₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := (real_inner_comm _ _).trans h₁₂
  have horth : Orthonormal ℝ ![e₀, e₁, e₂] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  have hw : w = b.repr w 0 • e₀ + b.repr w 1 • e₁ + b.repr w 2 • e₂ := by
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_three, show b 0 = e₀ by simp [b],
      show b 1 = e₁ by simp [b], show b 2 = e₂ by simp [b]]
  have hi : ∀ i : Fin 3, ⟪w, ![e₀, e₁, e₂] i⟫ = b.repr w i := fun i ↦ by
    conv_lhs => rw [hw]
    fin_cases i <;>
      simp [inner_add_left, real_inner_smul_left, hn₀, hn₁, hn₂, h₀₁, h₀₂, h₁₂, h₁₀, h₂₀, h₂₁]
  rw [show ⟪w, e₀⟫ = b.repr w 0 from hi 0, show ⟪w, e₁⟫ = b.repr w 1 from hi 1,
    show ⟪w, e₂⟫ = b.repr w 2 from hi 2]; exact hw

private lemma coord_two_mem_Ioo_of_ne_poles {p : Sphere2}
    (hN : p ≠ sphNorthPole) (hS : p ≠ -sphNorthPole) :
    (p.val : Euc3) 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hsq : (p.val : Euc3) 0 ^ 2 + (p.val : Euc3) 1 ^ 2 + (p.val : Euc3) 2 ^ 2 = 1 := by
    rw [← norm_sq_euc3, p.norm_val, one_pow]
  have h0 : 0 ≤ (p.val : Euc3) 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (p.val : Euc3) 1 ^ 2 := sq_nonneg _
  have hle : |(p.val : Euc3) 2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith
  rcases abs_le.mp hle with ⟨hlb, hub⟩
  refine ⟨lt_of_le_of_ne hlb fun h ↦ hS ?_, lt_of_le_of_ne hub fun h ↦ hN ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [SpaceForm.SphereSpace.coe_val_neg, coe_sphNorthPole] <;> nlinarith)

private lemma arccos_mem_Ioo_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos z ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr hz.2, Real.arccos_lt_pi.mpr hz.1⟩

private lemma inner_deriv_val_eq_zero {γ : ℝ → Sphere2} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    ⟪deriv (fun s ↦ (γ s).val.1) t, (γ t).val.1⟫ = 0 := by
  have h1 : (fun s ↦ ⟪(γ s).val.1, (γ s).val.1⟫) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
    rw [real_inner_self_eq_norm_sq, (γ s).norm_val, one_pow]
  have hi := (hdiff.hasDerivAt.inner ℝ hdiff.hasDerivAt).deriv
  have hcomm : ⟪(γ t).val.1, deriv (fun s ↦ (γ s).val.1) t⟫ =
      ⟪deriv (fun s ↦ (γ s).val.1) t, (γ t).val.1⟫ := real_inner_comm _ _
  rw [h1, deriv_const, hcomm] at hi; linarith

private lemma inner_secondDeriv_val_eq {γ : ℝ → Sphere2} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) :
    ⟪deriv (deriv (fun s ↦ (γ s).val.1)) t, (γ t).val.1⟫ = -sphSpeed γ t ^ 2 := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv hγ
  have h0 : ∀ s : ℝ, ⟪deriv (fun τ ↦ (γ τ).val.1) s, (γ s).val.1⟫ = 0 := fun s ↦ by
    by_cases hs : DifferentiableAt ℝ (fun τ ↦ (γ τ).val.1) s
    · exact inner_deriv_val_eq_zero hs
    · rw [deriv_zero_of_not_differentiableAt hs, inner_zero_left]
  have hi := (hd1.inner ℝ hd0).deriv
  simp only [funext h0, deriv_const] at hi
  rw [real_inner_self_eq_norm_sq, ← sphSpeed_def] at hi; linarith

/-! ### 1. Meridian and Parallel Circle Examples and Pole-Fixing Rigidity -/

/-- Geodesic curvature vanishes identically along any meridian $\gamma(t) = \Psi(t, v_0)$. -/
theorem sphCurvature_geodesic_northPole (v₀ t : ℝ) :
    sphCurvature (fun s ↦ sphPsi s v₀) t = 0 := by
  rw [sphCurvature_sphPsi_contDiff (u := fun s ↦ s) (v := fun _ ↦ v₀) (fun _ ↦ rfl)
    contDiffAt_id contDiffAt_const]; simp

/-- Along any meridian $\gamma(t) = \Psi(t, v_0)$,
$\langle \mathbf{n}(t), \xi(\gamma(t)) \rangle = 0$. -/
theorem inner_sphNormal_sphRayTangent_geodesic_northPole (v₀ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    ⟪sphNormal (fun s ↦ sphPsi s v₀) t, sphRayTangent (sphPsi t v₀)⟫ = 0 := by
  rw [inner_sphNormal_sphRayTangent_sphPsi (u := fun s ↦ s) (v := fun _ ↦ v₀) (fun _ ↦ rfl) ht
    differentiableAt_id (differentiableAt_const v₀)]; simp

/-- Every meridian ray $\gamma(t) = \Psi(t, v_0)$ on $(0, \pi)$ is $\alpha$-stationary for all
$\alpha \in \mathbb{R}$. -/
theorem sphGeodesic_through_northPole_stationary (v₀ α : ℝ) :
    IsSphericalStationary α (fun t ↦ sphPsi t v₀) (Set.Ioo 0 Real.pi) := by
  rw [isSphericalStationary_iff_curvature α _ (convex_Ioo 0 Real.pi)
    (nontrivial_Ioo_of_lt Real.pi_pos)]
  refine ⟨fun t ht ↦ sphPsi_ne_poles_of_mem_Ioo ht v₀,
    fun t _ ↦ contDiffAt_sphPsi contDiffAt_id contDiffAt_const, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sphSpeed_sphPsi (u := fun s ↦ s) (v := fun _ ↦ v₀) (fun _ ↦ rfl) differentiableAt_id
      (differentiableAt_const v₀)]; simp
  · rw [sphCurvature_geodesic_northPole, inner_sphNormal_sphRayTangent_geodesic_northPole v₀ ht,
      mul_zero, zero_div]

private lemma sphSpeed_circle_northPole {r : ℝ} (hsin : 0 ≤ Real.sin r) (t : ℝ) :
    sphSpeed (fun s ↦ sphPsi r s) t = Real.sin r := by
  rw [sphSpeed_sphPsi (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl) (differentiableAt_const r)
    differentiableAt_id]
  simp [Real.sqrt_sq hsin]

/-- Geodesic curvature along the parallel circle $\gamma(t) = \Psi(r, t)$ of radius
$r \in (0, \pi)$ equals $-\cot r$. -/
theorem sphCurvature_circle_northPole {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    sphCurvature (fun s ↦ sphPsi r s) t = -Real.cot r := by
  have hsin := Real.sin_pos_of_mem_Ioo hr
  rw [sphCurvature_sphPsi_contDiff (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl)
    contDiffAt_const contDiffAt_id, sphSpeed_circle_northPole hsin.le t, Real.cot_eq_cos_div_sin]
  simp only [deriv_const', deriv_id'', mul_zero, one_pow, one_mul, zero_sub]
  have hnum : -(Real.cos r * (2 * 0 ^ 2 + Real.sin r ^ 2) + Real.sin r * -(0 * 1)) =
      -(Real.cos r * Real.sin r ^ 2) := by ring
  rw [hnum]; field_simp [hsin.ne']

/-- Along the parallel circle $\gamma(t) = \Psi(r, t)$, the outward normal satisfies
$\langle \mathbf{n}(t), \xi(\gamma(t)) \rangle = 1$. -/
theorem inner_sphNormal_sphRayTangent_circle_northPole {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi)
    (t : ℝ) :
    ⟪sphNormal (fun s ↦ sphPsi r s) t, sphRayTangent (sphPsi r t)⟫ = 1 := by
  have hsin := Real.sin_pos_of_mem_Ioo hr
  rw [inner_sphNormal_sphRayTangent_sphPsi (u := fun _ ↦ r) (v := fun s ↦ s) (fun _ ↦ rfl) hr
    (differentiableAt_const r) differentiableAt_id, sphSpeed_circle_northPole hsin.le t]
  simp [hsin.ne']

/-- With respect to the inward normal $-\mathbf{n}(t)$, the parallel circle $\Psi(r, t)$ has
geodesic curvature $+\cot r$. -/
theorem inward_sphCurvature_circle_northPole {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    ⟪deriv (deriv (fun s ↦ (sphPsi r s).val.1)) t, -sphNormal (fun s ↦ sphPsi r s) t⟫ /
      sphSpeed (fun s ↦ sphPsi r s) t ^ 2 = Real.cot r := by
  have h := sphCurvature_circle_northPole hr t
  rw [sphCurvature_def] at h; rw [inner_neg_right, neg_div, h, neg_neg]

/-- With respect to the inward normal $-\mathbf{n}(t)$, the parallel circle $\Psi(r, t)$ satisfies
$\langle -\mathbf{n}(t), \xi(\gamma(t)) \rangle = -1$. -/
theorem inner_neg_sphNormal_sphRayTangent_circle_northPole {r : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) (t : ℝ) :
    ⟪-sphNormal (fun s ↦ sphPsi r s) t, sphRayTangent (sphPsi r t)⟫ = -1 := by
  rw [inner_neg_left, inner_sphNormal_sphRayTangent_circle_northPole hr t]

/-- A parallel circle $\gamma(t) = \Psi(r, t)$ ($r \in (0, \pi)$) centered at `sphNorthPole` is
$\alpha$-stationary on $\mathbb{R}$ if and only if $\alpha = -r \cot r$. -/
theorem sphCircle_centered_northPole_stationary_iff (α : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 Real.pi) :
    IsSphericalStationary α (fun t ↦ sphPsi r t) Set.univ ↔ α = -r * Real.cot r := by
  have hsin := Real.sin_pos_of_mem_Ioo hr
  rw [isSphericalStationary_iff_curvature α _ convex_univ
    ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ ?_, fun hα ↦ ⟨fun t _ ↦ sphPsi_ne_poles_of_mem_Ioo hr t,
    fun t _ ↦ contDiffAt_sphPsi contDiffAt_const contDiffAt_id,
    fun t _ ↦ by rw [sphSpeed_circle_northPole hsin.le t]; exact hsin, fun t _ ↦ ?_⟩⟩
  · have h0 := h 0 (mem_univ 0)
    rw [sphCurvature_circle_northPole hr 0, inner_sphNormal_sphRayTangent_circle_northPole hr 0,
      dist_sphPsi_northPole hr.1.le hr.2.le 0] at h0
    field_simp [hr.1.ne'] at h0 ⊢; linarith
  · rw [sphCurvature_circle_northPole hr t, inner_sphNormal_sphRayTangent_circle_northPole hr t,
      dist_sphPsi_northPole hr.1.le hr.2.le t, hα]
    field_simp [hr.1.ne']

/-- The range of $-r \cot r$ on $(0, \pi)$ equals $(-1, \infty)$. -/
theorem range_neg_mul_cot_Ioo :
    {α : ℝ | ∃ r ∈ Set.Ioo 0 Real.pi, α = -r * Real.cot r} = Set.Ioi (-1 : ℝ) := by
  let f : ℝ → ℝ := fun r ↦ -r * Real.cot r
  have hf_eq : ∀ r : ℝ, f r = -r * Real.cos r / Real.sin r :=
    fun r ↦ by simp [f, Real.cot_eq_cos_div_sin]; ring
  have hf_gt : ∀ r ∈ Set.Ioo 0 Real.pi, -1 < f r := fun r hr ↦ by
    have hsin := Real.sin_pos_of_mem_Ioo hr
    have hrcos : r * Real.cos r < Real.sin r := by
      rcases lt_trichotomy r (Real.pi / 2) with hlt | rfl | hgt
      · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1], hlt⟩
        have htan := Real.lt_tan hr.1 hlt
        rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
      · simp
      · have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hr.2]); nlinarith [hr.1]
    rw [hf_eq, lt_div_iff₀ hsin]; linarith
  ext α; refine ⟨fun ⟨r, hr, hα⟩ ↦ hα ▸ hf_gt r hr, fun hα ↦ ?_⟩
  rw [mem_Ioi] at hα
  set r₁ : ℝ := min (1 / 2) (Real.sqrt ((α + 1) / 2))
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hr₁_le : r₁ ≤ 1 / 2 := min_le_left _ _
  have hr₁_mem : r₁ ∈ Set.Ioo 0 Real.pi :=
    ⟨hr₁_pos, hr₁_le.trans_lt (by linarith [Real.two_le_pi])⟩
  have hf_r₁ : f r₁ < α := by
    have hsin₁ := Real.sin_pos_of_mem_Ioo hr₁_mem
    have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    have hsin_lb : r₁ / 2 ≤ Real.sin r₁ := calc r₁ / 2 = (1 / 2) * r₁ := by ring
      _ ≤ (2 / Real.pi) * r₁ := mul_le_mul_of_nonneg_right h2pi hr₁_pos.le
      _ ≤ Real.sin r₁ := Real.mul_le_sin hr₁_pos.le (hr₁_le.trans (by linarith [Real.two_le_pi]))
    have hcos_gt := Real.one_sub_sq_div_two_lt_cos hr₁_pos.ne'
    have hterm1 : -r₁ / Real.sin r₁ ≤ -1 := by
      rw [div_le_iff₀ hsin₁]; linarith [Real.sin_le hr₁_pos.le]
    have hterm2 : (r₁ ^ 3 / 2) / Real.sin r₁ ≤ r₁ ^ 2 :=
      (div_le_div₀ (by positivity) le_rfl (half_pos hr₁_pos) hsin_lb).trans_eq
        (by field_simp [hr₁_pos.ne'])
    have hsq : r₁ ^ 2 ≤ (α + 1) / 2 :=
      ((sq_le_sq₀ hr₁_pos.le (Real.sqrt_nonneg _)).mpr (min_le_right _ _)).trans_eq
        (Real.sq_sqrt (by linarith))
    rw [hf_eq]
    calc -r₁ * Real.cos r₁ / Real.sin r₁
        < (-r₁ + r₁ ^ 3 / 2) / Real.sin r₁ := div_lt_div_of_pos_right (by nlinarith) hsin₁
      _ = -r₁ / Real.sin r₁ + (r₁ ^ 3 / 2) / Real.sin r₁ := by ring
      _ ≤ -1 + r₁ ^ 2 := add_le_add hterm1 hterm2
      _ < α := by linarith
  set δ : ℝ := min (Real.pi / 3) (1 / (2 * (α + 2)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (one_div_pos.mpr (by linarith))
  set r₂ : ℝ := Real.pi - δ
  have hr₂_mem : r₂ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, min_le_left (Real.pi / 3) (1 / (2 * (α + 2)))], by linarith⟩
  have hf_r₂ : α < f r₂ := by
    have hsin₂ := Real.sin_pos_of_mem_Ioo hr₂_mem
    have hsin_ub : Real.sin r₂ ≤ δ := by
      rw [show r₂ = Real.pi - δ from rfl, Real.sin_pi_sub]; exact Real.sin_le hδ_pos.le
    have hcos_ub : Real.cos r₂ ≤ -(1 / 2) := by
      rw [show r₂ = Real.pi - δ from rfl, Real.cos_pi_sub, ← Real.cos_pi_div_three]
      exact neg_le_neg (Real.strictAntiOn_cos.antitoneOn
        ⟨hδ_pos.le, (min_le_left _ _).trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (min_le_left _ _))
    have hnum_gt : (2 : ℝ) / 3 ≤ -r₂ * Real.cos r₂ := by
      nlinarith [show (4 : ℝ) / 3 ≤ r₂ by
        linarith [Real.two_le_pi, min_le_left (Real.pi / 3) (1 / (2 * (α + 2)))]]
    have hinv_gt : 2 * (α + 2) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (Real.pi / 3) (1 / (2 * (α + 2))))
        (by linarith : 0 ≤ 2 * (α + 2))
      rwa [mul_one_div_cancel (by linarith : 2 * (α + 2) ≠ 0)] at h1
    rw [hf_eq]
    calc α < 2 / 3 * (2 * (α + 2)) := by linarith
      _ ≤ 2 / 3 * (1 / δ) := mul_le_mul_of_nonneg_left hinv_gt (by norm_num)
      _ ≤ 2 / 3 * (1 / Real.sin r₂) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsin₂ hsin_ub) (by norm_num)
      _ = (2 / 3) / Real.sin r₂ := by ring
      _ ≤ -r₂ * Real.cos r₂ / Real.sin r₂ := div_le_div_of_nonneg_right hnum_gt hsin₂.le
  have hf_cont : ContinuousOn f (Set.uIcc r₁ r₂) := fun r hr ↦ by
    rw [show f = fun s ↦ -s * Real.cos s / Real.sin s from funext hf_eq]
    exact ((continuousOn_id.neg.mul Real.continuous_cos.continuousOn).div
      Real.continuous_sin.continuousOn fun s hs ↦ (Real.sin_pos_of_mem_Ioo
        ((convex_Ioo 0 Real.pi).ordConnected.uIcc_subset hr₁_mem hr₂_mem hs)).ne') r hr
  obtain ⟨r, hr_uIcc, hr_eq⟩ := intermediate_value_uIcc hf_cont
    (Set.mem_uIcc.mpr (Or.inl ⟨hf_r₁.le, hf_r₂.le⟩))
  exact ⟨r, (convex_Ioo 0 Real.pi).ordConnected.uIcc_subset hr₁_mem hr₂_mem hr_uIcc, hr_eq.symm⟩

/-- Pole-fixing rigidity at a single parameter $\alpha \in (-1, \infty) \setminus \{0\}$: any
isometry of $\mathbb{S}^2$ mapping $\alpha$-stationary curves (whose images avoid $\{N, -N\}$) to
$\alpha$-stationary curves fixes `sphNorthPole`. -/
theorem sph_eq_northPole_of_maps_stationary_to_stationary_at {α : ℝ} (hα0 : α ≠ 0) (hα1 : -1 < α)
    (T : Sphere2 ≃ᵢ Sphere2)
    (hT : ∀ (γ : ℝ → Sphere2) (I : Set ℝ), Convex ℝ I → I.Nontrivial →
      (∀ t ∈ I, T (γ t) ≠ sphNorthPole ∧ T (γ t) ≠ -sphNorthPole) →
      IsSphericalStationary α γ I → IsSphericalStationary α (T ∘ γ) I) :
    T sphNorthPole = sphNorthPole := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_sphereIsometry T
  obtain ⟨ε, hε, hcross⟩ := cross_map_of_linearIsometryEquiv e
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let b₀ : Euc3 := !₂[1, 0, 0]; let b₁ : Euc3 := !₂[0, 1, 0]; let b₂ : Euc3 := !₂[0, 0, 1]
  have hmer : ∀ v : ℝ, ⟪e (Real.sin v • b₀ - Real.cos v • b₁), (sphNorthPole.val : Euc3)⟫ = 0 :=
    fun v ↦ by
      let γ : ℝ → Sphere2 := fun t ↦ sphPsi t v
      set p₁ : ℝ := dist (T.symm sphNorthPole) sphNorthPole
      set p₂ : ℝ := dist (T.symm (-sphNorthPole)) sphNorthPole
      have hex : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ Real.pi ∧
          p₁ ∉ Set.Ioo a b ∧ p₂ ∉ Set.Ioo a b := by
        by_cases h1 : p₁ ∉ Set.Ioo 0 (Real.pi / 3) ∧ p₂ ∉ Set.Ioo 0 (Real.pi / 3)
        · exact ⟨0, Real.pi / 3, le_rfl, by positivity, by linarith [Real.pi_pos], h1.1, h1.2⟩
        · by_cases h2 : p₁ ∉ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3) ∧
              p₂ ∉ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3)
          · exact ⟨Real.pi / 3, 2 * Real.pi / 3, by positivity, by linarith [Real.pi_pos],
              by linarith [Real.pi_pos], h2.1, h2.2⟩
          · by_cases h3 : p₁ ∉ Set.Ioo (2 * Real.pi / 3) Real.pi ∧
                p₂ ∉ Set.Ioo (2 * Real.pi / 3) Real.pi
            · exact ⟨2 * Real.pi / 3, Real.pi, by positivity, by linarith [Real.pi_pos],
                le_rfl, h3.1, h3.2⟩
            · rw [not_and_or, not_not, not_not] at h1 h2 h3
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
                linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      obtain ⟨a, b, ha0, hab, hbpi, hp1, hp2⟩ := hex
      have hsub : Set.Ioo a b ⊆ Set.Ioo 0 Real.pi :=
        fun t ht ↦ ⟨ha0.trans_lt ht.1, ht.2.trans_le hbpi⟩
      have hγ_stat : IsSphericalStationary α γ (Set.Ioo a b) := by
        have hbase := (isSphericalStationary_def α γ (Set.Ioo 0 Real.pi)).mp
          (sphGeodesic_through_northPole_stationary v α)
        exact (isSphericalStationary_def α γ (Set.Ioo a b)).mpr
          ⟨fun t ht ↦ hbase.1 t (hsub ht), fun t ht ↦ hbase.2.1 t (hsub ht),
            fun t ht ↦ hbase.2.2.1 t (hsub ht),
            fun c d hcd hcd_sub ↦ hbase.2.2.2 c d hcd (hcd_sub.trans hsub)⟩
      have hT_poles : ∀ t ∈ Set.Ioo a b,
          T (γ t) ≠ sphNorthPole ∧ T (γ t) ≠ -sphNorthPole := fun t ht ↦ by
        have ht0 := hsub ht
        refine ⟨fun h ↦ hp1 ?_, fun h ↦ hp2 ?_⟩
        · have heq : sphPsi t v = T.symm sphNorthPole := T.eq_symm_apply.mpr h
          dsimp only [p₁]
          rwa [← heq, dist_sphPsi_northPole ht0.1.le ht0.2.le]
        · have heq : sphPsi t v = T.symm (-sphNorthPole) := T.eq_symm_apply.mpr h
          dsimp only [p₂]
          rwa [← heq, dist_sphPsi_northPole ht0.1.le ht0.2.le]
      have hstat := (isSphericalStationary_iff_curvature α (T ∘ γ) (convex_Ioo a b)
        (nontrivial_Ioo_of_lt hab)).mp
        (hT γ (Set.Ioo a b) (convex_Ioo a b) (nontrivial_Ioo_of_lt hab) hT_poles hγ_stat)
      set tm : ℝ := (a + b) / 2
      have htm : tm ∈ Set.Ioo a b := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
      obtain ⟨_, hn_eq, hcurv_eq⟩ :=
        sphNormal_and_curvature_comp_linearIsometry T e he ε hcross γ tm
      have heq := hstat.2.2.2 tm htm
      rw [hcurv_eq, sphCurvature_geodesic_northPole, mul_zero] at heq
      have hpoles := hstat.1 tm htm
      have hxi_zero : ⟪sphNormal (T ∘ γ) tm, sphRayTangent ((T ∘ γ) tm)⟫ = 0 := by
        by_contra hne
        exact (div_ne_zero (mul_ne_zero hα0 hne) (dist_pos.mpr hpoles.1).ne') heq.symm
      have hsin_pos : 0 < Real.sin (dist ((T ∘ γ) tm) sphNorthPole) := by
        rw [dist_sphNorthPole]
        exact Real.sin_pos_of_mem_Ioo (arccos_mem_Ioo_of_mem_Ioo
          (coord_two_mem_Ioo_of_ne_poles hpoles.1 hpoles.2))
      rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        inner_sphNormal_val, mul_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hxi_zero
      have hnN := hxi_zero.resolve_left (inv_ne_zero hsin_pos.ne')
      have hspd1 : sphSpeed γ tm = 1 := by
        rw [sphSpeed_sphPsi (u := fun s ↦ s) (v := fun _ ↦ v) (fun _ ↦ rfl) differentiableAt_id
          (differentiableAt_const v)]; simp
      have hn_vec : sphNormal γ tm = Real.sin v • b₀ - Real.cos v • b₁ := by
        rw [sphNormal_sphPsi (u := fun s ↦ s) (v := fun _ ↦ v) (fun _ ↦ rfl) differentiableAt_id
          (differentiableAt_const v), hspd1]
        ext j; fin_cases j <;> simp [b₀, b₁]
      rw [hn_eq, hn_vec, real_inner_smul_left] at hnN
      exact (mul_eq_zero.mp hnN).resolve_left hε_ne
  have hn0 : ‖e b₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e.norm_map, norm_sq_euc3]; simp [b₀]
  have hn1 : ‖e b₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e.norm_map, norm_sq_euc3]; simp [b₁]
  have hn2 : ‖e b₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, e.norm_map, norm_sq_euc3]; simp [b₂]
  have h01 : ⟪e b₀, e b₁⟫ = 0 := by rw [e.inner_map_map]; simp [b₀, b₁, inner_euc3]
  have h02 : ⟪e b₀, e b₂⟫ = 0 := by rw [e.inner_map_map]; simp [b₀, b₂, inner_euc3]
  have h12 : ⟪e b₁, e b₂⟫ = 0 := by rw [e.inner_map_map]; simp [b₁, b₂, inner_euc3]
  have hb0N : ⟪e b₀, (sphNorthPole.val : Euc3)⟫ = 0 := by simpa [b₀, b₁] using hmer (Real.pi / 2)
  have hb1N : ⟪e b₁, (sphNorthPole.val : Euc3)⟫ = 0 :=
    neg_eq_zero.mp (by simpa [b₀, b₁] using hmer 0)
  have hN_exp := euc3_orthonormal_expansion hn0 hn1 hn2 h01 h02 h12 (sphNorthPole.val : Euc3)
  rw [(real_inner_comm _ _).trans hb0N, (real_inner_comm _ _).trans hb1N,
    zero_smul, zero_smul, zero_add, zero_add] at hN_exp
  set c : ℝ := ⟪(sphNorthPole.val : Euc3), e b₂⟫
  have hc_sq : c ^ 2 = 1 := by
    have h1 : ‖(sphNorthPole.val : Euc3)‖ ^ 2 = 1 := by rw [sphNorthPole.norm_val, one_pow]
    have h2 : ‖c • e b₂‖ ^ 2 = c ^ 2 := by rw [norm_smul, hn2, mul_one, Real.norm_eq_abs, sq_abs]
    rw [← hN_exp, h1] at h2; exact h2.symm
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcn1
  · rw [hc1, one_smul] at hN_exp
    have heb2 : e b₂ = (sphNorthPole.val : Euc3) := hN_exp.symm
    ext i; change ((T sphNorthPole).val : Euc3) i = (sphNorthPole.val : Euc3) i
    rw [he]; conv_lhs => rw [coe_sphNorthPole]
    rw [show (!₂[(0 : ℝ), 0, 1] : Euc3) = b₂ from rfl, heb2]
  · exfalso
    rw [hcn1, neg_one_smul] at hN_exp
    have heN_neg : e (sphNorthPole.val : Euc3) = -(sphNorthPole.val : Euc3) := by
      have h1 : -e b₂ = (sphNorthPole.val : Euc3) := hN_exp.symm
      rw [show (sphNorthPole.val : Euc3) = b₂ from coe_sphNorthPole] at h1 ⊢
      exact neg_eq_iff_eq_neg.mp h1
    have hmem_Ioi : α ∈ Set.Ioi (-1 : ℝ) := hα1
    rw [← range_neg_mul_cot_Ioo] at hmem_Ioi
    obtain ⟨r, hr, hα_eq⟩ := hmem_Ioi
    let γ : ℝ → Sphere2 := fun t ↦ sphPsi r t
    have hdist : ∀ t : ℝ, dist ((T ∘ γ) t) sphNorthPole = Real.pi - r := fun t ↦ by
      rw [dist_sphNorthPole, Function.comp_apply, ← inner_sphNorthPole, he,
        show (sphNorthPole.val : Euc3) = -(-(sphNorthPole.val : Euc3)) from (neg_neg _).symm,
        ← heN_neg, inner_neg_right, e.inner_map_map, inner_sphNorthPole, coe_sphPsi,
        sphPsiVec_apply_two, ← Real.cos_pi_sub]
      exact Real.arccos_cos (by linarith [hr.2]) (by linarith [hr.1])
    have hT_poles : ∀ t ∈ Set.univ, T (γ t) ≠ sphNorthPole ∧ T (γ t) ≠ -sphNorthPole :=
      fun t _ ↦ ⟨fun h ↦ by
        have hd := hdist t
        rw [Function.comp_apply, h, dist_self] at hd
        linarith [hr.2], fun h ↦ by
        have hd := hdist t
        rw [Function.comp_apply, h, dist_sphNorthPole, coe_neg_sphNorthPole] at hd
        simp at hd; linarith [hr.1]⟩
    have hstat := (isSphericalStationary_iff_curvature α (T ∘ γ) convex_univ
      ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩).mp
      (hT γ Set.univ convex_univ ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩ hT_poles
        ((sphCircle_centered_northPole_stationary_iff α hr).mpr hα_eq))
    have h0 := hstat.2.2.2 0 (mem_univ 0)
    have hdist0 : dist ((T ∘ γ) 0) sphNorthPole = Real.pi - r := hdist 0
    obtain ⟨_, hn0', hc0'⟩ := sphNormal_and_curvature_comp_linearIsometry T e he ε hcross γ 0
    have hcurv0 : sphCurvature (T ∘ γ) 0 = ε * (-Real.cot r) := by
      rw [hc0', sphCurvature_circle_northPole hr 0]
    have hxi0 : ⟪sphNormal (T ∘ γ) 0, sphRayTangent ((T ∘ γ) 0)⟫ = -ε := by
      have hnN : ⟪sphNormal γ 0, (sphNorthPole.val : Euc3)⟫ = -Real.sin r := by
        have h1 := inner_sphNormal_sphRayTangent_circle_northPole hr 0
        change ⟪sphNormal γ 0, sphRayTangent (γ 0)⟫ = 1 at h1
        rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          inner_sphNormal_val, mul_zero, zero_sub, mul_neg,
          dist_sphPsi_northPole hr.1.le hr.2.le 0] at h1
        field_simp [(Real.sin_pos_of_mem_Ioo hr).ne'] at h1; linarith
      rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        inner_sphNormal_val, mul_zero, zero_sub, hdist0, Real.sin_pi_sub, hn0',
        show (sphNorthPole.val : Euc3) = -(-(sphNorthPole.val : Euc3)) from (neg_neg _).symm,
        ← heN_neg, inner_neg_right, real_inner_smul_left, e.inner_map_map, hnN]
      field_simp [(Real.sin_pos_of_mem_Ioo hr).ne']
    rw [hcurv0, hxi0, hdist0, hα_eq] at h0
    have hcot0 : Real.cot r = 0 := by
      have hmul := congrArg (· * (Real.pi - r)) h0
      rw [div_mul_cancel₀ _ (by linarith [hr.2] : Real.pi - r ≠ 0)] at hmul
      have hpi_cot : ε * (Real.pi * Real.cot r) = 0 := by linear_combination -hmul
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hpi_cot).resolve_left hε_ne)).resolve_left
        Real.pi_ne_zero
    rw [hcot0, mul_zero] at hα_eq; exact hα0 hα_eq

/-- Any isometry of $\mathbb{S}^2$ mapping every $\alpha$-stationary curve ($\alpha \ne 0$, whose
image avoids $\{N, -N\}$) to an $\alpha$-stationary curve must fix `sphNorthPole`. -/
theorem sph_eq_northPole_of_maps_stationary_to_stationary (T : Sphere2 ≃ᵢ Sphere2)
    (hT : ∀ (α : ℝ), α ≠ 0 → ∀ (γ : ℝ → Sphere2) (I : Set ℝ), Convex ℝ I → I.Nontrivial →
      (∀ t ∈ I, T (γ t) ≠ sphNorthPole ∧ T (γ t) ≠ -sphNorthPole) →
      IsSphericalStationary α γ I → IsSphericalStationary α (T ∘ γ) I) :
    T sphNorthPole = sphNorthPole :=
  sph_eq_northPole_of_maps_stationary_to_stationary_at (α := 1) one_ne_zero (by norm_num)
    T (hT 1 one_ne_zero)

/-! ### 2. Constant-Curvature Curves $C_{a, \tau}$ and Classification -/

/-- Planar slice $C_{a, \tau} = \{p \in \mathbb{S}^2 \mid \langle p, a \rangle = \tau\}$. -/
@[expose] def sphConstCurvSet (a : Euc3) (τ : ℝ) : Set Sphere2 :=
  {p | ⟪(p.val : Euc3), a⟫ = τ}

/-- Definitional unfolding of `sphConstCurvSet`. -/
theorem sphConstCurvSet_def (a : Euc3) (τ : ℝ) :
    sphConstCurvSet a τ = {p | ⟪(p.val : Euc3), a⟫ = τ} := rfl

/-- Membership characterization for `sphConstCurvSet`. -/
@[simp, grind =]
theorem mem_sphConstCurvSet {a : Euc3} {τ : ℝ} {p : Sphere2} :
    p ∈ sphConstCurvSet a τ ↔ ⟪(p.val : Euc3), a⟫ = τ := Iff.rfl

/-- Unit normal vector field along $C_{a, \tau}$:
$\tilde{\mathbf{n}}(p) = \frac{1}{\sqrt{1 - \tau^2}}(a - \tau p)$. -/
@[expose] noncomputable def sphConstCurvNormal (a : Euc3) (τ : ℝ) (p : Sphere2) : Euc3 :=
  (1 / Real.sqrt (1 - τ ^ 2)) • (a - τ • (p.val : Euc3))

/-- Definitional unfolding of `sphConstCurvNormal`. -/
theorem sphConstCurvNormal_def (a : Euc3) (τ : ℝ) (p : Sphere2) :
    sphConstCurvNormal a τ p = (1 / Real.sqrt (1 - τ ^ 2)) • (a - τ • (p.val : Euc3)) := rfl

/-- For $\|a\| = 1$ and $|\tau| < 1$, `sphConstCurvNormal a τ p` is a unit vector at every
$p \in C_{a, \tau}$. -/
theorem norm_sphConstCurvNormal {a : Euc3} {τ : ℝ} (ha : ‖a‖ = 1) (hτ : |τ| < 1)
    {p : Sphere2} (hp : p ∈ sphConstCurvSet a τ) :
    ‖sphConstCurvNormal a τ p‖ = 1 := by
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have hap : ⟪a, (p.val : Euc3)⟫ = τ := (real_inner_comm _ _).trans (mem_sphConstCurvSet.mp hp)
  have hpa : ⟪(p.val : Euc3), a⟫ = τ := mem_sphConstCurvSet.mp hp
  have hsq : ‖a - τ • (p.val : Euc3)‖ ^ 2 = 1 - τ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, p.norm_val, hap, hpa]; ring
  have hnorm : ‖a - τ • (p.val : Euc3)‖ = Real.sqrt (1 - τ ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hsq, Real.sq_sqrt h1τ.le])
  rw [sphConstCurvNormal_def, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), hnorm,
    one_div_mul_cancel (Real.sqrt_pos.mpr h1τ).ne']

/-- At every $p \in C_{a, \tau}$, `sphConstCurvNormal a τ p` is orthogonal to
$p \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem inner_sphConstCurvNormal_val {a : Euc3} {τ : ℝ}
    {p : Sphere2} (hp : p ∈ sphConstCurvSet a τ) :
    ⟪sphConstCurvNormal a τ p, (p.val : Euc3)⟫ = 0 := by
  have hap : ⟪a, (p.val : Euc3)⟫ = τ := (real_inner_comm _ _).trans (mem_sphConstCurvSet.mp hp)
  rw [sphConstCurvNormal_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, p.norm_val, hap]; ring

/-- Along any differentiable curve in $C_{a, \tau}$ on a nondegenerate convex interval $I$,
`sphConstCurvNormal a τ (γ t)` is orthogonal to the velocity $\gamma'(t)$. -/
theorem inner_sphConstCurvNormal_deriv {a : Euc3} {τ : ℝ} {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ) {t : ℝ} (ht : t ∈ I)
    (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    ⟪sphConstCurvNormal a τ (γ t), deriv (fun s ↦ (γ s).val.1) t⟫ = 0 := by
  have hda := deriv_eq_zero_of_const_on (uniqueDiffOn_of_convex_nontrivial hI hI_ne)
    (fun s hs ↦ mem_sphConstCurvSet.mp (hmem s hs)) ht
    (hdiff.hasDerivAt.inner ℝ (hasDerivAt_const t a)).differentiableAt
  have hda_eq : deriv (fun s ↦ ⟪(γ s).val.1, a⟫) t = ⟪deriv (fun s ↦ (γ s).val.1) t, a⟫ := by
    simpa using (hdiff.hasDerivAt.inner ℝ (hasDerivAt_const t a)).deriv
  rw [sphConstCurvNormal_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    (real_inner_comm _ _).trans (hda_eq.symm.trans hda),
    (real_inner_comm _ _).trans (inner_deriv_val_eq_zero hdiff)]; ring

private lemma sphConstCurv_frame_identities {a : Euc3} {τ : ℝ} (ha : ‖a‖ = 1)
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) {t : ℝ} (ht : t ∈ I) :
    a = τ • (γ t).val.1 + ⟪a, sphNormal γ t⟫ • sphNormal γ t ∧
      ⟪a, sphNormal γ t⟫ ^ 2 = 1 - τ ^ 2 ∧
      sphCurvature γ t * ⟪a, sphNormal γ t⟫ = τ := by
  have hud := uniqueDiffOn_of_convex_nontrivial hI hI_ne
  obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv (hγ t ht)
  let p : ℝ → Euc3 := fun s ↦ (γ s).val.1
  set spd := sphSpeed γ t; have hspd_pos : 0 < spd := hreg t ht
  set T : Euc3 := spd⁻¹ • deriv p t; set n : Euc3 := sphNormal γ t
  have hp_norm : ‖p t‖ = 1 := (γ t).norm_val
  have hT_norm : ‖T‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspd_pos.le), ← sphSpeed_def,
      inv_mul_cancel₀ hspd_pos.ne']
  have hn_norm : ‖n‖ = 1 := norm_sphNormal hspd_pos.ne' hd0.differentiableAt
  have hpT_orth : ⟪p t, T⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm,
      inner_deriv_val_eq_zero hd0.differentiableAt, mul_zero]
  have hpn_orth : ⟪p t, n⟫ = 0 := by rw [real_inner_comm, inner_sphNormal_val]
  have hTn_orth : ⟪T, n⟫ = 0 := by
    have hcomm : ⟪deriv p t, sphNormal γ t⟫ = ⟪sphNormal γ t, deriv p t⟫ := real_inner_comm _ _
    dsimp only [T, n]; rw [real_inner_smul_left, hcomm, inner_sphNormal_deriv, mul_zero]
  have ha_d1 : ∀ s ∈ I, ⟪deriv p s, a⟫ = 0 := fun s hs ↦ by
    have hd := ((hγ s hs).differentiableAt (by norm_num)).hasDerivAt
    have h0 := deriv_eq_zero_of_const_on hud (fun τ hτ ↦ mem_sphConstCurvSet.mp (hmem τ hτ)) hs
      (hd.inner ℝ (hasDerivAt_const s a)).differentiableAt
    simpa using (hd.inner ℝ (hasDerivAt_const s a)).deriv.symm.trans h0
  have ha_exp : a = τ • p t + ⟪a, n⟫ • n := by
    have hexp := euc3_orthonormal_expansion hp_norm hT_norm hn_norm hpT_orth hpn_orth hTn_orth a
    have h1 : ⟪a, p t⟫ = τ := by rw [real_inner_comm]; exact mem_sphConstCurvSet.mp (hmem t ht)
    have h2 : ⟪a, T⟫ = 0 := by
      have hcomm : ⟪a, deriv p t⟫ = ⟪deriv p t, a⟫ := real_inner_comm _ _
      rw [real_inner_smul_right, hcomm, ha_d1 t ht, mul_zero]
    rw [h1, h2, zero_smul, add_zero] at hexp; exact hexp
  have hn_sq : ⟪a, n⟫ ^ 2 = 1 - τ ^ 2 := by
    have h1 : ‖a‖ ^ 2 = 1 := by rw [ha, one_pow]
    have hnp_orth : ⟪n, p t⟫ = 0 := (real_inner_comm _ _).trans hpn_orth
    have h2 : ‖τ • p t + ⟪a, n⟫ • n‖ ^ 2 = τ ^ 2 + ⟪a, n⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq (p t), real_inner_self_eq_norm_sq n, hp_norm, hn_norm,
        hpn_orth, hnp_orth]; ring
    rw [← ha_exp, h1] at h2; linarith
  have hd2_p : ⟪deriv (deriv p) t, p t⟫ = -spd ^ 2 := inner_secondDeriv_val_eq (hγ t ht)
  have hd2_a : ⟪deriv (deriv p) t, a⟫ = 0 := by
    have h0 := deriv_eq_zero_of_const_on hud ha_d1 ht
      (hd1.inner ℝ (hasDerivAt_const t a)).differentiableAt
    simpa using (hd1.inner ℝ (hasDerivAt_const t a)).deriv.symm.trans h0
  have hd2_n : ⟪deriv (deriv p) t, n⟫ = sphCurvature γ t * spd ^ 2 := by
    rw [sphCurvature_def, div_mul_cancel₀ _ (pow_ne_zero 2 hspd_pos.ne')]
  have hcurv_rel : sphCurvature γ t * ⟪a, n⟫ = τ := by
    have h0 := hd2_a; conv_lhs at h0 => rw [ha_exp]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hd2_p, hd2_n] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 :
      (sphCurvature γ t * ⟪a, n⟫ - τ) * spd ^ 2 = 0)).resolve_right (pow_ne_zero 2 hspd_pos.ne'))
  exact ⟨ha_exp, hn_sq, hcurv_rel⟩

/-- Any regular $C^2$ curve in $C_{a, \tau}$ ($\|a\| = 1$, $|\tau| < 1$) on a nondegenerate convex
interval has constant $|\kappa| = |\tau| / \sqrt{1 - \tau^2}$. -/
theorem abs_sphCurvature_of_mem_sphConstCurvSet {a : Euc3} {τ : ℝ} (ha : ‖a‖ = 1) (hτ : |τ| < 1)
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) {t : ℝ} (ht : t ∈ I) :
    |sphCurvature γ t| = |τ| / Real.sqrt (1 - τ ^ 2) := by
  obtain ⟨-, hn_sq, hcurv⟩ := sphConstCurv_frame_identities ha hI hI_ne hmem hγ hreg ht
  have habs_n : |⟪a, sphNormal γ t⟫| = Real.sqrt (1 - τ ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hn_sq]
  have h1 := congrArg abs hcurv; rw [abs_mul, habs_n] at h1
  exact (eq_div_iff (Real.sqrt_pos.mpr (by nlinarith [sq_abs τ, abs_nonneg τ])).ne').mpr h1

/-- Any regular $C^2$ curve in the great circle $C_{a, 0}$ ($\|a\| = 1$) has vanishing geodesic
curvature. -/
theorem sphCurvature_eq_zero_of_mem_sphConstCurvSet_zero {a : Euc3} (ha : ‖a‖ = 1)
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a 0)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) {t : ℝ} (ht : t ∈ I) :
    sphCurvature γ t = 0 := by
  simpa using abs_sphCurvature_of_mem_sphConstCurvSet ha (by norm_num) hI hI_ne hmem hγ hreg ht

/-- Any regular $C^2$ curve in the circle $C_{a, \tau}$ with $\|a\| = 1$ and $0 < |\tau| < 1$ has
strictly positive $|\kappa| = |\tau| / \sqrt{1 - \tau^2} > 0$. -/
theorem abs_sphCurvature_pos_of_mem_sphConstCurvSet_ne_zero {a : Euc3} {τ : ℝ}
    (ha : ‖a‖ = 1) (hτ0 : τ ≠ 0) (hτ1 : |τ| < 1)
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) {t : ℝ} (ht : t ∈ I) :
    0 < |sphCurvature γ t| := by
  rw [abs_sphCurvature_of_mem_sphConstCurvSet ha hτ1 hI hI_ne hmem hγ hreg ht]
  exact div_pos (abs_pos.mpr hτ0) (Real.sqrt_pos.mpr (by nlinarith [sq_abs τ, abs_nonneg τ]))

/-- Signed curvature and normal orientation along a regular $C^2$ curve in $C_{a, \tau}$
($\|a\| = 1$, $|\tau| < 1$): $\mathbf{n}(t) = \pm \tilde{\mathbf{n}}(\gamma(t))$,
$|\kappa(t)| = |\tau| / \sqrt{1 - \tau^2}$, and when $\mathbf{n}(t) = \tilde{\mathbf{n}}(\gamma(t))$
we have $\kappa(t) = \tau / \sqrt{1 - \tau^2}$. -/
theorem sphCurvature_of_mem_sphConstCurvSet {a : Euc3} {τ : ℝ} (ha : ‖a‖ = 1) (hτ : |τ| < 1)
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t) {t : ℝ} (ht : t ∈ I) :
    (sphNormal γ t = sphConstCurvNormal a τ (γ t) ∨
      sphNormal γ t = -sphConstCurvNormal a τ (γ t)) ∧
      |sphCurvature γ t| = |τ| / Real.sqrt (1 - τ ^ 2) ∧
      (sphNormal γ t = sphConstCurvNormal a τ (γ t) →
        sphCurvature γ t = τ / Real.sqrt (1 - τ ^ 2)) := by
  obtain ⟨ha_exp, hn_sq, hcurv⟩ := sphConstCurv_frame_identities ha hI hI_ne hmem hγ hreg ht
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  set S : ℝ := Real.sqrt (1 - τ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr h1τ
  have hS_sq : S ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt h1τ.le
  have hsub_eq : a - τ • (γ t).val.1 = ⟪a, sphNormal γ t⟫ • sphNormal γ t := by
    conv_lhs => rw [ha_exp]
    exact add_sub_cancel_left _ _
  have hns : sphConstCurvNormal a τ (γ t) = (⟪a, sphNormal γ t⟫ / S) • sphNormal γ t := by
    rw [sphConstCurvNormal_def, hsub_eq, smul_smul, one_div_mul_eq_div]
  have hpm : ⟪a, sphNormal γ t⟫ = S ∨ ⟪a, sphNormal γ t⟫ = -S :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hn_sq.trans hS_sq.symm)
  refine ⟨?_, abs_sphCurvature_of_mem_sphConstCurvSet ha hτ hI hI_ne hmem hγ hreg ht,
    fun hn_eq ↦ ?_⟩
  · rcases hpm with hpos | hneg
    · left; rw [hns, hpos, div_self hS_pos.ne', one_smul]
    · right; rw [hns, hneg, neg_div, div_self hS_pos.ne', neg_one_smul, neg_neg]
  · rcases hpm with hpos | hneg
    · rw [hpos] at hcurv; exact eq_div_of_mul_eq hS_pos.ne' hcurv
    · exfalso
      have hopp : sphConstCurvNormal a τ (γ t) = -sphNormal γ t := by
        rw [hns, hneg, neg_div, div_self hS_pos.ne', neg_one_smul]
      have hinner_eq := congrArg (fun v ↦ ⟪a, v⟫) (hn_eq.trans hopp)
      rw [inner_neg_right, hneg] at hinner_eq
      linarith

/-- Any regular $C^2$ curve on a convex interval $I$ with constant geodesic curvature $\kappa$
lies in $C_{a, \tau}$ for some $\|a\| = 1$ and $|\tau| < 1$ with
$\tau / \sqrt{1 - \tau^2} = \kappa$, and its normal agrees with `sphConstCurvNormal a τ`. -/
theorem exists_sphConstCurvSet_of_const_curvature
    {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ I, 0 < sphSpeed γ t)
    {κ : ℝ} (hκ : ∀ t ∈ I, sphCurvature γ t = κ) :
    ∃ a : Euc3, ∃ τ : ℝ,
      ‖a‖ = 1 ∧ |τ| < 1 ∧ τ / Real.sqrt (1 - τ ^ 2) = κ ∧
      (τ = 0 ∨ (0 < |τ| ∧ |τ| < 1)) ∧
      (∀ t ∈ I, γ t ∈ sphConstCurvSet a τ) ∧
      (∀ t ∈ I, sphNormal γ t = sphConstCurvNormal a τ (γ t)) := by
  set D : ℝ := Real.sqrt (κ ^ 2 + 1)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD_sq : D ^ 2 = κ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set τ : ℝ := κ / D
  have hτ_lt : |τ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, div_pow, hD_sq, div_lt_one (by positivity)]; linarith
  have hsqrt_1τ : Real.sqrt (1 - τ ^ 2) = 1 / D := by
    rw [show 1 - τ ^ 2 = 1 / (κ ^ 2 + 1) by rw [div_pow, hD_sq]; field_simp; ring,
      one_div, Real.sqrt_inv, ← hD_sq, Real.sqrt_sq hD_pos.le, one_div]
  have hτ_div : τ / Real.sqrt (1 - τ ^ 2) = κ := by
    rw [hsqrt_1τ, one_div, div_inv_eq_mul]; exact div_mul_cancel₀ κ hD_pos.ne'
  have hτ_split : τ = 0 ∨ (0 < |τ| ∧ |τ| < 1) := by
    rcases eq_or_ne τ 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨abs_pos.mpr h0, hτ_lt⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · refine ⟨!₂[0, 0, 1], τ, ?_, hτ_lt, hτ_div, hτ_split, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp
  let p : ℝ → Euc3 := fun s ↦ (γ s).val.1
  let a : Euc3 := (1 / D) • (κ • p t₀ + sphNormal γ t₀)
  have ha_norm : ‖a‖ = 1 := by
    have hn0 : ‖sphNormal γ t₀‖ = 1 :=
      norm_sphNormal (hreg t₀ ht₀).ne' ((hγ t₀ ht₀).differentiableAt (by norm_num))
    have hpn0 : ⟪p t₀, sphNormal γ t₀⟫ = 0 := (real_inner_comm _ _).trans (inner_sphNormal_val γ t₀)
    have hnp0 : ⟪sphNormal γ t₀, p t₀⟫ = 0 := inner_sphNormal_val γ t₀
    have hsq : ‖κ • p t₀ + sphNormal γ t₀‖ ^ 2 = D ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq (p t₀), real_inner_self_eq_norm_sq (sphNormal γ t₀),
        show ‖p t₀‖ = 1 from (γ t₀).norm_val, hn0, hpn0, hnp0, hD_sq]; ring
    have hn := (sq_eq_sq₀ (norm_nonneg _) hD_pos.le).mp (by rw [hsq, hD_sq])
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hD_pos.le), hn,
      one_div_mul_cancel hD_pos.ne']
  have hinner_id : ∀ t, ⟪p t, (1 / D) • (κ • p t + sphNormal γ t)⟫ = τ := fun t ↦ by
    have hpnt : ⟪p t, sphNormal γ t⟫ = 0 := (real_inner_comm _ _).trans (inner_sphNormal_val γ t)
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖p t‖ = 1 from (γ t).norm_val, hpnt]
    dsimp [τ]; ring
  have hnormal_id : ∀ t,
      sphConstCurvNormal ((1 / D) • (κ • p t + sphNormal γ t)) τ (γ t) = sphNormal γ t :=
    fun t ↦ by
      rw [sphConstCurvNormal_def, hsqrt_1τ, one_div_one_div, smul_sub, smul_smul, smul_smul,
        mul_one_div_cancel hD_pos.ne', one_smul,
        show D * τ = κ from by dsimp [τ]; exact mul_div_cancel₀ κ hD_pos.ne',
        add_sub_cancel_left]
  refine ⟨a, τ, ha_norm, hτ_lt, hτ_div, hτ_split, ?_⟩
  rcases Set.subsingleton_or_nontrivial I with hsub | hI_ne
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hsub ht ht₀, mem_sphConstCurvSet]; exact hinner_id t₀
    · rw [hsub ht ht₀]; exact (hnormal_id t₀).symm
  · have hud := uniqueDiffOn_of_convex_nontrivial hI hI_ne
    let w : ℝ → Euc3 := fun s ↦ κ • p s + sphNormal γ s
    have hw_deriv : ∀ t ∈ I, HasDerivAt w 0 t := fun t ht ↦ by
      obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv (hγ t ht)
      set spd : ℝ := sphSpeed γ t
      have hspd_pos : 0 < spd := hreg t ht
      set T : Euc3 := spd⁻¹ • deriv p t
      set n : Euc3 := sphNormal γ t
      have hp_norm : ‖p t‖ = 1 := (γ t).norm_val
      have hT_norm : ‖T‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspd_pos.le), ← sphSpeed_def,
          inv_mul_cancel₀ hspd_pos.ne']
      have hn_norm : ‖n‖ = 1 := norm_sphNormal hspd_pos.ne' hd0.differentiableAt
      have hdp0 : ⟪deriv p t, p t⟫ = 0 := inner_deriv_val_eq_zero hd0.differentiableAt
      have hpT : ⟪p t, T⟫ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, hdp0, mul_zero]
      have hpn : ⟪p t, n⟫ = 0 := by rw [real_inner_comm, inner_sphNormal_val]
      have hTn : ⟪T, n⟫ = 0 := by
        have hcomm : ⟪deriv p t, n⟫ = ⟪n, deriv p t⟫ := real_inner_comm _ _
        dsimp only [T, n]; rw [real_inner_smul_left, hcomm, inner_sphNormal_deriv, mul_zero]
      have hspd_eq : sphSpeed γ = fun s ↦ Real.sqrt ⟪deriv p s, deriv p s⟫ :=
        funext fun s ↦ by rw [sphSpeed_def, norm_eq_sqrt_real_inner]
      have hspd_diff : DifferentiableAt ℝ (sphSpeed γ) t := by
        rw [hspd_eq]
        have hg := hd1.inner ℝ hd1
        have hgt : ⟪deriv p t, deriv p t⟫ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq, ← sphSpeed_def]
          exact pow_ne_zero 2 hspd_pos.ne'
        exact (hg.sqrt hgt).differentiableAt
      have hn_diff : DifferentiableAt ℝ (sphNormal γ) t := by
        rw [show sphNormal γ = fun s ↦ (sphSpeed γ s)⁻¹ • ((deriv p s).cross (p s)) from
          funext fun s ↦ sphNormal_def γ s]
        exact ((hspd_diff.inv hspd_pos.ne').hasDerivAt.smul
          (hasDerivAt_cross hd1 hd0)).differentiableAt
      have hn' := hn_diff.hasDerivAt
      have h_np : ⟪deriv (sphNormal γ) t, p t⟫ = 0 := by
        have h0 : (fun s ↦ ⟪sphNormal γ s, p s⟫) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ inner_sphNormal_val γ s
        have hd := (hn'.inner ℝ hd0).deriv
        rw [h0, deriv_const, inner_sphNormal_deriv, zero_add] at hd
        exact hd.symm
      have h_nn : ⟪deriv (sphNormal γ) t, n⟫ = 0 := by
        have h0 := deriv_eq_zero_of_const_on hud (fun s hs ↦ by
          rw [real_inner_self_eq_norm_sq,
            norm_sphNormal (hreg s hs).ne' ((hγ s hs).differentiableAt (by norm_num)),
            one_pow]) ht (hn'.inner ℝ hn').differentiableAt
        have hi := (hn'.inner ℝ hn').deriv
        change deriv (fun s ↦ ⟪sphNormal γ s, sphNormal γ s⟫) t =
          ⟪sphNormal γ t, deriv (sphNormal γ) t⟫ + ⟪deriv (sphNormal γ) t, sphNormal γ t⟫ at hi
        have hcomm : ⟪sphNormal γ t, deriv (sphNormal γ) t⟫ =
            ⟪deriv (sphNormal γ) t, sphNormal γ t⟫ := real_inner_comm _ _
        rw [h0, hcomm] at hi
        dsimp only [n]
        linarith
      have h_nT : ⟪deriv (sphNormal γ) t, T⟫ = -κ * spd := by
        have h0 : (fun s ↦ ⟪sphNormal γ s, deriv p s⟫) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ inner_sphNormal_deriv γ s
        have hd := (hn'.inner ℝ hd1).deriv
        rw [h0, deriv_const] at hd
        have hk : ⟪sphNormal γ t, deriv (deriv p) t⟫ = κ * spd ^ 2 := by
          rw [real_inner_comm, ← hκ t ht, sphCurvature_def,
            div_mul_cancel₀ _ (pow_ne_zero 2 hspd_pos.ne')]
        have hn_dp : ⟪deriv (sphNormal γ) t, deriv p t⟫ = -κ * spd ^ 2 := by linarith
        dsimp only [T]
        rw [real_inner_smul_right, hn_dp]
        field_simp [hspd_pos.ne']
      have hn'_eq : deriv (sphNormal γ) t = -κ • deriv p t := by
        have hexp := euc3_orthonormal_expansion hp_norm hT_norm hn_norm hpT hpn hTn
          (deriv (sphNormal γ) t)
        rw [h_np, h_nT, h_nn, zero_smul, zero_smul, zero_add, add_zero] at hexp
        rw [hexp]; dsimp [T]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hspd_pos.ne', mul_one]
      exact ((hd0.const_smul κ).add hn').congr_deriv
        (by rw [hn'_eq, ← add_smul, add_neg_cancel, zero_smul])
    have ha_eq : ∀ t ∈ I, a = (1 / D) • w t := fun t ht ↦ by
      dsimp [a]; rw [isConst_of_hasDerivAt_eq_zero hI hw_deriv ht ht₀]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [mem_sphConstCurvSet, ha_eq t ht]; exact hinner_id t
    · rw [ha_eq t ht]; exact (hnormal_id t).symm

/-- Classification of constant-curvature $\alpha$-stationary curves ($\alpha \ne 0$) in
$\mathbb{S}^2$: any regular $C^2$ curve in $C_{a, \tau}$ ($\|a\| = 1$, $|\tau| < 1$) on a
nondegenerate convex interval $I$ avoiding $\{N, -N\}$ that is $\alpha$-stationary on $I$ is
either a meridian through $N$ ($\tau = 0$) or a circle centered at $N$ ($\tau \ne 0$) with
$\alpha = -r \cot r$. -/
theorem spherical_constCurvature_stationary_classification
    {α : ℝ} (hα : α ≠ 0) {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    {a : Euc3} {τ : ℝ} (ha : ‖a‖ = 1) (hτ : |τ| < 1)
    (hmem : ∀ t ∈ I, γ t ∈ sphConstCurvSet a τ)
    (hstat : IsSphericalStationary α γ I) :
    (τ = 0 ∧ sphNorthPole ∈ sphConstCurvSet a 0 ∧
      ∃ v₀ : ℝ, ∀ t ∈ I, ∃ u ∈ Set.Ioo 0 Real.pi, γ t = sphPsi u v₀) ∨
    (τ ≠ 0 ∧ ∃ r ∈ Set.Ioo 0 Real.pi,
      (∀ t ∈ I, dist (γ t) sphNorthPole = r) ∧ α = -r * Real.cot r) := by
  obtain ⟨hpoles, hγ_cd, hreg, hcurv⟩ :=
    (isSphericalStationary_iff_curvature α γ hI hI_ne).mp hstat
  obtain ⟨t₀, ht₀⟩ := hI_ne.nonempty
  obtain ⟨u, v, hu, hv, hu_mem, hlift⟩ := exists_sphPsi_lift hI ht₀ hpoles hγ_cd
  have hxi_zero_of_curv0 : ∀ t ∈ I, sphCurvature γ t = 0 →
      ⟪sphNormal γ t, sphRayTangent (γ t)⟫ = 0 := fun t ht hk0 ↦ by
    have heq := hcurv t ht; rw [hk0] at heq; by_contra hne
    exact (div_ne_zero (mul_ne_zero hα hne) (dist_pos.mpr (hpoles t ht).1).ne') heq.symm
  rcases eq_or_ne τ 0 with rfl | hτ0
  · refine Or.inl ⟨rfl, ?_, v t₀, fun t ht ↦ ⟨u t, hu_mem t ht, ?_⟩⟩
    · obtain ⟨ha_exp, _, _⟩ := sphConstCurv_frame_identities ha hI hI_ne hmem hγ_cd hreg ht₀
      rw [zero_smul, zero_add] at ha_exp
      have hxi0 := hxi_zero_of_curv0 t₀ ht₀
        (sphCurvature_eq_zero_of_mem_sphConstCurvSet_zero ha hI hI_ne hmem hγ_cd hreg ht₀)
      have hsin_pos : 0 < Real.sin (dist (γ t₀) sphNorthPole) := by
        rw [dist_sphNorthPole]
        exact Real.sin_pos_of_mem_Ioo (arccos_mem_Ioo_of_mem_Ioo
          (coord_two_mem_Ioo_of_ne_poles (hpoles t₀ ht₀).1 (hpoles t₀ ht₀).2))
      rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        inner_sphNormal_val, mul_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at hxi0
      have hnN := hxi0.resolve_left (inv_ne_zero hsin_pos.ne')
      have hcomm : ⟪(sphNorthPole.val : Euc3), sphNormal γ t₀⟫ =
          ⟪sphNormal γ t₀, (sphNorthPole.val : Euc3)⟫ := real_inner_comm _ _
      rw [mem_sphConstCurvSet, ha_exp, real_inner_smul_right, hcomm, hnN, mul_zero]
    · have hdv_int : ∀ s ∈ interior I, deriv v s = 0 := fun s hs ↦ by
        have hsI : s ∈ I := interior_subset hs
        have hxi0 := hxi_zero_of_curv0 s hsI
          (sphCurvature_eq_zero_of_mem_sphConstCurvSet_zero ha hI hI_ne hmem hγ_cd hreg hsI)
        rw [inner_sphNormal_sphRayTangent_sphPsi_of_eventuallyEq
          (eventually_of_mem (mem_interior_iff_mem_nhds.mp hs) hlift) (hu_mem s hsI)
          ((hu s hsI).differentiableAt (by norm_num))
          ((hv s hsI).differentiableAt (by norm_num))] at hxi0
        exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hxi0).resolve_right
          (hreg s hsI).ne')).resolve_right (Real.sin_pos_of_mem_Ioo (hu_mem s hsI)).ne'
      have hdv_all : ∀ s ∈ I, deriv v s = 0 := fun s hs ↦
        eq_zero_on_convex_of_eq_zero_on_interior hI hI_ne
          (fun σ hσ ↦ (contDiffAt_two_continuousAt_deriv (hv σ hσ)).continuousWithinAt) hdv_int hs
      have hv_eq := isConst_of_hasDerivAt_eq_zero hI
        (fun s hs ↦ hdv_all s hs ▸ ((hv s hs).differentiableAt (by norm_num)).hasDerivAt) ht ht₀
      rw [← hv_eq]; exact hlift t ht
  · refine Or.inr ⟨hτ0, ?_⟩
    let Φ : ℝ → ℝ := fun w ↦ τ * w * Real.sin w - α * τ * Real.cos w + α * a 2
    let Φ₁ : ℝ → ℝ := fun w ↦ τ * ((1 + α) * Real.sin w + w * Real.cos w)
    let Φ₂ : ℝ → ℝ := fun w ↦ τ * ((2 + α) * Real.cos w - w * Real.sin w)
    have hΦ_d1 : ∀ w : ℝ, HasDerivAt Φ (Φ₁ w) w := fun w ↦
      ((((hasDerivAt_id w).const_mul τ).fun_mul (Real.hasDerivAt_sin w)).fun_sub
        ((Real.hasDerivAt_cos w).const_mul (α * τ))).add_const (α * a 2) |>.congr_deriv
        (by dsimp [Φ₁]; ring)
    have hΦ_d2 : ∀ w : ℝ, HasDerivAt Φ₁ (Φ₂ w) w := fun w ↦
      (((Real.hasDerivAt_sin w).const_mul (1 + α)).fun_add
        ((hasDerivAt_id w).fun_mul (Real.hasDerivAt_cos w))).const_mul τ |>.congr_deriv
        (by dsimp [Φ₂]; ring)
    have hΦ_eq : ∀ t ∈ I, Φ (u t) = 0 := fun t ht ↦ by
      obtain ⟨ha_exp, _, hcurv_rel⟩ :=
        sphConstCurv_frame_identities ha hI hI_ne hmem hγ_cd hreg ht
      have han_ne : ⟪a, sphNormal γ t⟫ ≠ 0 := fun h0 ↦ hτ0 (by simpa [h0] using hcurv_rel.symm)
      have ha2 : a 2 = τ * Real.cos (u t) +
          ⟪a, sphNormal γ t⟫ * ⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫ := by
        have h1 : a 2 = ⟪a, (sphNorthPole.val : Euc3)⟫ := by rw [coe_sphNorthPole, inner_euc3]; simp
        rw [h1]; conv_lhs => rw [ha_exp]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hlift t ht,
          inner_sphNorthPole, coe_sphPsi, sphPsiVec_apply_two]
      have hdist : dist (γ t) sphNorthPole = u t := by
        rw [hlift t ht, dist_sphPsi_northPole (hu_mem t ht).1.le (hu_mem t ht).2.le]
      have hxi : ⟪sphNormal γ t, sphRayTangent (γ t)⟫ =
          -⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫ / Real.sin (u t) := by
        rw [sphRayTangent_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          inner_sphNormal_val, mul_zero, zero_sub, hdist]; ring
      have hstat_t := hcurv t ht
      rw [hxi, hdist, eq_div_of_mul_eq han_ne hcurv_rel] at hstat_t
      have hsin_ne := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
      have hu_ne := (hu_mem t ht).1.ne'
      have hmul : τ * u t * Real.sin (u t) =
          -α * (⟪a, sphNormal γ t⟫ * ⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫) := by
        calc τ * u t * Real.sin (u t)
            = (τ / ⟪a, sphNormal γ t⟫) * (⟪a, sphNormal γ t⟫ * u t * Real.sin (u t)) := by
              field_simp [han_ne]
          _ = (α * (-⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫ / Real.sin (u t)) / u t) *
                (⟪a, sphNormal γ t⟫ * u t * Real.sin (u t)) := by rw [hstat_t]
          _ = -α * (⟪a, sphNormal γ t⟫ * ⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫) := by
              field_simp [hsin_ne, hu_ne]
      have hsub : ⟪a, sphNormal γ t⟫ * ⟪sphNormal γ t, (sphNorthPole.val : Euc3)⟫ =
          a 2 - τ * Real.cos (u t) := by linarith
      rw [hsub] at hmul; dsimp only [Φ]; linarith
    have hdu_zero : ∀ t ∈ I, deriv u t = 0 := by
      by_contra hne; push Not at hne; obtain ⟨t₁, ht₁, ht₁_ne⟩ := hne
      have hnot_int : ¬ ∀ t ∈ interior I, deriv u t = 0 := fun hint ↦
        ht₁_ne (eq_zero_on_convex_of_eq_zero_on_interior hI hI_ne
          (fun s hs ↦ (contDiffAt_two_continuousAt_deriv (hu s hs)).continuousWithinAt) hint ht₁)
      push Not at hnot_int; obtain ⟨t₂, ht₂_int, ht₂_ne⟩ := hnot_int
      have ht₂_I : t₂ ∈ I := interior_subset ht₂_int
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (Filter.Eventually.and (mem_interior_iff_mem_nhds.mp ht₂_int) (Filter.Eventually.and
          ((contDiffAt_two_continuousAt_deriv (hu t₂ ht₂_I)).eventually_ne ht₂_ne)
          ((hu t₂ ht₂_I).eventually (by simp))))
      have hΦ1_ball : ∀ s ∈ Metric.ball t₂ δ, Φ₁ (u s) = 0 := fun s hs ↦ by
        have hd : deriv (fun σ ↦ Φ (u σ)) s = Φ₁ (u s) * deriv u s :=
          ((hΦ_d1 (u s)).comp s ((hball hs).2.2.differentiableAt (by norm_num)).hasDerivAt).deriv
        have hev : (fun σ ↦ Φ (u σ)) =ᶠ[𝓝 s] 0 :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun σ hσ ↦ hΦ_eq σ (hball hσ).1
        rw [hev.deriv_eq] at hd; simp at hd; exact hd.resolve_right (hball hs).2.1
      have hcos_ball : ∀ s ∈ Metric.ball t₂ δ, 2 * τ * Real.cos (u s) + α * a 2 = 0 := fun s hs ↦ by
        have hd : deriv (fun σ ↦ Φ₁ (u σ)) s = Φ₂ (u s) * deriv u s :=
          ((hΦ_d2 (u s)).comp s ((hball hs).2.2.differentiableAt (by norm_num)).hasDerivAt).deriv
        have hev : (fun σ ↦ Φ₁ (u σ)) =ᶠ[𝓝 s] 0 :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hΦ1_ball
        rw [hev.deriv_eq] at hd; simp at hd
        have h2 : Φ₂ (u s) = 0 := hd.resolve_right (hball hs).2.1
        have h0 : Φ (u s) = 0 := hΦ_eq s (hball hs).1
        dsimp only [Φ, Φ₂] at h0 h2; linarith
      have hd_cos := (((Real.hasDerivAt_cos (u t₂)).comp t₂
        ((hu t₂ ht₂_I).differentiableAt (by norm_num)).hasDerivAt).const_mul (2 * τ)).add_const
        (α * a 2)
      have hev_cos : (fun s ↦ 2 * τ * (Real.cos ∘ u) s + α * a 2) =ᶠ[𝓝 t₂] 0 :=
        eventually_of_mem (Metric.ball_mem_nhds t₂ hδ) fun s hs ↦ by simpa using hcos_ball s hs
      have hsin0 : 2 * τ * (-Real.sin (u t₂) * deriv u t₂) = 0 := by
        rw [← hd_cos.deriv, hev_cos.deriv_eq]; simp
      rcases mul_eq_zero.mp hsin0 with h1 | hneg
      · rcases mul_eq_zero.mp h1 with h2 | hτ0'
        · norm_num at h2
        · exact hτ0 hτ0'
      · rcases mul_eq_zero.mp hneg with hnsin | hdu
        · exact (Real.sin_pos_of_mem_Ioo (hu_mem t₂ ht₂_I)).ne' (neg_eq_zero.mp hnsin)
        · exact ht₂_ne hdu
    have hu_const : ∀ t ∈ I, u t = u t₀ := fun t ht ↦ isConst_of_hasDerivAt_eq_zero hI
      (fun s hs ↦ hdu_zero s hs ▸ ((hu s hs).differentiableAt (by norm_num)).hasDerivAt) ht ht₀
    set r : ℝ := u t₀
    have hr_mem : r ∈ Set.Ioo 0 Real.pi := hu_mem t₀ ht₀
    refine ⟨r, hr_mem, fun t ht ↦ ?_, ?_⟩
    · rw [hlift t ht, hu_const t ht, dist_sphPsi_northPole hr_mem.1.le hr_mem.2.le]
    · obtain ⟨t₁, ht₁, t₂, ht₂, ht₁₂⟩ := hI_ne
      set tm := (min t₁ t₂ + max t₁ t₂) / 2
      have htm_Ioo : tm ∈ Set.Ioo (min t₁ t₂) (max t₁ t₂) :=
        ⟨by dsimp [tm]; linarith [min_lt_max.mpr ht₁₂],
          by dsimp [tm]; linarith [min_lt_max.mpr ht₁₂]⟩
      have hsub_cd := hI.ordConnected.uIcc_subset ht₁ ht₂
      have htm_I : tm ∈ I := hsub_cd (Ioo_subset_Icc_self htm_Ioo)
      have hev_ψ : ∀ᶠ s in 𝓝 tm, γ s = sphPsi r (v s) :=
        eventually_of_mem (mem_of_superset (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2) hsub_cd)
          fun s hs ↦ by rw [hlift s hs, hu_const s hs]
      have hsin : 0 < Real.sin r := Real.sin_pos_of_mem_Ioo hr_mem
      have hv1 : ∀ᶠ s in 𝓝 tm, DifferentiableAt ℝ v s :=
        ((hv tm htm_I).eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
      have hv2 : DifferentiableAt ℝ (deriv v) tm :=
        ((hv tm htm_I).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
      have hspd_eq : sphSpeed γ tm = Real.sin r * |deriv v tm| := by
        rw [sphSpeed_sphPsi_of_eventuallyEq hev_ψ (differentiableAt_const r) hv1.self_of_nhds,
          deriv_const', zero_pow (by decide), zero_add,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin.le, Real.sqrt_sq_eq_abs]
      have hdv_ne : deriv v tm ≠ 0 := fun h0 ↦ by
        have hs := hreg tm htm_I; rw [hspd_eq, h0, abs_zero, mul_zero] at hs; exact lt_irrefl 0 hs
      have hcurv_tm : sphCurvature γ tm =
          -(deriv v tm * Real.cos r * (deriv v tm ^ 2 * Real.sin r ^ 2)) /
            (Real.sin r * |deriv v tm|) ^ 3 := by
        rw [sphCurvature_sphPsi_of_eventuallyEq hev_ψ
          (Eventually.of_forall fun _ ↦ differentiableAt_const r) hv1
          (by rw [deriv_const' r]; exact differentiableAt_const 0) hv2, hspd_eq]; simp
      have hxi_tm : ⟪sphNormal γ tm, sphRayTangent (γ tm)⟫ =
          (deriv v tm * Real.sin r) / (Real.sin r * |deriv v tm|) := by
        rw [inner_sphNormal_sphRayTangent_sphPsi_of_eventuallyEq hev_ψ hr_mem
          (differentiableAt_const r) hv1.self_of_nhds, hspd_eq]
      have hdist_tm : dist (γ tm) sphNorthPole = r := by
        rw [hlift tm htm_I, hu_const tm htm_I, dist_sphPsi_northPole hr_mem.1.le hr_mem.2.le]
      have heq_tm := hcurv tm htm_I
      rw [hcurv_tm, hxi_tm, hdist_tm] at heq_tm; rw [Real.cot_eq_cos_div_sin]
      have habs_ne : |deriv v tm| ≠ 0 := abs_ne_zero.mpr hdv_ne
      have h1 : -(deriv v tm / |deriv v tm|) * (Real.cos r / Real.sin r) =
          α * (deriv v tm / |deriv v tm|) / r := by
        calc -(deriv v tm / |deriv v tm|) * (Real.cos r / Real.sin r)
            = -(deriv v tm * Real.cos r * (deriv v tm ^ 2 * Real.sin r ^ 2)) /
                (Real.sin r * |deriv v tm|) ^ 3 := by
              rw [← sq_abs (deriv v tm)]; field_simp [hsin.ne', habs_ne]
          _ = α * ((deriv v tm * Real.sin r) / (Real.sin r * |deriv v tm|)) / r := heq_tm
          _ = α * (deriv v tm / |deriv v tm|) / r := by
              field_simp [hsin.ne', habs_ne, hr_mem.1.ne']
      have hsgn_ne : deriv v tm / |deriv v tm| ≠ 0 := div_ne_zero hdv_ne habs_ne
      field_simp [hsgn_ne, hr_mem.1.ne', hsin.ne'] at h1 ⊢; linarith

/-- Intrinsic classification of constant-curvature $\alpha$-stationary curves ($\alpha \ne 0$) in
$\mathbb{S}^2$: any $\alpha$-stationary curve on a nondegenerate convex interval $I$ with constant
geodesic curvature $\kappa$ is either a meridian through $N$ ($\kappa = 0$) or a parallel circle
centered at $N$ ($\kappa \ne 0$) with $\alpha = -r \cot r$. -/
theorem exists_meridian_or_circle_of_const_curvature_stationary
    {α : ℝ} (hα : α ≠ 0) {γ : ℝ → Sphere2} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial)
    (hstat : IsSphericalStationary α γ I)
    {κ : ℝ} (hκ : ∀ t ∈ I, sphCurvature γ t = κ) :
    (κ = 0 ∧ ∃ v₀ : ℝ, ∀ t ∈ I, ∃ u ∈ Set.Ioo 0 Real.pi, γ t = sphPsi u v₀) ∨
    (κ ≠ 0 ∧ ∃ r ∈ Set.Ioo 0 Real.pi,
      (∀ t ∈ I, dist (γ t) sphNorthPole = r) ∧ α = -r * Real.cot r) := by
  have hγ := (isSphericalStationary_def α γ I).mp hstat
  obtain ⟨a, τ, ha, hτ, hτ_div, _, hmem, _⟩ :=
    exists_sphConstCurvSet_of_const_curvature hI hγ.2.1 hγ.2.2.1 hκ
  rcases spherical_constCurvature_stationary_classification hα hI hI_ne ha hτ hmem hstat with
    ⟨rfl, -, hv⟩ | ⟨hτ0, r, hr, hdist, hα_eq⟩
  · exact Or.inl ⟨by simpa using hτ_div.symm, hv⟩
  · refine Or.inr ⟨fun hk ↦ hτ0 ?_, r, hr, hdist, hα_eq⟩
    have hsqrt : Real.sqrt (1 - τ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [sq_abs τ, abs_nonneg τ])).ne'
    exact (div_eq_zero_iff.mp (hτ_div.trans hk)).resolve_right hsqrt

end Papers.arxiv_2510_00544

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_12861.EuclideanHelices

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Equivalence of General Helices for Rotation Fields and Circular Helices

Formalization of Theorem `\ref{te0}` and the Section 2 comparison corollary with $\partial_z$
from Rafael López, *"A note on helices in the Euclidean space and in the hyperbolic space"*
(`arXiv:2507.12861v1`):

* `theorem_te0_to_unitSpeedHelix`, `theorem_te0_of_unitSpeedHelix`, `theorem_te0_general_rotation`,
  and `theorem_te0_general_rotation_of_ne_zero`: equivalence between general helices along
  rotation Killing fields $p \mapsto u \times (p - p_0)$ ($u \ne 0$) and unit-speed circular
  helices or parallel lines,
* `theorem_te0_line_converse`, `theorem_te0_line_converse_general`, and
  `theorem_te0_exists_all_angles`: straight-line helices along the rotation axis and existence of
  rotation-field helices for all angles and nonzero axes,
* `theorem_te0_const_curvature_torsion`, `theorem_te0_iff_const_curvature_torsion`, and
  `theorem_te0_iff_const_curvature_torsion_on_Ioo`: global and interval equivalence with constant
  Frenet curvature $\kappa \ge 0$ and constant Frenet torsion $\tau$,
* `corollary_rotKillingZ_iff_transKillingZ`, `corollary_rotKillingZ_to_transKillingZ`,
  `corollary_cylinder_transKillingZ_to_rotKillingZ`, and
  `not_isGeneralHelixForFieldOn_rotKillingZ_of_shifted_helix`: comparison between general helices
  for $W = -y\,\partial_x + x\,\partial_y$ and $\partial_z$ (Section 2 Corollary).
-/

public section

open InnerProductGeometry Matrix Set WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_12861

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Algebraic, Frame & Calculus Helpers -/

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private lemma deriv_coord_of_differentiableAt {γ : ℝ → ℝ³} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (i : Fin 3) :
    deriv (fun t ↦ (γ t).ofLp i) s = (deriv γ s).ofLp i :=
  ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv

private lemma hasDerivAt_coord_of_differentiableAt {γ : ℝ → ℝ³} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (i : Fin 3) :
    HasDerivAt (fun t ↦ (γ t).ofLp i) (deriv (fun t ↦ (γ t).ofLp i) s) s := by
  rw [deriv_coord_of_differentiableAt hγ i]
  exact (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt

private lemma eq_of_hasDerivAt_zero_on_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma inner_xy_deriv_eq_zero_of_sq_const {x y : ℝ → ℝ} {a b r : ℝ}
    (hx : ∀ s ∈ Ioo a b, HasDerivAt x (deriv x s) s)
    (hy : ∀ s ∈ Ioo a b, HasDerivAt y (deriv y s) s)
    (hsq : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = r ^ 2) :
    ∀ s ∈ Ioo a b, x s * deriv x s + y s * deriv y s = 0 := fun s hs ↦ by
  have hd : HasDerivAt (x ^ 2 + y ^ 2) (2 * x s * deriv x s + 2 * y s * deriv y s) s := by
    simpa [two_mul, mul_assoc] using ((hx s hs).pow 2).add ((hy s hs).pow 2)
  have h0 := hd.unique ((hasDerivAt_const s (r ^ 2)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq))
  linarith

private lemma eq_const_of_sq_eq_sq_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hsq : ∀ s ∈ Ioo a b, f s ^ 2 = c ^ 2) :
    ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ s ∈ Ioo a b, f s = σ * c := by
  by_cases hc0 : c = 0
  · refine ⟨1, by simp, fun s hs ↦ ?_⟩
    have h0 := hsq s hs; rw [hc0, zero_pow two_ne_zero] at h0
    simp [hc0, sq_eq_zero_iff.mp h0]
  · let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hor : ∀ s ∈ Ioo a b, f s = c ∨ f s = -c := fun s hs ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs)
    have hno : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, f s₁ = c → f s₂ = -c → False := by
      intro s₁ hs₁ s₂ hs₂ h1 h2
      have h0_mem : (0 : ℝ) ∈ Icc (f s₂) (f s₁) ∨ (0 : ℝ) ∈ Icc (f s₁) (f s₂) := by
        rw [h1, h2]
        rcases le_total c 0 with hle | hge
        · right; exact ⟨hle, by linarith⟩
        · left; exact ⟨by linarith, hge⟩
      obtain ⟨t, ht, hft0⟩ : (0 : ℝ) ∈ f '' Ioo a b := by
        rcases h0_mem with h0 | h0
        · exact (isPreconnected_Ioo.intermediate_value hs₂ hs₁ hcont) h0
        · exact (isPreconnected_Ioo.intermediate_value hs₁ hs₂ hcont) h0
      have ht0 := hsq t ht; rw [hft0, zero_pow two_ne_zero] at ht0
      exact hc0 (sq_eq_zero_iff.mp ht0.symm)
    rcases hor s₀ hs₀ with hpos0 | hneg0
    · exact ⟨1, by simp, fun s hs ↦ by
        rw [one_mul]; rcases hor s hs with h | h
        · exact h
        · exact absurd h (hno s₀ hs₀ s hs hpos0)⟩
    · exact ⟨-1, by simp, fun s hs ↦ by
        rcases hor s hs with h | h
        · exact False.elim (hno s hs s₀ hs₀ h hneg0)
        · linarith⟩

private noncomputable def cylVec (φ a b c : ℝ) : ℝ³ :=
  toLp 2 ![a * Real.cos φ - b * Real.sin φ, a * Real.sin φ + b * Real.cos φ, c]

private lemma inner_cylVec (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪cylVec φ a₁ b₁ c₁, cylVec φ a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  dsimp [cylVec]; rw [inner_toLp_vec3]
  linear_combination (a₁ * a₂ + b₁ * b₂) * Real.cos_sq_add_sin_sq φ

private lemma hasDerivAt_cylVec {φ a b c : ℝ → ℝ} {φ' a' b' c' s : ℝ}
    (hφ : HasDerivAt φ φ' s) (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun t ↦ cylVec (φ t) (a t) (b t) (c t))
      (cylVec (φ s) (a' - b s * φ') (b' + a s * φ') c') s := by
  refine hasDerivAt_vec3 ?_ ?_ hc
  · refine ((ha.mul ((Real.hasDerivAt_cos (φ s)).comp s hφ)).sub
      (hb.mul ((Real.hasDerivAt_sin (φ s)).comp s hφ))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  · refine ((ha.mul ((Real.hasDerivAt_sin (φ s)).comp s hφ)).add
      (hb.mul ((Real.hasDerivAt_cos (φ s)).comp s hφ))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = u ∧ Real.sin φ = v := by
  by_cases hu : u = 0
  · subst hu
    rcases sq_eq_one_iff.mp (by linarith : v ^ 2 = 1) with hv | hv
    · exact ⟨Real.pi / 2, Real.cos_pi_div_two, by simp [hv]⟩
    · exact ⟨-(Real.pi / 2), by simp, by simp [hv]⟩
  · have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
    have hpos : 0 ≤ Real.sin (Real.arccos u) :=
      Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
    have hsq : Real.sin (Real.arccos u) ^ 2 = v ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
    refine ⟨if 0 ≤ v then Real.arccos u else -Real.arccos u,
      by split_ifs <;> simp [Real.cos_arccos hu1 hu2], ?_⟩
    split_ifs with hv
    · exact (sq_eq_sq₀ hpos hv).mp hsq
    · push Not at hv; rw [Real.sin_neg]
      have hsq' : Real.sin (Real.arccos u) ^ 2 = (-v) ^ 2 := by linarith
      linarith [(sq_eq_sq₀ hpos (by linarith)).mp hsq']

private lemma exists_isRightHandedFrame3_third {u : ℝ³} (hu : ‖u‖ = 1) :
    ∃ t n : ℝ³, IsRightHandedFrame3 t n u := by
  have hunorm : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  let v₁ : ℝ³ := toLp 2 ![-u.ofLp 1, u.ofLp 0, 0]
  let v₂ : ℝ³ := toLp 2 ![-u.ofLp 2, 0, u.ofLp 0]
  have hv_sum : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = 1 + u.ofLp 0 ^ 2 := by
    simp only [v₁, v₂, norm_sq_toLp_vec3]; linarith
  have hv_ne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2, norm_zero] at hv_sum; nlinarith [sq_nonneg (u.ofLp 0)]
  have hex_orth : ∃ v : ℝ³, v ≠ 0 ∧ ⟪v, u⟫ = 0 := by
    have hu_eq : u = toLp 2 ![u.ofLp 0, u.ofLp 1, u.ofLp 2] := by ext i; fin_cases i <;> rfl
    rcases hv_ne with h1 | h2
    · exact ⟨v₁, h1, by rw [hu_eq]; dsimp [v₁]; rw [inner_toLp_vec3]; ring⟩
    · exact ⟨v₂, h2, by rw [hu_eq]; dsimp [v₂]; rw [inner_toLp_vec3]; ring⟩
  obtain ⟨v, hv0, hvu⟩ := hex_orth
  let t : ℝ³ := ‖v‖⁻¹ • v
  have ht : ‖t‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have htu : ⟪t, u⟫ = 0 := by rw [real_inner_smul_left, hvu, mul_zero]
  let n : ℝ³ := cross3 u t
  have hn : ‖n‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero (by rw [real_inner_comm, htu]), hu, ht, mul_one]
  refine ⟨t, n, (isRightHandedFrame3_iff t n u).mpr
    ⟨ht, hn, by dsimp [n]; rw [real_inner_comm]; exact inner_cross3_right_self u t, ?_⟩⟩
  dsimp [n]
  rw [cross3_cross3_right, real_inner_self_eq_norm_sq, ht, one_pow, one_smul, htu, zero_smul,
    sub_zero]

private noncomputable def cross3CLM (u : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ cross3 u v
      map_add' := fun v w ↦ cross3_add_right u v w
      map_smul' := fun c v ↦ cross3_smul_right c u v }

private lemma hasFDerivAt_rotKillingField (p₀ u x : ℝ³) :
    HasFDerivAt (rotKillingField p₀ u) (cross3CLM u) x := by
  have heq : rotKillingField p₀ u = (cross3CLM u : ℝ³ → ℝ³) + fun _ ↦ -cross3 u p₀ := by
    funext p
    have hneg : cross3 u (-p₀) = -cross3 u p₀ := by
      rw [← neg_one_smul ℝ p₀, cross3_smul_right, neg_one_smul]
    simp [rotKillingField_def, cross3CLM, sub_eq_add_neg, cross3_add_right, hneg]
  rw [heq]
  simpa only [add_zero] using (cross3CLM u).hasFDerivAt.add (hasFDerivAt_const (-cross3 u p₀) x)

private lemma euclidRotHelixGeneral_eq_cylVec (r θ φ₀ z₀ σ s : ℝ) :
    euclidRotHelixGeneral r θ φ₀ z₀ σ s =
      cylVec (φ₀ + Real.cos θ / r * s) r 0 (z₀ + σ * (s * Real.sin θ)) := by
  ext i; fin_cases i <;> simp [cylVec]

private lemma deriv_cylVec_lin_const (φ₀ freq a b c c' s : ℝ) :
    deriv (fun u ↦ cylVec (φ₀ + freq * u) a b (c + c' * u)) s =
      cylVec (φ₀ + freq * s) (-b * freq) (a * freq) c' := by
  have harg : HasDerivAt (fun u ↦ φ₀ + freq * u) freq s :=
    ((hasDerivAt_const s φ₀).add ((hasDerivAt_id s).const_mul freq)).congr_deriv (by ring)
  have hc : HasDerivAt (fun u ↦ c + c' * u) c' s :=
    ((hasDerivAt_const s c).add ((hasDerivAt_id s).const_mul c')).congr_deriv (by ring)
  have h := hasDerivAt_cylVec harg (hasDerivAt_const s a) (hasDerivAt_const s b) hc
  rw [zero_sub, zero_add] at h
  exact (h.congr_deriv (by congr 1; ring)).deriv

private lemma deriv_euclidRotHelixGeneral {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ) :
    deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s =
      cylVec (φ₀ + Real.cos θ / r * s) 0 (Real.cos θ) (σ * Real.sin θ) := by
  have heq : euclidRotHelixGeneral r θ φ₀ z₀ σ =
      fun u ↦ cylVec (φ₀ + Real.cos θ / r * u) r 0 (z₀ + (σ * Real.sin θ) * u) := by
    funext u; rw [euclidRotHelixGeneral_eq_cylVec]; ring_nf
  rw [heq, deriv_cylVec_lin_const]; congr 1
  · ring
  · field_simp [hr]

private lemma frenetCurvature_congr_of_eventuallyEq {γ₁ γ₂ : ℝ → ℝ³} {s : ℝ}
    (h : γ₁ =ᶠ[nhds s] γ₂) : frenetCurvature γ₁ s = frenetCurvature γ₂ s := by
  have hd : deriv γ₁ =ᶠ[nhds s] deriv γ₂ := h.eventuallyEq_nhds.mono fun _ ht ↦ ht.deriv_eq
  simp only [frenetCurvature_def, curveNormalAccel_def, h.deriv_eq, hd.deriv_eq]

private lemma frenetTorsion_congr_of_eventuallyEq {γ₁ γ₂ : ℝ → ℝ³} {s : ℝ}
    (h : γ₁ =ᶠ[nhds s] γ₂) : frenetTorsion γ₁ s = frenetTorsion γ₂ s := by
  have hd : deriv γ₁ =ᶠ[nhds s] deriv γ₂ := h.eventuallyEq_nhds.mono fun _ ht ↦ ht.deriv_eq
  have hd2 : deriv (deriv γ₁) =ᶠ[nhds s] deriv (deriv γ₂) :=
    hd.eventuallyEq_nhds.mono fun _ ht ↦ ht.deriv_eq
  have hN : principalNormal γ₁ =ᶠ[nhds s] principalNormal γ₂ := by
    filter_upwards [hd, hd2] with t hdt hd2t
    simp only [principalNormal_def, curveNormalAccel_def, hdt, hd2t]
  have hB : curveBinormal γ₁ =ᶠ[nhds s] curveBinormal γ₂ := by
    filter_upwards [hd, hN] with t hdt hNt
    simp only [curveBinormal_def, curveTangent_def, hdt, hNt]
  simp only [frenetTorsion_def, curveNormalAccel_def, principalNormal_def, h.deriv_eq,
    hd2.eq_of_nhds, hB.deriv_eq]

private lemma frenet_affine_line (q₀ w : ℝ³) (c s : ℝ) :
    frenetCurvature (fun t ↦ q₀ + (c * t) • w) s = 0 ∧
      frenetTorsion (fun t ↦ q₀ + (c * t) • w) s = 0 := by
  let α : ℝ → ℝ³ := fun t ↦ q₀ + (c * t) • w
  have hd1 : ∀ t, deriv α t = c • w := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (c * u) • w) (c • w) t := by
      simpa using ((hasDerivAt_id t).const_mul c).smul_const w
    exact (((hasDerivAt_const t q₀).add h1).congr_deriv (zero_add _)).deriv
  have hd2 : deriv (deriv α) s = 0 := by
    rw [show deriv α = fun _ ↦ c • w from funext hd1]
    exact (hasDerivAt_const s (c • w)).deriv
  have hacc0 : curveNormalAccel α s = 0 := by
    rw [curveNormalAccel_def, hd2, inner_zero_left, zero_smul, smul_zero, sub_zero]
  have hN0 : principalNormal α s = 0 := by rw [principalNormal_def, hacc0, smul_zero]
  exact ⟨by change frenetCurvature α s = 0; rw [frenetCurvature_def, hacc0, norm_zero, mul_zero],
    by change frenetTorsion α s = 0; rw [frenetTorsion_def, hN0, inner_zero_right, mul_zero]⟩

private lemma eq_z_axis_line_of_on_axis {η : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hη_cd : ContDiffOn ℝ 3 η (Ioo a b)) (hη_spd : ∀ s ∈ Ioo a b, ‖deriv η s‖ = 1)
    (haxis : ∀ s ∈ Ioo a b, (η s).ofLp 0 = 0 ∧ (η s).ofLp 1 = 0) :
    ∃ (c₀ : ℝ) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
      ∀ s ∈ Ioo a b, η s = (c₀ + σ * s) • transKillingZ := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hη_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ η s := fun s hs ↦
    (hη_cd.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)
  let z : ℝ → ℝ := fun s ↦ (η s).ofLp 2
  have hdz_sq : ∀ s ∈ Ioo a b, deriv z s ^ 2 = 1 ^ 2 := fun s hs ↦ by
    have h1 : ‖deriv η s‖ ^ 2 = 1 := by rw [hη_spd s hs, one_pow]
    have hd0 : (deriv η s).ofLp 0 = 0 := by
      rw [← deriv_coord_of_differentiableAt (hη_diff s hs) 0]
      exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (haxis t ht).1)).deriv
    have hd1 : (deriv η s).ofLp 1 = 0 := by
      rw [← deriv_coord_of_differentiableAt (hη_diff s hs) 1]
      exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (haxis t ht).2)).deriv
    have hd_eq : deriv η s = toLp 2 ![0, 0, deriv z s] := by
      ext i; fin_cases i <;> simp [z, hd0, hd1, deriv_coord_of_differentiableAt (hη_diff s hs)]
    rw [hd_eq, norm_sq_toLp_vec3] at h1; linarith
  have hdz_cont : ContinuousOn (deriv z) (Ioo a b) := by
    have hd_cd := hη_cd.deriv_of_isOpen hopen (m := 1) (by norm_num)
    exact (((continuous_apply 2).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))).comp_continuousOn
      (hd_cd.continuousOn)).congr fun s hs ↦ deriv_coord_of_differentiableAt (hη_diff s hs) 2
  obtain ⟨σ, hσ, hdz_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo hab hdz_cont hdz_sq
  let g : ℝ → ℝ := fun s ↦ z s - σ * s
  have hg_has : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
    refine ((hasDerivAt_coord_of_differentiableAt (hη_diff s hs) 2).sub
      ((hasDerivAt_id s).const_mul σ)).congr_deriv ?_
    dsimp [z]; rw [hdz_eq s hs]; ring
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  refine ⟨g s₀, σ, hσ, fun s hs ↦ ?_⟩
  have hzs : z s = g s₀ + σ * s := by
    have hg := eq_of_hasDerivAt_zero_on_Ioo hg_has hs hs₀; dsimp [g] at hg ⊢; linarith
  obtain ⟨hx0, hy0⟩ := haxis s hs
  ext i; fin_cases i <;> simp [transKillingZ_def, hx0, hy0, ← hzs, z]

private lemma rotKillingField_rigidMotion {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1)
    (p₀ y : ℝ³) :
    rotKillingField p₀ (ρ transKillingZ) (ρ y + p₀) = ρ (rotKillingZ y) := by
  rw [rotKillingField_def, add_sub_cancel_right, cross3_linearIsometryEquiv_of_det_one hdet,
    ← rotKillingField_zero_transKillingZ, rotKillingField_def, sub_zero]

private lemma isGeneralHelixForFieldOn_rigidMotion {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hdet : ρ.toLinearMap.det = 1) (p₀ : ℝ³) {η : ℝ → ℝ³} {I : Set ℝ} {θ : ℝ}
    (hopen : IsOpen I) (hη : IsGeneralHelixForFieldOn η rotKillingZ I θ) :
    IsGeneralHelixForFieldOn (fun s ↦ ρ (η s) + p₀) (rotKillingField p₀ (ρ transKillingZ)) I θ := by
  rcases hη with ⟨hcd, hspd, ⟨r, hr0, hr⟩, hang⟩
  have hderiv_rel : ∀ s ∈ I, deriv (fun t ↦ ρ (η t) + p₀) s = ρ (deriv η s) := fun s hs ↦
    ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hcd.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt).add_const
      p₀).deriv
  refine ⟨(ρ.toContinuousLinearEquiv.contDiff.comp_contDiffOn hcd).add contDiffOn_const,
    fun s hs ↦ by rw [hderiv_rel s hs, ρ.norm_map, hspd s hs],
    ⟨r, hr0, fun s hs ↦ by rw [rotKillingField_rigidMotion hdet, ρ.norm_map, hr s hs]⟩,
    fun s hs ↦ by
      rw [hderiv_rel s hs, rotKillingField_rigidMotion hdet, ρ.inner_map_map, ρ.norm_map,
        hang s hs]⟩

/-! ### General Rotation Characterization -/

/-- **Theorem `\ref{te0}` (Forward direction)**: a general helix for a unit-axis rotation Killing
field is either a straight line parallel to the rotation axis or agrees on $(a, b)$ with a
unit-speed circular helix (`InnerProductGeometry.IsUnitSpeedHelix`). -/
theorem theorem_te0_to_unitSpeedHelix {γ : ℝ → ℝ³} {p₀ u : ℝ³} (hu : ‖u‖ = 1) {a b θ : ℝ}
    (hab : a < b) (hhel : IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) (Ioo a b) θ) :
    (∃ (q₀ : ℝ³) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧ ∀ s ∈ Ioo a b, γ s = q₀ + (σ * s) • u) ∨
      ∃ (γ₀ : ℝ → ℝ³) (κ τ : ℝ), IsUnitSpeedHelix γ₀ κ τ ∧ ∀ s ∈ Ioo a b, γ s = γ₀ s := by
  obtain ⟨t₂, n₂, hf₂⟩ := exists_isRightHandedFrame3_third hu
  let ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := isRightHandedFrame3_basisFun.equiv hf₂
  have hdet : ρ.toLinearMap.det = 1 := isRightHandedFrame3_basisFun.det_equiv_eq_one hf₂
  have hρ_e3 : ρ transKillingZ = u := by
    have he3 : transKillingZ = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
      ext i; fin_cases i <;> simp [transKillingZ_def, EuclideanSpace.basisFun_apply]
    rw [he3]; exact isRightHandedFrame3_basisFun.equiv_apply_b hf₂
  let η : ℝ → ℝ³ := fun s ↦ ρ.symm (γ s - p₀)
  have hγ_eq : ∀ s, γ s = ρ (η s) + p₀ := fun s ↦ by simp [η]
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hη_hel : IsGeneralHelixForFieldOn η rotKillingZ (Ioo a b) θ := by
    rcases hhel with ⟨hcd, hspd, ⟨r, hr0, hr⟩, hang⟩
    have hη_cd : ContDiffOn ℝ 3 η (Ioo a b) :=
      ρ.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hcd.sub contDiffOn_const)
    have hderiv_rel : ∀ s ∈ Ioo a b, deriv γ s = ρ (deriv η s) := fun s hs ↦ by
      rw [show γ = fun t ↦ ρ (η t) + p₀ from funext hγ_eq]
      have hdη := ((hη_cd.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      exact ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hdη).add_const p₀).deriv
    have hfield_rel : ∀ s, rotKillingField p₀ u (γ s) = ρ (rotKillingZ (η s)) := fun s ↦ by
      rw [hγ_eq s, ← hρ_e3, rotKillingField_rigidMotion hdet]
    refine ⟨hη_cd, fun s hs ↦ ?_, ⟨r, hr0, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · have h1 := hspd s hs; rwa [hderiv_rel s hs, ρ.norm_map] at h1
    · have h1 := hr s hs; rwa [hfield_rel s, ρ.norm_map] at h1
    · have h1 := hang s hs; rwa [hderiv_rel s hs, hfield_rel s, ρ.inner_map_map, ρ.norm_map] at h1
  rcases theorem_te01_classification hab hη_hel with haxis | ⟨r, hr, φ₀, z₀, σ, hσ, hparam⟩
  · left
    obtain ⟨c₀, σ, hσ, hline⟩ := eq_z_axis_line_of_on_axis hab hη_hel.1 hη_hel.2.1 haxis
    refine ⟨p₀ + c₀ • u, σ, hσ, fun s hs ↦ ?_⟩
    rw [hγ_eq s, hline s hs, map_smul, hρ_e3, add_smul, mul_smul]; abel
  · by_cases hcos : Real.cos θ = 0
    · left
      have hsin_sq : Real.sin θ ^ 2 = 1 := by
        have h := Real.cos_sq_add_sin_sq θ; rw [hcos] at h; linarith
      have hsin_mem : σ * Real.sin θ ∈ ({-1, 1} : Set ℝ) := by
        rcases hσ with rfl | rfl <;> rcases sq_eq_one_iff.mp hsin_sq with h | h <;> simp [h]
      refine ⟨p₀ + ρ (toLp 2 ![r * Real.cos φ₀, r * Real.sin φ₀, z₀]), σ * Real.sin θ,
        hsin_mem, fun s hs ↦ ?_⟩
      have hηs : η s = toLp 2 ![r * Real.cos φ₀, r * Real.sin φ₀, z₀] +
          (σ * Real.sin θ * s) • transKillingZ := by
        rw [hparam s hs]
        ext i; fin_cases i <;> simp [transKillingZ_def, hcos]; ring
      rw [hγ_eq s, hηs, map_add, map_smul, hρ_e3]; abel
    · right
      let γ₀ : ℝ → ℝ³ := fun s ↦ ρ (euclidRotHelixGeneral r θ φ₀ z₀ σ s) + p₀
      refine ⟨γ₀, Real.cos θ ^ 2 / r, σ * (Real.sin θ * Real.cos θ / r), ?_, fun s hs ↦ ?_⟩
      · obtain ⟨hκ, hcd, hspd, hκeq, hτeq⟩ :=
          isUnitSpeedHelix_iff.mp (isUnitSpeedHelix_euclidRotHelixGeneral hr hcos φ₀ z₀ hσ)
        refine isUnitSpeedHelix_iff.mpr
          ⟨hκ, (ρ.toContinuousLinearEquiv.contDiff.comp hcd).add contDiff_const,
            fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
        · have hd : deriv γ₀ s = ρ (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s) :=
            ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
              (hcd.differentiable (by norm_num) s).hasDerivAt).add_const p₀).deriv
          rw [hd, ρ.norm_map, hspd s]
        · exact (frenetCurvature_rigidMotion ρ.toLinearIsometry p₀
            ((hcd.of_le (by norm_num)).contDiffAt)).trans (hκeq s)
        · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (by rw [hκeq s]; exact hκ)
          exact (frenetTorsion_rigidMotion_of_det_one hdet p₀ (hcd.contDiffAt) hreg hacc).trans
            (hτeq s)
      · rw [hγ_eq s, hparam s hs]

/-- **Theorem `\ref{te0}` (Converse direction)**: every unit-speed circular helix is a general
helix on $\mathbb{R}$ for some unit-axis rotation Killing vector field. -/
theorem theorem_te0_of_unitSpeedHelix {γ : ℝ → ℝ³} {κ τ : ℝ} (hγ : IsUnitSpeedHelix γ κ τ) :
    ∃ (p₀ u : ℝ³) (θ : ℝ), ‖u‖ = 1 ∧
      IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) Set.univ θ := by
  obtain ⟨ρ, c, hdet, heq⟩ := hγ.exists_rigidMotion_eq_unitSpeedHelix
  have hκ : 0 < κ := (isUnitSpeedHelix_iff.mp hγ).1
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  let freq : ℝ := √(κ ^ 2 + τ ^ 2)
  have hfreq : 0 < freq := Real.sqrt_pos.mpr hkt
  have hfreq2 : freq ^ 2 = κ ^ 2 + τ ^ 2 := Real.sq_sqrt hkt.le
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one
    (by field_simp [hfreq.ne']; linarith : (κ / freq) ^ 2 + (τ / freq) ^ 2 = 1)
  let r : ℝ := κ / (κ ^ 2 + τ ^ 2)
  have hr : 0 < r := div_pos hκ hkt
  have hstd_eq : unitSpeedHelix κ τ = euclidRotHelix r θ := by
    funext s
    have harg : s * √(κ ^ 2 + τ ^ 2) = Real.cos θ / r * s := by
      have h1 : Real.cos θ / r = freq := by
        rw [hcos]; dsimp [r]; field_simp [hκ.ne', hfreq.ne']; nlinarith [hfreq2]
      rw [h1]; dsimp [freq]; ring
    rw [unitSpeedHelix_def, circularHelix_def, euclidRotHelix_def, harg]
    ext i; fin_cases i
    · rfl
    · rfl
    · dsimp only [ofLp_toLp, Matrix.cons_val]; rw [hsin, hcos]; dsimp [freq, r]
      field_simp [hfreq.ne', hkt.ne', hκ.ne']
  have hhel0 := isGeneralHelixForFieldOn_euclidRotHelix hr θ Set.univ
  rw [← hstd_eq] at hhel0
  have hpush := isGeneralHelixForFieldOn_rigidMotion hdet c isOpen_univ hhel0
  rw [show (fun s ↦ ρ (unitSpeedHelix κ τ s) + c) = γ from (funext heq).symm] at hpush
  exact ⟨c, ρ transKillingZ, θ, by rw [ρ.norm_map, norm_transKillingZ], hpush⟩

/-- **Theorem `\ref{te0}` (Combined characterization and converse)**. -/
theorem theorem_te0_general_rotation :
    (∀ {γ : ℝ → ℝ³} {p₀ u : ℝ³} {a b θ : ℝ}, ‖u‖ = 1 → a < b →
      IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) (Ioo a b) θ →
      (∃ (q₀ : ℝ³) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧ ∀ s ∈ Ioo a b, γ s = q₀ + (σ * s) • u) ∨
        ∃ (γ₀ : ℝ → ℝ³) (κ τ : ℝ), IsUnitSpeedHelix γ₀ κ τ ∧ ∀ s ∈ Ioo a b, γ s = γ₀ s) ∧
    (∀ {γ : ℝ → ℝ³} {κ τ : ℝ}, IsUnitSpeedHelix γ κ τ →
      ∃ (p₀ u : ℝ³) (θ : ℝ), ‖u‖ = 1 ∧
        IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) Set.univ θ) :=
  ⟨fun hu hab hhel ↦ theorem_te0_to_unitSpeedHelix hu hab hhel,
   fun hγ ↦ theorem_te0_of_unitSpeedHelix hγ⟩

private lemma rotKillingField_smul_axis (p₀ u : ℝ³) (c : ℝ) (p : ℝ³) :
    rotKillingField p₀ (c • u) p = c • rotKillingField p₀ u p := by
  simp only [rotKillingField_def, cross3_smul_left]

private lemma isGeneralHelixForFieldOn_rotKillingField_smul_pos {γ : ℝ → ℝ³} {p₀ u : ℝ³}
    {c : ℝ} (hc : 0 < c) {I : Set ℝ} {θ : ℝ}
    (hhel : IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) I θ) :
    IsGeneralHelixForFieldOn γ (rotKillingField p₀ (c • u)) I θ := by
  rcases hhel with ⟨hcd, hspd, ⟨r, hr0, hr⟩, hang⟩
  refine ⟨hcd, hspd, ⟨c * r, mul_nonneg hc.le hr0, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [rotKillingField_smul_axis, norm_smul, Real.norm_of_nonneg hc.le, hr s hs]
  · rw [rotKillingField_smul_axis, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_right,
      hang s hs]
    ring

private lemma isGeneralHelixForFieldOn_rotKillingField_unit_of_ne_zero {γ : ℝ → ℝ³} {p₀ u : ℝ³}
    (hu : u ≠ 0) {I : Set ℝ} {θ : ℝ}
    (hhel : IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) I θ) :
    IsGeneralHelixForFieldOn γ (rotKillingField p₀ (‖u‖⁻¹ • u)) I θ :=
  isGeneralHelixForFieldOn_rotKillingField_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hu)) hhel

/-- **Theorem `\ref{te0}` (Nonzero-axis rotation characterization and converse)**: a curve
$\gamma$ on $(a, b)$ ($a < b$) is a general helix for the rotation Killing vector field
$p \mapsto u \times (p - p_0)$ around any nonzero axis $u \ne 0$ if and only if $\gamma$ is a
unit-speed line parallel to $u$ or agrees on $(a, b)$ with a unit-speed circular helix, and
conversely every unit-speed circular helix is a general helix on $\mathbb{R}$ for some nonzero
rotation Killing vector field. -/
theorem theorem_te0_general_rotation_of_ne_zero :
    (∀ {γ : ℝ → ℝ³} {p₀ u : ℝ³} {a b θ : ℝ}, u ≠ 0 → a < b →
      IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) (Ioo a b) θ →
      (∃ (q₀ : ℝ³) (σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) ∧
          ∀ s ∈ Ioo a b, γ s = q₀ + (σ * s) • (‖u‖⁻¹ • u)) ∨
        ∃ (γ₀ : ℝ → ℝ³) (κ τ : ℝ), IsUnitSpeedHelix γ₀ κ τ ∧ ∀ s ∈ Ioo a b, γ s = γ₀ s) ∧
    (∀ {γ : ℝ → ℝ³} {κ τ : ℝ}, IsUnitSpeedHelix γ κ τ →
      ∃ (p₀ u : ℝ³) (θ : ℝ), u ≠ 0 ∧
        IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) Set.univ θ) := by
  refine ⟨fun {γ p₀ u a b θ} hu hab hhel ↦ ?_, fun hγ ↦ ?_⟩
  · have hu₀ : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    exact theorem_te0_to_unitSpeedHelix hu₀ hab
      (isGeneralHelixForFieldOn_rotKillingField_unit_of_ne_zero hu hhel)
  · obtain ⟨p₀, u, θ, hu1, hhel⟩ := theorem_te0_of_unitSpeedHelix hγ
    exact ⟨p₀, u, θ, by rintro rfl; simp at hu1, hhel⟩

/-- **Theorem `\ref{te0}` (Constant curvature and torsion)**: any general helix $\gamma$ on
$(a, b)$ ($a < b$) for a rotation Killing vector field $p \mapsto u \times (p - p_0)$ ($u \ne 0$)
has constant Frenet curvature $\kappa \ge 0$ and constant Frenet torsion $\tau$ on $(a, b)$. -/
theorem theorem_te0_const_curvature_torsion {γ : ℝ → ℝ³} {p₀ u : ℝ³} (hu : u ≠ 0) {a b θ : ℝ}
    (hab : a < b) (hhel : IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) (Ioo a b) θ) :
    ∃ κ τ : ℝ, 0 ≤ κ ∧ ∀ s ∈ Ioo a b, frenetCurvature γ s = κ ∧ frenetTorsion γ s = τ := by
  rcases theorem_te0_general_rotation_of_ne_zero.1 hu hab hhel with
    ⟨q₀, σ, _, hline⟩ | ⟨γ₀, κ, τ, hunit, heq⟩
  · refine ⟨0, 0, le_rfl, fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[nhds s] fun t ↦ q₀ + (σ * t) • (‖u‖⁻¹ • u) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hline
    rw [frenetCurvature_congr_of_eventuallyEq hev, frenetTorsion_congr_of_eventuallyEq hev]
    exact frenet_affine_line q₀ (‖u‖⁻¹ • u) σ s
  · obtain ⟨hκ, _, _, hκeq, hτeq⟩ := isUnitSpeedHelix_iff.mp hunit
    refine ⟨κ, τ, hκ.le, fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[nhds s] γ₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
    rw [frenetCurvature_congr_of_eventuallyEq hev, frenetTorsion_congr_of_eventuallyEq hev]
    exact ⟨hκeq s, hτeq s⟩

/-! ### Section 2 Corollary: Comparison with $\partial_z$ -/

theorem isGeneralHelixForFieldOn_euclidRotHelix_transKillingZ {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (I : Set ℝ) :
    IsGeneralHelixForFieldOn (euclidRotHelix r θ) (fun _ ↦ transKillingZ) I (Real.pi / 2 - θ) := by
  refine ⟨(contDiff_euclidRotHelix r θ).contDiffOn,
    fun s _ ↦ norm_deriv_euclidRotHelix hr.ne' θ s,
    ⟨1, zero_le_one, fun _ _ ↦ norm_transKillingZ⟩, fun s _ ↦ ?_⟩
  rw [euclidRotHelix_eq_general, deriv_euclidRotHelixGeneral hr.ne', norm_transKillingZ,
    inner_transKillingZ_right, Real.cos_pi_div_two_sub]
  simp [cylVec]

/-- **Corollary (Section 2, comparison with axis $\partial_z$)**. -/
theorem corollary_rotKillingZ_iff_transKillingZ {γ : ℝ → ℝ³} {a b θ : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 3 γ (Ioo a b)) (hspd : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) :
    IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ ↔
      (∀ s ∈ Ioo a b, (γ s).ofLp 0 = 0 ∧ (γ s).ofLp 1 = 0) ∨
        ∃ r > 0, ∃ φ₀ z₀ : ℝ, ∃ σ ∈ ({-1, 1} : Set ℝ),
          (∀ s ∈ Ioo a b, γ s = euclidRotHelixGeneral r θ φ₀ z₀ σ s) ∧
          IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo a b) (Real.pi / 2 - σ * θ) := by
  rw [theorem_te01_iff hab hcd hspd]
  refine or_congr_right ⟨fun ⟨r, hr, φ₀, z₀, σ, hσ, heq⟩ ↦ ?_,
    fun ⟨r, hr, φ₀, z₀, σ, hσ, heq, _⟩ ↦ ⟨r, hr, φ₀, z₀, σ, hσ, heq⟩⟩
  refine ⟨r, hr, φ₀, z₀, σ, hσ, heq, hcd, hspd, ⟨1, zero_le_one, fun _ _ ↦ norm_transKillingZ⟩,
    fun s hs ↦ ?_⟩
  have hev : γ =ᶠ[nhds s] euclidRotHelixGeneral r θ φ₀ z₀ σ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
  rw [hev.deriv_eq, deriv_euclidRotHelixGeneral hr.ne', norm_transKillingZ,
    inner_transKillingZ_right, Real.cos_pi_div_two_sub]
  have hsin_odd : Real.sin (σ * θ) = σ * Real.sin θ := by rcases hσ with rfl | rfl <;> simp
  simp [cylVec, hsin_odd]

/-- **Corollary (Section 2, angle relation with $\partial_z$)**: any general helix $\gamma$ on
$(a, b)$ ($a < b$) for $W = -y\partial_x + x\partial_y$ with angle $\theta$ that does not lie on
the $z$-axis is also a general helix for $\partial_z$ with complementary angle
$\frac{\pi}{2} - \theta$ or $\frac{\pi}{2} + \theta$. -/
theorem corollary_rotKillingZ_to_transKillingZ {γ : ℝ → ℝ³} {a b θ : ℝ} (hab : a < b)
    (hoff : ∀ s ∈ Ioo a b, (γ s).ofLp 0 ≠ 0 ∨ (γ s).ofLp 1 ≠ 0)
    (hhel : IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ) :
    IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo a b) (Real.pi / 2 - θ) ∨
      IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo a b) (Real.pi / 2 + θ) := by
  rcases (corollary_rotKillingZ_iff_transKillingZ hab hhel.1 hhel.2.1).mp hhel with
    haxis | ⟨_, _, _, _, σ, hσ, _, htrans⟩
  · let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    obtain ⟨hx0, hy0⟩ := haxis s₀ hs₀
    rcases hoff s₀ hs₀ with hx | hy
    · exact absurd hx0 hx
    · exact absurd hy0 hy
  · rcases hσ with rfl | rfl
    · right
      have hang : Real.pi / 2 - (-1 : ℝ) * θ = Real.pi / 2 + θ := by ring
      rwa [hang] at htrans
    · left
      have hang : Real.pi / 2 - (1 : ℝ) * θ = Real.pi / 2 - θ := by ring
      rwa [hang] at htrans

/-- Conversely, any $C^3$ unit-speed curve on $(a, b)$ lying on a circular cylinder
$x^2 + y^2 = r^2$ ($r > 0$) and making constant angle $\frac{\pi}{2} - \theta$ with $\partial_z$
is a general helix for $W = -y\partial_x + x\partial_y$ with angle $\theta$ or $\pi - \theta$. -/
theorem corollary_cylinder_transKillingZ_to_rotKillingZ {γ : ℝ → ℝ³} {a b r θ : ℝ}
    (hab : a < b) (hr : 0 < r)
    (hcyl : ∀ s ∈ Ioo a b, ‖rotKillingZ (γ s)‖ = r)
    (htrans : IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo a b) (Real.pi / 2 - θ)) :
    IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ ∨
      IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) (Real.pi - θ) := by
  rcases htrans with ⟨hcd, hspd, _, hang_z⟩
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ γ s := fun s hs ↦
    (hcd.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)
  let x : ℝ → ℝ := fun s ↦ (γ s).ofLp 0
  let y : ℝ → ℝ := fun s ↦ (γ s).ofLp 1
  let z : ℝ → ℝ := fun s ↦ (γ s).ofLp 2
  have hxy_sq : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = r ^ 2 := fun s hs ↦ by
    have h1 : ‖rotKillingZ (γ s)‖ ^ 2 = r ^ 2 := by rw [hcyl s hs]
    rw [norm_sq_rotKillingZ] at h1; exact h1
  have horth_xy := inner_xy_deriv_eq_zero_of_sq_const
    (fun s hs ↦ hasDerivAt_coord_of_differentiableAt (hdiff s hs) 0)
    (fun s hs ↦ hasDerivAt_coord_of_differentiableAt (hdiff s hs) 1) hxy_sq
  have hdz_eq : ∀ s ∈ Ioo a b, deriv z s = Real.sin θ := fun s hs ↦ by
    have ha := hang_z s hs
    have hd_eq : deriv γ s = toLp 2 ![deriv x s, deriv y s, deriv z s] := by
      ext i; fin_cases i <;> simp [x, y, z, deriv_coord_of_differentiableAt (hdiff s hs)]
    rw [hd_eq, norm_transKillingZ, transKillingZ_def, inner_toLp_vec3,
      Real.cos_pi_div_two_sub] at ha
    dsimp [z] at ha ⊢; linarith
  let f : ℝ → ℝ := fun s ↦ ⟪deriv γ s, rotKillingZ (γ s)⟫
  have hf_sq : ∀ s ∈ Ioo a b, f s ^ 2 = (r * Real.cos θ) ^ 2 := fun s hs ↦ by
    have h1 : ‖deriv γ s‖ ^ 2 = 1 := by rw [hspd s hs, one_pow]
    have hd_eq : deriv γ s = toLp 2 ![deriv x s, deriv y s, deriv z s] := by
      ext i; fin_cases i <;> simp [x, y, z, deriv_coord_of_differentiableAt (hdiff s hs)]
    rw [hd_eq, norm_sq_toLp_vec3, hdz_eq s hs] at h1
    have hdxdy : deriv x s ^ 2 + deriv y s ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    have hfs : f s = -y s * deriv x s + x s * deriv y s := by
      dsimp [f]; rw [hd_eq, rotKillingZ_def, inner_toLp_vec3]; dsimp [x, y]; ring
    rw [hfs]
    have hor := horth_xy s hs; have hxy := hxy_sq s hs
    have hid : (-y s * deriv x s + x s * deriv y s) ^ 2 + (x s * deriv x s + y s * deriv y s) ^ 2 =
        (x s ^ 2 + y s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2) := by ring
    rw [hor, hxy, hdxdy] at hid; linarith
  have hf_cont : ContinuousOn f (Ioo a b) := by
    have hd_cd := hcd.deriv_of_isOpen hopen (m := 1) (by norm_num)
    have hW_cont : Continuous rotKillingZ := by
      rw [← rotKillingField_zero_transKillingZ]
      exact continuous_iff_continuousAt.mpr fun p ↦
        (hasFDerivAt_rotKillingField 0 transKillingZ p).continuousAt
    exact hd_cd.continuousOn.inner (hW_cont.comp_continuousOn hcd.continuousOn)
  obtain ⟨σ, hσ, hf_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo hab hf_cont hf_sq
  rcases hσ with rfl | rfl
  · right; refine ⟨hcd, hspd, ⟨r, hr.le, hcyl⟩, fun s hs ↦ ?_⟩
    have hfs := hf_eq s hs; dsimp [f] at hfs; rw [hcyl s hs, Real.cos_pi_sub, hfs]; ring
  · left; refine ⟨hcd, hspd, ⟨r, hr.le, hcyl⟩, fun s hs ↦ ?_⟩
    have hfs := hf_eq s hs; dsimp [f] at hfs; rw [hcyl s hs, hfs, one_mul]

/-- Sharpness witness: the line $s \mapsto (s, 1, 0)$ is a general helix for $\partial_z$
with angle $\frac{\pi}{2} - 0$ on $(0, 1)$, yet is not a general helix for $W$. -/
theorem not_isGeneralHelixForFieldOn_rotKillingZ_of_transKillingZ_line :
    let γ : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 1, 0]
    IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo 0 1) (Real.pi / 2 - 0) ∧
      ¬ IsGeneralHelixForFieldOn γ rotKillingZ (Ioo 0 1) 0 := by
  dsimp only
  let γ : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 1, 0]
  have hd : ∀ s, deriv γ s = toLp 2 ![1, 0, 0] := fun s ↦
    (hasDerivAt_vec3 (hasDerivAt_id s) (hasDerivAt_const s 1) (hasDerivAt_const s 0)).deriv
  have hspd : ∀ s, ‖deriv γ s‖ = 1 := fun s ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, hd s, norm_sq_toLp_vec3]; norm_num
  have hcd : ContDiff ℝ 3 γ := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact contDiff_id; exact contDiff_const; exact contDiff_const]
  refine ⟨⟨hcd.contDiffOn, fun s _ ↦ hspd s, ⟨1, zero_le_one, fun _ _ ↦ norm_transKillingZ⟩,
      fun s _ ↦ by
        dsimp only; rw [hd s, norm_transKillingZ, transKillingZ_def, inner_toLp_vec3]; simp⟩,
    fun ⟨_, _, ⟨r, _, hr⟩, _⟩ ↦ ?_⟩
  have h1 : ‖rotKillingZ (γ (1 / 4))‖ ^ 2 = r ^ 2 := by rw [hr (1 / 4) ⟨by norm_num, by norm_num⟩]
  have h2 : ‖rotKillingZ (γ (3 / 4))‖ ^ 2 = r ^ 2 := by rw [hr (3 / 4) ⟨by norm_num, by norm_num⟩]
  rw [norm_sq_rotKillingZ] at h1 h2; simp only [γ, Matrix.cons_val] at h1 h2; linarith

/-- **Theorem `\ref{te0}` (Converse direction for straight lines)**: every unit-speed straight line
along the rotation axis through $q_0$ in direction $u \ne 0$ is a general helix on $\mathbb{R}$ for
the rotation Killing vector field $p \mapsto u \times (p - q_0)$ (with angle $\pi/2$). -/
theorem theorem_te0_line_converse (q₀ u : ℝ³) (hu : u ≠ 0) {σ : ℝ}
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    IsGeneralHelixForFieldOn (fun s : ℝ ↦ q₀ + (σ * s) • (‖u‖⁻¹ • u))
      (rotKillingField q₀ u) Set.univ (Real.pi / 2) := by
  let u₀ : ℝ³ := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let γ : ℝ → ℝ³ := fun s ↦ q₀ + (σ * s) • u₀
  have hcd : ContDiff ℝ 3 γ :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hspd : ∀ s, ‖deriv γ s‖ = 1 := fun s ↦ by
    have hd : HasDerivAt γ (σ • u₀) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ σ * t) σ s := by
        simpa using (hasDerivAt_id s).const_mul σ
      exact (h1.smul_const u₀).const_add q₀
    rw [hd.deriv, norm_smul, Real.norm_eq_abs, hu₀, mul_one]
    rcases hσ with rfl | rfl <;> norm_num
  have hfield : ∀ s, rotKillingField q₀ u (γ s) = 0 := fun s ↦ by
    dsimp [γ, u₀]
    rw [rotKillingField_def, add_sub_cancel_left, cross3_smul_right, cross3_smul_right,
      cross3_self, smul_zero, smul_zero]
  exact ⟨hcd.contDiffOn, fun s _ ↦ hspd s, ⟨0, le_rfl, fun s _ ↦ by rw [hfield s, norm_zero]⟩,
    fun s _ ↦ by rw [hfield s, inner_zero_right, norm_zero, zero_mul]⟩

/-- Sharpness witness (all angles): the line $s \mapsto (s, 1, 0)$ is a general helix for
$\partial_z$ with angle $\pi/2$ on $(0, 1)$, yet is not a general helix for $W$ at any angle
$\theta \in \mathbb{R}$. -/
theorem not_isGeneralHelixForFieldOn_rotKillingZ_of_transKillingZ_line_all :
    let γ : ℝ → ℝ³ := fun s ↦ toLp 2 ![s, 1, 0]
    IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo 0 1) (Real.pi / 2) ∧
      ∀ θ : ℝ, ¬ IsGeneralHelixForFieldOn γ rotKillingZ (Ioo 0 1) θ := by
  dsimp only
  refine ⟨by simpa only [sub_zero] using
      not_isGeneralHelixForFieldOn_rotKillingZ_of_transKillingZ_line.1,
    fun θ ⟨_, _, ⟨r, _, hr⟩, _⟩ ↦ ?_⟩
  have h1 : ‖rotKillingZ (toLp 2 ![1 / 4, 1, 0])‖ ^ 2 = r ^ 2 := by
    rw [hr (1 / 4) ⟨by norm_num, by norm_num⟩]
  have h2 : ‖rotKillingZ (toLp 2 ![3 / 4, 1, 0])‖ ^ 2 = r ^ 2 := by
    rw [hr (3 / 4) ⟨by norm_num, by norm_num⟩]
  rw [norm_sq_rotKillingZ] at h1 h2; simp only [Matrix.cons_val] at h1 h2; linarith

/-- Counterexample to the literal Section 2 Corollary: the shifted unit-speed circular helix
$\gamma(s) = \mathrm{euclidRotHelix}(1, \pi/4)(s) + (1, 0, 0)$ is a non-degenerate unit-speed
circular helix ($\kappa = 1/2$, $\tau = 1/2$) and a general helix for $\partial_z$ on $\mathbb{R}$
at angle $\pi/4$, yet is not a general helix for $W = -y\partial_x + x\partial_y$ on $(0, 1)$ at
any angle $\theta \in \mathbb{R}$. -/
theorem not_isGeneralHelixForFieldOn_rotKillingZ_of_shifted_helix :
    let γ : ℝ → ℝ³ := fun s ↦ euclidRotHelix 1 (Real.pi / 4) s + toLp 2 ![1, 0, 0]
    IsUnitSpeedHelix γ (1 / 2) (1 / 2) ∧
      IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) Set.univ (Real.pi / 4) ∧
      ∀ θ : ℝ, ¬ IsGeneralHelixForFieldOn γ rotKillingZ (Ioo 0 1) θ := by
  dsimp only
  let γ₀ : ℝ → ℝ³ := euclidRotHelix 1 (Real.pi / 4)
  let c : ℝ³ := toLp 2 ![1, 0, 0]
  let γ : ℝ → ℝ³ := fun s ↦ γ₀ s + c
  have hcos : Real.cos (Real.pi / 4) = √2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := by rw [hcos]; positivity
  have hκ_eq : Real.cos (Real.pi / 4) ^ 2 / 1 = 1 / 2 := by
    rw [hcos, div_one, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hτ_eq : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) / 1 = 1 / 2 := by
    rw [hsin, hcos, div_one]; nlinarith [Real.sq_sqrt zero_le_two]
  have hunit₀ : IsUnitSpeedHelix γ₀ (1 / 2) (1 / 2) := by
    have hu := isUnitSpeedHelix_euclidRotHelix zero_lt_one hcos_ne
    rwa [hκ_eq, hτ_eq] at hu
  obtain ⟨hκ, hcd₀, hspd₀, hκeq₀, hτeq₀⟩ := isUnitSpeedHelix_iff.mp hunit₀
  have hdγ : ∀ s, deriv γ s = deriv γ₀ s := fun s ↦
    (((hcd₀.differentiable (by norm_num) s).hasDerivAt).add_const c).deriv
  have hunit : IsUnitSpeedHelix γ (1 / 2) (1 / 2) := by
    refine isUnitSpeedHelix_iff.mpr
      ⟨hκ, hcd₀.add contDiff_const, fun s ↦ by rw [hdγ s, hspd₀ s], fun s ↦ ?_, fun s ↦ ?_⟩
    · exact (frenetCurvature_rigidMotion LinearIsometry.id c
        ((hcd₀.of_le (by norm_num)).contDiffAt)).trans (hκeq₀ s)
    · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (by rw [hκeq₀ s]; exact hκ)
      exact (frenetTorsion_rigidMotion_of_det_one (ρ := LinearIsometryEquiv.refl ℝ ℝ³)
        (by simp) c hcd₀.contDiffAt hreg hacc).trans (hτeq₀ s)
  have htrans₀ : IsGeneralHelixForFieldOn γ₀ (fun _ ↦ transKillingZ) Set.univ (Real.pi / 4) := by
    have ht := isGeneralHelixForFieldOn_euclidRotHelix_transKillingZ
      zero_lt_one (Real.pi / 4) Set.univ
    have hang : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    rwa [hang] at ht
  have htrans : IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) Set.univ (Real.pi / 4) :=
    ⟨(hcd₀.add contDiff_const).contDiffOn, fun s _ ↦ by rw [hdγ s, hspd₀ s],
      htrans₀.2.2.1, fun s _ ↦ by rw [hdγ s]; exact htrans₀.2.2.2 s trivial⟩
  refine ⟨hunit, htrans, fun θ ⟨_, _, ⟨r, _, hr⟩, _⟩ ↦ ?_⟩
  have hnorm_sq : ∀ s : ℝ, ‖rotKillingZ (γ s)‖ ^ 2 =
      2 + 2 * Real.cos (√2 / 2 * s) := fun s ↦ by
    rw [norm_sq_rotKillingZ]
    simp only [γ, γ₀, c, PiLp.add_apply, euclidRotHelix_apply_zero, euclidRotHelix_apply_one,
      hcos, Matrix.cons_val, div_one]
    linear_combination Real.sin_sq_add_cos_sq (√2 / 2 * s)
  have h1 : ‖rotKillingZ (γ (1 / 4))‖ ^ 2 = r ^ 2 := by
    rw [hr (1 / 4) ⟨by norm_num, by norm_num⟩]
  have h2 : ‖rotKillingZ (γ (3 / 4))‖ ^ 2 = r ^ 2 := by
    rw [hr (3 / 4) ⟨by norm_num, by norm_num⟩]
  rw [hnorm_sq] at h1 h2
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt_two : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx1_mem : √2 / 2 * (1 / 4) ∈ Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hx2_mem : √2 / 2 * (3 / 4) ∈ Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hlt : Real.cos (√2 / 2 * (3 / 4)) < Real.cos (√2 / 2 * (1 / 4)) :=
    Real.strictAntiOn_cos hx1_mem hx2_mem (by linarith)
  linarith

/-- **Theorem `\ref{te0}` (Converse direction for any line parallel to the rotation axis)**:
every unit-speed straight line parallel to `u ≠ 0` is a general helix on `ℝ` for the rotation
Killing vector field `p ↦ u × (p - p₀)` around any basepoint `p₀` (with angle `π / 2`). -/
theorem theorem_te0_line_converse_general (p₀ q₀ u : ℝ³) (hu : u ≠ 0) {σ : ℝ}
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    IsGeneralHelixForFieldOn (fun s : ℝ ↦ q₀ + (σ * s) • (‖u‖⁻¹ • u))
      (rotKillingField p₀ u) Set.univ (Real.pi / 2) := by
  let u₀ : ℝ³ := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let γ : ℝ → ℝ³ := fun s ↦ q₀ + (σ * s) • u₀
  have hcd : ContDiff ℝ 3 γ :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)
  have hderiv : ∀ s, deriv γ s = σ • u₀ := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ σ * t) σ s := by
      simpa using (hasDerivAt_id s).const_mul σ
    exact ((h1.smul_const u₀).const_add q₀).deriv
  have hspd : ∀ s, ‖deriv γ s‖ = 1 := fun s ↦ by
    rw [hderiv s, norm_smul, Real.norm_eq_abs, hu₀, mul_one]
    rcases hσ with rfl | rfl <;> norm_num
  have hfield : ∀ s, rotKillingField p₀ u (γ s) = cross3 u (q₀ - p₀) := fun s ↦ by
    dsimp [γ, u₀]
    rw [rotKillingField_def, add_sub_right_comm, cross3_add_right, cross3_smul_right,
      cross3_smul_right, cross3_self, smul_zero, smul_zero, add_zero]
  refine ⟨hcd.contDiffOn, fun s _ ↦ hspd s,
    ⟨‖cross3 u (q₀ - p₀)‖, norm_nonneg _, fun s _ ↦ by rw [hfield s]⟩, fun s _ ↦ ?_⟩
  rw [hderiv s, hfield s, Real.cos_pi_div_two, mul_zero, real_inner_smul_left]
  dsimp [u₀]
  rw [real_inner_smul_left, real_inner_comm, inner_cross3_left_self, mul_zero, mul_zero]

/-- **Theorem `\ref{te0}` (Existence for all angles and axes)**: for every rotation axis through
$p_0 \in \mathbb{R}^3$ in nonzero direction $u \ne 0$ and every angle $\theta \in \mathbb{R}$,
there exists a general helix on $\mathbb{R}$ for $p \mapsto u \times (p - p_0)$ with angle
$\theta$. -/
theorem theorem_te0_exists_all_angles (p₀ u : ℝ³) (hu : u ≠ 0) (θ : ℝ) :
    ∃ γ : ℝ → ℝ³, IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) Set.univ θ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u₀ : ℝ³ := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnu.ne']
  obtain ⟨t₂, n₂, hf₂⟩ := exists_isRightHandedFrame3_third hu₀
  let ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := isRightHandedFrame3_basisFun.equiv hf₂
  have hdet : ρ.toLinearMap.det = 1 := isRightHandedFrame3_basisFun.det_equiv_eq_one hf₂
  have hρ_e3 : ρ transKillingZ = u₀ := by
    have he3 : transKillingZ = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
      ext i; fin_cases i <;> simp [transKillingZ_def, EuclideanSpace.basisFun_apply]
    rw [he3]; exact isRightHandedFrame3_basisFun.equiv_apply_b hf₂
  have hhel0 := isGeneralHelixForFieldOn_rigidMotion hdet p₀ isOpen_univ
    (isGeneralHelixForFieldOn_euclidRotHelix zero_lt_one θ Set.univ)
  rw [hρ_e3] at hhel0
  have hhel := isGeneralHelixForFieldOn_rotKillingField_smul_pos hnu hhel0
  rw [smul_inv_smul₀ hnu.ne'] at hhel
  exact ⟨_, hhel⟩

/-- **Theorem `\ref{te0}` (Global equivalence with constant curvature and torsion)**: a $C^3$
unit-speed curve `γ : ℝ → ℝ³` is a general helix on `ℝ` for some nonzero rotation Killing vector
field `p ↦ u × (p - p₀)` (`u ≠ 0`) if and only if `γ` has constant Frenet curvature `κ ≥ 0` and
constant Frenet torsion `τ` on `ℝ`. -/
theorem theorem_te0_iff_const_curvature_torsion {γ : ℝ → ℝ³}
    (hcd : ContDiff ℝ 3 γ) (hspd : ∀ s : ℝ, ‖deriv γ s‖ = 1) :
    (∃ (p₀ u : ℝ³) (θ : ℝ), u ≠ 0 ∧
      IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) Set.univ θ) ↔
      ∃ κ τ : ℝ, 0 ≤ κ ∧ ∀ s : ℝ, frenetCurvature γ s = κ ∧ frenetTorsion γ s = τ := by
  constructor
  · rintro ⟨p₀, u, θ, hu, hhel⟩
    obtain ⟨κ, τ, hκ0, h0⟩ := theorem_te0_const_curvature_torsion hu (by norm_num : (-1 : ℝ) < 1)
      (hhel.mono (subset_univ _))
    refine ⟨κ, τ, hκ0, fun s ↦ ?_⟩
    let a : ℝ := min s (-1) - 1
    let b : ℝ := max s 1 + 1
    have hab : a < b := by dsimp [a, b]; linarith [min_le_right s (-1), le_max_right s 1]
    obtain ⟨κ', τ', _, h'⟩ := theorem_te0_const_curvature_torsion hu hab (hhel.mono (subset_univ _))
    have ha0 : (0 : ℝ) ∈ Ioo a b :=
      ⟨by dsimp [a]; linarith [min_le_right s (-1)], by dsimp [b]; linarith [le_max_right s 1]⟩
    have has : s ∈ Ioo a b :=
      ⟨by dsimp [a]; linarith [min_le_left s (-1)], by dsimp [b]; linarith [le_max_left s 1]⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hκ_eq : κ' = κ := (h' 0 ha0).1.symm.trans (h0 0 h0_mem).1
    have hτ_eq : τ' = τ := (h' 0 ha0).2.symm.trans (h0 0 h0_mem).2
    rw [← hκ_eq, ← hτ_eq]; exact h' s has
  · rintro ⟨κ, τ, hκ0, hκτ⟩
    rcases eq_or_lt_of_le hκ0 with hκ_zero | hκpos
    · let p₀ : ℝ³ := γ 0
      let u : ℝ³ := deriv γ 0
      have hu1 : ‖u‖ = 1 := hspd 0
      have hu : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu1; norm_num at hu1
      have hline : γ = fun s : ℝ ↦ p₀ + (1 * s) • (‖u‖⁻¹ • u) := by
        funext t
        let R : ℝ := |t| + 1
        have h0_mem : (0 : ℝ) ∈ Ioo (-R) R :=
          ⟨by dsimp [R]; linarith [abs_nonneg t], by dsimp [R]; linarith [abs_nonneg t]⟩
        have ht_mem : t ∈ Ioo (-R) R :=
          ⟨by dsimp [R]; linarith [neg_abs_le t], by dsimp [R]; linarith [le_abs_self t]⟩
        have hline_Ioo := (frenetCurvature_eq_zero_on_Ioo_iff_eq_line h0_mem
          (hcd.of_le (by norm_num)).contDiffOn (fun s _ ↦ hspd s)).mp
          (fun s _ ↦ (hκτ s).1.trans hκ_zero.symm) t ht_mem
        rw [hline_Ioo, sub_zero, one_mul, hu1, inv_one, one_smul]
      refine ⟨p₀, u, Real.pi / 2, hu, ?_⟩
      rw [hline]; exact theorem_te0_line_converse p₀ u hu (σ := 1) (by simp)
    · exact theorem_te0_general_rotation_of_ne_zero.2 <|
        isUnitSpeedHelix_iff.mpr ⟨hκpos, hcd, hspd, fun s ↦ (hκτ s).1, fun s ↦ (hκτ s).2⟩

/-- **Theorem `\ref{te0}` (Interval equivalence with constant curvature and torsion)**: a $C^3$
unit-speed curve `γ : ℝ → ℝ³` on `(a, b)` is a general helix on `(a, b)` for some nonzero rotation
Killing vector field if and only if `γ` has constant `κ ≥ 0` and constant `τ` on `(a, b)`. -/
theorem theorem_te0_iff_const_curvature_torsion_on_Ioo {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 3 γ (Ioo a b)) (hspd : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) :
    (∃ (p₀ u : ℝ³) (θ : ℝ), u ≠ 0 ∧
      IsGeneralHelixForFieldOn γ (rotKillingField p₀ u) (Ioo a b) θ) ↔
      ∃ κ τ : ℝ, 0 ≤ κ ∧ ∀ s ∈ Ioo a b, frenetCurvature γ s = κ ∧ frenetTorsion γ s = τ := by
  refine ⟨fun ⟨p₀, u, θ, hu, hhel⟩ ↦ theorem_te0_const_curvature_torsion hu hab hhel, ?_⟩
  have hcongr : ∀ {γ₁ γ₂ : ℝ → ℝ³} {V : ℝ³ → ℝ³} {θ : ℝ},
      (∀ s ∈ Ioo a b, γ₁ s = γ₂ s) →
      IsGeneralHelixForFieldOn γ₂ V (Ioo a b) θ →
      ContDiffOn ℝ 3 γ₁ (Ioo a b) →
      (∀ s ∈ Ioo a b, ‖deriv γ₁ s‖ = 1) →
      IsGeneralHelixForFieldOn γ₁ V (Ioo a b) θ := by
    rintro γ₁ γ₂ V θ heq ⟨_, _, ⟨r, hr0, hr⟩, hang⟩ hcd₁ hspd₁
    exact ⟨hcd₁, hspd₁, ⟨r, hr0, fun s hs ↦ by rw [heq s hs]; exact hr s hs⟩, fun s hs ↦ by
      have hev : γ₁ =ᶠ[nhds s] γ₂ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
      rw [hev.deriv_eq, heq s hs]; exact hang s hs⟩
  rintro ⟨κ, τ, hκ0, hκτ⟩
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  rcases eq_or_lt_of_le hκ0 with rfl | hκpos
  · let u : ℝ³ := deriv γ s₀
    have hu1 : ‖u‖ = 1 := hspd s₀ hs₀
    have hu : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu1; norm_num at hu1
    let p₀ : ℝ³ := γ s₀ - s₀ • u
    have hline : ∀ s ∈ Ioo a b, γ s = p₀ + (1 * s) • (‖u‖⁻¹ • u) := fun s hs ↦ by
      have h0 := (frenetCurvature_eq_zero_on_Ioo_iff_eq_line hs₀
        (hcd.of_le (by norm_num)) hspd).mp (fun t ht ↦ (hκτ t ht).1) s hs
      rw [h0, hu1, inv_one, one_smul, one_mul, sub_smul]; dsimp [p₀, u]; abel
    exact ⟨p₀, u, Real.pi / 2, hu, hcongr hline
      ((theorem_te0_line_converse_general p₀ p₀ u hu (σ := 1) (by simp)).mono (subset_univ _))
      hcd hspd⟩
  · obtain ⟨⟨ρ, c⟩, ⟨hdet, hrig⟩, _⟩ := existsUnique_rigidMotion_of_frenet_eqOn_Ioo hs₀
      (contDiff_unitSpeedHelix κ τ).contDiffOn hcd
      (fun s _ ↦ norm_deriv_unitSpeedHelix (by positivity) s) hspd
      (fun s _ ↦ by rw [frenetCurvature_unitSpeedHelix hκpos]; exact hκpos)
      (fun s _ ↦ by rw [frenetCurvature_unitSpeedHelix hκpos, (hκτ s ‹_›).1])
      (fun s _ ↦ by rw [frenetTorsion_unitSpeedHelix hκpos, (hκτ s ‹_›).2])
    let γ₀ : ℝ → ℝ³ := fun s ↦ ρ (unitSpeedHelix κ τ s) + c
    have hcd₁ := contDiff_unitSpeedHelix (n := 3) κ τ
    have hunit₀ : IsUnitSpeedHelix γ₀ κ τ := isUnitSpeedHelix_iff.mpr
      ⟨hκpos, (ρ.toContinuousLinearEquiv.contDiff.comp hcd₁).add contDiff_const,
        fun s ↦ by
          have hd := ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
            (hcd₁.differentiable (by norm_num) s).hasDerivAt).add_const c).deriv
          change deriv γ₀ s = ρ (deriv (unitSpeedHelix κ τ) s) at hd
          rw [hd, ρ.norm_map, norm_deriv_unitSpeedHelix (by positivity) s],
        fun s ↦ (frenetCurvature_rigidMotion ρ.toLinearIsometry c
          (hcd₁.of_le (by norm_num)).contDiffAt).trans
          (frenetCurvature_unitSpeedHelix hκpos τ s),
        fun s ↦ by
          have hκs := frenetCurvature_unitSpeedHelix hκpos τ s
          obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκs.symm ▸ hκpos)
          exact (frenetTorsion_rigidMotion_of_det_one hdet c hcd₁.contDiffAt hreg hacc).trans
            (frenetTorsion_unitSpeedHelix hκpos τ s)⟩
    obtain ⟨p₀, u, θ, hu, hhel⟩ := theorem_te0_general_rotation_of_ne_zero.2 hunit₀
    exact ⟨p₀, u, θ, hu, hcongr hrig (hhel.mono (subset_univ _)) hcd hspd⟩

end Papers.arxiv_2507_12861

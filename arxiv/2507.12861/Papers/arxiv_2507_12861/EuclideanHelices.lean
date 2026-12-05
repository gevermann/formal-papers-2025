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
public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Helices in Euclidean Space Associated to Rotations

Formalization of Sections 1 and 2 of Rafael López, *"A note on helices in the
Euclidean space and in the hyperbolic space"* (`arXiv:2507.12861v1`), characterizing general
helices in $\mathbb{R}^3$ along rotation Killing vector fields (`\label{te01}`,
`\eqref{ww}`, `\eqref{h2}`):

* `rotKillingZ`, `transKillingZ`, `rotKillingField`, and `isKillingField_rotKillingField`:
  rotation and translation Killing vector fields on $\mathbb{R}^3$,
* `IsGeneralHelixForFieldOn`: general helices along a vector field,
* `euclidRotHelix` and `euclidRotHelixGeneral`: explicit circular helices (`\eqref{h2}`),
* `theorem_te01_classification`, `theorem_te01_iff`, `theorem_te01_curvature_torsion`, and
  `theorem_te01_exists_all_angles`: classification, curvature/torsion formulas, and existence
  for all angles,
* `exists_nondegenerate_te01_helix` and `erratum_te01_pitch_period_counterexample`:
  non-degenerate witness and pitch-period check.
-/

public section

open Bundle CovariantDerivative InnerProductGeometry Matrix Set WithLp
open scoped EuclideanSpace Manifold Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_12861

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Algebraic, Cylindrical-Frame & Calculus Helpers -/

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

private lemma norm_sq_cylVec (φ a b c : ℝ) :
    ‖cylVec φ a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cylVec]; ring

private lemma cross3_cylVec (φ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    cross3 (cylVec φ a₁ b₁ c₁) (cylVec φ a₂ b₂ c₂) =
      cylVec φ (b₁ * c₂ - c₁ * b₂) (c₁ * a₂ - a₁ * c₂) (a₁ * b₂ - b₁ * a₂) := by
  dsimp [cylVec]; rw [cross3_def]; ext i; fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.mk_one, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply, Matrix.cons_val]
    linear_combination (a₁ * b₂ - b₁ * a₂) * Real.cos_sq_add_sin_sq φ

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

/-! ### Killing Vector Fields on Euclidean 3-Space -/

/-- The rotation Killing vector field $W(x, y, z) = -y\,\partial_x + x\,\partial_y$ around the
$z$-axis in $\mathbb{R}^3$ (`\eqref{ww}`). -/
@[expose] noncomputable def rotKillingZ (p : ℝ³) : ℝ³ := toLp 2 ![-p.ofLp 1, p.ofLp 0, 0]

lemma rotKillingZ_def (p : ℝ³) : rotKillingZ p = toLp 2 ![-p.ofLp 1, p.ofLp 0, 0] := rfl

@[simp]
lemma rotKillingZ_apply_zero (p : ℝ³) : (rotKillingZ p).ofLp 0 = -p.ofLp 1 := rfl

@[simp]
lemma rotKillingZ_apply_one (p : ℝ³) : (rotKillingZ p).ofLp 1 = p.ofLp 0 := rfl

@[simp]
lemma rotKillingZ_apply_two (p : ℝ³) : (rotKillingZ p).ofLp 2 = 0 := rfl

lemma norm_sq_rotKillingZ (p : ℝ³) : ‖rotKillingZ p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
  rw [rotKillingZ_def, norm_sq_toLp_vec3]; ring

lemma inner_rotKillingZ_left (p v : ℝ³) :
    ⟪rotKillingZ p, v⟫ = -p.ofLp 1 * v.ofLp 0 + p.ofLp 0 * v.ofLp 1 := by
  have hv : v = toLp 2 ![v.ofLp 0, v.ofLp 1, v.ofLp 2] := by ext i; fin_cases i <;> rfl
  rw [rotKillingZ_def, hv, inner_toLp_vec3]; simp

lemma inner_rotKillingZ_right (v p : ℝ³) :
    ⟪v, rotKillingZ p⟫ = -p.ofLp 1 * v.ofLp 0 + p.ofLp 0 * v.ofLp 1 := by
  rw [real_inner_comm, inner_rotKillingZ_left]

/-- The vertical translation Killing vector field $\partial_z = (0, 0, 1)$ in $\mathbb{R}^3$. -/
@[expose] noncomputable def transKillingZ : ℝ³ := toLp 2 ![0, 0, 1]

lemma transKillingZ_def : transKillingZ = toLp 2 ![0, 0, 1] := rfl

@[simp]
lemma transKillingZ_apply_zero : transKillingZ.ofLp 0 = 0 := rfl

@[simp]
lemma transKillingZ_apply_one : transKillingZ.ofLp 1 = 0 := rfl

@[simp]
lemma transKillingZ_apply_two : transKillingZ.ofLp 2 = 1 := rfl

@[simp]
lemma inner_transKillingZ_left (v : ℝ³) : ⟪transKillingZ, v⟫ = v.ofLp 2 := by
  have hv : v = toLp 2 ![v.ofLp 0, v.ofLp 1, v.ofLp 2] := by ext i; fin_cases i <;> rfl
  rw [transKillingZ_def, hv, inner_toLp_vec3]; simp

@[simp]
lemma inner_transKillingZ_right (v : ℝ³) : ⟪v, transKillingZ⟫ = v.ofLp 2 := by
  rw [real_inner_comm, inner_transKillingZ_left]

@[simp]
lemma norm_transKillingZ : ‖transKillingZ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, transKillingZ, norm_sq_toLp_vec3]; norm_num

/-- The infinitesimal rotation Killing vector field $p \mapsto u \times (p - p_0)$ around the axis
through $p_0 \in \mathbb{R}^3$ in direction $u \in \mathbb{R}^3$. -/
@[expose] noncomputable def rotKillingField (p₀ u p : ℝ³) : ℝ³ := cross3 u (p - p₀)

lemma rotKillingField_def (p₀ u p : ℝ³) : rotKillingField p₀ u p = cross3 u (p - p₀) := rfl

lemma rotKillingField_apply (p₀ u p : ℝ³) : rotKillingField p₀ u p = cross3 u (p - p₀) := rfl

@[simp]
lemma rotKillingField_zero_transKillingZ : rotKillingField 0 transKillingZ = rotKillingZ := by
  funext p; ext i; fin_cases i <;> simp [rotKillingField, transKillingZ, rotKillingZ, cross_apply]

/-- Coordinate expression for the infinitesimal rotation around the $x$-axis,
$-z\,\partial_y + y\,\partial_z$ (written $-y\,\partial_z + y\,\partial_z$ in Section 1). -/
lemma rotKillingField_zero_basis_zero (p : ℝ³) :
    rotKillingField 0 (toLp 2 ![1, 0, 0]) p = toLp 2 ![0, -p.ofLp 2, p.ofLp 1] := by
  ext i; fin_cases i <;> simp [rotKillingField, cross_apply]

/-- Coordinate expression for the infinitesimal rotation around the $y$-axis,
$-x\,\partial_z + z\,\partial_x$. -/
lemma rotKillingField_zero_basis_one (p : ℝ³) :
    rotKillingField 0 (toLp 2 ![0, 1, 0]) p = toLp 2 ![p.ofLp 2, 0, -p.ofLp 0] := by
  ext i; fin_cases i <;> simp [rotKillingField, cross_apply]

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
    simp [rotKillingField, cross3CLM, sub_eq_add_neg, cross3_add_right, hneg]
  rw [heq]
  simpa only [add_zero] using (cross3CLM u).hasFDerivAt.add (hasFDerivAt_const (-cross3 u p₀) x)

private lemma isKillingField_of_const_fderiv {V : ℝ³ → ℝ³} (L : ℝ³ →L[ℝ] ℝ³)
    (hV : ∀ x, HasFDerivAt V L x) (hskew : ∀ v : ℝ³, inner ℝ (L v) v = 0) :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) V := by
  have haff : ∀ x, V x - L x = V 0 - L 0 := fun x ↦
    convex_univ.is_const_of_fderivWithin_eq_zero
      (fun y _ ↦ ((hV y).sub L.hasFDerivAt).differentiableAt.differentiableWithinAt)
      (fun y _ ↦ by rw [fderivWithin_univ, ((hV y).sub L.hasFDerivAt).fderiv, sub_self])
      trivial trivial
  have hVeq : V = fun x ↦ V 0 + L x := funext fun x ↦ by
    have h := haff x; simp only [map_zero, sub_zero] at h; exact eq_add_of_sub_eq h
  let V' : (x : ℝ³) → TangentSpace 𝓘(ℝ, ℝ³) x := fun x ↦ V x
  have hVcd : ContDiff ℝ (↑(⊤ : ℕ∞)) V := hVeq ▸ (contDiff_const.add L.contDiff)
  have hVcd' : ContDiff ℝ (↑(⊤ : ℕ∞)) V' := hVcd
  have hkill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) V' := by
    rw [(isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ³)).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, ℝ³))]
    refine ⟨contMDiff_vectorSpace_iff_contDiff.mpr hVcd', fun x v ↦ ?_⟩
    let v' : ℝ³ := tangentSpaceCastModel 𝓘(ℝ, ℝ³) x v
    have hflat := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := ℝ³) (V := V) (x := x) (hV x).differentiableAt v'
    rw [(hV x).fderiv] at hflat
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ³) x
      (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³ V x
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ³) x).symm v'))) v' = 0
    rw [hflat]; exact hskew v'
  exact hkill

/-- Every rotation vector field $p \mapsto u \times (p - p_0)$ is a Killing vector field on
$\mathbb{R}^3$. -/
theorem isKillingField_rotKillingField (p₀ u : ℝ³) :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) (rotKillingField p₀ u) :=
  isKillingField_of_const_fderiv (cross3CLM u) (hasFDerivAt_rotKillingField p₀ u)
    (inner_cross3_right_self u)

/-- The rotation field $W = -y\,\partial_x + x\,\partial_y$ is a Killing vector field on
$\mathbb{R}^3$. -/
theorem isKillingField_rotKillingZ :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) rotKillingZ := by
  rw [← rotKillingField_zero_transKillingZ]; exact isKillingField_rotKillingField 0 transKillingZ

/-- The constant translation field $\partial_z$ is a Killing vector field on $\mathbb{R}^3$. -/
theorem isKillingField_transKillingZ :
    TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) (fun _ : ℝ³ ↦ transKillingZ) :=
  isKillingField_of_const_fderiv 0 (fun x ↦ hasFDerivAt_const transKillingZ x) (fun _ ↦ by simp)

/-! ### General Helices Along a Vector Field -/

/-- A $C^3$ unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a **general helix for the
vector field $V$ with angle $\theta$** on $I \subseteq \mathbb{R}$ if $\|V(\gamma(s))\|$ is
constant on $I$ and $\langle \gamma'(s), V(\gamma(s)) \rangle = \|V(\gamma(s))\| \cos \theta$ for
all $s \in I$. -/
@[expose] def IsGeneralHelixForFieldOn (γ : ℝ → ℝ³) (V : ℝ³ → ℝ³) (I : Set ℝ) (θ : ℝ) : Prop :=
  ContDiffOn ℝ 3 γ I ∧ (∀ s ∈ I, ‖deriv γ s‖ = 1) ∧
    (∃ r : ℝ, 0 ≤ r ∧ ∀ s ∈ I, ‖V (γ s)‖ = r) ∧
    (∀ s ∈ I, ⟪deriv γ s, V (γ s)⟫ = ‖V (γ s)‖ * Real.cos θ)

@[simp]
lemma isGeneralHelixForFieldOn_iff {γ : ℝ → ℝ³} {V : ℝ³ → ℝ³} {I : Set ℝ} {θ : ℝ} :
    IsGeneralHelixForFieldOn γ V I θ ↔
      ContDiffOn ℝ 3 γ I ∧ (∀ s ∈ I, ‖deriv γ s‖ = 1) ∧
        (∃ r : ℝ, 0 ≤ r ∧ ∀ s ∈ I, ‖V (γ s)‖ = r) ∧
        (∀ s ∈ I, ⟪deriv γ s, V (γ s)⟫ = ‖V (γ s)‖ * Real.cos θ) := Iff.rfl

theorem IsGeneralHelixForFieldOn.mono {γ : ℝ → ℝ³} {V : ℝ³ → ℝ³} {I J : Set ℝ} {θ : ℝ}
    (h : IsGeneralHelixForFieldOn γ V J θ) (hsub : I ⊆ J) :
    IsGeneralHelixForFieldOn γ V I θ := by
  rcases h with ⟨hcd, hspd, ⟨r, hr0, hr⟩, hang⟩
  exact ⟨hcd.mono hsub, fun s hs ↦ hspd s (hsub hs), ⟨r, hr0, fun s hs ↦ hr s (hsub hs)⟩,
    fun s hs ↦ hang s (hsub hs)⟩

/-- Any general helix for a constant unit vector field $V \equiv u$ ($\|u\| = 1$) is a classical
generalized helix (`InnerProductGeometry.IsGeneralizedHelixOn`). -/
theorem IsGeneralHelixForFieldOn.isGeneralizedHelixOn {γ : ℝ → ℝ³} {u : ℝ³} {I : Set ℝ} {θ : ℝ}
    (h : IsGeneralHelixForFieldOn γ (fun _ ↦ u) I θ) (hu : ‖u‖ = 1) :
    IsGeneralizedHelixOn γ I := by
  rcases h with ⟨_, hspd, _, hang⟩
  refine isGeneralizedHelixOn_iff.mpr ⟨u, hu, Real.cos θ, fun s hs ↦ ?_⟩
  rw [curveTangent_def, hspd s hs, inv_one, one_smul, hang s hs, hu, one_mul]

/-- A $C^3$ unit-speed curve on $I$ is a classical generalized helix iff it is a general helix for
some constant unit vector field $u$ at some angle $\theta$. -/
theorem isGeneralizedHelixOn_iff_exists_isGeneralHelixForFieldOn {γ : ℝ → ℝ³} {I : Set ℝ}
    (hcd : ContDiffOn ℝ 3 γ I) (hspd : ∀ s ∈ I, ‖deriv γ s‖ = 1) :
    IsGeneralizedHelixOn γ I ↔
      ∃ (u : ℝ³) (θ : ℝ), ‖u‖ = 1 ∧ IsGeneralHelixForFieldOn γ (fun _ ↦ u) I θ := by
  refine ⟨fun h ↦ ?_, fun ⟨u, _, hu, h⟩ ↦ h.isGeneralizedHelixOn hu⟩
  obtain ⟨u, hu, c, hc⟩ := isGeneralizedHelixOn_iff.mp h
  by_cases hI : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hI
    have hc_le : |c| ≤ 1 := by
      rw [← hc s₀ hs₀]
      calc |⟪curveTangent γ s₀, u⟫| ≤ ‖curveTangent γ s₀‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [curveTangent_def, hspd s₀ hs₀, inv_one, one_smul, hspd s₀ hs₀, hu, mul_one]
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_le]
    refine ⟨u, Real.arccos c, hu, hcd, hspd, ⟨1, zero_le_one, fun _ _ ↦ hu⟩, fun s hs ↦ ?_⟩
    have hT : curveTangent γ s = deriv γ s := by rw [curveTangent_def, hspd s hs, inv_one, one_smul]
    rw [hu, one_mul, Real.cos_arccos (by nlinarith) (by nlinarith), ← hT, hc s hs]
  · rw [Set.not_nonempty_iff_eq_empty] at hI; subst hI
    exact ⟨u, 0, hu, hcd, by simp, ⟨1, zero_le_one, by simp⟩, by simp⟩

/-! ### Explicit Circular Helices Associated to Rotations -/

/-- Explicit helix $\gamma(s) = (r \cos(\frac{\cos \theta}{r} s), r \sin(\frac{\cos \theta}{r} s),
s \sin \theta)$ associated to rotations around the $z$-axis (`\eqref{h2}`). -/
@[expose] noncomputable def euclidRotHelix (r θ s : ℝ) : ℝ³ :=
  toLp 2 ![r * Real.cos (Real.cos θ / r * s), r * Real.sin (Real.cos θ / r * s), s * Real.sin θ]

/-- Definitional unfolding of `euclidRotHelix`. -/
lemma euclidRotHelix_def (r θ s : ℝ) :
    euclidRotHelix r θ s =
      toLp 2 ![r * Real.cos (Real.cos θ / r * s),
        r * Real.sin (Real.cos θ / r * s), s * Real.sin θ] := rfl

/-- First coordinate of `euclidRotHelix`. -/
@[simp]
lemma euclidRotHelix_apply_zero (r θ s : ℝ) :
    (euclidRotHelix r θ s).ofLp 0 = r * Real.cos (Real.cos θ / r * s) := rfl

/-- Second coordinate of `euclidRotHelix`. -/
@[simp]
lemma euclidRotHelix_apply_one (r θ s : ℝ) :
    (euclidRotHelix r θ s).ofLp 1 = r * Real.sin (Real.cos θ / r * s) := rfl

/-- Third coordinate of `euclidRotHelix`. -/
@[simp]
lemma euclidRotHelix_apply_two (r θ s : ℝ) :
    (euclidRotHelix r θ s).ofLp 2 = s * Real.sin θ := rfl

/-- General family of helices
$\gamma(s) = (r \cos(\varphi_0 + \frac{\cos \theta}{r} s),
r \sin(\varphi_0 + \frac{\cos \theta}{r} s), z_0 + \sigma s \sin \theta)$. -/
@[expose] noncomputable def euclidRotHelixGeneral (r θ φ₀ z₀ σ s : ℝ) : ℝ³ :=
  toLp 2 ![r * Real.cos (φ₀ + Real.cos θ / r * s),
    r * Real.sin (φ₀ + Real.cos θ / r * s),
    z₀ + σ * (s * Real.sin θ)]

/-- Definitional unfolding of `euclidRotHelixGeneral`. -/
lemma euclidRotHelixGeneral_def (r θ φ₀ z₀ σ s : ℝ) :
    euclidRotHelixGeneral r θ φ₀ z₀ σ s =
      toLp 2 ![r * Real.cos (φ₀ + Real.cos θ / r * s),
        r * Real.sin (φ₀ + Real.cos θ / r * s),
        z₀ + σ * (s * Real.sin θ)] := rfl

/-- First coordinate of `euclidRotHelixGeneral`. -/
@[simp]
lemma euclidRotHelixGeneral_apply_zero (r θ φ₀ z₀ σ s : ℝ) :
    (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 0 =
      r * Real.cos (φ₀ + Real.cos θ / r * s) := rfl

/-- Second coordinate of `euclidRotHelixGeneral`. -/
@[simp]
lemma euclidRotHelixGeneral_apply_one (r θ φ₀ z₀ σ s : ℝ) :
    (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 1 =
      r * Real.sin (φ₀ + Real.cos θ / r * s) := rfl

/-- Third coordinate of `euclidRotHelixGeneral`. -/
@[simp]
lemma euclidRotHelixGeneral_apply_two (r θ φ₀ z₀ σ s : ℝ) :
    (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 2 =
      z₀ + σ * (s * Real.sin θ) := rfl

lemma euclidRotHelix_eq_general (r θ : ℝ) :
    euclidRotHelix r θ = euclidRotHelixGeneral r θ 0 0 1 :=
  funext fun s ↦ by simp [euclidRotHelix, euclidRotHelixGeneral]

private lemma euclidRotHelixGeneral_eq_cylVec (r θ φ₀ z₀ σ s : ℝ) :
    euclidRotHelixGeneral r θ φ₀ z₀ σ s =
      cylVec (φ₀ + Real.cos θ / r * s) r 0 (z₀ + σ * (s * Real.sin θ)) := by
  ext i; fin_cases i <;> simp [cylVec]

theorem contDiff_euclidRotHelixGeneral (r θ φ₀ z₀ σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (euclidRotHelixGeneral r θ φ₀ z₀ σ) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  have harg : ContDiff ℝ n (fun s : ℝ ↦ φ₀ + Real.cos θ / r * s) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp harg)
  · exact contDiff_const.mul (Real.contDiff_sin.comp harg)
  · exact contDiff_const.add (contDiff_const.mul (contDiff_id.mul contDiff_const))

theorem contDiff_euclidRotHelix (r θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (euclidRotHelix r θ) := by
  rw [euclidRotHelix_eq_general]; exact contDiff_euclidRotHelixGeneral r θ 0 0 1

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

private lemma deriv_deriv_euclidRotHelixGeneral {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ) :
    deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s =
      cylVec (φ₀ + Real.cos θ / r * s) (-(Real.cos θ ^ 2 / r)) 0 0 := by
  have heq : deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) =
      fun u ↦ cylVec (φ₀ + Real.cos θ / r * u) 0 (Real.cos θ) (σ * Real.sin θ + 0 * u) := by
    funext u; rw [deriv_euclidRotHelixGeneral hr]; simp
  rw [heq, deriv_cylVec_lin_const]; congr 1 <;> ring

private lemma deriv3_euclidRotHelixGeneral {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ) :
    deriv (deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ))) s =
      cylVec (φ₀ + Real.cos θ / r * s) 0 (-(Real.cos θ ^ 3 / r ^ 2)) 0 := by
  have heq : deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) =
      fun u ↦ cylVec (φ₀ + Real.cos θ / r * u) (-(Real.cos θ ^ 2 / r)) 0 (0 + 0 * u) := by
    funext u; rw [deriv_deriv_euclidRotHelixGeneral hr]; simp
  rw [heq, deriv_cylVec_lin_const]; congr 1 <;> ring

theorem norm_deriv_euclidRotHelixGeneral {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (s : ℝ) :
    ‖deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, deriv_euclidRotHelixGeneral hr, norm_sq_cylVec]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  linear_combination Real.sin θ ^ 2 * hσ2 + Real.cos_sq_add_sin_sq θ

theorem norm_deriv_euclidRotHelix {r : ℝ} (hr : r ≠ 0) (θ s : ℝ) :
    ‖deriv (euclidRotHelix r θ) s‖ = 1 := by
  rw [euclidRotHelix_eq_general]; exact norm_deriv_euclidRotHelixGeneral hr θ 0 0 (by simp) s

theorem norm_rotKillingZ_euclidRotHelixGeneral {r : ℝ} (hr : 0 ≤ r) (θ φ₀ z₀ σ s : ℝ) :
    ‖rotKillingZ (euclidRotHelixGeneral r θ φ₀ z₀ σ s)‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [rotKillingZ, euclidRotHelixGeneral, norm_sq_toLp_vec3]
  dsimp only [ofLp_toLp, Matrix.cons_val]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ₀ + Real.cos θ / r * s)

theorem norm_rotKillingZ_euclidRotHelix {r : ℝ} (hr : 0 ≤ r) (θ s : ℝ) :
    ‖rotKillingZ (euclidRotHelix r θ s)‖ = r := by
  rw [euclidRotHelix_eq_general]; exact norm_rotKillingZ_euclidRotHelixGeneral hr θ 0 0 1 s

theorem inner_deriv_rotKillingZ_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) (θ φ₀ z₀ σ s : ℝ) :
    ⟪deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s,
      rotKillingZ (euclidRotHelixGeneral r θ φ₀ z₀ σ s)⟫ =
      ‖rotKillingZ (euclidRotHelixGeneral r θ φ₀ z₀ σ s)‖ * Real.cos θ := by
  have hW : rotKillingZ (euclidRotHelixGeneral r θ φ₀ z₀ σ s) =
      cylVec (φ₀ + Real.cos θ / r * s) 0 r 0 := by
    ext i; fin_cases i <;> simp [cylVec, rotKillingZ]
  rw [norm_rotKillingZ_euclidRotHelixGeneral hr.le, deriv_euclidRotHelixGeneral hr.ne', hW,
    inner_cylVec]; ring

theorem isGeneralHelixForFieldOn_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) (θ φ₀ z₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (I : Set ℝ) :
    IsGeneralHelixForFieldOn (euclidRotHelixGeneral r θ φ₀ z₀ σ) rotKillingZ I θ :=
  ⟨(contDiff_euclidRotHelixGeneral r θ φ₀ z₀ σ).contDiffOn,
    fun s _ ↦ norm_deriv_euclidRotHelixGeneral hr.ne' θ φ₀ z₀ hσ s,
    ⟨r, hr.le, fun s _ ↦ norm_rotKillingZ_euclidRotHelixGeneral hr.le θ φ₀ z₀ σ s⟩,
    fun s _ ↦ inner_deriv_rotKillingZ_euclidRotHelixGeneral hr θ φ₀ z₀ σ s⟩

theorem isGeneralHelixForFieldOn_euclidRotHelix {r : ℝ} (hr : 0 < r) (θ : ℝ) (I : Set ℝ) :
    IsGeneralHelixForFieldOn (euclidRotHelix r θ) rotKillingZ I θ := by
  rw [euclidRotHelix_eq_general]
  exact isGeneralHelixForFieldOn_euclidRotHelixGeneral hr θ 0 0 (by simp) I

theorem frenetCurvature_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) (θ φ₀ z₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (s : ℝ) :
    frenetCurvature (euclidRotHelixGeneral r θ φ₀ z₀ σ) s = Real.cos θ ^ 2 / r := by
  rw [frenetCurvature_of_unitSpeed (contDiff_euclidRotHelixGeneral r θ φ₀ z₀ σ).contDiffAt
    (Filter.Eventually.of_forall (norm_deriv_euclidRotHelixGeneral hr.ne' θ φ₀ z₀ hσ))]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [deriv_deriv_euclidRotHelixGeneral hr.ne', norm_sq_cylVec]; ring

theorem frenetCurvature_euclidRotHelix {r : ℝ} (hr : 0 < r) (θ s : ℝ) :
    frenetCurvature (euclidRotHelix r θ) s = Real.cos θ ^ 2 / r := by
  rw [euclidRotHelix_eq_general]; exact frenetCurvature_euclidRotHelixGeneral hr θ 0 0 (by simp) s

private lemma cross_deriv_euclidRotHelixGeneral {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ) :
    toLp 2 (ofLp (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s) ⨯₃
      ofLp (deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s)) =
      cylVec (φ₀ + Real.cos θ / r * s) 0
        (-(σ * Real.sin θ * (Real.cos θ ^ 2 / r))) (Real.cos θ ^ 3 / r) := by
  rw [← cross3_def, deriv_euclidRotHelixGeneral hr, deriv_deriv_euclidRotHelixGeneral hr,
    cross3_cylVec]
  congr 1 <;> ring

private lemma norm_cross_deriv_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) (θ φ₀ z₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (s : ℝ) :
    ‖toLp 2 (ofLp (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s) ⨯₃
      ofLp (deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s))‖ = Real.cos θ ^ 2 / r := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [cross_deriv_euclidRotHelixGeneral hr.ne', norm_sq_cylVec]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  linear_combination (Real.sin θ * (Real.cos θ ^ 2 / r)) ^ 2 * hσ2 +
    (Real.cos θ ^ 2 / r) ^ 2 * Real.sin_sq_add_cos_sq θ

theorem frenetTorsion_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    (φ₀ z₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (s : ℝ) :
    frenetTorsion (euclidRotHelixGeneral r θ φ₀ z₀ σ) s = σ * (Real.sin θ * Real.cos θ / r) := by
  have hreg : deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_deriv_euclidRotHelixGeneral hr.ne' θ φ₀ z₀ hσ s]; exact one_ne_zero
  have hW_ne : toLp 2 (ofLp (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ) s) ⨯₃
      ofLp (deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_cross_deriv_euclidRotHelixGeneral hr θ φ₀ z₀ hσ s]
    exact div_ne_zero (pow_ne_zero 2 hθ) hr.ne'
  rw [frenetTorsion_eq_inner_crossProduct_div
      (contDiff_euclidRotHelixGeneral r θ φ₀ z₀ σ).contDiffAt
      hreg ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr hW_ne),
    norm_cross_deriv_euclidRotHelixGeneral hr θ φ₀ z₀ hσ s,
    cross_deriv_euclidRotHelixGeneral hr.ne', deriv3_euclidRotHelixGeneral hr.ne', inner_cylVec]
  field_simp [hr.ne', hθ]; ring

theorem frenetTorsion_euclidRotHelix {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : Real.cos θ ≠ 0) (s : ℝ) :
    frenetTorsion (euclidRotHelix r θ) s = Real.sin θ * Real.cos θ / r := by
  rw [euclidRotHelix_eq_general, frenetTorsion_euclidRotHelixGeneral hr hθ 0 0 (by simp) s, one_mul]

/-- Frenet torsion of `euclidRotHelixGeneral r θ φ₀ z₀ σ` for all angles $\theta \in \mathbb{R}$,
including $\cos \theta = 0$ where the curve is a vertical line with zero torsion. -/
theorem frenetTorsion_euclidRotHelixGeneral_all {r : ℝ} (hr : 0 < r) (θ φ₀ z₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (s : ℝ) :
    frenetTorsion (euclidRotHelixGeneral r θ φ₀ z₀ σ) s = σ * (Real.sin θ * Real.cos θ / r) := by
  by_cases hθ : Real.cos θ = 0
  · let γ := euclidRotHelixGeneral r θ φ₀ z₀ σ
    have hacc0 : curveNormalAccel γ s = 0 := by
      rw [curveNormalAccel_of_unitSpeed (contDiff_euclidRotHelixGeneral r θ φ₀ z₀ σ).contDiffAt
        (Filter.Eventually.of_forall (norm_deriv_euclidRotHelixGeneral hr.ne' θ φ₀ z₀ hσ)),
        deriv_deriv_euclidRotHelixGeneral hr.ne', hθ]
      ext i; fin_cases i <;> simp [cylVec]
    have hN0 : principalNormal γ s = 0 := by rw [principalNormal_def, hacc0, smul_zero]
    rw [frenetTorsion_def, hN0, inner_zero_right, mul_zero, hθ]
    ring
  · exact frenetTorsion_euclidRotHelixGeneral hr hθ φ₀ z₀ hσ s

theorem isUnitSpeedHelix_euclidRotHelixGeneral {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    (φ₀ z₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    IsUnitSpeedHelix (euclidRotHelixGeneral r θ φ₀ z₀ σ)
      (Real.cos θ ^ 2 / r) (σ * (Real.sin θ * Real.cos θ / r)) :=
  isUnitSpeedHelix_iff.mpr
    ⟨div_pos (sq_pos_of_ne_zero hθ) hr, contDiff_euclidRotHelixGeneral r θ φ₀ z₀ σ,
      norm_deriv_euclidRotHelixGeneral hr.ne' θ φ₀ z₀ hσ,
      frenetCurvature_euclidRotHelixGeneral hr θ φ₀ z₀ hσ,
      frenetTorsion_euclidRotHelixGeneral hr hθ φ₀ z₀ hσ⟩

theorem isUnitSpeedHelix_euclidRotHelix {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    IsUnitSpeedHelix (euclidRotHelix r θ) (Real.cos θ ^ 2 / r) (Real.sin θ * Real.cos θ / r) := by
  rw [euclidRotHelix_eq_general, ← one_mul (Real.sin θ * Real.cos θ / r)]
  exact isUnitSpeedHelix_euclidRotHelixGeneral hr hθ 0 0 (by simp)

theorem euclidRotHelixGeneral_mem_cylinder (r θ φ₀ z₀ σ s : ℝ) :
    ((euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 0) ^ 2 +
      ((euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 1) ^ 2 = r ^ 2 := by
  simp only [euclidRotHelixGeneral, ofLp_toLp, Matrix.cons_val]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (φ₀ + Real.cos θ / r * s)

theorem euclidRotHelix_mem_cylinder (r θ s : ℝ) :
    ((euclidRotHelix r θ s).ofLp 0) ^ 2 + ((euclidRotHelix r θ s).ofLp 1) ^ 2 = r ^ 2 := by
  rw [euclidRotHelix_eq_general]; exact euclidRotHelixGeneral_mem_cylinder r θ 0 0 1 s

theorem deriv_deriv_euclidRotHelixGeneral_eq_radial {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ) :
    deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s =
      (-(Real.cos θ / r) ^ 2) •
        toLp 2 ![(euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 0,
          (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 1, 0] := by
  rw [deriv_deriv_euclidRotHelixGeneral hr]; ext i; fin_cases i
  · simp only [cylVec, euclidRotHelixGeneral, PiLp.smul_apply, smul_eq_mul, ofLp_toLp,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val, zero_mul, sub_zero]; field_simp [hr]
  · simp only [cylVec, euclidRotHelixGeneral, PiLp.smul_apply, smul_eq_mul, ofLp_toLp,
      Fin.mk_one, Fin.isValue, Matrix.cons_val, zero_mul, add_zero]; field_simp [hr]
  · simp [cylVec]

/-- Every general helix `euclidRotHelixGeneral r θ φ₀ z₀ σ` is a geodesic on the circular cylinder
$x^2 + y^2 = r^2$: its acceleration $\gamma''(s)$ is orthogonal to every tangent vector $v$ to the
cylinder at $\gamma(s)$. -/
theorem euclidRotHelixGeneral_cylinder_geodesic {r : ℝ} (hr : r ≠ 0) (θ φ₀ z₀ σ s : ℝ)
    (v : ℝ³)
    (hv : (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 0 * v.ofLp 0 +
      (euclidRotHelixGeneral r θ φ₀ z₀ σ s).ofLp 1 * v.ofLp 1 = 0) :
    ⟪deriv (deriv (euclidRotHelixGeneral r θ φ₀ z₀ σ)) s, v⟫ = 0 := by
  rw [deriv_deriv_euclidRotHelixGeneral_eq_radial hr, real_inner_smul_left]
  have hv_eq : v = toLp 2 ![v.ofLp 0, v.ofLp 1, v.ofLp 2] := by ext i; fin_cases i <;> rfl
  rw [hv_eq, inner_toLp_vec3]; dsimp only [ofLp_toLp, Matrix.cons_val]
  linear_combination -(Real.cos θ / r) ^ 2 * hv

theorem euclidRotHelix_cylinder_geodesic {r : ℝ} (hr : r ≠ 0) (θ s : ℝ) (v : ℝ³)
    (hv : (euclidRotHelix r θ s).ofLp 0 * v.ofLp 0 + (euclidRotHelix r θ s).ofLp 1 * v.ofLp 1 = 0) :
    ⟪deriv (deriv (euclidRotHelix r θ)) s, v⟫ = 0 := by
  rw [euclidRotHelix_eq_general] at hv ⊢
  exact euclidRotHelixGeneral_cylinder_geodesic hr θ 0 0 1 s v hv

theorem euclidRotHelix_pitch {r : ℝ} (hr : r ≠ 0) {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    let s₁ := 2 * Real.pi * r / Real.cos θ
    (euclidRotHelix r θ s₁).ofLp 0 = (euclidRotHelix r θ 0).ofLp 0 ∧
      (euclidRotHelix r θ s₁).ofLp 1 = (euclidRotHelix r θ 0).ofLp 1 ∧
      (euclidRotHelix r θ s₁).ofLp 2 - (euclidRotHelix r θ 0).ofLp 2 =
        2 * Real.pi * r * Real.tan θ := by
  dsimp only
  have harg : Real.cos θ / r * (2 * Real.pi * r / Real.cos θ) = 2 * Real.pi := by
    field_simp [hr, hθ]
  refine ⟨by simp [harg], by simp [harg], ?_⟩
  simp only [euclidRotHelix_apply_two, zero_mul, sub_zero, Real.tan_eq_sin_div_cos]
  field_simp [hθ]

theorem euclidRotHelix_zero_specialization {r : ℝ} (hr : 0 < r) (s : ℝ) :
    euclidRotHelix r 0 s = toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r), 0] ∧
      frenetCurvature (euclidRotHelix r 0) s = 1 / r ∧
      frenetTorsion (euclidRotHelix r 0) s = 0 :=
  ⟨by ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm],
   by rw [frenetCurvature_euclidRotHelix hr 0 s]; simp,
   by rw [frenetTorsion_euclidRotHelix hr (by simp) s]; simp⟩

theorem euclidRotHelixGeneral_zero_specialization {r : ℝ} (hr : 0 < r) (c s : ℝ) :
    euclidRotHelixGeneral r 0 0 c 1 s = toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r), c] ∧
      frenetCurvature (euclidRotHelixGeneral r 0 0 c 1) s = 1 / r ∧
      frenetTorsion (euclidRotHelixGeneral r 0 0 c 1) s = 0 :=
  ⟨by ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm],
   by rw [frenetCurvature_euclidRotHelixGeneral hr 0 0 c (by simp) s]; simp,
   by rw [frenetTorsion_euclidRotHelixGeneral hr (by simp) 0 c (by simp) s]; simp⟩

/-! ### Classification Theorem -/

/-- **Theorem `\ref{te01}` (Forward classification)**: a general helix $\gamma$ on $(a, b)$
($a < b$) for $W = -y\partial_x + x\partial_y$ with angle $\theta$ either lies on the $z$-axis
$\{x = 0, y = 0\}$ or is parametrized on $(a, b)$ by `euclidRotHelixGeneral r θ φ₀ z₀ σ`. -/
theorem theorem_te01_classification {γ : ℝ → ℝ³} {a b θ : ℝ} (hab : a < b)
    (hhel : IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ) :
    (∀ s ∈ Ioo a b, (γ s).ofLp 0 = 0 ∧ (γ s).ofLp 1 = 0) ∨
      ∃ r > 0, ∃ φ₀ z₀ : ℝ, ∃ σ ∈ ({-1, 1} : Set ℝ),
        ∀ s ∈ Ioo a b, γ s = euclidRotHelixGeneral r θ φ₀ z₀ σ s := by
  rcases hhel with ⟨hcd, hspd, ⟨r, hr0, hr_norm⟩, hang⟩
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let x : ℝ → ℝ := fun s ↦ (γ s).ofLp 0
  let y : ℝ → ℝ := fun s ↦ (γ s).ofLp 1
  let z : ℝ → ℝ := fun s ↦ (γ s).ofLp 2
  have hxy_sq : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = r ^ 2 := fun s hs ↦ by
    have h1 : ‖rotKillingZ (γ s)‖ ^ 2 = r ^ 2 := by rw [hr_norm s hs]
    rw [rotKillingZ, norm_sq_toLp_vec3] at h1; dsimp [x, y]; linarith
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · left; intro s hs
    have h0 := hxy_sq s hs; rw [zero_pow two_ne_zero] at h0
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x s), sq_nonneg (y s)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x s), sq_nonneg (y s)])⟩
  · right
    have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ γ s := fun s hs ↦
      (hcd.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)
    have hc_has (i : Fin 3) (s : ℝ) (hs : s ∈ Ioo a b) :
        HasDerivAt (fun t ↦ (γ t).ofLp i) (deriv (fun t ↦ (γ t).ofLp i) s) s :=
      hasDerivAt_coord_of_differentiableAt (hdiff s hs) i
    have horth_xy := inner_xy_deriv_eq_zero_of_sq_const (hc_has 0) (hc_has 1) hxy_sq
    have hang_xy : ∀ s ∈ Ioo a b, -y s * deriv x s + x s * deriv y s = r * Real.cos θ :=
      fun s hs ↦ by
        have ha := hang s hs; rw [hr_norm s hs] at ha
        have hd_eq : deriv γ s = toLp 2 ![deriv x s, deriv y s, deriv z s] := by
          ext i; fin_cases i <;> simp [x, y, z, deriv_coord_of_differentiableAt (hdiff s hs)]
        rw [hd_eq, rotKillingZ, inner_toLp_vec3] at ha; dsimp [x, y] at ha ⊢; linarith
    let freq : ℝ := Real.cos θ / r
    have hxy_ode : ∀ s ∈ Ioo a b, deriv x s = -freq * y s ∧ deriv y s = freq * x s := fun s hs ↦ by
      have hmx : r ^ 2 * deriv x s = -r * Real.cos θ * y s := by
        linear_combination x s * horth_xy s hs - y s * hang_xy s hs - deriv x s * hxy_sq s hs
      have hmy : r ^ 2 * deriv y s = r * Real.cos θ * x s := by
        linear_combination y s * horth_xy s hs + x s * hang_xy s hs - deriv y s * hxy_sq s hs
      dsimp [freq]; field_simp [hr_pos.ne']
      exact ⟨mul_right_cancel₀ hr_pos.ne' (by linear_combination hmx),
        mul_right_cancel₀ hr_pos.ne' (by linear_combination hmy)⟩
    let u : ℝ → ℝ := fun s ↦ x s * Real.cos (freq * s) + y s * Real.sin (freq * s)
    let v : ℝ → ℝ := fun s ↦ -x s * Real.sin (freq * s) + y s * Real.cos (freq * s)
    have harg_has : ∀ s, HasDerivAt (fun t ↦ freq * t) freq s := fun s ↦ by
      simpa using (hasDerivAt_id s).const_mul freq
    have hu_has : ∀ s ∈ Ioo a b, HasDerivAt u 0 s := fun s hs ↦ by
      refine (((hc_has 0 s hs).mul ((Real.hasDerivAt_cos (freq * s)).comp s (harg_has s))).add
        ((hc_has 1 s hs).mul ((Real.hasDerivAt_sin (freq * s)).comp s (harg_has s)))).congr_deriv ?_
      dsimp only [Function.comp_apply]; rw [(hxy_ode s hs).1, (hxy_ode s hs).2]; ring
    have hv_has : ∀ s ∈ Ioo a b, HasDerivAt v 0 s := fun s hs ↦ by
      refine ((((hc_has 0 s hs).neg).mul ((Real.hasDerivAt_sin (freq * s)).comp s (harg_has s))).add
        ((hc_has 1 s hs).mul ((Real.hasDerivAt_cos (freq * s)).comp s (harg_has s)))).congr_deriv ?_
      dsimp only [Pi.neg_apply, Function.comp_apply]; rw [(hxy_ode s hs).1, (hxy_ode s hs).2]; ring
    let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have huv_sq : (u s₀ / r) ^ 2 + (v s₀ / r) ^ 2 = 1 := by
      have hid : u s₀ ^ 2 + v s₀ ^ 2 = x s₀ ^ 2 + y s₀ ^ 2 := by
        dsimp [u, v]
        linear_combination (x s₀ ^ 2 + y s₀ ^ 2) * Real.cos_sq_add_sin_sq (freq * s₀)
      field_simp [hr_pos.ne']; linarith [hxy_sq s₀ hs₀]
    obtain ⟨φ₀, hcosφ₀, hsinφ₀⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one huv_sq
    have hu₀ : u s₀ = r * Real.cos φ₀ := by rw [hcosφ₀]; field_simp [hr_pos.ne']
    have hv₀ : v s₀ = r * Real.sin φ₀ := by rw [hsinφ₀]; field_simp [hr_pos.ne']
    have hxy_sol : ∀ s ∈ Ioo a b,
        x s = r * Real.cos (φ₀ + freq * s) ∧ y s = r * Real.sin (φ₀ + freq * s) := fun s hs ↦ by
      have h1 := (eq_of_hasDerivAt_zero_on_Ioo hu_has hs hs₀).trans hu₀
      have h2 := (eq_of_hasDerivAt_zero_on_Ioo hv_has hs hs₀).trans hv₀
      dsimp [u, v] at h1 h2; rw [Real.cos_add, Real.sin_add]
      refine ⟨?_, ?_⟩
      · linear_combination Real.cos (freq * s) * h1 - Real.sin (freq * s) * h2 -
          x s * Real.cos_sq_add_sin_sq (freq * s)
      · linear_combination Real.sin (freq * s) * h1 + Real.cos (freq * s) * h2 -
          y s * Real.cos_sq_add_sin_sq (freq * s)
    have hdz_sq : ∀ s ∈ Ioo a b, deriv z s ^ 2 = Real.sin θ ^ 2 := fun s hs ↦ by
      have h1 : ‖deriv γ s‖ ^ 2 = 1 := by rw [hspd s hs, one_pow]
      have hd_eq : deriv γ s = toLp 2 ![deriv x s, deriv y s, deriv z s] := by
        ext i; fin_cases i <;> simp [x, y, z, deriv_coord_of_differentiableAt (hdiff s hs)]
      rw [hd_eq, norm_sq_toLp_vec3, (hxy_ode s hs).1, (hxy_ode s hs).2] at h1
      have hfr : freq ^ 2 * r ^ 2 = Real.cos θ ^ 2 := by dsimp [freq]; field_simp [hr_pos.ne']
      linear_combination h1 - freq ^ 2 * hxy_sq s hs - hfr - Real.cos_sq_add_sin_sq θ
    have hdz_cont : ContinuousOn (deriv z) (Ioo a b) := by
      have hd_cd := hcd.deriv_of_isOpen hopen (m := 1) (by norm_num)
      exact (((continuous_apply 2).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))).comp_continuousOn
        (hd_cd.continuousOn)).congr fun s hs ↦ deriv_coord_of_differentiableAt (hdiff s hs) 2
    obtain ⟨σ, hσ, hdz_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo hab hdz_cont hdz_sq
    let g : ℝ → ℝ := fun s ↦ z s - σ * (s * Real.sin θ)
    have hg_has : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦ by
      have hlin : HasDerivAt (fun t ↦ σ * (t * Real.sin θ)) (σ * Real.sin θ) s := by
        simpa using ((hasDerivAt_id s).mul_const (Real.sin θ)).const_mul σ
      refine ((hc_has 2 s hs).sub hlin).congr_deriv ?_; rw [hdz_eq s hs, sub_self]
    refine ⟨r, hr_pos, φ₀, g s₀, σ, hσ, fun s hs ↦ ?_⟩
    have hz_sol : z s = g s₀ + σ * (s * Real.sin θ) := by
      have hg := eq_of_hasDerivAt_zero_on_Ioo hg_has hs hs₀; dsimp [g] at hg ⊢; linarith
    ext i; fin_cases i <;> [exact (hxy_sol s hs).1; exact (hxy_sol s hs).2; exact hz_sol]

/-- **Theorem `\ref{te01}` (Full equivalence)**: a $C^3$ unit-speed curve $\gamma$ on $(a, b)$
($a < b$) is a general helix for $W = -y\partial_x + x\partial_y$ with angle $\theta$ if and
only if either $\gamma$ lies on the $z$-axis $\{x = 0, y = 0\}$ or $\gamma$ agrees on $(a, b)$
with `euclidRotHelixGeneral r θ φ₀ z₀ σ` for some $r > 0$, $\varphi_0, z_0 \in \mathbb{R}$, and
$\sigma \in \{-1, 1\}$. -/
theorem theorem_te01_iff {γ : ℝ → ℝ³} {a b θ : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 3 γ (Ioo a b)) (hspd : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1) :
    IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ ↔
      (∀ s ∈ Ioo a b, (γ s).ofLp 0 = 0 ∧ (γ s).ofLp 1 = 0) ∨
        ∃ r > 0, ∃ φ₀ z₀ : ℝ, ∃ σ ∈ ({-1, 1} : Set ℝ),
          ∀ s ∈ Ioo a b, γ s = euclidRotHelixGeneral r θ φ₀ z₀ σ s := by
  refine ⟨theorem_te01_classification hab, fun h ↦ ?_⟩
  rcases h with hz | ⟨r, hr, φ₀, z₀, σ, hσ, heq⟩
  · have hW0 : ∀ s ∈ Ioo a b, rotKillingZ (γ s) = 0 := fun s hs ↦ by
      obtain ⟨hx0, hy0⟩ := hz s hs; ext i; fin_cases i <;> simp [rotKillingZ, hx0, hy0]
    exact ⟨hcd, hspd, ⟨0, le_rfl, fun s hs ↦ by simp [hW0 s hs]⟩, fun s hs ↦ by simp [hW0 s hs]⟩
  · rcases isGeneralHelixForFieldOn_euclidRotHelixGeneral hr θ φ₀ z₀ hσ (Ioo a b) with
      ⟨_, _, ⟨r', hr'0, hr'⟩, hang'⟩
    refine ⟨hcd, hspd, ⟨r', hr'0, fun s hs ↦ by rw [heq s hs]; exact hr' s hs⟩, fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[nhds s] euclidRotHelixGeneral r θ φ₀ z₀ σ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
    rw [hev.deriv_eq, heq s hs]; exact hang' s hs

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
  ext i; fin_cases i <;> simp [transKillingZ, hx0, hy0, ← hzs, z]

/-- **Theorem `\ref{te01}` (Explicit parametrization, curvature, and torsion)**: a general helix
$\gamma$ on $(a, b)$ ($a < b$) for $W = -y\partial_x + x\partial_y$ with angle $\theta$ either
lies on the $z$-axis $\{x = 0, y = 0\}$ with $\kappa = \tau = 0$, or is parametrized on $(a, b)$
by `euclidRotHelixGeneral r θ φ₀ z₀ σ` with $\kappa = \cos^2 \theta / r$ and
$\tau = \sigma \sin \theta \cos \theta / r$. -/
theorem theorem_te01_curvature_torsion {γ : ℝ → ℝ³} {a b θ : ℝ} (hab : a < b)
    (hhel : IsGeneralHelixForFieldOn γ rotKillingZ (Ioo a b) θ) :
    ((∀ s ∈ Ioo a b, (γ s).ofLp 0 = 0 ∧ (γ s).ofLp 1 = 0) ∧
        ∀ s ∈ Ioo a b, frenetCurvature γ s = 0 ∧ frenetTorsion γ s = 0) ∨
      ∃ r > 0, ∃ φ₀ z₀ : ℝ, ∃ σ ∈ ({-1, 1} : Set ℝ),
        ∀ s ∈ Ioo a b, γ s = euclidRotHelixGeneral r θ φ₀ z₀ σ s ∧
          frenetCurvature γ s = Real.cos θ ^ 2 / r ∧
          frenetTorsion γ s = σ * (Real.sin θ * Real.cos θ / r) := by
  rcases theorem_te01_classification hab hhel with haxis | ⟨r, hr, φ₀, z₀, σ, hσ, heq⟩
  · left
    refine ⟨haxis, fun s hs ↦ ?_⟩
    obtain ⟨c₀, σ, _, hline⟩ := eq_z_axis_line_of_on_axis hab hhel.1 hhel.2.1 haxis
    have hev : γ =ᶠ[nhds s] fun t ↦ c₀ • transKillingZ + (σ * t) • transKillingZ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ by rw [hline t ht, add_smul]
    rw [frenetCurvature_congr_of_eventuallyEq hev, frenetTorsion_congr_of_eventuallyEq hev]
    exact frenet_affine_line (c₀ • transKillingZ) transKillingZ σ s
  · right
    refine ⟨r, hr, φ₀, z₀, σ, hσ, fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[nhds s] euclidRotHelixGeneral r θ φ₀ z₀ σ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
    refine ⟨heq s hs, ?_, ?_⟩
    · rw [frenetCurvature_congr_of_eventuallyEq hev]
      exact frenetCurvature_euclidRotHelixGeneral hr θ φ₀ z₀ hσ s
    · rw [frenetTorsion_congr_of_eventuallyEq hev]
      exact frenetTorsion_euclidRotHelixGeneral_all hr θ φ₀ z₀ hσ s

/-- **Theorem `\ref{te01}` (Existence for all angles)**: for every angle $\theta \in \mathbb{R}$,
there exists a general helix on $\mathbb{R}$ for $W = -y\,\partial_x + x\,\partial_y$ with angle
$\theta$. -/
theorem theorem_te01_exists_all_angles (θ : ℝ) :
    ∃ γ : ℝ → ℝ³, IsGeneralHelixForFieldOn γ rotKillingZ Set.univ θ :=
  ⟨euclidRotHelix 1 θ, isGeneralHelixForFieldOn_euclidRotHelix zero_lt_one θ Set.univ⟩

/-- Unconditional non-degenerate witness for Theorem `\ref{te01}`, Theorem `\ref{te0}`, and the
Section 2 Corollary: the unit-radius circular helix $\gamma(s) = \mathrm{euclidRotHelix}(1, \pi/4)$
is a general helix on $(0, 1)$ for both Killing vector fields $W = -y\partial_x + x\partial_y$
(angle $\pi/4$) and $\partial_z$ (complementary angle $\pi/4$), and is a unit-speed circular
helix with strictly positive curvature $\kappa = 1/2$ and nonzero torsion $\tau = 1/2$. -/
theorem exists_nondegenerate_te01_helix :
    ∃ (γ : ℝ → ℝ³) (θ κ τ : ℝ),
      0 < κ ∧ τ ≠ 0 ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) rotKillingZ ∧
      TauCeti.Manifold.IsKillingField 𝓘(ℝ, ℝ³) (fun _ : ℝ³ ↦ transKillingZ) ∧
      IsGeneralHelixForFieldOn γ rotKillingZ (Ioo 0 1) θ ∧
      IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo 0 1) (Real.pi / 2 - θ) ∧
      IsUnitSpeedHelix γ κ τ ∧
      IsGeneralizedHelixOn γ (Ioo 0 1) := by
  let γ : ℝ → ℝ³ := euclidRotHelix 1 (Real.pi / 4)
  let θ : ℝ := Real.pi / 4
  have hcos : Real.cos θ = √2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin θ = √2 / 2 := Real.sin_pi_div_four
  have hcos_ne : Real.cos θ ≠ 0 := by rw [hcos]; positivity
  have hκ_eq : Real.cos θ ^ 2 / 1 = 1 / 2 := by
    rw [hcos, div_one, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hτ_eq : Real.sin θ * Real.cos θ / 1 = 1 / 2 := by
    rw [hsin, hcos, div_one]; nlinarith [Real.sq_sqrt zero_le_two]
  have htrans : IsGeneralHelixForFieldOn γ (fun _ ↦ transKillingZ) (Ioo 0 1) (Real.pi / 2 - θ) := by
    refine ⟨(contDiff_euclidRotHelix 1 θ).contDiffOn,
      fun s _ ↦ norm_deriv_euclidRotHelix one_ne_zero θ s,
      ⟨1, zero_le_one, fun _ _ ↦ norm_transKillingZ⟩, fun s _ ↦ ?_⟩
    dsimp only [γ]
    rw [euclidRotHelix_eq_general, deriv_euclidRotHelixGeneral one_ne_zero, norm_transKillingZ,
      transKillingZ, Real.cos_pi_div_two_sub]
    simp [cylVec, inner_toLp_vec3, hsin]
  have hunit : IsUnitSpeedHelix γ (1 / 2) (1 / 2) := by
    have hu := isUnitSpeedHelix_euclidRotHelix zero_lt_one hcos_ne
    rwa [hκ_eq, hτ_eq] at hu
  exact ⟨γ, θ, 1 / 2, 1 / 2, by norm_num, by norm_num, isKillingField_rotKillingZ,
    isKillingField_transKillingZ,
    isGeneralHelixForFieldOn_euclidRotHelix zero_lt_one θ (Ioo 0 1),
    htrans, hunit, htrans.isGeneralizedHelixOn norm_transKillingZ⟩

/-- Counterexample showing that at `r = 2, θ = 0`, the unscaled period `s = 2π / cos θ`
printed in Section 2 (`helix-space-for-arxiv.tex:125`) does not return to the starting
`(x, y)`-projection (missing the radius factor `r` in `s₁ = 2π r / cos θ`). -/
theorem erratum_te01_pitch_period_counterexample :
    (euclidRotHelix 2 0 (2 * Real.pi / Real.cos 0)).ofLp 0 ≠
      (euclidRotHelix 2 0 0).ofLp 0 := by
  simp only [euclidRotHelix_apply_zero, Real.cos_zero, div_one, mul_zero]
  rw [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.cos_pi]
  norm_num

end Papers.arxiv_2507_12861

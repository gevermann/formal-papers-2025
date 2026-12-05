module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.StarDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3 (Similarity ODE Core): Profile, Uniqueness, and PDE Reduction (`arXiv:2501.08746`)

Formalizes the similarity ODE theory (`main.tex:637-703`) under standard Lean axioms:
1. Derivatives and ODE satisfaction for `similarityBasisPhi` (`hasDerivAt_similarityBasisPhi`,
   `similarityBasisPhi_ode`) and `similarityFuncT` (`hasDerivAt_similarityFuncT`,
   `similarityFuncT_ode`), plus `similarity_ode_unique_on_Icc`.
2. Similarity PDE reduction (`similarity_partialSpace`, `similarity_partialSpace2`,
   `similarity_partialTime`, `similarity_heat_eq_iff_ode`) and
   `isProblemP1Solution_similarity_to_ode`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### 1. Fundamental Solution and Uniqueness of the Similarity ODE -/

private theorem hasStrictDerivAt_similarityBasisPhi (η : ℝ) :
    HasStrictDerivAt similarityBasisPhi (Real.sqrt Real.pi * erf η) η := by
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
      (Real.exp (-η ^ 2) * -(2 * η ^ (2 - 1))) η := ((hasStrictDerivAt_pow 2 η).neg).exp
  have h2 : HasStrictDerivAt (fun x : ℝ ↦ Real.sqrt Real.pi * x) (Real.sqrt Real.pi * 1) η :=
    (hasStrictDerivAt_id η).const_mul (Real.sqrt Real.pi)
  convert h1.add (h2.mul (hasStrictDerivAt_erf η)) using 1
  · exact similarityBasisPhi_def
  · field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring

/-- Derivative of the fundamental similarity profile `Φ(η) = exp(-η^2) + √π * η * erf(η)`. -/
theorem hasDerivAt_similarityBasisPhi (η : ℝ) :
    HasDerivAt similarityBasisPhi (Real.sqrt Real.pi * erf η) η :=
  (hasStrictDerivAt_similarityBasisPhi η).hasDerivAt

/-- Formula for `deriv similarityBasisPhi`. -/
theorem deriv_similarityBasisPhi (η : ℝ) : deriv similarityBasisPhi η = Real.sqrt Real.pi * erf η :=
  (hasDerivAt_similarityBasisPhi η).deriv

/-- Second derivative of the fundamental similarity profile `Φ`. -/
theorem hasDerivAt_deriv_similarityBasisPhi (η : ℝ) :
    HasDerivAt (deriv similarityBasisPhi) (2 * Real.exp (-η ^ 2)) η := by
  rw [show deriv similarityBasisPhi = fun x ↦ Real.sqrt Real.pi * erf x from
    funext deriv_similarityBasisPhi]
  exact ((hasDerivAt_erf η).const_mul (Real.sqrt Real.pi)).congr_deriv
    (by field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos])

/-- Formula for the second derivative of `similarityBasisPhi`. -/
theorem deriv2_similarityBasisPhi (η : ℝ) :
    deriv (deriv similarityBasisPhi) η = 2 * Real.exp (-η ^ 2) :=
  (hasDerivAt_deriv_similarityBasisPhi η).deriv

/-- The fundamental profile `Φ` satisfies `Φ''(η) + 2η Φ'(η) - 2Φ(η) = 0`. -/
theorem similarityBasisPhi_ode (η : ℝ) :
    deriv (deriv similarityBasisPhi) η +
      2 * η * deriv similarityBasisPhi η - 2 * similarityBasisPhi η = 0 := by
  rw [deriv2_similarityBasisPhi, deriv_similarityBasisPhi, similarityBasisPhi_apply]; ring

/-- Evaluation of `similarityBasisPhi` at `0`. -/
theorem similarityBasisPhi_zero : similarityBasisPhi 0 = 1 := by
  rw [similarityBasisPhi_apply]; simp [erf_zero]

private theorem deriv_similarityBasisPhi_zero : deriv similarityBasisPhi 0 = 0 := by
  rw [deriv_similarityBasisPhi, erf_zero, mul_zero]

/-- Strict derivative of the general similarity profile `similarityFuncT A B`. -/
theorem hasStrictDerivAt_similarityFuncT (A B η : ℝ) :
    HasStrictDerivAt (similarityFuncT A B) (A * Real.sqrt Real.pi * erf η + B) η := by
  convert ((hasStrictDerivAt_similarityBasisPhi η).const_mul A).add
    ((hasStrictDerivAt_id η).const_mul B) using 1
  · exact similarityFuncT_def A B
  · ring

/-- First derivative of the general similarity profile `T(η) = A Φ(η) + B η`. -/
theorem hasDerivAt_similarityFuncT (A B η : ℝ) :
    HasDerivAt (similarityFuncT A B) (A * Real.sqrt Real.pi * erf η + B) η :=
  (hasStrictDerivAt_similarityFuncT A B η).hasDerivAt

/-- Formula for `deriv (similarityFuncT A B)`. -/
theorem deriv_similarityFuncT (A B η : ℝ) :
    deriv (similarityFuncT A B) η = A * Real.sqrt Real.pi * erf η + B :=
  (hasDerivAt_similarityFuncT A B η).deriv

/-- Differentiability of `similarityFuncT A B`. -/
theorem differentiable_similarityFuncT (A B : ℝ) : Differentiable ℝ (similarityFuncT A B) :=
  fun η ↦ (hasDerivAt_similarityFuncT A B η).differentiableAt

/-- Second derivative of `similarityFuncT A B`. -/
theorem hasDerivAt_deriv_similarityFuncT (A B η : ℝ) :
    HasDerivAt (deriv (similarityFuncT A B)) (2 * A * Real.exp (-η ^ 2)) η := by
  rw [show deriv (similarityFuncT A B) = fun x ↦ A * Real.sqrt Real.pi * erf x + B from
    funext (deriv_similarityFuncT A B)]
  exact (((hasDerivAt_erf η).const_mul (A * Real.sqrt Real.pi)).add_const B).congr_deriv
    (by field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos])

/-- Formula for the second derivative of `similarityFuncT A B`. -/
theorem deriv2_similarityFuncT (A B η : ℝ) :
    deriv (deriv (similarityFuncT A B)) η = 2 * A * Real.exp (-η ^ 2) :=
  (hasDerivAt_deriv_similarityFuncT A B η).deriv

/-- Differentiability of `deriv (similarityFuncT A B)`. -/
theorem differentiable_deriv_similarityFuncT (A B : ℝ) :
    Differentiable ℝ (deriv (similarityFuncT A B)) :=
  fun η ↦ (hasDerivAt_deriv_similarityFuncT A B η).differentiableAt

/-- The general profile `similarityFuncT A B` solves the similarity ODE everywhere on `ℝ`. -/
theorem similarityFuncT_ode (A B η : ℝ) :
    deriv (deriv (similarityFuncT A B)) η +
      2 * η * deriv (similarityFuncT A B) η - 2 * similarityFuncT A B η = 0 := by
  rw [deriv2_similarityFuncT, deriv_similarityFuncT, similarityFuncT_apply,
    similarityBasisPhi_apply]; ring

/-- Evaluation of `similarityFuncT A B` at `0`. -/
theorem similarityFuncT_zero (A B : ℝ) : similarityFuncT A B 0 = A := by
  rw [similarityFuncT_apply, similarityBasisPhi_zero]; ring

/-- Evaluation of `deriv (similarityFuncT A B)` at `0`. -/
theorem deriv_similarityFuncT_zero (A B : ℝ) : deriv (similarityFuncT A B) 0 = B := by
  rw [deriv_similarityFuncT, erf_zero]; ring

/-- Uniqueness of solutions to the similarity ODE on `[0, γ]`. -/
theorem similarity_ode_unique_on_Icc {T : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hT_cont : ContinuousOn T (Icc 0 γ)) (hT_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η)
    (hT'_cont : ContinuousOn (deriv T) (Icc 0 γ))
    (hT'_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ (deriv T) η)
    (hode : ∀ η, 0 < η → η < γ → deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0) :
    ∃ B : ℝ, (∀ η ∈ Icc 0 γ, T η = similarityFuncT (T 0) B η) ∧
      (∀ η ∈ Icc 0 γ, deriv T η = deriv (similarityFuncT (T 0) B) η) := by
  let F : ℝ → ℝ := fun η ↦ Real.exp (η ^ 2) * (η * deriv T η - T η)
  have hF_cont : ContinuousOn F (Icc 0 γ) := (Real.continuous_exp.comp
    (continuous_pow 2)).continuousOn.mul ((continuousOn_id.mul hT'_cont).sub hT_cont)
  have hF_deriv : ∀ η ∈ Ioo 0 γ, HasDerivAt F 0 η := fun η hη ↦ by
    refine (((hasDerivAt_pow 2 η).exp.mul (((hasDerivAt_id' η).mul
      (hT'_diff η hη).hasDerivAt).sub (hT_diff η hη).hasDerivAt))).congr_deriv ?_
    calc Real.exp (η ^ 2) * (2 * η ^ (2 - 1)) * (η * deriv T η - T η) +
          Real.exp (η ^ 2) * (1 * deriv T η + η * deriv (deriv T) η - deriv T η)
        = η * Real.exp (η ^ 2) * (deriv (deriv T) η + 2 * η * deriv T η - 2 * T η) := by ring
      _ = 0 := by rw [hode η hη.1 hη.2, mul_zero]
  have hF_const : ∀ η ∈ Icc 0 γ, F η = -T 0 := fun η hη ↦ by
    rcases eq_or_lt_of_le hη.1 with rfl | hηpos
    · simp [F]
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hηpos
        (hF_cont.mono (Icc_subset_Icc_right hη.2))
        (fun x hx ↦ hF_deriv x (Ioo_subset_Ioo_right hη.2 hx))
      have hF0 : F 0 = -T 0 := by simp [F]
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hηpos.ne')]
  let R : ℝ → ℝ := fun η ↦ T η - T 0 * similarityBasisPhi η
  have hR_cont : ContinuousOn R (Icc 0 γ) := hT_cont.sub
    ((continuous_iff_continuousAt.mpr fun η ↦ (hasDerivAt_similarityBasisPhi η).continuousAt
      ).continuousOn.const_mul (T 0))
  let Q : ℝ → ℝ := fun η ↦ R η / η
  have hQ_deriv : ∀ η ∈ Ioo 0 γ, HasDerivAt Q 0 η := fun η hη ↦ by
    have hRd : HasDerivAt R (deriv T η - T 0 * (Real.sqrt Real.pi * erf η)) η :=
      (hT_diff η hη).hasDerivAt.sub ((hasDerivAt_similarityBasisPhi η).const_mul (T 0))
    refine (hRd.div (hasDerivAt_id' η) hη.1.ne').congr_deriv ?_
    have hmul := congrArg (fun u ↦ Real.exp (-η ^ 2) * u) (hF_const η ⟨hη.1.le, hη.2.le⟩)
    dsimp only [F] at hmul
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    rw [show (deriv T η - T 0 * (Real.sqrt Real.pi * erf η)) * η - R η * 1 = 0 by
      dsimp only [R]; rw [similarityBasisPhi_apply]; linarith, zero_div]
  let B : ℝ := Q γ
  have hT_eq : ∀ η ∈ Icc 0 γ, T η = similarityFuncT (T 0) B η := fun η hη ↦ by
    rcases eq_or_lt_of_le hη.1 with rfl | hηpos
    · rw [similarityFuncT_zero]
    · have hQ_eq : Q η = B := by
        rcases eq_or_lt_of_le hη.2 with rfl | hηlt
        · rfl
        · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) hηlt
            ((hR_cont.mono (Icc_subset_Icc_left hηpos.le)).div continuousOn_id
              fun x hx ↦ (lt_of_lt_of_le hηpos hx.1).ne')
            (fun x hx ↦ hQ_deriv x (Ioo_subset_Ioo_left hηpos.le hx))
          linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hηlt.ne')]
      have hRη := congrArg (fun u ↦ u * η) hQ_eq
      dsimp only [Q, R] at hRη; rw [div_mul_cancel₀ _ hηpos.ne'] at hRη
      rw [similarityFuncT_apply]; linarith
  refine ⟨B, hT_eq, EqOn.of_subset_closure (fun η hη ↦
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 γ, isOpen_Ioo.mem_nhds hη,
      fun x hx ↦ hT_eq x ⟨hx.1.le, hx.2.le⟩⟩).deriv_eq) hT'_cont
    (differentiable_deriv_similarityFuncT (T 0) B).continuous.continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo hγ.ne])⟩

/-! ### 2. Similarity Transformation PDE Reduction -/

/-- Spatial derivative of `similarityEta ξ t` at `z`. -/
theorem hasDerivAt_similarityEta_space (z t : ℝ) :
    HasDerivAt (fun ξ ↦ similarityEta ξ t) (1 / (2 * Real.sqrt t)) z := by
  rw [show (fun ξ ↦ similarityEta ξ t) = fun ξ ↦ ξ / (2 * Real.sqrt t) from
    funext fun ξ ↦ similarityEta_apply ξ t]
  exact (hasDerivAt_id' z).div_const (2 * Real.sqrt t)

/-- Spatial first derivative under `w(z, t) = 2 √t T(z / (2 √t))`. -/
theorem similarity_partialSpace {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : DifferentiableAt ℝ T (similarityEta z t)) :
    partialSpace (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
      deriv T (similarityEta z t) := by
  rw [partialSpace_apply]
  have hd : deriv (fun ξ ↦ 2 * Real.sqrt t * T (similarityEta ξ t)) z =
      2 * Real.sqrt t * (deriv T (similarityEta z t) * (1 / (2 * Real.sqrt t))) :=
    ((hT.hasDerivAt.comp z (hasDerivAt_similarityEta_space z t)).const_mul (2 * Real.sqrt t)).deriv
  rw [hd]; field_simp [mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne']

private theorem similarity_partialSpace2_nhds {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : ∀ᶠ η in 𝓝 (similarityEta z t), DifferentiableAt ℝ T η)
    (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
      (1 / (2 * Real.sqrt t)) * deriv (deriv T) (similarityEta z t) := by
  rw [partialSpace2_apply]
  have hη := hasDerivAt_similarityEta_space z t
  have hev : deriv (fun ξ ↦ 2 * Real.sqrt t * T (similarityEta ξ t)) =ᶠ[𝓝 z]
      deriv T ∘ fun ξ ↦ similarityEta ξ t := by
    filter_upwards [hη.continuousAt.tendsto.eventually hT] with ξ hξ
    rw [← partialSpace_apply (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ))]
    exact similarity_partialSpace ht hξ
  rw [hev.deriv_eq, (hT'.hasDerivAt.comp z hη).deriv]; ring

/-- Spatial second derivative under `w(z, t) = 2 √t T(z / (2 √t))`. -/
theorem similarity_partialSpace2 {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t) (hT : Differentiable ℝ T)
    (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
      (1 / (2 * Real.sqrt t)) * deriv (deriv T) (similarityEta z t) :=
  similarity_partialSpace2_nhds ht (Filter.Eventually.of_forall fun η ↦ hT η) hT'

/-- Time derivative under `w(z, t) = 2 √t T(z / (2 √t))`. -/
theorem similarity_partialTime {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : DifferentiableAt ℝ T (similarityEta z t)) :
    partialTime (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
      (1 / Real.sqrt t) * T (similarityEta z t) -
        (similarityEta z t / Real.sqrt t) * deriv T (similarityEta z t) := by
  rw [partialTime_apply]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h2sqrt_d : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have hη_d : HasDerivAt (fun τ ↦ similarityEta z τ)
      ((0 * (2 * Real.sqrt t) - z * (2 * (1 / (2 * Real.sqrt t)))) / (2 * Real.sqrt t) ^ 2) t := by
    rw [show (fun τ ↦ similarityEta z τ) = fun τ ↦ z / (2 * Real.sqrt τ) from
      funext fun τ ↦ similarityEta_apply z τ]
    exact (hasDerivAt_const t z).div h2sqrt_d (mul_ne_zero two_ne_zero hsqrt_ne)
  have hd : deriv (fun τ ↦ 2 * Real.sqrt τ * T (similarityEta z τ)) t = _ :=
    (h2sqrt_d.mul (hT.hasDerivAt.comp t hη_d)).deriv
  dsimp only [Function.comp_def] at hd
  rw [hd, similarityEta_apply]; field_simp [hsqrt_ne]; ring

private theorem similarity_heat_eq_iff_ode_nhds {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : ∀ᶠ η in 𝓝 (similarityEta z t), DifferentiableAt ℝ T η)
    (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
        partialTime (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t ↔
      deriv (deriv T) (similarityEta z t) +
        2 * similarityEta z t * deriv T (similarityEta z t) - 2 * T (similarityEta z t) = 0 := by
  rw [similarity_partialSpace2_nhds ht hT hT', similarity_partialTime ht hT.self_of_nhds]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  constructor
  · intro h; have hmul := congrArg (fun u ↦ 2 * Real.sqrt t * u) h
    field_simp [hsqrt_ne] at hmul; linarith
  · intro h; field_simp [hsqrt_ne]; linarith

/-- Equivalence between the heat equation `w_{zz} = w_t` and the similarity ODE for `t > 0`. -/
theorem similarity_heat_eq_iff_ode {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : Differentiable ℝ T) (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
        partialTime (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t ↔
      deriv (deriv T) (similarityEta z t) +
        2 * similarityEta z t * deriv T (similarityEta z t) - 2 * T (similarityEta z t) = 0 :=
  similarity_heat_eq_iff_ode_nhds ht (Filter.Eventually.of_forall fun η ↦ hT η) hT'

/-- Derivative of the similarity free boundary `s(t) = 2 γ √t` for `t > 0`. -/
theorem deriv_dirichletSimilarityS (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (dirichletSimilarityS γ) t = γ / Real.sqrt t := by
  rw [dirichletSimilarityS_def, ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * γ)).deriv]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Similarity variable evaluated along the free boundary `z = 2 γ √t`. -/
theorem similarityEta_at_boundary (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityEta (dirichletSimilarityS γ t) t = γ := by
  rw [similarityEta_apply, dirichletSimilarityS_apply]
  field_simp [mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne']

private theorem similarity_eventuallyEq_space_one {γ ξ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t)) (hξ : ξ ∈ Ioo 0 (2 * γ)) :
    (fun ζ ↦ w ζ 1) =ᶠ[𝓝 ξ] fun ζ ↦ 2 * Real.sqrt 1 * T (similarityEta ζ 1) := by
  filter_upwards [isOpen_Ioo.mem_nhds hξ] with ζ (hζ : ζ ∈ Ioo 0 (2 * γ))
  exact hw ζ 1 one_pos hζ.1.le
    (by rw [dirichletSimilarityS_apply, Real.sqrt_one, mul_one]; exact hζ.2.le)

/-- Interior differentiability on `(0, γ)` of a regular similarity profile `T`. -/
theorem similarity_profile_diff_Ioo {L₀ v₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
      (specialMeltingTemp w_m₀) w (dirichletSimilarityS γ)) :
    (∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η) ∧
      (∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ (deriv T) η) := by
  rcases isProblemP1Solution_iff.mp hp1 with ⟨_, _, hw_reg, _⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  have hmem_1 : ∀ η ∈ Ioo 0 γ, (2 * η, (1 : ℝ)) ∈ movingDomain (dirichletSimilarityS γ) :=
    fun η hη ↦ by
      rw [mem_movingDomain_iff, dirichletSimilarityS_apply, Real.sqrt_one, mul_one]
      exact ⟨one_pos, by linarith [hη.1], by linarith [hη.2]⟩
  have hT_Ioo : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η := fun η hη ↦ by
    have hev : T =ᶠ[𝓝 η] fun ζ ↦ (1 / 2 : ℝ) * w (2 * ζ) 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with ζ hζ
      rw [hw (2 * ζ) 1 one_pos (by linarith [hζ.1])
        (by rw [dirichletSimilarityS_apply, Real.sqrt_one, mul_one]; linarith [hζ.2]),
        Real.sqrt_one, similarityEta_apply, Real.sqrt_one]
      rw [show (2 * ζ) / (2 * 1) = ζ by ring]; ring
    exact hev.differentiableAt_iff.mpr (((hw_diff _ (hmem_1 η hη)).1.comp η
      ((hasDerivAt_id' η).const_mul 2).differentiableAt).const_mul _)
  refine ⟨hT_Ioo, fun η hη ↦ ?_⟩
  have h_wz_eq : (fun ξ ↦ partialSpace w ξ 1) =ᶠ[𝓝 (2 * η)] fun ξ ↦ deriv T (ξ / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show 2 * η ∈ Ioo 0 (2 * γ) from
      ⟨by linarith [hη.1], by linarith [hη.2]⟩)] with ξ (hξ : ξ ∈ Ioo 0 (2 * γ))
    rw [partialSpace_apply, (similarity_eventuallyEq_space_one hw hξ).deriv_eq,
      ← partialSpace_apply (fun ζ τ ↦ 2 * Real.sqrt τ * T (similarityEta ζ τ)) ξ 1]
    simpa [similarityEta_apply, Real.sqrt_one] using similarity_partialSpace one_pos (by
      simpa [similarityEta_apply, Real.sqrt_one] using
        hT_Ioo (ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hev_deriv : deriv T =ᶠ[𝓝 η] fun ζ ↦ partialSpace w (2 * ζ) 1 := by
    filter_upwards [((continuous_const_mul 2).continuousAt.tendsto).eventually h_wz_eq] with ζ hζ
    rw [hζ]; congr 1; ring
  exact hev_deriv.differentiableAt_iff.mpr
    ((hw_diff _ (hmem_1 η hη)).2.2.comp η ((hasDerivAt_id' η).const_mul 2).differentiableAt)

/-- Reduction of a regular similarity solution of `(P_1)` to the Dirichlet similarity ODE
boundary-value problem (25a)–(25d) (`main.tex:686-703`). -/
theorem isProblemP1Solution_similarity_to_ode
    {L₀ v₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hT_gamma : DifferentiableAt ℝ T γ)
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ dirichletSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1Solution (specialLatentHeat L₀) (specialFixedFaceTemp v₀)
      (specialMeltingTemp w_m₀) w (dirichletSimilarityS γ)) :
    IsDirichletSimilarityODESolution L₀ v₀ w_m₀ T γ := by
  rcases isProblemP1Solution_iff.mp hp1 with ⟨hs_pos, _, _, h_heat, h_stefan, hws, hw0, _⟩
  obtain ⟨hT_Ioo, hT'_Ioo⟩ := similarity_profile_diff_Ioo hw hp1
  let W : ℝ → ℝ → ℝ := fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)
  have hODE : ∀ η, 0 < η → η < γ →
      deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0 := fun η hη0 hηγ ↦ by
    have hη : η ∈ Ioo 0 γ := ⟨hη0, hηγ⟩
    have h_space_eq : partialSpace2 w (2 * η) 1 = partialSpace2 W (2 * η) 1 := by
      rw [partialSpace2_apply, partialSpace2_apply, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 (2 * γ), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩,
          fun ξ hξ ↦ (similarity_eventuallyEq_space_one hw hξ).deriv_eq⟩).deriv_eq]
    have h_time_eq : partialTime w (2 * η) 1 = partialTime W (2 * η) 1 :=
      partialTime_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (isOpen_Ioi.inter
        ((isOpen_Ioi (a := 2 * η)).preimage (continuous_sqrt.const_mul (2 * γ)))).mem_nhds
        ⟨one_pos, by simp [Real.sqrt_one]; linarith⟩, fun τ hτ ↦ hw (2 * η) τ hτ.1 (by linarith)
        (by rw [dirichletSimilarityS_apply]; exact (mem_preimage.mp hτ.2).le)⟩)
    have hpde := h_heat (2 * η) 1 one_pos (by linarith)
      (by rw [dirichletSimilarityS_apply, Real.sqrt_one, mul_one]; linarith)
    rw [h_space_eq, h_time_eq] at hpde
    have hη_sim : similarityEta (2 * η) 1 = η := by rw [similarityEta_apply, Real.sqrt_one]; ring
    simpa [hη_sim] using (similarity_heat_eq_iff_ode_nhds one_pos
      (by rw [hη_sim]; exact Filter.Eventually.mono (isOpen_Ioo.mem_nhds hη) hT_Ioo)
      (by simpa [hη_sim] using hT'_Ioo η hη)).mp hpde
  have hT'_gamma : deriv T γ = -L₀ * γ := by
    obtain ⟨hd_ws, h_stef⟩ := h_stefan 1 one_pos
    have hs1_pos : 0 < dirichletSimilarityS γ 1 := hs_pos 1 one_pos
    have hW_deriv : HasDerivAt (fun ξ ↦ W ξ 1) (deriv T γ) (dirichletSimilarityS γ 1) := by
      have h_at : DifferentiableAt ℝ T (similarityEta (dirichletSimilarityS γ 1) 1) := by
        simpa [similarityEta_at_boundary γ one_pos] using hT_gamma
      exact ((h_at.hasDerivAt.comp (dirichletSimilarityS γ 1)
        (hasDerivAt_similarityEta_space (dirichletSimilarityS γ 1) 1)).const_mul
        (2 * Real.sqrt 1)).congr_deriv
        (by rw [similarityEta_at_boundary γ one_pos, Real.sqrt_one]; norm_num; ring)
    have h_w_within : HasDerivWithinAt (fun ξ ↦ W ξ 1) (partialSpace w (dirichletSimilarityS γ 1) 1)
        (Icc 0 (dirichletSimilarityS γ 1)) (dirichletSimilarityS γ 1) := by
      rw [partialSpace_apply]; exact hd_ws.hasDerivAt.hasDerivWithinAt.congr_of_mem
        (fun ξ hξ ↦ (hw ξ 1 one_pos hξ.1 hξ.2).symm) ⟨hs1_pos.le, le_rfl⟩
    rw [((uniqueDiffOn_Icc hs1_pos).uniqueDiffWithinAt ⟨hs1_pos.le, le_rfl⟩).eq_deriv _
      hW_deriv.hasDerivWithinAt h_w_within, h_stef, specialLatentHeat_apply,
      deriv_dirichletSimilarityS γ one_pos, Real.sqrt_one]; ring
  have hT_gamma_val : T γ = w_m₀ := by
    have h1 := hws 1 one_pos
    rw [hw (dirichletSimilarityS γ 1) 1 one_pos (hs_pos 1 one_pos).le le_rfl,
      similarityEta_at_boundary γ one_pos, specialMeltingTemp_apply, Real.sqrt_one] at h1; linarith
  have hT_zero_val : T 0 = v₀ := by
    have h1 := hw0 1 one_pos
    rw [hw 0 1 one_pos le_rfl (hs_pos 1 one_pos).le, similarityEta_apply, zero_div,
      specialFixedFaceTemp_apply, Real.sqrt_one] at h1; linarith
  exact isDirichletSimilarityODESolution_iff.mpr ⟨hγ, hODE, hT'_gamma, hT_gamma_val, hT_zero_val⟩

end Papers.arxiv_2501_08746

end

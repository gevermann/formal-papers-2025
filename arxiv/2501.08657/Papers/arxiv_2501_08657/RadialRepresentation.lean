module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.RadialOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial Directional Representation, Convexity, and Extremal Frames

Formalizes radial evaluation, monotonicity/convexity in $\theta^2$, and extremal frame attainment
(`[BGT, Lemma 3.3, Theorem 3.4(i),(iii)]`) for radial functions $u(x) = g(|x|^2)$ in
Galise–Ishii (`arXiv:2501.08657`):

* `exists_frame_first_eq_unit`, `exists_frame_inner_eq_inv_sqrt`: frame constructions via
  Householder reflections.
* `radialDirIntegral`, `radialDirIntegralSq`, `integrableOn_radialDirIntegral`,
  `dirFracOp_radial_eq`: radial representation $I(|x|, \theta)$ for $\mathcal{I}_\xi u(x)$.
* `monotoneOn_radialDirIntegralSq`, `convexOn_radialDirIntegralSq`: monotonicity and convexity of
  $y \mapsto I(r, \sqrt{y})$ on $[0, 1]$.
* `truncFracOpMax_radial`, `frameSumOp_radial_of_first_eq`, `truncFracOpMin_N_radial`,
  `frameSumOp_radial_of_inner_eq_inv_sqrt`, `truncFracOpMin_N_le_truncFracOpMax`: extremal frame
  formulas for $\mathcal{I}^+_k$ and $\mathcal{I}^-_N$ (supporting `main.tex` Propositions
  `\ref{w}`, `\ref{propSubsol}`, `\ref{T49-2}`).

All results are proved under standard Lean axioms. Source discrepancies: none.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Orthonormal frame constructions -/

section FrameConstruction

/-- There exists an orthonormal $k$-frame in $\mathbb{R}^N$ whose first vector equals any
prescribed unit vector `v`. -/
theorem exists_frame_first_eq_unit {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ = 1) :
    ∃ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameVec ξ ⟨0, hk₀⟩ = v := by
  let e : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hkN i) (1 : ℝ)
  have he_orth : Orthonormal ℝ e :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).comp _ (Fin.castLE_injective hkN)
  let R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    Submodule.reflection (ℝ ∙ (e ⟨0, hk₀⟩ - v))ᗮ
  let w : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦ R (e i)
  have hw_orth : Orthonormal ℝ w := he_orth.comp_linearIsometry R.toLinearIsometry
  refine ⟨mkFrame w hw_orth, ?_⟩
  rw [frameVec_mkFrame]
  exact Submodule.reflection_sub (by rw [he_orth.1 ⟨0, hk₀⟩, hv])

/-- There exists an orthonormal $N$-basis in $\mathbb{R}^N$ whose inner product with a given unit
vector `v` equals `1 / Real.sqrt N` on every basis vector. -/
theorem exists_frame_inner_eq_inv_sqrt {N : ℕ} (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ = 1) :
    ∃ ξ : TauCeti.finiteOrthonormalFrame ℝ N N,
      ∀ i : Fin N, inner ℝ v (frameVec ξ i) = 1 / Real.sqrt N := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_orth : Orthonormal ℝ e := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)
  let s : EuclideanSpace ℝ (Fin N) := ∑ i : Fin N, e i
  have hinner_s : ∀ i : Fin N, inner ℝ s (e i) = 1 := fun i ↦ by
    dsimp only [s]
    rw [sum_inner, Finset.sum_eq_single i (fun _ _ hji ↦ he_orth.2 hji)
      (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq, he_orth.1 i, one_pow]
  have hs_norm : ‖s‖ = Real.sqrt N := by
    have hsq : ‖s‖ ^ 2 = (N : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      calc inner ℝ s s = ∑ i : Fin N, inner ℝ s (e i) := by
            nth_rw 2 [show s = ∑ i : Fin N, e i from rfl]; exact inner_sum _ _ _
        _ = (N : ℝ) := by simp [hinner_s]
    rw [← Real.sqrt_sq (norm_nonneg s), hsq]
  let u : EuclideanSpace ℝ (Fin N) := (1 / Real.sqrt N) • s
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hs_norm, one_div_mul_cancel hsqrt_pos.ne']
  let R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    Submodule.reflection (ℝ ∙ (u - v))ᗮ
  let w : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ R (e i)
  have hw_orth : Orthonormal ℝ w := he_orth.comp_linearIsometry R.toLinearIsometry
  refine ⟨mkFrame w hw_orth, fun i ↦ ?_⟩
  have hRu : R u = v := Submodule.reflection_sub (by rw [hu_norm, hv])
  rw [frameVec_mkFrame, ← hRu, R.inner_map_map]
  dsimp only [u]
  rw [real_inner_smul_left, hinner_s i, mul_one]

end FrameConstruction

/-! ### Radial directional integral -/

section RadialIntegral

/-- Radial directional integral $I(r, \theta)$ representing $\mathcal{I}_\xi u(x)$ for
$u(z) = g(|z|^2)$ with $r = |x|$ and $\theta = \langle \hat{x}, \xi \rangle$. -/
@[expose] def radialDirIntegral (s : ℝ) (g : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  fracConst s * r ^ (-2 * s) *
    ∫ u in Set.Ioi (0 : ℝ),
      (g (r ^ 2 * (1 + u ^ 2 + 2 * u * θ)) +
        g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s)

theorem radialDirIntegral_def (s : ℝ) (g : ℝ → ℝ) (r θ : ℝ) :
    radialDirIntegral s g r θ =
      fracConst s * r ^ (-2 * s) *
        ∫ u in Set.Ioi (0 : ℝ),
          (g (r ^ 2 * (1 + u ^ 2 + 2 * u * θ)) +
            g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s) := rfl

/-- Reparameterization $y \mapsto I(r, \sqrt{y})$ of `radialDirIntegral` in $y = \theta^2$. -/
@[expose] def radialDirIntegralSq (s : ℝ) (g : ℝ → ℝ) (r y : ℝ) : ℝ :=
  radialDirIntegral s g r (Real.sqrt y)

theorem radialDirIntegralSq_def (s : ℝ) (g : ℝ → ℝ) (r y : ℝ) :
    radialDirIntegralSq s g r y = radialDirIntegral s g r (Real.sqrt y) := rfl

theorem radialDirIntegral_neg_θ (s : ℝ) (g : ℝ → ℝ) (r θ : ℝ) :
    radialDirIntegral s g r (-θ) = radialDirIntegral s g r θ := by
  rw [radialDirIntegral_def, radialDirIntegral_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show 1 + u ^ 2 + 2 * u * -θ = 1 + u ^ 2 - 2 * u * θ by ring,
    show 1 + u ^ 2 - 2 * u * -θ = 1 + u ^ 2 + 2 * u * θ by ring]
  ring

@[simp]
theorem radialDirIntegralSq_sq (s : ℝ) (g : ℝ → ℝ) (r θ : ℝ) :
    radialDirIntegralSq s g r (θ ^ 2) = radialDirIntegral s g r θ := by
  rw [radialDirIntegralSq_def, Real.sqrt_sq_eq_abs]
  rcases abs_choice θ with h | h
  exacts [congrArg _ h, (congrArg _ h).trans (radialDirIntegral_neg_θ s g r θ)]

private lemma contDiff_one_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) := by
  have heq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun _ ↦ (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).symm
  rw [heq]; exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Extract the radial polynomial growth bound on `g` from `MemGrowthSpaceOn s Ω` applied to
`x ↦ g (‖x‖ ^ 2)`. -/
theorem growth_of_memGrowthSpaceOn_radial {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hu : MemGrowthSpaceOn s Ω (fun x ↦ g (‖x‖ ^ 2))) :
    ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * (1 + Real.sqrt t) ^ α := by
  rcases (memGrowthSpaceOn_iff s Ω _).1 hu with ⟨_, α, hα, C, hC, hbd⟩
  refine ⟨α, hα, C, hC, fun t ht ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin N) := Real.sqrt t • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hx_norm : ‖x‖ = Real.sqrt t := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 ⟨0, hN⟩, mul_one]
  have hbx := hbd x
  rwa [hx_norm, Real.sq_sqrt ht] at hbx

private lemma norm_inv_norm_smul {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

private lemma sqrt_mem_Icc_neg_one_one {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.2 hy.2⟩

private lemma radial_arg_eq (r u θ : ℝ) :
    r ^ 2 * (1 + u ^ 2 + 2 * u * θ) = r ^ 2 * (1 + u ^ 2) + 2 * r ^ 2 * u * θ ∧
    r ^ 2 * (1 + u ^ 2 - 2 * u * θ) = r ^ 2 * (1 + u ^ 2) - 2 * r ^ 2 * u * θ :=
  ⟨by ring, by ring⟩

/-- Integrability of the radial directional integrand on `(0, ∞)` for `s ∈ (0, 1)`,
`θ ∈ [-1, 1]`, `g ∈ C^2`, and sub-`2s` radial growth. -/
theorem integrableOn_radialDirIntegral {s r θ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hbd : ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * (1 + Real.sqrt t) ^ α) :
    IntegrableOn (fun u : ℝ ↦
      (g (r ^ 2 * (1 + u ^ 2 + 2 * u * θ)) +
        g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s))
      (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦
    (g (r ^ 2 * (1 + u ^ 2 + 2 * u * θ)) +
      g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s)
  have hf_meas : Measurable f :=
    (((hg.continuous.comp (by fun_prop)).add (hg.continuous.comp (by fun_prop))).sub
      continuous_const).measurable.div (measurable_id.pow_const _)
  have hint_small : IntegrableOn f (Set.Ioo 0 1) := by
    let p : ℝ → ℝ := fun t ↦ r ^ 2 * (1 + t ^ 2 + 2 * t * θ)
    let h : ℝ → ℝ := fun t ↦ g (p t)
    have hh_cd : ContDiff ℝ 2 h := hg.comp (by dsimp [p]; fun_prop)
    have hh'_cd : ContDiff ℝ 1 (deriv h) := contDiff_one_deriv hh_cd
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hh'_cd.continuous_deriv (by norm_num)).continuousOn
    set M := max M₀ 0
    have hpow : IntegrableOn (fun u : ℝ ↦ (2 * M) * u ^ (1 - 2 * s)) (Set.Ioo 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
        Ioo_subset_Ioc_self).const_mul (2 * M)
    refine hpow.mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have hsym := symm_second_diff_le (h := h) (h' := deriv h) (h'' := deriv (deriv h))
      zero_le_one (le_max_right M₀ 0)
      (fun t _ ↦ (hh_cd.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ ↦ (hh'_cd.differentiable one_ne_zero t).hasDerivAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using (hM₀ t ht).trans (le_max_left M₀ 0))
      hu.1.le hu.2.le
    have hf_eq : f u = (h u + h (-u) - 2 * h 0) / u ^ (1 + 2 * s) := by
      dsimp only [f, h, p]; ring_nf
    rw [Real.norm_eq_abs, hf_eq, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    exact (div_le_div_of_nonneg_right hsym (Real.rpow_nonneg hu.1.le _)).trans_eq (by
      rw [mul_div_assoc, ← Real.rpow_natCast u 2, ← Real.rpow_sub hu.1]; congr 2; ring)
  have hint_tail : IntegrableOn f (Set.Ici 1) := by
    rcases hbd with ⟨α, hα, C, hC, hbd⟩
    let K₁ : ℝ := 2 * C * (1 + 2 * r) ^ α
    let K₂ : ℝ := 2 * |g (r ^ 2)|
    have hpow1 : IntegrableOn (fun u : ℝ ↦ K₁ * u ^ (α - (1 + 2 * s))) (Set.Ici 1) :=
      ((integrableOn_Ioi_rpow_of_lt (a := α - (1 + 2 * s)) (by linarith [hα.2])
        one_pos).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul K₁
    have hpow2 : IntegrableOn (fun u : ℝ ↦ K₂ * u ^ (-(1 + 2 * s))) (Set.Ici 1) :=
      ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith)
        one_pos).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul K₂
    refine (hpow1.add hpow2).mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun u (hu : 1 ≤ u) ↦ ?_
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have harg_bd : ∀ η ∈ Set.Icc (-1 : ℝ) 1,
        |g (r ^ 2 * (1 + u ^ 2 + 2 * u * η))| ≤ C * (1 + 2 * r) ^ α * u ^ α := fun η hη ↦ by
      have hmin : 0 ≤ 1 + u ^ 2 + 2 * u * η := by
        have h1 : -1 ≤ η := hη.1; nlinarith [sq_nonneg (u - 1)]
      have hmax : 1 + u ^ 2 + 2 * u * η ≤ (2 * u) ^ 2 := by
        have h2 : η ≤ 1 := hη.2; nlinarith [sq_nonneg u]
      have hsqrt_le : Real.sqrt (r ^ 2 * (1 + u ^ 2 + 2 * u * η)) ≤ 2 * r * u :=
        (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hmax (sq_nonneg r)).trans_eq
          (by ring))).trans_eq (Real.sqrt_sq (by positivity))
      have hpow_le : (1 + Real.sqrt (r ^ 2 * (1 + u ^ 2 + 2 * u * η))) ^ α ≤
          (1 + 2 * r) ^ α * u ^ α := by
        rw [← Real.mul_rpow (by positivity) hu0.le]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith [hu, hr, hsqrt_le]) hα.1
      exact (hbd _ (mul_nonneg (sq_nonneg r) hmin)).trans
        ((mul_le_mul_of_nonneg_left hpow_le hC.le).trans_eq (by ring))
    have hp := harg_bd θ hθ
    have hm : |g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ))| ≤ C * (1 + 2 * r) ^ α * u ^ α := by
      have hm_raw := harg_bd (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      rwa [show r ^ 2 * (1 + u ^ 2 + 2 * u * -θ) = r ^ 2 * (1 + u ^ 2 - 2 * u * θ) by ring]
        at hm_raw
    let a₁ := g (r ^ 2 * (1 + u ^ 2 + 2 * u * θ))
    let a₂ := g (r ^ 2 * (1 + u ^ 2 - 2 * u * θ))
    have hnum : |a₁ + a₂ - 2 * g (r ^ 2)| ≤ K₁ * u ^ α + K₂ := by
      have h1 := abs_sub (a₁ + a₂) (2 * g (r ^ 2))
      have h2 := abs_add_le a₁ a₂
      have h3 : |2 * g (r ^ 2)| = K₂ := by dsimp [K₂]; rw [abs_mul, abs_two]
      dsimp [K₁, a₁, a₂] at *; linarith
    rw [Real.norm_eq_abs]; dsimp only [f]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    dsimp only [Pi.add_apply]
    exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)).trans_eq (by
      rw [add_div, mul_div_assoc, ← Real.rpow_sub hu0, div_eq_mul_inv, ← Real.rpow_neg hu0.le])
  exact (hint_small.union hint_tail).mono_set fun u hu ↦ by
    simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi] at hu ⊢
    exact (lt_or_ge u 1).imp (fun h ↦ ⟨hu, h⟩) id

/-- Radial evaluation formula for the directional operator $\mathcal{I}_\xi u(x)$ when
$u(z) = g(|z|^2)$. -/
theorem dirFracOp_radial_eq {N : ℕ} (s : ℝ) (g : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1) :
    dirFracOp s ξ (fun z ↦ g (‖z‖ ^ 2)) x =
      radialDirIntegral s g ‖x‖ (inner ℝ (‖x‖⁻¹ • x) ξ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [dirFracOp_def, radialDirIntegral_def]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (secondDiffIntegrand s ξ (fun z ↦ g (‖z‖ ^ 2)) x) 0 hr
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [show ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ (fun z ↦ g (‖z‖ ^ 2)) x τ =
      ‖x‖ * ∫ u in Set.Ioi (0 : ℝ),
        secondDiffIntegrand s ξ (fun z ↦ g (‖z‖ ^ 2)) x (‖x‖ * u) from by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ secondDiffIntegrand s ξ (fun z ↦ g (‖z‖ ^ 2)) x (‖x‖ * u))
      (fun u : ℝ ↦ ‖x‖ ^ (-(1 + 2 * s)) *
        ((g (‖x‖ ^ 2 * (1 + u ^ 2 + 2 * u * inner ℝ (‖x‖⁻¹ • x) ξ)) +
          g (‖x‖ ^ 2 * (1 + u ^ 2 - 2 * u * inner ℝ (‖x‖⁻¹ • x) ξ)) - 2 * g (‖x‖ ^ 2)) /
          u ^ (1 + 2 * s))) (Set.Ioi 0) := by
    intro u (hu : 0 < u)
    dsimp only
    rw [secondDiffIntegrand_def]
    have hinner : inner ℝ x ξ = ‖x‖ * inner ℝ (‖x‖⁻¹ • x) ξ := by
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hnorm_p : ‖x + (‖x‖ * u) • ξ‖ ^ 2 =
        ‖x‖ ^ 2 * (1 + u ^ 2 + 2 * u * inner ℝ (‖x‖⁻¹ • x) ξ) := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hu.le), hξ, mul_one,
        real_inner_smul_right, hinner]; ring
    have hnorm_m : ‖x - (‖x‖ * u) • ξ‖ ^ 2 =
        ‖x‖ ^ 2 * (1 + u ^ 2 - 2 * u * inner ℝ (‖x‖⁻¹ • x) ξ) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hu.le), hξ, mul_one,
        real_inner_smul_right, hinner]; ring
    rw [hnorm_p, hnorm_m, Real.mul_rpow hr.le hu.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hr.le, ← div_eq_mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hpow : ‖x‖ * ‖x‖ ^ (-(1 + 2 * s)) = ‖x‖ ^ (-2 * s) := by
    nth_rw 1 [← Real.rpow_one ‖x‖, ← Real.rpow_add hr]; congr 1; ring
  rw [← mul_assoc (‖x‖), hpow, ← mul_assoc]

/-- Evaluation of $\mathcal{I}_{\hat{x}} u(x)$ along the radial direction $\hat{x} = x / |x|$. -/
theorem dirFracOp_radial_unit_eq {N : ℕ} (s : ℝ) (g : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    dirFracOp s (‖x‖⁻¹ • x) (fun z ↦ g (‖z‖ ^ 2)) x = radialDirIntegral s g ‖x‖ 1 := by
  have hunit := norm_inv_norm_smul hx
  rw [dirFracOp_radial_eq s g hx hunit, real_inner_self_eq_norm_sq, hunit, one_pow]

/-- Evaluation of $\mathcal{I}_\eta u(x)$ along any unit direction $\eta \perp x$. -/
theorem dirFracOp_radial_perp_eq {N : ℕ} (s : ℝ) (g : ℝ → ℝ)
    {x η : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (hη : ‖η‖ = 1) (hperp : inner ℝ x η = 0) :
    dirFracOp s η (fun z ↦ g (‖z‖ ^ 2)) x = radialDirIntegral s g ‖x‖ 0 := by
  rw [dirFracOp_radial_eq s g hx hη, real_inner_smul_left, hperp, mul_zero]

end RadialIntegral

/-! ### Convexity and monotonicity in `y = θ^2` (`[BGT, Lemma 3.3]`) -/

section RadialConvexity

private lemma convexOn_add_sub_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {A δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hδ₂A : δ₂ ≤ A) :
    f (A + δ₁) + f (A - δ₁) ≤ f (A + δ₂) + f (A - δ₂) := by
  rcases eq_or_lt_of_le (hδ₁.trans hδ₁₂) with hδ₂0 | hδ₂_pos
  · have h1 : δ₁ = 0 := le_antisymm (hδ₁₂.trans hδ₂0.symm.le) hδ₁
    rw [h1, ← hδ₂0]
  · let t : ℝ := (δ₂ - δ₁) / (2 * δ₂)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hδ₁₂) (by positivity)
    have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hx_neg : A - δ₂ ∈ Set.Ici (0 : ℝ) := sub_nonneg.2 hδ₂A
    have hx_pos : A + δ₂ ∈ Set.Ici (0 : ℝ) := show 0 ≤ A + δ₂ by linarith [hδ₂_pos.le, hδ₂A]
    have hcv1 := hf.2 hx_neg hx_pos (sub_nonneg.2 ht1) ht0 (by ring)
    have hcv2 := hf.2 hx_neg hx_pos ht0 (sub_nonneg.2 ht1) (by ring)
    have harg1 : (1 - t) • (A - δ₂) + t • (A + δ₂) = A - δ₁ := by
      simp only [smul_eq_mul, t]; field_simp [hδ₂_pos.ne']; ring
    have harg2 : t • (A - δ₂) + (1 - t) • (A + δ₂) = A + δ₁ := by
      simp only [smul_eq_mul, t]; field_simp [hδ₂_pos.ne']; ring
    rw [harg1] at hcv1; rw [harg2] at hcv2
    simp only [smul_eq_mul] at hcv1 hcv2; linarith

/-- If `g` is `C^2`, convex on `[0, ∞)`, and satisfies sub-`2s` growth, then
`y ↦ radialDirIntegralSq s g r y` is monotone on `[0, 1]`. -/
theorem monotoneOn_radialDirIntegralSq {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hbd : ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * (1 + Real.sqrt t) ^ α) :
    MonotoneOn (radialDirIntegralSq s g r) (Set.Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hint₁ := integrableOn_radialDirIntegral hs₀ hs₁ hr (sqrt_mem_Icc_neg_one_one hy₁) hg hbd
  have hint₂ := integrableOn_radialDirIntegral hs₀ hs₁ hr (sqrt_mem_Icc_neg_one_one hy₂) hg hbd
  simp only [radialDirIntegralSq_def, radialDirIntegral_def]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi
    fun u (hu : 0 < u) ↦ div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _))
    (mul_nonneg (fracConst_pos hs₀ hs₁).le (Real.rpow_nonneg hr.le _))
  let A : ℝ := r ^ 2 * (1 + u ^ 2)
  let B : ℝ := 2 * r ^ 2 * u
  have hB : 0 ≤ B := by positivity
  have hBA : B ≤ A := by dsimp [A, B]; nlinarith [sq_nonneg (r * (1 - u))]
  have hle_pt := convexOn_add_sub_le hg_conv
    (mul_nonneg hB (Real.sqrt_nonneg y₁))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy₁₂) hB)
    ((mul_le_of_le_one_right hB (Real.sqrt_le_one.2 hy₂.2)).trans hBA)
  rw [(radial_arg_eq r u (Real.sqrt y₁)).1, (radial_arg_eq r u (Real.sqrt y₁)).2,
    (radial_arg_eq r u (Real.sqrt y₂)).1, (radial_arg_eq r u (Real.sqrt y₂)).2]
  dsimp only [A, B] at hle_pt; linarith

private lemma hasDerivAt_symm_sqrt {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {A B y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun w : ℝ ↦ g (A + B * Real.sqrt w) + g (A - B * Real.sqrt w))
      ((B ^ 2 / 2) * ∫ t in (0 : ℝ)..1,
        (deriv (deriv g) (A + B * Real.sqrt y * t) +
          deriv (deriv g) (A - B * Real.sqrt y * t))) y := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv hg
  have hg'_diff : Differentiable ℝ (deriv g) := hg'_cd.differentiable one_ne_zero
  have hsum : HasDerivAt (fun w : ℝ ↦ g (A + B * Real.sqrt w) + g (A - B * Real.sqrt w))
      ((B / (2 * Real.sqrt y)) *
        (deriv g (A + B * Real.sqrt y) - deriv g (A - B * Real.sqrt y))) y := by
    have dp := (hg_diff _).hasDerivAt.comp y
      (((Real.hasDerivAt_sqrt hy.ne').const_mul B).const_add A)
    have dm := (hg_diff _).hasDerivAt.comp y
      (((Real.hasDerivAt_sqrt hy.ne').const_mul B).const_sub A)
    exact (dp.add dm).congr_deriv (by ring)
  let δ : ℝ := B * Real.sqrt y
  let F : ℝ → ℝ := fun t ↦ deriv g (A + δ * t) - deriv g (A - δ * t)
  let F' : ℝ → ℝ := fun t ↦ δ * (deriv (deriv g) (A + δ * t) + deriv (deriv g) (A - δ * t))
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t _ ↦ by
    have d1 := (hg'_diff _).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul δ).const_add A)
    have d2 := (hg'_diff _).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul δ).const_sub A)
    exact (d1.sub d2).congr_deriv (by dsimp [F']; ring)
  have hF'_int : IntervalIntegrable F' volume 0 1 := by
    have hc : Continuous (deriv (deriv g)) := hg'_cd.continuous_deriv (by norm_num)
    exact (((hc.comp (by fun_prop)).add (hc.comp (by fun_prop))).const_mul δ).intervalIntegrable
      0 1
  have hsub : deriv g (A + δ) - deriv g (A - δ) = ∫ t in (0 : ℝ)..1, F' t := by
    simpa [F] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int).symm
  have hpull : ∫ t in (0 : ℝ)..1, F' t =
      δ * ∫ t in (0 : ℝ)..1, (deriv (deriv g) (A + δ * t) + deriv (deriv g) (A - δ * t)) :=
    intervalIntegral.integral_const_mul δ _
  dsimp only [δ] at hsub hpull
  refine hsum.congr_deriv ?_
  rw [hsub, hpull]; field_simp [(Real.sqrt_pos.2 hy).ne']

private lemma convexOn_symm_sqrt {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg2 : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g))) {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    ConvexOn ℝ (Set.Icc 0 1)
      (fun y : ℝ ↦ g (A + B * Real.sqrt y) + g (A - B * Real.sqrt y)) := by
  let φ : ℝ → ℝ := fun y ↦ g (A + B * Real.sqrt y) + g (A - B * Real.sqrt y)
  let ψ : ℝ → ℝ := fun y ↦ (B ^ 2 / 2) * ∫ t in (0 : ℝ)..1,
    (deriv (deriv g) (A + B * Real.sqrt y * t) + deriv (deriv g) (A - B * Real.sqrt y * t))
  have hg''_cont : Continuous (deriv (deriv g)) :=
    (contDiff_one_deriv hg).continuous_deriv (by norm_num)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    ((hg.continuous.comp (by fun_prop)).add (hg.continuous.comp (by fun_prop))).continuousOn
  have hφ_deriv : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt φ (ψ y) y := by
    intro y hy; rw [interior_Icc] at hy; exact hasDerivAt_symm_sqrt hg hy.1
  have hderiv_mono : MonotoneOn (deriv φ) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    rw [(hφ_deriv y₁ hy₁).deriv, (hφ_deriv y₂ hy₂).deriv]
    rw [interior_Icc] at hy₁ hy₂
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (((hg''_cont.comp (by fun_prop)).add (hg''_cont.comp (by fun_prop))).intervalIntegrable 0 1)
      (((hg''_cont.comp (by fun_prop)).add (hg''_cont.comp (by fun_prop))).intervalIntegrable 0 1)
      fun t ht ↦ ?_) (by positivity)
    have hδ₂A : B * Real.sqrt y₂ * t ≤ A := by
      have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hy₂.2.le) hB
      nlinarith [mul_le_of_le_one_right (mul_nonneg hB (Real.sqrt_nonneg y₂)) ht.2,
        mul_le_mul_of_nonneg_right hb ht.1]
    exact convexOn_add_sub_le hg2 (mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg y₁)) ht.1)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy₁₂) hB) ht.1)
      hδ₂A
  exact hderiv_mono.convexOn_of_deriv (convex_Icc 0 1) hφ_cont
    fun y hy ↦ (hφ_deriv y hy).differentiableAt.differentiableWithinAt

/-- If `g ∈ C^2` satisfies sub-`2s` growth and `deriv (deriv g)` is convex on `[0, ∞)`, then
`y ↦ radialDirIntegralSq s g r y` is convex on `[0, 1]` (`[BGT, Lemma 3.3]`). -/
theorem convexOn_radialDirIntegralSq {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hbd : ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * (1 + Real.sqrt t) ^ α) :
    ConvexOn ℝ (Set.Icc 0 1) (radialDirIntegralSq s g r) := by
  refine ⟨convex_Icc 0 1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hy_mem : a • y₁ + b • y₂ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hy₁ hy₂ ha hb hab
  set F : ℝ → ℝ → ℝ := fun y u ↦
    (g (r ^ 2 * (1 + u ^ 2 + 2 * u * Real.sqrt y)) +
      g (r ^ 2 * (1 + u ^ 2 - 2 * u * Real.sqrt y)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s)
  have hint (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : IntegrableOn (F y) (Set.Ioi 0) :=
    integrableOn_radialDirIntegral hs₀ hs₁ hr (sqrt_mem_Icc_neg_one_one hy) hg hbd
  have hintm : IntegrableOn (F (a * y₁ + b * y₂)) (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using hint _ hy_mem
  simp only [radialDirIntegralSq_def, radialDirIntegral_def, smul_eq_mul]
  have hfac : 0 ≤ fracConst s * r ^ (-2 * s) :=
    mul_nonneg (fracConst_pos hs₀ hs₁).le (Real.rpow_nonneg hr.le _)
  have hint_le : ∫ u in Set.Ioi (0 : ℝ), F (a * y₁ + b * y₂) u ≤
      a * (∫ u in Set.Ioi (0 : ℝ), F y₁ u) + b * (∫ u in Set.Ioi (0 : ℝ), F y₂ u) := by
    have hm := setIntegral_mono_on hintm
      (((hint y₁ hy₁).const_mul a).add ((hint y₂ hy₂).const_mul b))
      measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    · dsimp only [Pi.add_apply] at hm
      rwa [integral_add ((hint y₁ hy₁).const_mul a) ((hint y₂ hy₂).const_mul b),
        integral_const_mul, integral_const_mul] at hm
    let A : ℝ := r ^ 2 * (1 + u ^ 2)
    let B : ℝ := 2 * r ^ 2 * u
    have hB : 0 ≤ B := by positivity
    have hBA : B ≤ A := by dsimp [A, B]; nlinarith [sq_nonneg (r * (1 - u))]
    let φ : ℝ → ℝ := fun y ↦ g (A + B * Real.sqrt y) + g (A - B * Real.sqrt y)
    have hF_eq : ∀ y, F y u = (φ y - 2 * g (r ^ 2)) / u ^ (1 + 2 * s) := fun y ↦ by
      dsimp only [F, φ, A, B]
      rw [(radial_arg_eq r u (Real.sqrt y)).1, (radial_arg_eq r u (Real.sqrt y)).2]
    have hcv : φ (a * y₁ + b * y₂) ≤ a * φ y₁ + b * φ y₂ := by
      simpa only [smul_eq_mul] using (convexOn_symm_sqrt hg hg2_conv hB hBA).2 hy₁ hy₂ ha hb hab
    dsimp only [Pi.add_apply]
    rw [hF_eq, hF_eq, hF_eq]
    have hnum : φ (a * y₁ + b * y₂) - 2 * g (r ^ 2) ≤
        a * (φ y₁ - 2 * g (r ^ 2)) + b * (φ y₂ - 2 * g (r ^ 2)) := by
      nth_rw 1 [← one_mul (2 * g (r ^ 2)), ← hab]; linarith
    exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu.le _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hint_le hfac).trans_eq (by ring)

end RadialConvexity

/-! ### Extremal frame attainment (`[BGT, Theorem 3.4(i),(iii)]`) -/

section ExtremalFrames

private lemma sq_inner_frameVec_mem_Icc {k N : ℕ} {xhat : EuclideanSpace ℝ (Fin N)}
    (hxhat : ‖xhat‖ = 1) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (i : Fin k) :
    (inner ℝ xhat (frameVec ξ i)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have habs : |inner ℝ xhat (frameVec ξ i)| ≤ 1 := by
    simpa [hxhat, norm_frameVec ξ i] using abs_real_inner_le_norm xhat (frameVec ξ i)
  nlinarith [abs_le.1 habs]

private lemma hasQuadDiffAt_radial {N : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin N)) :
    ∃ r M, HasQuadDiffAt (fun z ↦ g (‖z‖ ^ 2)) x r M :=
  hasQuadDiffAt_of_contDiffAt ((hg.comp (contDiff_norm_sq ℝ)).contDiffAt (x := x))

/-- Frame sum formula when the first frame vector equals $\hat{x} = x / |x|$. -/
theorem frameSumOp_radial_of_first_eq_val {k N : ℕ} (hk₀ : 1 ≤ k) (s : ℝ) (g : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N)
    (hξ0 : frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x) :
    frameSumOp s ξ (fun z ↦ g (‖z‖ ^ 2)) x =
      radialDirIntegral s g ‖x‖ 1 + (k - 1 : ℝ) * radialDirIntegral s g ‖x‖ 0 := by
  rw [frameSumOp_def]
  have hi0 : ⟨0, hk₀⟩ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ hi0, hξ0, dirFracOp_radial_unit_eq s g hx]
  have hrest : ∀ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk₀⟩,
      dirFracOp s (frameVec ξ i) (fun z ↦ g (‖z‖ ^ 2)) x = radialDirIntegral s g ‖x‖ 0 := by
    intro i hi
    have hne : (⟨0, hk₀⟩ : Fin k) ≠ i := (Finset.mem_erase.1 hi).1.symm
    have horth : inner ℝ (‖x‖⁻¹ • x) (frameVec ξ i) = 0 := by
      rw [← hξ0]; exact (frameVec_orthonormal ξ).2 hne
    rw [dirFracOp_radial_eq s g hx (norm_frameVec ξ i), horth]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hi0,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk₀, Nat.cast_one]

/-- Maximal $k$-th fractional truncated Laplacian on radial functions
(`[BGT, Theorem 3.4(i)]`). -/
theorem truncFracOpMax_radial {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0) :
    truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x =
      radialDirIntegral s g ‖x‖ 1 + (k - 1 : ℝ) * radialDirIntegral s g ‖x‖ 0 := by
  have hbd := growth_of_memGrowthSpaceOn_radial (hk₀.trans hkN) hu
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmono := monotoneOn_radialDirIntegralSq hs₀ hs₁ hr hg hg_conv hbd
  have hconv := convexOn_radialDirIntegralSq hs₀ hs₁ hr hg hg2_conv hbd
  let φ : ℝ → ℝ := radialDirIntegralSq s g ‖x‖
  have hφ01 : φ 0 ≤ φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  let xhat : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
  have hxhat : ‖xhat‖ = 1 := norm_inv_norm_smul hx
  have hφ1 : φ 1 = radialDirIntegral s g ‖x‖ 1 := by simp [φ, radialDirIntegralSq_def]
  have hφ0 : φ 0 = radialDirIntegral s g ‖x‖ 0 := by simp [φ, radialDirIntegralSq_def]
  have hupper : truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x ≤ φ 1 + (k - 1 : ℝ) * φ 0 := by
    refine truncFracOpMax_le hkN fun ξ ↦ ?_
    rw [frameSumOp_def]
    let y : Fin k → ℝ := fun i ↦ (inner ℝ xhat (frameVec ξ i)) ^ 2
    have hsum_y : ∑ i : Fin k, y i ≤ 1 := by
      have hbess := (frameVec_orthonormal ξ).sum_inner_products_le (s := Finset.univ) xhat
      have hsq : ∑ i : Fin k, y i = ∑ i : Fin k, ‖inner ℝ (frameVec ξ i) xhat‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
      rw [hsq]; simpa [hxhat] using hbess
    have hterm : ∀ i : Fin k, φ (y i) ≤ φ 0 + y i * (φ 1 - φ 0) := fun i ↦ by
      have hyi := sq_inner_frameVec_mem_Icc hxhat ξ i
      have hcv := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.2 hyi.2) hyi.1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcv; linarith
    calc ∑ i : Fin k, dirFracOp s (frameVec ξ i) (fun z ↦ g (‖z‖ ^ 2)) x
        = ∑ i : Fin k, φ (y i) := Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [φ, y]
            rw [dirFracOp_radial_eq s g hx (norm_frameVec ξ i), radialDirIntegralSq_sq]
      _ ≤ ∑ i : Fin k, (φ 0 + y i * (φ 1 - φ 0)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (k : ℝ) * φ 0 + (∑ i : Fin k, y i) * (φ 1 - φ 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ (k : ℝ) * φ 0 + 1 * (φ 1 - φ 0) := by gcongr
      _ = φ 1 + (k - 1 : ℝ) * φ 0 := by ring
  have hlower : φ 1 + (k - 1 : ℝ) * φ 0 ≤ truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x := by
    obtain ⟨ξ, hξ0⟩ := exists_frame_first_eq_unit hk₀ hkN hxhat
    obtain ⟨_, _, hq⟩ := hasQuadDiffAt_radial hg x
    rw [hφ1, hφ0]
    linarith [frameSumOp_le_truncFracOpMax hs₀ hs₁ hu hxΩ hq ξ,
      frameSumOp_radial_of_first_eq_val hk₀ s g hx ξ hξ0]
  rw [hφ1, hφ0] at hupper hlower; linarith

/-- Attainment of `truncFracOpMax` by any orthonormal $k$-frame whose first vector equals
$\hat{x} = x / |x|$. -/
theorem frameSumOp_radial_of_first_eq {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (hξ0 : frameVec ξ ⟨0, hk₀⟩ = ‖x‖⁻¹ • x) :
    frameSumOp s ξ (fun z ↦ g (‖z‖ ^ 2)) x = truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x := by
  rw [frameSumOp_radial_of_first_eq_val hk₀ s g hx ξ hξ0,
    truncFracOpMax_radial hk₀ hkN hs₀ hs₁ hg hg_conv hg2_conv hu hxΩ hx]

/-- Frame sum formula when all $N$ vectors of an orthonormal basis have inner product
$1 / \sqrt{N}$ with $\hat{x} = x / |x|$. -/
theorem frameSumOp_radial_of_inner_eq_inv_sqrt_val {N : ℕ} (s : ℝ) (g : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (ξ : TauCeti.finiteOrthonormalFrame ℝ N N)
    (hξ : ∀ i : Fin N, inner ℝ (‖x‖⁻¹ • x) (frameVec ξ i) = 1 / Real.sqrt N) :
    frameSumOp s ξ (fun z ↦ g (‖z‖ ^ 2)) x =
      (N : ℝ) * radialDirIntegral s g ‖x‖ (1 / Real.sqrt N) := by
  rw [frameSumOp_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      dirFracOp s (frameVec ξ i) (fun z ↦ g (‖z‖ ^ 2)) x =
        radialDirIntegral s g ‖x‖ (1 / Real.sqrt N) := fun i _ ↦ by
    rw [dirFracOp_radial_eq s g hx (norm_frameVec ξ i), hξ i]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Minimal $N$-th fractional truncated Laplacian on radial functions
(`[BGT, Theorem 3.4(iii)]`). -/
theorem truncFracOpMin_N_radial {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0) :
    truncFracOpMin N s (fun z ↦ g (‖z‖ ^ 2)) x =
      (N : ℝ) * radialDirIntegral s g ‖x‖ (1 / Real.sqrt N) := by
  have hbd := growth_of_memGrowthSpaceOn_radial hN hu
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hconv := convexOn_radialDirIntegralSq hs₀ hs₁ hr hg hg2_conv hbd
  let φ : ℝ → ℝ := radialDirIntegralSq s g ‖x‖
  let xhat : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
  have hxhat : ‖xhat‖ = 1 := norm_inv_norm_smul hx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hφ : φ (1 / (N : ℝ)) = radialDirIntegral s g ‖x‖ (1 / Real.sqrt N) := by
    dsimp only [φ]; rw [radialDirIntegralSq_def, one_div, Real.sqrt_inv, ← one_div]
  have hlower : (N : ℝ) * φ (1 / N) ≤ truncFracOpMin N s (fun z ↦ g (‖z‖ ^ 2)) x := by
    refine le_truncFracOpMin le_rfl fun ξ ↦ ?_
    rw [frameSumOp_def]
    let y : Fin N → ℝ := fun i ↦ (inner ℝ xhat (frameVec ξ i)) ^ 2
    have hsum_y : ∑ i : Fin N, y i = 1 := by
      have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
        (basisOfLinearIndependentOfCardEqFinrank (frameVec_orthonormal ξ).linearIndependent
          (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
          (by simpa using frameVec_orthonormal ξ)
      simpa [y, hxhat, show ⇑b = frameVec ξ from by ext i; simp [b]] using
        b.sum_sq_inner_left xhat
    have hjen := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹)
      (p := y) (fun _ _ ↦ inv_nonneg.2 hN_pos.le)
      (by simp [Finset.sum_const, hN_pos.ne']) (fun i _ ↦ sq_inner_frameVec_mem_Icc hxhat ξ i)
    rw [show ∑ i : Fin N, (N : ℝ)⁻¹ • y i = 1 / (N : ℝ) by
      simp only [smul_eq_mul, ← Finset.mul_sum, hsum_y, mul_one, one_div]] at hjen
    have hsum_le : (N : ℝ) * φ (1 / (N : ℝ)) ≤ ∑ i : Fin N, φ (y i) := by
      have hmul := mul_le_mul_of_nonneg_left hjen hN_pos.le
      simpa [smul_eq_mul, Finset.mul_sum, ← mul_assoc, hN_pos.ne'] using hmul
    exact hsum_le.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [φ, y]
      rw [dirFracOp_radial_eq s g hx (norm_frameVec ξ i), radialDirIntegralSq_sq])
  have hupper : truncFracOpMin N s (fun z ↦ g (‖z‖ ^ 2)) x ≤ (N : ℝ) * φ (1 / N) := by
    obtain ⟨ξ, hξ⟩ := exists_frame_inner_eq_inv_sqrt hN hxhat
    obtain ⟨_, _, hq⟩ := hasQuadDiffAt_radial hg x
    rw [hφ]
    linarith [truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hxΩ hq ξ,
      frameSumOp_radial_of_inner_eq_inv_sqrt_val s g hx ξ hξ]
  rw [hφ] at hlower hupper; linarith

/-- Attainment of `truncFracOpMin N` by any orthonormal $N$-basis satisfying
$\langle \hat{x}, \xi_i \rangle = 1 / \sqrt{N}$ for all $i$. -/
theorem frameSumOp_radial_of_inner_eq_inv_sqrt {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ N N)
    (hξ : ∀ i : Fin N, inner ℝ (‖x‖⁻¹ • x) (frameVec ξ i) = 1 / Real.sqrt N) :
    frameSumOp s ξ (fun z ↦ g (‖z‖ ^ 2)) x = truncFracOpMin N s (fun z ↦ g (‖z‖ ^ 2)) x := by
  rw [frameSumOp_radial_of_inner_eq_inv_sqrt_val s g hx ξ hξ,
    truncFracOpMin_N_radial hN hs₀ hs₁ hg hg2_conv hu hxΩ hx]

/-- Strict negativity of $I(r, 0)$ when `g` is strictly decreasing on `[0, ∞)`. -/
theorem radialDirIntegral_zero_neg_of_strictAntiOn {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hr : 0 < r) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hg_anti : StrictAntiOn g (Set.Ici 0))
    (hbd : ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * (1 + Real.sqrt t) ^ α) :
    radialDirIntegral s g r 0 < 0 := by
  have hint := integrableOn_radialDirIntegral hs₀ hs₁ hr (θ := 0)
    ⟨by norm_num, by norm_num⟩ hg hbd
  let f : ℝ → ℝ := fun u ↦
    (g (r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) +
      g (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) - 2 * g (r ^ 2)) / u ^ (1 + 2 * s)
  have hpos_pt : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < (-f) u := fun u (hu : 0 < u) ↦ by
    have hlt : r ^ 2 < r ^ 2 * (1 + u ^ 2) :=
      lt_mul_of_one_lt_right (sq_pos_of_pos hr) (by nlinarith [sq_pos_of_pos hu])
    have hnum : g (r ^ 2 * (1 + u ^ 2 + 2 * u * 0)) +
        g (r ^ 2 * (1 + u ^ 2 - 2 * u * 0)) - 2 * g (r ^ 2) < 0 := by
      simp only [mul_zero, add_zero, sub_zero]
      linarith [hg_anti (sq_nonneg r) (lt_of_le_of_lt (sq_nonneg r) hlt).le hlt]
    exact neg_pos.2 (div_neg_of_neg_of_pos hnum (Real.rpow_pos_of_pos hu _))
  have hint_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (-f) u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (hpos_pt u hu).le) hint.neg,
      show Function.support (-f) ∩ Set.Ioi 0 = Set.Ioi 0 from by
        ext u; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨(hpos_pt u hu).ne', hu⟩⟩]; simp [Real.volume_Ioi]
  dsimp only [Pi.neg_apply] at hint_pos; rw [integral_neg, neg_pos] at hint_pos
  rw [radialDirIntegral_def]
  exact mul_neg_of_pos_of_neg (mul_pos (fracConst_pos hs₀ hs₁) (Real.rpow_pos_of_pos hr _))
    hint_pos

/-- Monotonicity of $\mathcal{I}^+_k u(x)$ in $k$ for decreasing convex radial functions:
$\mathcal{I}^+_N u(x) \le \mathcal{I}^+_k u(x)$ for $1 \le k \le N$. -/
theorem truncFracOpMax_N_le_truncFracOpMax {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_anti : StrictAntiOn g (Set.Ici 0))
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0) :
    truncFracOpMax N s (fun z ↦ g (‖z‖ ^ 2)) x ≤
      truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x := by
  have hN : 1 ≤ N := hk₀.trans hkN
  rw [truncFracOpMax_radial hN le_rfl hs₀ hs₁ hg hg_conv hg2_conv hu hxΩ hx,
    truncFracOpMax_radial hk₀ hkN hs₀ hs₁ hg hg_conv hg2_conv hu hxΩ hx]
  have hI0 : radialDirIntegral s g ‖x‖ 0 < 0 :=
    radialDirIntegral_zero_neg_of_strictAntiOn hs₀ hs₁ (norm_pos_iff.mpr hx) hg hg_anti
      (growth_of_memGrowthSpaceOn_radial hN hu)
  have hkN' : (k : ℝ) - 1 ≤ (N : ℝ) - 1 := sub_le_sub_right (Nat.cast_le.2 hkN) 1
  nlinarith [mul_le_mul_of_nonpos_right hkN' hI0.le]

/-- Ordering $\mathcal{I}^-_N u(x) \le \mathcal{I}^+_k u(x)$ for $1 \le k \le N$ on decreasing
convex radial functions (`Prop \ref{w}`). -/
theorem truncFracOpMin_N_le_truncFracOpMax {k N : ℕ} (hk₀ : 1 ≤ k) (hkN : k ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_anti : StrictAntiOn g (Set.Ici 0))
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g)
    (hg2_conv : ConvexOn ℝ (Set.Ici 0) (deriv (deriv g)))
    (hu : MemGrowthSpaceOn s Ω (fun z ↦ g (‖z‖ ^ 2)))
    {x : EuclideanSpace ℝ (Fin N)} (hxΩ : x ∈ Ω) (hx : x ≠ 0) :
    truncFracOpMin N s (fun z ↦ g (‖z‖ ^ 2)) x ≤
      truncFracOpMax k s (fun z ↦ g (‖z‖ ^ 2)) x := by
  obtain ⟨r₀, M₀, hq⟩ := hasQuadDiffAt_radial hg x
  exact (truncFracOpMin_le_truncFracOpMax le_rfl hs₀ hs₁ hu hxΩ hq).trans
    (truncFracOpMax_N_le_truncFracOpMax hk₀ hkN hs₀ hs₁ hg hg_anti hg_conv hg2_conv hu hxΩ hx)

end ExtremalFrames

end Papers.arxiv_2501_08657

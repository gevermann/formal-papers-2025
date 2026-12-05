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

public import Papers.arxiv_2510_00544.Hyperbolic.ConstCurvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic North-Pole Symmetry Rigidity and Boundary Examples

Formalizes the Section 2.2 symmetry rigidity converses and boundary counterexamples for
`α`-stationary curves in `HypPlane`:
- `eq_northPole_of_maps_stationary_to_stationary`, `eq_northPole_of_maps_circle_stationary`:
  converses of Remark `h-rem` showing any isometry preserving `α`-stationary curves (`α ≠ 0`) on
  pole-avoiding subarcs fixes `hypNorthPole`.
- `not_eq_northPole_of_maps_stationary_zero`: boundary failure at `α = 0` via a Lorentz boost.
- `exists_nonRadial_geodesic_stationary_zero`: boundary counterexample at `α = 0` for a non-radial
  geodesic on `ℝ` (`Theorem h-ccurv` boundary).

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`), Section 2.2 (Remark `h-rem`, Theorem `h-ccurv`).
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

private lemma lorentzSpace_ext {p q : LorentzSpace}
    (h1 : p.1 = q.1) (h20 : p.2 0 = q.2 0) (h21 : p.2 1 = q.2 1) : p = q :=
  Prod.ext h1 (by ext i; fin_cases i <;> assumption)

private lemma lorentzForm_plane (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma deriv_data_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨f', ⟨s, hs, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact ⟨Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).differentiableAt,
    ((hf'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).hasDerivAt.deriv)⟩

private lemma hypCurve_of_coords (x₀ x₁ x₂ dx₀ dx₁ dx₂ : ℝ → ℝ)
    (hc₀ : ContDiff ℝ 2 x₀) (hc₁ : ContDiff ℝ 2 x₁) (hc₂ : ContDiff ℝ 2 x₂)
    (hd₀ : ∀ t, HasDerivAt x₀ (dx₀ t) t) (hd₁ : ∀ t, HasDerivAt x₁ (dx₁ t) t)
    (hd₂ : ∀ t, HasDerivAt x₂ (dx₂ t) t)
    (htime : ∀ t, 0 < x₀ t) (hnorm : ∀ t, x₀ t ^ 2 - (x₁ t ^ 2 + x₂ t ^ 2) = 1)
    (hsp : ∀ t, 0 < dx₁ t ^ 2 + dx₂ t ^ 2 - dx₀ t ^ 2) :
    ∃ γ : ℝ → HypPlane,
      (∀ t, (γ t).toHyperboloid.1 = (x₀ t, !₂[x₁ t, x₂ t])) ∧
      (∀ t, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
      (∀ t, 0 < hypSpeed γ t) := by
  let vec : ℝ → LorentzSpace := fun t ↦ (x₀ t, !₂[x₁ t, x₂ t])
  have hmem : ∀ t, vec t ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := fun t ↦ by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    refine ⟨htime t, ?_⟩
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    exact hnorm t
  let γ : ℝ → HypPlane := fun t ↦ TauCeti.HyperboloidSpace.ofHyperboloid ⟨vec t, hmem t⟩
  let e₀ : LorentzSpace := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  let e₁ : LorentzSpace := (0, !₂[1, 0]); let e₂ : LorentzSpace := (0, !₂[0, 1])
  have hdecomp : (fun s ↦ (γ s).toHyperboloid.1) =
      fun s ↦ x₀ s • e₀ + x₁ s • e₁ + x₂ s • e₂ := funext fun s ↦
    lorentzSpace_ext (by simp [γ, vec, e₀, e₁, e₂]) (by simp [γ, vec, e₀, e₁, e₂])
      (by simp [γ, vec, e₀, e₁, e₂])
  have hc2 : ∀ t, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t := fun t ↦ by
    rw [hdecomp]
    exact (((hc₀.contDiffAt.smul contDiffAt_const).add
      (hc₁.contDiffAt.smul contDiffAt_const)).add (hc₂.contDiffAt.smul contDiffAt_const))
  have hderiv : ∀ t, deriv (fun s ↦ (γ s).toHyperboloid.1) t = (dx₀ t, !₂[dx₁ t, dx₂ t]) :=
    fun t ↦ by
      have hd : HasDerivAt (fun s ↦ x₀ s • e₀ + x₁ s • e₁ + x₂ s • e₂)
          (dx₀ t • e₀ + dx₁ t • e₁ + dx₂ t • e₂) t :=
        (((hd₀ t).smul_const e₀).add ((hd₁ t).smul_const e₁)).add ((hd₂ t).smul_const e₂)
      rw [hdecomp, hd.deriv]
      exact lorentzSpace_ext (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
  refine ⟨γ, fun _ ↦ rfl, hc2, fun t ↦ ?_⟩
  rw [hypSpeed_def, hderiv t, lorentzForm_plane]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
  exact Real.sqrt_pos.mpr (hsp t)

private lemma mul_coth_injOn_Ioi : Set.InjOn (fun x : ℝ ↦ x * Real.coth x) (Set.Ioi 0) := by
  intro x hx y hy heq; by_contra hne
  let f : ℝ → ℝ := fun s ↦ s * Real.coth s
  have hf_cont : ContinuousOn f (Set.uIcc x y) := fun s hs ↦ by
    have hs_pos : 0 < s := by
      rcases le_total x y with hle | hle
      · rw [uIcc_of_le hle] at hs; exact hx.trans_le hs.1
      · rw [uIcc_comm, uIcc_of_le hle] at hs; exact hy.trans_le hs.1
    exact (continuous_id.continuousAt.mul
      (Real.continuousAt_coth hs_pos.ne')).continuousWithinAt
  have hf_deriv : ∀ s ∈ Set.Ioo (min x y) (max x y),
      HasDerivAt f ((Real.sinh s * Real.cosh s - s) / Real.sinh s ^ 2) s := fun s hs ↦ by
    have hs_pos : 0 < s := (lt_min hx hy).trans hs.1
    have hsh : Real.sinh s ≠ 0 := Real.sinh_ne_zero.mpr hs_pos.ne'
    convert (hasDerivAt_id' s).mul (Real.hasDerivAt_coth hs_pos.ne') using 1
    rw [Real.coth_def]; field_simp [hsh]; ring
  have hf_cont' : ContinuousOn f (Set.Icc (min x y) (max x y)) := by
    rcases le_total x y with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle, uIcc_of_le hle] using hf_cont
    · simpa [min_eq_right hle, max_eq_left hle, uIcc_of_ge hle] using hf_cont
  have hf_eq' : f (min x y) = f (max x y) := by
    rcases le_total x y with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle, f] using heq
    · simpa [min_eq_right hle, max_eq_left hle, f] using heq.symm
  obtain ⟨η, hη, hh'⟩ := exists_hasDerivAt_eq_zero (min_lt_max.mpr hne) hf_cont' hf_eq' hf_deriv
  have hη_pos : 0 < η := (lt_min hx hy).trans hη.1
  have hη_eq : Real.sinh η * Real.cosh η - η = 0 :=
    (div_eq_zero_iff.mp hh').resolve_right (pow_ne_zero 2 (Real.sinh_ne_zero.mpr hη_pos.ne'))
  obtain ⟨ζ, hζ, hk'⟩ := exists_hasDerivAt_eq_zero hη_pos
    (by fun_prop : Continuous fun s ↦ Real.sinh s * Real.cosh s - s).continuousOn
    (by simp [hη_eq]) fun s _ ↦
      ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s)).sub (hasDerivAt_id' s)
  have hsh_pos : 0 < Real.sinh ζ := Real.sinh_pos_iff.mpr hζ.1
  have h1 : Real.cosh ζ ^ 2 + Real.sinh ζ ^ 2 = 1 := by linear_combination hk'
  have h2 := Real.cosh_sq_sub_sinh_sq ζ
  nlinarith [sq_pos_of_pos hsh_pos]

/-- If `α = -r * Real.coth r` for `r > 0` and an isometry `T : HypPlane ≃ᵢ HypPlane` maps every
subarc of `t ↦ hypPsi r t` avoiding `T.symm hypNorthPole` to an `α`-stationary curve, then
`T hypNorthPole = hypNorthPole`. -/
theorem eq_northPole_of_maps_circle_stationary {α r : ℝ} (hr : 0 < r) (hα : α = -r * Real.coth r)
    (T : HypPlane ≃ᵢ HypPlane)
    (hT : ∀ a b : ℝ, a < b → (∀ t ∈ Set.Icc a b, T (hypPsi r t) ≠ hypNorthPole) →
      IsHyperbolicStationaryOn α (T ∘ fun t ↦ hypPsi r t) a b) :
    T hypNorthPole = hypNorthPole := by
  by_contra hne
  have hsymm : T.symm hypNorthPole ≠ hypNorthPole :=
    fun h ↦ hne (by simpa using (congrArg T h).symm)
  obtain ⟨u₀, hu₀, v₀, hv₀⟩ := exists_hypPsi_eq_of_ne_northPole hsymm
  let a : ℝ := v₀ + Real.pi / 2; let b : ℝ := v₀ + 3 * Real.pi / 2
  have hab : a < b := by dsimp only [a, b]; linarith [Real.pi_pos]
  have havoid : ∀ t ∈ Set.Icc a b, T (hypPsi r t) ≠ hypNorthPole := fun t ht heq ↦ by
    have h1 : hypPsi r t = hypPsi u₀ v₀ := by
      rw [hv₀]; exact T.injective (heq.trans (T.apply_symm_apply hypNorthPole).symm)
    have hr_eq : r = u₀ := by
      simpa [dist_hypPsi_northPole hr.le, dist_hypPsi_northPole hu₀.le] using
        congrArg (fun q : HypPlane ↦ dist q hypNorthPole) h1
    subst hr_eq; have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
    have h2 := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) h1
    rw [val_hypPsi, val_hypPsi] at h2
    have hcos : Real.cos t = Real.cos v₀ := mul_left_cancel₀ hsh
      (by simpa [hypPsiVec_snd_zero] using congrArg (fun q : LorentzSpace ↦ q.2 0) h2)
    have hsin : Real.sin t = Real.sin v₀ := mul_left_cancel₀ hsh
      (by simpa [hypPsiVec_snd_one] using congrArg (fun q : LorentzSpace ↦ q.2 1) h2)
    have hsub : Real.cos (t - v₀) = 1 := by
      rw [Real.cos_sub, hcos, hsin]; simpa [sq] using Real.cos_sq_add_sin_sq v₀
    have hle : Real.cos (t - v₀) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> dsimp only [a, b] at ht <;>
        linarith [ht.1, ht.2]
    linarith
  have hstatOn := hT a b hab havoid
  obtain ⟨L, hL_form, hL_T⟩ := isometry_eq_lorentzLinear T
  have hα_ne : α ≠ 0 := by have := Real.one_lt_coth_of_pos hr; nlinarith
  let a₀ : LorentzSpace := (1 / Real.sinh r, 0); let τ₀ : ℝ := -Real.coth r
  have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hpos₀ : 0 < τ₀ ^ 2 + TauCeti.lorentzForm a₀ a₀ := by
    dsimp only [a₀, τ₀]; rw [lorentzForm_plane, Real.coth_def]
    have hcs := Real.cosh_sq_sub_sinh_sq r
    have h1 : (-(Real.cosh r / Real.sinh r)) ^ 2 +
        ((0 : ℝ) * 0 + 0 * 0 - 1 / Real.sinh r * (1 / Real.sinh r)) = 1 := by
      field_simp [hsh_pos.ne']; linarith
    simp only [PiLp.zero_apply]; linarith
  have hposL : 0 < τ₀ ^ 2 + TauCeti.lorentzForm (L a₀) (L a₀) := by rw [hL_form]; exact hpos₀
  have hC : ∀ t ∈ Set.Icc a b, (T ∘ fun s ↦ hypPsi r s) t ∈ hypConstCurvSet (L a₀) τ₀ :=
    fun t _ ↦ by
      rw [mem_hypConstCurvSet, Function.comp_apply, hL_T, hL_form, val_hypPsi, lorentzForm_plane]
      simp [a₀, τ₀, Real.coth_def]; field_simp [hsh_pos.ne']
  have hstatI : IsHyperbolicStationary α (T ∘ fun s ↦ hypPsi r s) (Set.Icc a b) := by
    obtain ⟨-, h1, h2, h3, _⟩ := (isHyperbolicStationaryOn_def α _ a b).mp hstatOn
    rw [isHyperbolicStationary_def]
    refine ⟨h1, h2, h3, fun a' b' hab' hsub' ↦ ?_⟩
    exact (isHyperbolicStationaryOn_iff_curvature hab' (fun s hs ↦ h1 s (hsub' hs))
      (fun s hs ↦ h2 s (hsub' hs)) (fun s hs ↦ h3 s (hsub' hs))).mpr
      fun s hs ↦ (isHyperbolicStationaryOn_iff_curvature hab h1 h2 h3).mp hstatOn s (hsub' hs)
  have hτ₀_ne : τ₀ ≠ 0 := by have := Real.one_lt_coth_of_pos hr; dsimp only [τ₀]; linarith
  rcases hyperbolic_constCurvature_stationary_classification hα_ne hposL (convex_Icc a b)
    hab subset_rfl hC hstatI with ⟨h0, -⟩ | ⟨-, r', hr', hdist', hα'⟩
  · exact hτ₀_ne h0
  · have hr'_eq : r' = r := mul_coth_injOn_Ioi hr' hr (by linarith [hα'.symm.trans hα])
    rw [hr'_eq] at hdist'
    let q : LorentzSpace := L.symm (1, 0)
    have hform : ∀ t ∈ Set.Icc a b, TauCeti.lorentzForm (hypPsiVec r t) q = -Real.cosh r :=
      fun t ht ↦ by
        have hch := TauCeti.HyperboloidSpace.cosh_dist (T (hypPsi r t)) hypNorthPole
        dsimp only [Function.comp_apply] at hdist'
        rw [hdist' t ht, val_hypNorthPole, hL_T] at hch
        rw [← L.apply_symm_apply (1, 0)] at hch
        change Real.cosh r = -TauCeti.lorentzForm (L (hypPsi r t).toHyperboloid.1) (L q) at hch
        rw [hL_form, val_hypPsi] at hch; linarith
    have hq_eq : q = (1, 0) := by
      have hpi := hform (v₀ + Real.pi)
        ⟨by dsimp only [a]; linarith [Real.pi_pos], by dsimp only [b]; linarith [Real.pi_pos]⟩
      have hpi2 := hform a (left_mem_Icc.mpr hab.le)
      have h3pi2 := hform b (right_mem_Icc.mpr hab.le)
      rw [lorentzForm_plane, hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
        Real.cos_add_pi, Real.sin_add_pi] at hpi
      dsimp only [a] at hpi2
      rw [lorentzForm_plane, hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hpi2
      dsimp only [b] at h3pi2
      rw [lorentzForm_plane, hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
        show v₀ + 3 * Real.pi / 2 = (v₀ + Real.pi) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi] at h3pi2
      have hq1_mul : (q.1 - 1) * Real.cosh r = 0 :=
        (mul_eq_zero.mp (by linear_combination -hpi2 - h3pi2 :
          2 * ((q.1 - 1) * Real.cosh r) = 0)).resolve_left two_ne_zero
      have hq1 : q.1 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hq1_mul).resolve_right (Real.cosh_pos r).ne')
      have hB : -q.2 0 * Real.sin v₀ + q.2 1 * Real.cos v₀ = 0 := by
        have h1 : 2 * (Real.sinh r * (-q.2 0 * Real.sin v₀ + q.2 1 * Real.cos v₀)) = 0 := by
          linear_combination hpi2 - h3pi2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left two_ne_zero)).resolve_left
          hsh_pos.ne'
      have hA : q.2 0 * Real.cos v₀ + q.2 1 * Real.sin v₀ = 0 := by
        rw [hq1] at hpi
        exact (mul_eq_zero.mp (by linear_combination -hpi :
          Real.sinh r * (q.2 0 * Real.cos v₀ + q.2 1 * Real.sin v₀) = 0)).resolve_left
          hsh_pos.ne'
      have hq20 : q.2 0 = 0 := by
        linear_combination
          -q.2 0 * Real.cos_sq_add_sin_sq v₀ + Real.cos v₀ * hA - Real.sin v₀ * hB
      have hq21 : q.2 1 = 0 := by
        linear_combination
          -q.2 1 * Real.cos_sq_add_sin_sq v₀ + Real.sin v₀ * hA + Real.cos v₀ * hB
      exact lorentzSpace_ext hq1 hq20 hq21
    have hTp : (T hypNorthPole).toHyperboloid.1 = (1, 0) :=
      calc (T hypNorthPole).toHyperboloid.1
          = L (1, 0) := by rw [hL_T hypNorthPole, val_hypNorthPole]
        _ = L q := congrArg L hq_eq.symm
        _ = (1, 0) := L.apply_symm_apply (1, 0)
    exact hne (TauCeti.HyperboloidSpace.ext (hTp.trans val_hypNorthPole.symm))

/-- Any isometry `T : HypPlane ≃ᵢ HypPlane` preserving `α`-stationarity (`α ≠ 0`) on convex
intervals where the image curve avoids `hypNorthPole` must fix `hypNorthPole`. -/
theorem eq_northPole_of_maps_stationary_to_stationary {α : ℝ} (hα : α ≠ 0)
    (T : HypPlane ≃ᵢ HypPlane)
    (hT : ∀ (γ : ℝ → HypPlane) (I : Set ℝ), Convex ℝ I →
      IsHyperbolicStationary α γ I → (∀ t ∈ I, T (γ t) ≠ hypNorthPole) →
      IsHyperbolicStationary α (T ∘ γ) I) :
    T hypNorthPole = hypNorthPole := by
  by_contra hne
  have hsymm : T.symm hypNorthPole ≠ hypNorthPole :=
    fun h ↦ hne (by simpa using (congrArg T h).symm)
  let u₀ : ℝ := dist (T.symm hypNorthPole) hypNorthPole
  have hu₀ : 0 < u₀ := dist_pos.mpr hsymm
  let I : Set ℝ := Set.Ioo u₀ (u₀ + 1)
  have hI_pos : I ⊆ Set.Ioi 0 := fun t ht ↦ hu₀.trans ht.1
  obtain ⟨L, hL_form, hL_T⟩ := isometry_eq_lorentzLinear T
  have hnorth_perp : ∀ v₀ : ℝ,
      TauCeti.lorentzForm (T.symm hypNorthPole).toHyperboloid.1
        (0, !₂[-Real.sin v₀, Real.cos v₀]) = 0 := fun v₀ ↦ by
    let γ : ℝ → HypPlane := fun s ↦ hypPsi s v₀
    have hstat0 := (isHyperbolicStationary_def α γ (Set.Ioi 0)).mp
      (hypGeodesic_through_northPole_stationary α v₀).2.2
    have hstatI : IsHyperbolicStationary α γ I :=
      (isHyperbolicStationary_def α γ I).mpr
        ⟨fun t ht ↦ hstat0.1 t (hI_pos ht), fun t ht ↦ hstat0.2.1 t (hI_pos ht),
          fun t ht ↦ hstat0.2.2.1 t (hI_pos ht),
          fun a b hab hsub ↦ hstat0.2.2.2 a b hab (hsub.trans hI_pos)⟩
    have havoid : ∀ t ∈ I, T (γ t) ≠ hypNorthPole := fun t ht heq ↦ by
      have hdist := congrArg (fun p : HypPlane ↦ dist p hypNorthPole)
        (T.injective (heq.trans (T.apply_symm_apply hypNorthPole).symm))
      rw [dist_hypPsi_northPole (hI_pos ht).le v₀] at hdist; exact ht.1.ne' hdist
    let a₀ : LorentzSpace := (0, !₂[-Real.sin v₀, Real.cos v₀])
    have hposL : 0 < (0 : ℝ) ^ 2 + TauCeti.lorentzForm (L a₀) (L a₀) := by
      rw [hL_form, lorentzForm_plane]
      simp only [a₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      linarith [Real.cos_sq_add_sin_sq v₀, neg_sq (Real.sin v₀)]
    have hC : ∀ t ∈ I, (T ∘ γ) t ∈ hypConstCurvSet (L a₀) 0 := fun t _ ↦ by
      rw [mem_hypConstCurvSet, Function.comp_apply, hL_T, hL_form, val_hypPsi, lorentzForm_plane]
      simp [a₀, hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one]; ring
    rcases hyperbolic_constCurvature_stationary_classification hα hposL (convex_Ioo u₀ (u₀ + 1))
        (by linarith : u₀ + 1 / 4 < u₀ + 3 / 4)
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        hC (hT γ I (convex_Ioo u₀ (u₀ + 1)) hstatI havoid) with ⟨-, hN_mem, -⟩ | ⟨h0, -⟩
    · have hL_symm : L (T.symm hypNorthPole).toHyperboloid.1 = (1, 0) := by
        rw [← hL_T, T.apply_symm_apply, val_hypNorthPole]
      rwa [mem_hypConstCurvSet, val_hypNorthPole, ← hL_symm, hL_form] at hN_mem
    · exact absurd rfl h0
  let q : LorentzSpace := (T.symm hypNorthPole).toHyperboloid.1
  have h0 := hnorth_perp 0; have hpi2 := hnorth_perp (Real.pi / 2)
  rw [lorentzForm_plane] at h0 hpi2
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, zero_add, sub_zero] at h0
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero, mul_neg, sub_zero, neg_eq_zero] at hpi2
  have hq_sq : q.1 ^ 2 = 1 := by
    have h := (T.symm hypNorthPole).time_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    change q.1 ^ 2 = 1 + (q.2 0 ^ 2 + q.2 1 ^ 2) at h; rw [h0, hpi2] at h; linarith
  have hq_pos : 0 < q.1 := TauCeti.Hyperboloid.time_pos (T.symm hypNorthPole).toHyperboloid
  exact hsymm (TauCeti.HyperboloidSpace.ext
    ((lorentzSpace_ext (by nlinarith) hpi2 h0).trans val_hypNorthPole.symm))

/-- Boundary failure at `α = 0`: there exists an isometry `T : HypPlane ≃ᵢ HypPlane`
(a Lorentz boost) preserving `0`-stationarity on all convex intervals avoiding `T.symm N`,
yet `T hypNorthPole ≠ hypNorthPole`. -/
theorem not_eq_northPole_of_maps_stationary_zero :
    ∃ T : HypPlane ≃ᵢ HypPlane,
      (∀ (γ : ℝ → HypPlane) (I : Set ℝ), Convex ℝ I →
        IsHyperbolicStationary 0 γ I → (∀ t ∈ I, T (γ t) ≠ hypNorthPole) →
        IsHyperbolicStationary 0 (T ∘ γ) I) ∧
      T hypNorthPole ≠ hypNorthPole := by
  let B (s : ℝ) : LorentzSpace →L[ℝ] LorentzSpace :=
    { toFun := fun p ↦ (Real.cosh s * p.1 + Real.sinh s * p.2 0,
        !₂[Real.sinh s * p.1 + Real.cosh s * p.2 0, p.2 1])
      map_add' := fun p q ↦ lorentzSpace_ext (by simp; ring) (by simp; ring) (by simp)
      map_smul' := fun r p ↦ lorentzSpace_ext (by simp; ring) (by simp; ring) (by simp)
      cont := ((continuous_const.mul continuous_fst).add (continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd))).prodMk <|
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_const.mul continuous_fst).add (continuous_const.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd))
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd }
  have hB_form : ∀ (s : ℝ) (u v : LorentzSpace),
      TauCeti.lorentzForm (B s u) (B s v) = TauCeti.lorentzForm u v := fun s u v ↦ by
    rw [lorentzForm_plane, lorentzForm_plane]
    simp only [B, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (Real.sinh s * u.1 + Real.cosh s * u.2 0) *
        (Real.sinh s * v.1 + Real.cosh s * v.2 0) + u.2 1 * v.2 1 -
        (Real.cosh s * u.1 + Real.sinh s * u.2 0) *
        (Real.cosh s * v.1 + Real.sinh s * v.2 0) -
        (u.2 0 * v.2 0 + u.2 1 * v.2 1 - u.1 * v.1) =
        -(u.1 * v.1 - u.2 0 * v.2 0) * (Real.cosh s ^ 2 - Real.sinh s ^ 2 - 1) := by ring
    have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 - 1 = 0 :=
      sub_eq_zero.mpr (Real.cosh_sq_sub_sinh_sq s)
    rw [hcs, mul_zero] at h1; linarith
  have hq : ∀ (s : ℝ) (p : LorentzSpace),
      TauCeti.minkowskiNormSq (B s p) = TauCeti.minkowskiNormSq p := fun s p ↦ by
    have h := hB_form s p p
    rw [lorentzForm_plane, lorentzForm_plane] at h
    rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs] at *; linarith
  have hfc : ∀ s : ℝ, MapsTo (B s) (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2))) := fun s p hp ↦ by
    have hmq_pos : 0 < TauCeti.minkowskiNormSq (B s p) := by
      rw [hq s p]; exact TauCeti.minkowskiNormSq_pos hp
    rw [TauCeti.mem_futureCone] at hp ⊢
    have hmq : ‖(B s p).2‖ ^ 2 < (B s p).1 ^ 2 := by
      rwa [TauCeti.minkowskiNormSq_def, sub_pos] at hmq_pos
    have h0sq : p.2 0 ^ 2 ≤ ‖p.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_right]; exact sq_nonneg _
    have hp_lt : ‖p.2‖ ^ 2 < p.1 ^ 2 := pow_lt_pow_left₀ hp (norm_nonneg _) two_ne_zero
    have hp1_pos : 0 < p.1 := lt_of_le_of_lt (norm_nonneg _) hp
    have h0abs : |p.2 0| < p.1 := by nlinarith [sq_abs (p.2 0), abs_nonneg (p.2 0)]
    have hsh_lt : |Real.sinh s| < Real.cosh s := by
      have hcs := Real.cosh_sq_sub_sinh_sq s; have := Real.cosh_pos s
      nlinarith [sq_abs (Real.sinh s), abs_nonneg (Real.sinh s)]
    have hmul : |Real.sinh s * p.2 0| < Real.cosh s * p.1 := by
      rw [abs_mul]; exact mul_lt_mul' hsh_lt.le h0abs (abs_nonneg _) (Real.cosh_pos s)
    have hB1 : 0 < (B s p).1 := by
      change 0 < Real.cosh s * p.1 + Real.sinh s * p.2 0; linarith [(abs_lt.mp hmul).1]
    nlinarith [norm_nonneg (B s p).2]
  let T : HypPlane ≃ᵢ HypPlane :=
    { toFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := B 1) (hq 1) (hfc 1)
      invFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := B (-1)) (hq (-1)) (hfc (-1))
      left_inv := fun p ↦ TauCeti.HyperboloidSpace.ext <| by
        rw [TauCeti.HyperboloidSpace.val_lorentzIsometry,
          TauCeti.HyperboloidSpace.val_lorentzIsometry]
        have hcs := Real.cosh_sq_sub_sinh_sq 1
        refine lorentzSpace_ext ?_ ?_ (by simp [B])
        · simp [B, Real.cosh_neg, Real.sinh_neg]; linear_combination p.toHyperboloid.1.1 * hcs
        · simp [B, Real.cosh_neg, Real.sinh_neg]; linear_combination p.toHyperboloid.1.2 0 * hcs
      right_inv := fun p ↦ TauCeti.HyperboloidSpace.ext <| by
        rw [TauCeti.HyperboloidSpace.val_lorentzIsometry,
          TauCeti.HyperboloidSpace.val_lorentzIsometry]
        have hcs := Real.cosh_sq_sub_sinh_sq 1
        refine lorentzSpace_ext ?_ ?_ (by simp [B])
        · simp [B, Real.cosh_neg, Real.sinh_neg]; linear_combination p.toHyperboloid.1.1 * hcs
        · simp [B, Real.cosh_neg, Real.sinh_neg]; linear_combination p.toHyperboloid.1.2 0 * hcs
      isometry_toFun := TauCeti.HyperboloidSpace.isometry_lorentzIsometry (hq 1) (hfc 1) }
  have hB_cross : ∀ u v : LorentzSpace,
      TauCeti.Hyperboloid.lorentzCross (B 1 u) (B 1 v) =
        B 1 (TauCeti.Hyperboloid.lorentzCross u v) := fun u v ↦ by
    rw [TauCeti.Hyperboloid.lorentzCross_def, TauCeti.Hyperboloid.lorentzCross_def]
    refine lorentzSpace_ext (by simp [B]; ring) (by simp [B]; ring) ?_
    simp [B]; linear_combination (u.1 * v.2 0 - u.2 0 * v.1) * Real.cosh_sq_sub_sinh_sq 1
  refine ⟨T, fun γ I _ hγ_stat havoid ↦ ?_, fun hfix ↦ ?_⟩
  · obtain ⟨-, hγ, hreg, hOn⟩ := (isHyperbolicStationary_def 0 γ I).mp hγ_stat
    have hcomp : (fun s ↦ (T (γ s)).toHyperboloid.1) =
        (B 1 : LorentzSpace →L[ℝ] LorentzSpace) ∘ fun s ↦ (γ s).toHyperboloid.1 :=
      funext fun s ↦ TauCeti.HyperboloidSpace.val_lorentzIsometry (hq 1) (hfc 1) (γ s)
    have hC2 : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ ((T ∘ γ) s).toHyperboloid.1) t := fun t ht ↦ by
      change ContDiffAt ℝ 2 (fun s ↦ (T (γ s)).toHyperboloid.1) t
      rw [hcomp]; exact ((B 1).contDiff.contDiffAt (n := 2)).comp t (hγ t ht)
    have hsp : ∀ t ∈ I, hypSpeed (T ∘ γ) t = hypSpeed γ t := fun t ht ↦ by
      rw [hypSpeed_def, hypSpeed_def]
      change Real.sqrt (TauCeti.lorentzForm (deriv (fun s ↦ (T (γ s)).toHyperboloid.1) t)
        (deriv (fun s ↦ (T (γ s)).toHyperboloid.1) t)) = _
      rw [hcomp, ((B 1).hasFDerivAt.comp_hasDerivAt t
        (deriv_data_of_contDiffAt (hγ t ht)).1.self_of_nhds.hasDerivAt).deriv, hB_form]
    refine (isHyperbolicStationary_def 0 (T ∘ γ) I).mpr
      ⟨havoid, hC2, fun t ht ↦ by rw [hsp t ht]; exact hreg t ht, fun a b hab hsub ↦ ?_⟩
    have hcurv0 := (isHyperbolicStationaryOn_iff_curvature hab
      (fun s hs ↦ ((isHyperbolicStationary_def 0 γ I).mp hγ_stat).1 s (hsub hs))
      (fun s hs ↦ hγ s (hsub hs)) (fun s hs ↦ hreg s (hsub hs))).mp (hOn a b hab hsub)
    refine (isHyperbolicStationaryOn_iff_curvature hab (fun s hs ↦ havoid s (hsub hs))
      (fun s hs ↦ hC2 s (hsub hs)) (fun s hs ↦ by
        change 0 < hypSpeed (T ∘ γ) s
        rw [hsp s (hsub hs)]; exact hreg s (hsub hs))).mpr
      fun s hs ↦ ?_
    have hsI := hsub hs
    obtain ⟨hd1, hd2⟩ := deriv_data_of_contDiffAt (hγ s hsI)
    have hdT1 : ∀ r, DifferentiableAt ℝ (fun y ↦ (γ y).toHyperboloid.1) r →
        deriv (fun y ↦ (T (γ y)).toHyperboloid.1) r =
          B 1 (deriv (fun y ↦ (γ y).toHyperboloid.1) r) := fun r hr ↦ by
      rw [hcomp]; exact ((B 1).hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).deriv
    have hdT2 : deriv (deriv (fun y ↦ ((T ∘ γ) y).toHyperboloid.1)) s =
        B 1 (deriv (deriv (fun y ↦ (γ y).toHyperboloid.1)) s) := by
      have hev : deriv (fun y ↦ (T (γ y)).toHyperboloid.1) =ᶠ[𝓝 s]
          fun y ↦ B 1 (deriv (fun z ↦ (γ z).toHyperboloid.1) y) :=
        hd1.mono fun r hr ↦ hdT1 r hr
      change deriv (deriv (fun y ↦ (T (γ y)).toHyperboloid.1)) s = _
      rw [hev.deriv_eq]; exact ((B 1).hasFDerivAt.comp_hasDerivAt s hd2.hasDerivAt).deriv
    have hTval : (T (γ s)).toHyperboloid.1 = B 1 (γ s).toHyperboloid.1 :=
      TauCeti.HyperboloidSpace.val_lorentzIsometry (hq 1) (hfc 1) (γ s)
    have hinT : hypInwardNormal (T ∘ γ) s = B 1 (hypInwardNormal γ s) := by
      simp only [hypInwardNormal_def, hypNormal_def, Function.comp_apply]
      rw [hsp s hsI, hdT1 s hd1.self_of_nhds, hTval, hB_cross, ← map_smul, ← map_neg]
    have hcurvT : hypCurvature (T ∘ γ) s = hypCurvature γ s := by
      rw [hypCurvature_def, hypCurvature_def, hdT2, hinT, hB_form, hsp s hsI]
    have h0' := hcurv0 s hs; simp only [zero_mul, zero_div] at h0' ⊢
    change hypCurvature (T ∘ γ) s = 0
    rw [hcurvT, h0']
  · have h1 := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.1) hfix
    have hT_north : (T hypNorthPole).toHyperboloid.1 = B 1 hypNorthPole.toHyperboloid.1 :=
      TauCeti.HyperboloidSpace.val_lorentzIsometry (hq 1) (hfc 1) hypNorthPole
    rw [hT_north, val_hypNorthPole] at h1
    simp only [B, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.zero_apply, mul_one, mul_zero, add_zero] at h1
    exact (Real.one_lt_cosh.mpr one_ne_zero).ne' h1

/-- Boundary counterexample at `α = 0`: there exists a non-radial geodesic
(`hypNorthPole ∉ hypConstCurvSet a 0`, `τ = 0`, `⟨a, a⟩_{-1} = 1`) that is `0`-stationary on all of
`ℝ` without passing through `hypNorthPole`. -/
theorem exists_nonRadial_geodesic_stationary_zero :
    ∃ (a : LorentzSpace) (γ : ℝ → HypPlane),
      TauCeti.lorentzForm a a = 1 ∧ (∀ t : ℝ, γ t ∈ hypConstCurvSet a 0) ∧
        IsHyperbolicStationary 0 γ Set.univ ∧ hypNorthPole ∉ hypConstCurvSet a 0 ∧
        ¬ ∃ v₀ : ℝ, ∀ t : ℝ, ∃ u > 0, γ t = hypPsi u v₀ := by
  let a : LorentzSpace := (1, !₂[Real.sqrt 2, 0])
  obtain ⟨γ, hγ_val, hγ_c2, hsp_pos⟩ := hypCurve_of_coords
    (fun s ↦ Real.cosh s * Real.sqrt 2) Real.cosh Real.sinh
    (fun s ↦ Real.sinh s * Real.sqrt 2) Real.sinh Real.cosh
    (by fun_prop) Real.contDiff_cosh Real.contDiff_sinh
    (fun t ↦ (Real.hasDerivAt_cosh t).mul_const (Real.sqrt 2))
    Real.hasDerivAt_cosh Real.hasDerivAt_sinh
    (fun t ↦ mul_pos (Real.cosh_pos t) (Real.sqrt_pos.mpr zero_lt_two))
    (fun t ↦ by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [mul_pow, h2]; linear_combination 2 * Real.cosh_sq_sub_sinh_sq t -
        Real.cosh_sq_sub_sinh_sq t)
    (fun t ↦ by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h : Real.sinh t ^ 2 + Real.cosh t ^ 2 - (Real.sinh t * Real.sqrt 2) ^ 2 = 1 := by
        simp only [mul_pow, h2]; linear_combination Real.cosh_sq_sub_sinh_sq t
      linarith)
  let e₀ : LorentzSpace := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  let e₁ : LorentzSpace := (0, !₂[1, 0]); let e₂ : LorentzSpace := (0, !₂[0, 1])
  have hγ_second : ∀ t : ℝ, deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t =
      (γ t).toHyperboloid.1 := fun t ↦ by
    have hderiv1 : ∀ s : ℝ, deriv (fun r ↦ (γ r).toHyperboloid.1) s =
        (Real.sinh s * Real.sqrt 2) • e₀ + Real.sinh s • e₁ + Real.cosh s • e₂ := fun s ↦ by
      have hfn : (fun r ↦ (γ r).toHyperboloid.1) = fun r ↦
          (Real.cosh r * Real.sqrt 2) • e₀ + Real.cosh r • e₁ + Real.sinh r • e₂ :=
        funext fun r ↦ by
          rw [hγ_val r]
          exact lorentzSpace_ext (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
            (by simp [e₀, e₁, e₂])
      have hd1 : HasDerivAt
          (fun r ↦ (Real.cosh r * Real.sqrt 2) • e₀ + Real.cosh r • e₁ + Real.sinh r • e₂)
          ((Real.sinh s * Real.sqrt 2) • e₀ + Real.sinh s • e₁ + Real.cosh s • e₂) s :=
        (((((Real.hasDerivAt_cosh s).mul_const (Real.sqrt 2)).smul_const e₀).add
          ((Real.hasDerivAt_cosh s).smul_const e₁)).add
          ((Real.hasDerivAt_sinh s).smul_const e₂))
      rw [hfn, hd1.deriv]
    have hd2 : HasDerivAt
        (fun s ↦ (Real.sinh s * Real.sqrt 2) • e₀ + Real.sinh s • e₁ + Real.cosh s • e₂)
        ((Real.cosh t * Real.sqrt 2) • e₀ + Real.cosh t • e₁ + Real.sinh t • e₂) t :=
      (((((Real.hasDerivAt_sinh t).mul_const (Real.sqrt 2)).smul_const e₀).add
        ((Real.hasDerivAt_sinh t).smul_const e₁)).add
        ((Real.hasDerivAt_cosh t).smul_const e₂))
    rw [funext hderiv1, hd2.deriv, hγ_val t]
    exact lorentzSpace_ext (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
  refine ⟨a, γ, by rw [lorentzForm_plane]; norm_num [a],
    fun t ↦ by rw [mem_hypConstCurvSet, hγ_val t, lorentzForm_plane]; simp [a], ?_,
    by rw [mem_hypConstCurvSet, val_hypNorthPole, lorentzForm_plane]; simp [a], ?_⟩
  · rw [isHyperbolicStationary_iff_curvature convex_univ (a₀ := 0) (b₀ := 1) zero_lt_one
      (subset_univ _)
      (fun t _ heq ↦ by
        have h1 := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.1) heq
        rw [hγ_val t, val_hypNorthPole] at h1
        have := Real.one_le_cosh t; have := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
        nlinarith)
      (fun t _ ↦ hγ_c2 t) (fun t _ ↦ hsp_pos t)]
    intro t _
    rw [hypCurvature_def, hγ_second t, TauCeti.lorentzForm_comm, lorentzForm_hypInwardNormal_pos]
    simp
  · rintro ⟨v₀, hv⟩; obtain ⟨u0, _, h0⟩ := hv 0; obtain ⟨u1, _, h1⟩ := hv 1
    have h0y := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.2 1) h0
    have h1y := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.2 1) h1
    have h0x := congrArg (fun p : HypPlane ↦ p.toHyperboloid.1.2 0) h0
    rw [hγ_val 0, val_hypPsi] at h0y h0x; rw [hγ_val 1, val_hypPsi] at h1y
    simp only [Matrix.cons_val_one, hypPsiVec_snd_one, Real.sinh_zero] at h0y h1y
    simp only [Matrix.cons_val_zero, Real.cosh_zero, hypPsiVec_snd_zero] at h0x
    have hsin0 : Real.sin v₀ = 0 := by
      rcases mul_eq_zero.mp h0y.symm with hshu | hsin0
      · rw [hshu, zero_mul] at h0x; exact absurd h0x.symm zero_ne_one
      · exact hsin0
    rw [hsin0, mul_zero] at h1y; exact (Real.sinh_pos_iff.mpr zero_lt_one).ne' h1y

end Papers.arxiv_2510_00544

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

public import Papers.arxiv_2501_08746.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus Helpers and Coefficient Accessors (`arXiv:2501.08746`)

Shared analytical infrastructure for `Papers.«arxiv-2501.08746»`:

1. **Admissible Stefan coefficient accessors**: projections, positivity/continuity lemmas, and
   the exponential non-vacuity witness (`IsAdmissibleStefanCoeffs.continuousOn_L`,
   `IsAdmissibleStefanCoeffs.continuousOn_wm`, `exists_isAdmissibleStefanCoeffs`).
2. **Partial derivative calculus**: `HasDerivAt` bridges (`hasDerivAt_partialSpace`,
   `hasDerivAt_partialSpace2`, `hasDerivAt_partialSpace3`, `hasDerivAt_partialTime`), congruence
   lemmas, the curve chain rule (`hasDerivAt_comp_curve`), and Clairaut mixed-partial symmetry
   (`partialSpace_partialTime_eq`).
3. **Open-interval FTC**: `integral_eq_sub_of_hasDerivAt_Ioo`.
4. **Moving-boundary interval integrals**: continuity (`continuousOn_intervalIntegral_moving_total`,
   `continuousOn_intervalIntegral_moving_left`, `continuousOn_intervalIntegral_moving_right`) and
   `0^+` limit (`tendsto_intervalIntegral_zero_of_endpoint_tendsto_zero`).
5. **Moving-endpoint Leibniz integral rule**: `hasDerivAt_intervalIntegral_moving` and
   `hasDerivAt_intervalIntegral_moving_right`.
6. **Two-dimensional triangular inverse function theorem**: `hasStrictFDerivAt_triangular_inv`,
   `hasDerivAt_triangular_inv_space`, and `hasDerivAt_triangular_inv_time`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### 1. `IsAdmissibleStefanCoeffs` Accessors and Non-Vacuity -/

/-- Continuity of `L` on `(0, ∞)` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.continuousOn_L {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) : ContinuousOn L (Ioi 0) :=
  (isAdmissibleStefanCoeffs_iff.mp h).1

/-- Continuity of `v` on `(0, ∞)` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.continuousOn_v {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) : ContinuousOn v (Ioi 0) :=
  (isAdmissibleStefanCoeffs_iff.mp h).2.1

/-- Positivity of `L(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.L_pos {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : 0 < L t :=
  (isAdmissibleStefanCoeffs_iff.mp h).2.2.1 t ht

/-- Non-vanishing of `L(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.L_ne_zero {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : L t ≠ 0 :=
  ne_of_gt (h.L_pos ht)

/-- Differentiability of `w_m` at `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.differentiableAt_wm {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ w_m t :=
  (isAdmissibleStefanCoeffs_iff.mp h).2.2.2.1 t ht

/-- Continuity of `w_m` on `(0, ∞)` derived from `differentiableAt_wm`. -/
theorem IsAdmissibleStefanCoeffs.continuousOn_wm {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) : ContinuousOn w_m (Ioi 0) :=
  fun _ ht ↦ (h.differentiableAt_wm ht).continuousAt.continuousWithinAt

/-- Positivity of `w_m(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.wm_pos {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : 0 < w_m t :=
  ((isAdmissibleStefanCoeffs_iff.mp h).2.2.2.2.1 t ht).1

/-- Non-vanishing of `w_m(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.wm_ne_zero {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : w_m t ≠ 0 :=
  ne_of_gt (h.wm_pos ht)

/-- Strict inequality `w_m(t) < v(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.wm_lt_v {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : w_m t < v t :=
  ((isAdmissibleStefanCoeffs_iff.mp h).2.2.2.2.1 t ht).2

/-- Positivity of `v(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.v_pos {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : 0 < v t :=
  lt_trans (h.wm_pos ht) (h.wm_lt_v ht)

/-- Non-vanishing of `v(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.v_ne_zero {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : v t ≠ 0 :=
  ne_of_gt (h.v_pos ht)

/-- Positivity of `v(t) / w_m(t)` for `t > 0` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.v_div_wm_pos {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) {t : ℝ} (ht : 0 < t) : 0 < v t / w_m t :=
  div_pos (h.v_pos ht) (h.wm_pos ht)

/-- Initial compatibility `v(0) = w_m(0)` from `IsAdmissibleStefanCoeffs`. -/
theorem IsAdmissibleStefanCoeffs.v_zero_eq_wm_zero {L v w_m : ℝ → ℝ}
    (h : IsAdmissibleStefanCoeffs L v w_m) : v 0 = w_m 0 :=
  (isAdmissibleStefanCoeffs_iff.mp h).2.2.2.2.2

/-- Concrete admissible Stefan coefficient triple `L(t) = 1`, `v(t) = exp t`, `w_m(t) = 1`. -/
theorem isAdmissibleStefanCoeffs_exp :
    IsAdmissibleStefanCoeffs (fun _ ↦ 1) Real.exp (fun _ ↦ 1) := by
  rw [isAdmissibleStefanCoeffs_iff]
  refine ⟨continuousOn_const, Real.continuous_exp.continuousOn, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ differentiableAt_const 1, fun t ht ↦ ⟨zero_lt_one, ?_⟩, Real.exp_zero⟩
  simpa using Real.one_lt_exp_iff.mpr ht

/-- Non-vacuity of `IsAdmissibleStefanCoeffs`. -/
theorem exists_isAdmissibleStefanCoeffs :
    ∃ L v w_m : ℝ → ℝ, IsAdmissibleStefanCoeffs L v w_m :=
  ⟨fun _ ↦ 1, Real.exp, fun _ ↦ 1, isAdmissibleStefanCoeffs_exp⟩

/-! ### 2. Partial Derivative Calculus Helpers -/

/-- `HasDerivAt` for the first spatial slice `ξ ↦ u ξ t` at `z`. -/
theorem hasDerivAt_partialSpace {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hd : DifferentiableAt ℝ (fun ξ ↦ u ξ t) z) :
    HasDerivAt (fun ξ ↦ u ξ t) (partialSpace u z t) z := by
  rw [partialSpace_apply]
  exact hd.hasDerivAt

/-- `HasDerivAt` for the first spatial derivative slice `ξ ↦ partialSpace u ξ t` at `z`. -/
theorem hasDerivAt_partialSpace2 {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hd : DifferentiableAt ℝ (fun ξ ↦ partialSpace u ξ t) z) :
    HasDerivAt (fun ξ ↦ partialSpace u ξ t) (partialSpace2 u z t) z := by
  rw [partialSpace2_apply]
  have hfn : (fun ξ ↦ partialSpace u ξ t) = deriv (fun ξ ↦ u ξ t) := by
    ext ξ; exact partialSpace_apply u ξ t
  rw [← hfn]
  exact hd.hasDerivAt

/-- `HasDerivAt` for the second spatial derivative slice `ξ ↦ partialSpace2 u ξ t` at `z`. -/
theorem hasDerivAt_partialSpace3 {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hd : DifferentiableAt ℝ (fun ξ ↦ partialSpace2 u ξ t) z) :
    HasDerivAt (fun ξ ↦ partialSpace2 u ξ t) (partialSpace3 u z t) z := by
  rw [partialSpace3_apply]
  have hfn : (fun ξ ↦ partialSpace2 u ξ t) = deriv (deriv (fun ξ ↦ u ξ t)) := by
    ext ξ; exact partialSpace2_apply u ξ t
  rw [← hfn]
  exact hd.hasDerivAt

/-- `HasDerivAt` for the time slice `τ ↦ u z τ` at `t`. -/
theorem hasDerivAt_partialTime {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hd : DifferentiableAt ℝ (fun τ ↦ u z τ) t) :
    HasDerivAt (fun τ ↦ u z τ) (partialTime u z t) t := by
  rw [partialTime_apply]
  exact hd.hasDerivAt

/-- Iterating `partialSpace` twice equals `partialSpace2`. -/
theorem partialSpace_partialSpace (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialSpace (partialSpace u) z t = partialSpace2 u z t := by
  rw [partialSpace_apply, partialSpace_def, partialSpace2_apply]

/-- Applying `partialSpace` to `partialSpace2` equals `partialSpace3`. -/
theorem partialSpace_partialSpace2 (u : ℝ → ℝ → ℝ) (z t : ℝ) :
    partialSpace (partialSpace2 u) z t = partialSpace3 u z t := by
  rw [partialSpace_apply, partialSpace2_def, partialSpace3_apply]

/-- Congruence for `partialSpace` when two functions agree on the spatial slice at `t`. -/
theorem partialSpace_congr_space {u v : ℝ → ℝ → ℝ} {z t : ℝ}
    (h : ∀ ξ, u ξ t = v ξ t) : partialSpace u z t = partialSpace v z t := by
  rw [partialSpace_apply, partialSpace_apply,
    show (fun ξ ↦ u ξ t) = fun ξ ↦ v ξ t from funext h]

/-- Congruence for `partialSpace2` when two functions agree on the spatial slice at `t`. -/
theorem partialSpace2_congr_space {u v : ℝ → ℝ → ℝ} {z t : ℝ}
    (h : ∀ ξ, u ξ t = v ξ t) : partialSpace2 u z t = partialSpace2 v z t := by
  rw [partialSpace2_apply, partialSpace2_apply,
    show (fun ξ ↦ u ξ t) = fun ξ ↦ v ξ t from funext h]

/-- Congruence for `partialTime` when two functions agree in a neighborhood of `t` at `z`. -/
theorem partialTime_congr_nhds {u v : ℝ → ℝ → ℝ} {z t : ℝ}
    (h : (fun τ ↦ u z τ) =ᶠ[𝓝 t] fun τ ↦ v z τ) :
    partialTime u z t = partialTime v z t := by
  rw [partialTime_apply, partialTime_apply, h.deriv_eq]

private theorem partialSpace_eq_fderiv {u : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {z t : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) L (z, t)) :
    partialSpace u z t = L (1, 0) := by
  have hcomp : HasDerivAt (Function.uncurry u ∘ fun ξ ↦ (ξ, t)) (L (1, 0)) z :=
    hu.comp_hasDerivAt z (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))
  rw [partialSpace_apply]
  exact hcomp.deriv

private theorem partialTime_eq_fderiv {u : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {z t : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) L (z, t)) :
    partialTime u z t = L (0, 1) := by
  have hcomp : HasDerivAt (Function.uncurry u ∘ fun τ ↦ (z, τ)) (L (0, 1)) t :=
    hu.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))
  rw [partialTime_apply]
  exact hcomp.deriv

/-- Chain rule along a curve `τ ↦ (c τ, τ)` from a total Fréchet derivative `L`. -/
theorem hasDerivAt_comp_curve_of_hasFDerivAt {u : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {t : ℝ}
    (hu : HasFDerivAt (Function.uncurry u) L (c t, t))
    (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ u (c τ) τ)
      (partialSpace u (c t) t * deriv c t + partialTime u (c t) t) t := by
  let γ : ℝ → ℝ × ℝ := fun τ ↦ (c τ, τ)
  have hγ : HasDerivAt γ (deriv c t, 1) t :=
    HasDerivAt.prodMk hc.hasDerivAt (hasDerivAt_id' t)
  have hcomp : HasDerivAt (Function.uncurry u ∘ γ) (L (deriv c t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := γ) t hu hγ
  have hsplit : (deriv c t, (1 : ℝ)) = deriv c t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL_eq : L (deriv c t, 1) =
      partialSpace u (c t) t * deriv c t + partialTime u (c t) t := by
    rw [hsplit, L.map_add, L.map_smul, smul_eq_mul,
      ← partialSpace_eq_fderiv hu, ← partialTime_eq_fderiv hu]
    ring
  simpa [γ, Function.comp_def, Function.uncurry, hL_eq] using hcomp

/-- Chain rule along a differentiable curve `τ ↦ (c τ, τ)` for a differentiable map
`Function.uncurry u`. -/
theorem hasDerivAt_comp_curve {u : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (c t, t))
    (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun τ ↦ u (c τ) τ)
      (partialSpace u (c t) t * deriv c t + partialTime u (c t) t) t :=
  hasDerivAt_comp_curve_of_hasFDerivAt hu.hasFDerivAt hc

/-- Symmetry of mixed partial derivatives `u_{tz} = u_{zt}` under `C^2` regularity at `(z, t)`. -/
theorem partialSpace_partialTime_eq {u : ℝ → ℝ → ℝ} {z t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (z, t)) :
    partialSpace (partialTime u) z t = partialTime (partialSpace u) z t := by
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry u) (z, t) :=
    hu.isSymmSndFDerivAt (by simp)
  have hu1 : ContDiffAt ℝ 1 (Function.uncurry u) (z, t) := hu.of_le (by simp)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (z, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev_diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (z, t), DifferentiableAt ℝ (Function.uncurry u) p :=
    (hu1.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have h_pt_eq :
      (fun ξ ↦ partialTime u ξ t) =ᶠ[𝓝 z]
        fun ξ ↦ fderiv ℝ (Function.uncurry u) (ξ, t) (0, 1) :=
    ((continuous_id.continuousAt.prodMk continuousAt_const).tendsto.eventually
      hev_diff).mono fun _ hξ ↦ partialTime_eq_fderiv hξ.hasFDerivAt
  have h_ps_eq :
      (fun τ ↦ partialSpace u z τ) =ᶠ[𝓝 t]
        fun τ ↦ fderiv ℝ (Function.uncurry u) (z, τ) (1, 0) :=
    ((continuousAt_const.prodMk continuous_id.continuousAt).tendsto.eventually
      hev_diff).mono fun _ hτ ↦ partialSpace_eq_fderiv hτ.hasFDerivAt
  have h_eval_time :
      HasFDerivAt (fun p ↦ fderiv ℝ (Function.uncurry u) p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (z, t))) (z, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (z, t) hfderiv_diff.hasFDerivAt
  have h_eval_space :
      HasFDerivAt (fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (z, t))) (z, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (z, t) hfderiv_diff.hasFDerivAt
  have h_space_time :
      HasDerivAt (fun ξ ↦ partialTime u ξ t)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (z, t) (1, 0) (0, 1)) z :=
    (h_eval_time.comp_hasDerivAt z
      (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))).congr_of_eventuallyEq
      h_pt_eq
  have h_time_space :
      HasDerivAt (fun τ ↦ partialSpace u z τ)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (z, t) (0, 1) (1, 0)) t :=
    (h_eval_space.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))).congr_of_eventuallyEq
      h_ps_eq
  rw [partialSpace_apply, partialTime_apply, h_space_time.deriv, h_time_space.deriv]
  exact hsymm.eq (1, 0) (0, 1)

/-! ### 3. Fundamental Theorem of Calculus on `(a, b)` -/

/-- Fundamental theorem of calculus for `F` continuous on `[a, b]` and differentiable on `(a, b)`
with `IntervalIntegrable` derivative `f`. -/
theorem integral_eq_sub_of_hasDerivAt_Ioo {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF hd hf

/-! ### 4. Moving-Boundary Interval Integral Continuity and `0^+` Limit -/

private theorem continuousOn_intervalIntegral_univ {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) ((univ : Set ℝ) ×ˢ Ioi 0)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in q.1..q.2.1, g ξ q.2.2)
      ((univ : Set ℝ) ×ˢ (univ : Set ℝ) ×ˢ Ioi 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨u₀, v₀, t₀⟩ ⟨_, _, ht₀ : 0 < t₀⟩ ε hε
  set R : ℝ := max |u₀| |v₀| + 1
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (t₀ / 2) (t₀ + 1)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg_K : ContinuousOn (Function.uncurry g) K :=
    hg.mono fun ⟨ξ, t⟩ ⟨_, ht1, _⟩ ↦ ⟨mem_univ ξ, show 0 < t by dsimp only at ht1; linarith⟩
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hg_K
  set M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hg_unif := (Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous hg_K)) (ε / (3 * (|v₀ - u₀| + 1))) (by positivity)
  obtain ⟨η, hη_pos, hη⟩ := hg_unif
  set δ : ℝ := min (min (t₀ / 2) 1) (min η (ε / (3 * M')))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) zero_lt_one) (lt_min hη_pos (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨u, v, t⟩ ⟨_, _, ht_pos : 0 < t⟩ hdist
  have hdist_u : |u - u₀| < δ := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdist_vt : dist (v, t) (v₀, t₀) < δ := lt_of_le_of_lt (le_max_right _ _) hdist
  have hdist_v : |v - v₀| < δ := lt_of_le_of_lt (le_max_left _ _) hdist_vt
  have hdist_t : |t - t₀| < δ := lt_of_le_of_lt (le_max_right _ _) hdist_vt
  have hδ_t : δ ≤ t₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_η : δ ≤ η := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_M : δ ≤ ε / (3 * M') := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht_mem : t ∈ Icc (t₀ / 2) (t₀ + 1) := by
    rw [abs_sub_lt_iff] at hdist_t; exact ⟨by linarith, by linarith⟩
  have ht₀_mem : t₀ ∈ Icc (t₀ / 2) (t₀ + 1) := ⟨by linarith, by linarith⟩
  have hu₀_mem : u₀ ∈ Icc (-R) R :=
    abs_le.mp (le_trans (le_max_left _ _) (by linarith))
  have hv₀_mem : v₀ ∈ Icc (-R) R :=
    abs_le.mp (le_trans (le_max_right _ _) (by linarith))
  have hu_mem : u ∈ Icc (-R) R := by
    rw [abs_sub_lt_iff] at hdist_u
    rcases abs_le.mp (le_trans (le_max_left |u₀| |v₀|) (by linarith : max |u₀| |v₀| ≤ R - 1)) with
      ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hv_mem : v ∈ Icc (-R) R := by
    rw [abs_sub_lt_iff] at hdist_v
    rcases abs_le.mp (le_trans (le_max_right |u₀| |v₀|) (by linarith : max |u₀| |v₀| ≤ R - 1)) with
      ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have h_int_t : ∀ a b, IntervalIntegrable (fun ξ ↦ g ξ t) volume a b := fun a b ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ _ ↦ ⟨mem_univ ξ, ht_pos⟩).intervalIntegrable
  have h_int_t₀ : IntervalIntegrable (fun ξ ↦ g ξ t₀) volume u₀ v₀ :=
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun ξ _ ↦ ⟨mem_univ ξ, ht₀⟩).intervalIntegrable
  have hsplit_1 : (∫ ξ in u..v, g ξ t) - (∫ ξ in u₀..v₀, g ξ t) =
      (∫ ξ in u..u₀, g ξ t) + (∫ ξ in v₀..v, g ξ t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (h_int_t u u₀) (h_int_t u₀ v₀)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (h_int_t u v₀) (h_int_t v₀ v)
    linarith
  have hsplit_2 : (∫ ξ in u₀..v₀, g ξ t) - (∫ ξ in u₀..v₀, g ξ t₀) =
      ∫ ξ in u₀..v₀, (g ξ t - g ξ t₀) :=
    (intervalIntegral.integral_sub (h_int_t u₀ v₀) h_int_t₀).symm
  have hbound_M : ∀ a b, a ∈ Icc (-R) R → b ∈ Icc (-R) R →
      ‖∫ ξ in a..b, g ξ t‖ ≤ M' * |b - a| := fun a b ha hb ↦
    intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦
      le_trans (hM (ξ, t) ⟨uIcc_subset_Icc ha hb (uIoc_subset_uIcc hξ), ht_mem⟩)
        (by linarith [le_max_left M 0])
  have hbound_t :
      ‖∫ ξ in u₀..v₀, (g ξ t - g ξ t₀)‖ ≤ (ε / (3 * (|v₀ - u₀| + 1))) * |v₀ - u₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    have hξ_mem : ξ ∈ Icc (-R) R := uIcc_subset_Icc hu₀_mem hv₀_mem (uIoc_subset_uIcc hξ)
    have hdist_pair : dist (ξ, t) (ξ, t₀) < η := by
      have h_eq : dist (ξ, t) (ξ, t₀) = |t - t₀| := by simp [Prod.dist_eq, Real.dist_eq]
      rw [h_eq]; exact lt_of_lt_of_le hdist_t hδ_η
    exact le_of_lt (hη (ξ, t) ⟨hξ_mem, ht_mem⟩ (ξ, t₀) ⟨hξ_mem, ht₀_mem⟩ hdist_pair)
  have h_eps_u : M' * |u₀ - u| < ε / 3 := by
    have h1 : |u₀ - u| < ε / (3 * M') := by rw [abs_sub_comm]; exact lt_of_lt_of_le hdist_u hδ_M
    calc M' * |u₀ - u| < M' * (ε / (3 * M')) := mul_lt_mul_of_pos_left h1 hM'_pos
      _ = ε / 3 := by field_simp [hM'_pos.ne']
  have h_eps_v : M' * |v - v₀| < ε / 3 := by
    calc M' * |v - v₀| < M' * (ε / (3 * M')) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist_v hδ_M) hM'_pos
      _ = ε / 3 := by field_simp [hM'_pos.ne']
  have h_eps_t : (ε / (3 * (|v₀ - u₀| + 1))) * |v₀ - u₀| < ε / 3 := by
    have hpos : 0 < |v₀ - u₀| + 1 := by positivity
    calc (ε / (3 * (|v₀ - u₀| + 1))) * |v₀ - u₀|
        < (ε / (3 * (|v₀ - u₀| + 1))) * (|v₀ - u₀| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [hpos.ne']
  rw [Real.dist_eq]
  calc |(∫ ξ in u..v, g ξ t) - (∫ ξ in u₀..v₀, g ξ t₀)|
      = |((∫ ξ in u..u₀, g ξ t) + (∫ ξ in v₀..v, g ξ t)) +
          (∫ ξ in u₀..v₀, (g ξ t - g ξ t₀))| := by congr 1; linarith [hsplit_1, hsplit_2]
    _ ≤ |∫ ξ in u..u₀, g ξ t| + |∫ ξ in v₀..v, g ξ t| +
          |∫ ξ in u₀..v₀, (g ξ t - g ξ t₀)| := by
        grw [abs_add_le, abs_add_le]
    _ ≤ M' * |u₀ - u| + M' * |v - v₀| + (ε / (3 * (|v₀ - u₀| + 1))) * |v₀ - u₀| := by
        simpa [Real.norm_eq_abs] using add_le_add
          (add_le_add (hbound_M u u₀ hu_mem hu₀_mem) (hbound_M v₀ v hv₀_mem hv_mem)) hbound_t
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Joint continuity of `∫ ξ in u..v, f ξ t` on moving intervals `[a t, b t]` for `t > 0`. -/
theorem continuousOn_intervalIntegral_moving_endpoints {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hab : ∀ t, 0 < t → a t ≤ b t)
    (hf : ContinuousOn (Function.uncurry f)
      {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in q.1..q.2.1, f ξ q.2.2)
      {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ a q.2.2 ≤ q.1 ∧ q.1 ≤ b q.2.2 ∧
        a q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ b q.2.2} := by
  let g : ℝ → ℝ → ℝ := fun ξ t ↦ f (max (a t) (min ξ (b t))) t
  have hg_cont : ContinuousOn (Function.uncurry g) ((univ : Set ℝ) ×ˢ Ioi 0) := by
    have ha_snd : ContinuousOn (fun q : ℝ × ℝ ↦ a q.2) ((univ : Set ℝ) ×ˢ Ioi 0) :=
      ha.comp continuous_snd.continuousOn fun q hq ↦ hq.2
    have hb_snd : ContinuousOn (fun q : ℝ × ℝ ↦ b q.2) ((univ : Set ℝ) ×ˢ Ioi 0) :=
      hb.comp continuous_snd.continuousOn fun q hq ↦ hq.2
    have hclamp : ContinuousOn (fun q : ℝ × ℝ ↦ max (a q.2) (min q.1 (b q.2)))
        ((univ : Set ℝ) ×ˢ Ioi 0) :=
      ha_snd.sup (continuous_fst.continuousOn.inf hb_snd)
    refine hf.comp (hclamp.prodMk continuous_snd.continuousOn) ?_
    rintro ⟨ξ, t⟩ ⟨_, ht : 0 < t⟩
    exact ⟨ht, le_max_left _ _, max_le (hab t ht) (min_le_right _ _)⟩
  have hG : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in q.1..q.2.1, g ξ q.2.2)
      {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ a q.2.2 ≤ q.1 ∧ q.1 ≤ b q.2.2 ∧
        a q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ b q.2.2} :=
    (continuousOn_intervalIntegral_univ hg_cont).mono fun q hq ↦
      ⟨mem_univ q.1, mem_univ q.2.1, hq.1⟩
  refine hG.congr ?_
  rintro ⟨u, v, t⟩ ⟨ht, hau, hub, hav, hvb⟩
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  have hξ_mem : ξ ∈ Icc (a t) (b t) := uIcc_subset_Icc ⟨hau, hub⟩ ⟨hav, hvb⟩ hξ
  simp only [g, min_eq_left hξ_mem.2, max_eq_right hξ_mem.1]

/-- Continuity on `(0, ∞)` of `t ↦ ∫ ξ in (a t)..(b t), f ξ t`. -/
theorem continuousOn_intervalIntegral_moving_total {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hab : ∀ t, 0 < t → a t ≤ b t)
    (hf : ContinuousOn (Function.uncurry f)
      {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}) :
    ContinuousOn (fun t ↦ ∫ ξ in (a t)..(b t), f ξ t) (Ioi 0) :=
  (continuousOn_intervalIntegral_moving_endpoints ha hb hab hf).comp
    (ha.prodMk (hb.prodMk continuousOn_id))
    fun t ht ↦ ⟨ht, le_rfl, hab t ht, hab t ht, le_rfl⟩

/-- Continuity of `p ↦ ∫ ξ in p.1..(b p.2), f ξ p.2` on `{p | 0 < p.2 ∧ a p.2 ≤ p.1 ≤ b p.2}`.
-/
theorem continuousOn_intervalIntegral_moving_left {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hab : ∀ t, 0 < t → a t ≤ b t)
    (hf : ContinuousOn (Function.uncurry f)
      {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in p.1..(b p.2), f ξ p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2}
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, b p.2, p.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((hb.comp continuous_snd.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ S) ↦ hp.1).prodMk
        continuous_snd.continuousOn)
  refine (continuousOn_intervalIntegral_moving_endpoints ha hb hab hf).comp hmap ?_
  rintro ⟨z, t⟩ ⟨ht, haz, hzb⟩
  exact ⟨ht, haz, hzb, hab t ht, le_rfl⟩

/-- Continuity of `p ↦ ∫ ξ in (a p.2)..p.1, f ξ p.2` on `{p | 0 < p.2 ∧ a p.2 ≤ p.1 ≤ b p.2}`.
-/
theorem continuousOn_intervalIntegral_moving_right {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (hab : ∀ t, 0 < t → a t ≤ b t)
    (hf : ContinuousOn (Function.uncurry f)
      {q : ℝ × ℝ | 0 < q.2 ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in (a p.2)..p.1, f ξ p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2}
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (a p.2, p.1, p.2)) S :=
    (ha.comp continuous_snd.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ S) ↦ hp.1).prodMk
      (continuous_fst.continuousOn.prodMk continuous_snd.continuousOn)
  refine (continuousOn_intervalIntegral_moving_endpoints ha hb hab hf).comp hmap ?_
  rintro ⟨z, t⟩ ⟨ht, haz, hzb⟩
  exact ⟨ht, le_rfl, hab t ht, haz, hzb⟩

/-- Vanishing `0^+` limit of `∫ ξ in 0..(s t), f ξ t` when `s t → 0` as `t → 0^+` and `f` is
uniformly bounded near `(0, 0)`. -/
theorem tendsto_intervalIntegral_zero_of_endpoint_tendsto_zero
    {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {δ C : ℝ}
    (hs_tend : Tendsto s (𝓝[>] 0) (𝓝 0)) (hδ : 0 < δ)
    (hf : ∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖f ξ τ‖ ≤ C) :
    Tendsto (fun t ↦ ∫ ξ in (0 : ℝ)..(s t), f ξ t) (𝓝[>] 0) (𝓝 0) := by
  have hbound_norm : ∀ᶠ t in 𝓝[>] 0, ‖∫ ξ in (0 : ℝ)..(s t), f ξ t‖ ≤ C * |s t| := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := s t) (f := fun ξ ↦ f ξ t) (C := C) fun ξ hξ ↦
      hf ξ t ht.1 ht.2 (uIoc_subset_uIcc hξ)
  have h_tend_upper : Tendsto (fun t ↦ C * |s t|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt.tendsto.comp hs_tend).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_upper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_norm

/-! ### 5. Moving-Endpoint Leibniz Integral Rule -/

private theorem abs_sub_le_of_mem_uIcc {x y z : ℝ} (hz : z ∈ uIcc x y) : |z - x| ≤ |y - x| := by
  rcases mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith

private theorem hasDerivAt_intervalIntegral_endpoint {U : Set (ℝ × ℝ)} {c : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {c' t₀ : ℝ}
    (hU : IsOpen U) (hc₀ : (c t₀, t₀) ∈ U) (hc : HasDerivAt c c' t₀)
    (hf : ContinuousOn (Function.uncurry f) U) :
    HasDerivAt (fun τ ↦ ∫ ξ in (c t₀)..(c τ), f ξ τ) (f (c t₀) t₀ * c') t₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hf_at : ContinuousAt (Function.uncurry f) (c t₀, t₀) := hf.continuousAt (hU.mem_nhds hc₀)
  obtain ⟨M, hM⟩ := hc.isBigO_sub.bound
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := by positivity
  have hM' : ∀ᶠ τ in 𝓝 t₀, |c τ - c t₀| ≤ M' * |τ - t₀| := by
    filter_upwards [hM] with τ hτ
    calc |c τ - c t₀| ≤ M * |τ - t₀| := by simpa [Real.norm_eq_abs] using hτ
      _ ≤ M' * |τ - t₀| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
  have h_int_littleO :
      (fun τ ↦ ∫ ξ in (c t₀)..(c τ), (f ξ τ - f (c t₀) t₀)) =o[𝓝 t₀] fun τ ↦ τ - t₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hf_at (ε / M') (div_pos hε hM'_pos)
    filter_upwards [hM', hc.continuousAt (Metric.ball_mem_nhds (c t₀) hη_pos),
      Metric.ball_mem_nhds t₀ hη_pos] with τ hτM hτc hτt
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c t₀) (b := c τ)
      (f := fun ξ ↦ f ξ τ - f (c t₀) t₀) (C := ε / M') fun ξ hξ ↦ by
      have hdist_pair : dist (ξ, τ) (c t₀, t₀) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_of_le_of_lt (abs_sub_le_of_mem_uIcc (uIoc_subset_uIcc hξ)) hτc) hτt
      exact le_of_lt (by simpa [Real.dist_eq] using hη hdist_pair)
    calc ‖∫ ξ in (c t₀)..(c τ), (f ξ τ - f (c t₀) t₀)‖
        ≤ (ε / M') * |c τ - c t₀| := hle
      _ ≤ (ε / M') * (M' * |τ - t₀|) := mul_le_mul_of_nonneg_left hτM (by positivity)
      _ = ε * ‖τ - t₀‖ := by rw [Real.norm_eq_abs]; field_simp [hM'_pos.ne']
  have h_lin_littleO :
      (fun τ ↦ f (c t₀) t₀ * (c τ - c t₀) - f (c t₀) t₀ * c' * (τ - t₀)) =o[𝓝 t₀]
        fun τ ↦ τ - t₀ :=
    ((hasDerivAt_iff_isLittleO.mp hc).const_mul_left (f (c t₀) t₀)).congr_left
      fun τ ↦ by simp only [smul_eq_mul]; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hU (c t₀, t₀) hc₀
  have h_eq : ∀ᶠ τ in 𝓝 t₀,
      (∫ ξ in (c t₀)..(c τ), (f ξ τ - f (c t₀) t₀)) +
        (f (c t₀) t₀ * (c τ - c t₀) - f (c t₀) t₀ * c' * (τ - t₀)) =
      (∫ ξ in (c t₀)..(c τ), f ξ τ) - 0 - (τ - t₀) • (f (c t₀) t₀ * c') := by
    filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (c t₀) hδ_pos),
      Metric.ball_mem_nhds t₀ hδ_pos] with τ hτc hτt
    have hcont : ContinuousOn (fun ξ ↦ f ξ τ) (uIcc (c t₀) (c τ)) := by
      refine hf.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦ hδ ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (lt_of_le_of_lt (abs_sub_le_of_mem_uIcc hξ) hτc) hτt
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [smul_eq_mul, sub_zero]; ring
  rw [intervalIntegral.integral_same]
  exact (h_int_littleO.add h_lin_littleO).congr' h_eq EventuallyEq.rfl

/-- Moving-endpoint Leibniz rule for `τ ↦ ∫ ξ in (a τ)..(b τ), f ξ τ`. -/
theorem hasDerivAt_intervalIntegral_moving {U : Set (ℝ × ℝ)} {a b : ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {a' b' t₀ : ℝ}
    (hU : IsOpen U) (hsub : uIcc (a t₀) (b t₀) ×ˢ {t₀} ⊆ U)
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hg : ContinuousOn (Function.uncurry g) U)
    (hderiv : ∀ q ∈ U, HasDerivAt (fun τ ↦ f q.1 τ) (g q.1 q.2) q.2) :
    HasDerivAt (fun τ ↦ ∫ ξ in (a τ)..(b τ), f ξ τ)
      (f (b t₀) t₀ * b' - f (a t₀) t₀ * a' + ∫ ξ in (a t₀)..(b t₀), g ξ t₀) t₀ := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (isCompact_uIcc.prod isCompact_singleton).exists_thickening_subset_open hU hsub
  set δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  have hδ₁_lt : δ₁ < δ := half_lt_self hδ_pos
  have hbox_sub :
      Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) ×ˢ
        Icc (t₀ - δ₁) (t₀ + δ₁) ⊆ U := by
    rintro ⟨ξ, τ⟩ ⟨hξ, hτ⟩
    apply hδ
    rw [Metric.mem_thickening_iff]
    let ξ' : ℝ := max (min (a t₀) (b t₀)) (min ξ (max (a t₀) (b t₀)))
    refine ⟨(ξ', t₀), ⟨⟨le_max_left _ _, max_le inf_le_sup (min_le_right _ _)⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ (lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) hδ₁_lt)
    have hξ'_diff : |ξ - ξ'| ≤ δ₁ := by
      dsimp [ξ']
      rcases le_total ξ (min (a t₀) (b t₀)) with hlo | hlo
      · rw [min_eq_left (le_trans hlo inf_le_sup), max_eq_left hlo,
          abs_of_nonpos (sub_nonpos.mpr hlo)]
        linarith [hξ.1]
      · rcases le_total ξ (max (a t₀) (b t₀)) with hhi | hhi
        · rw [min_eq_left hhi, max_eq_right hlo, sub_self, abs_zero]; exact hδ₁_pos.le
        · rw [min_eq_right hhi, max_eq_right inf_le_sup, abs_of_nonneg (sub_nonneg.mpr hhi)]
          linarith [hξ.2]
    exact lt_of_le_of_lt hξ'_diff hδ₁_lt
  have h_fixed :
      HasDerivAt (fun τ ↦ ∫ ξ in (a t₀)..(b t₀), f ξ τ)
        (∫ ξ in (a t₀)..(b t₀), g ξ t₀) t₀ := by
    let K : Set (ℝ × ℝ) := uIcc (a t₀) (b t₀) ×ˢ Icc (t₀ - δ₁) (t₀ + δ₁)
    have hK_sub : K ⊆ U := fun ⟨_, _⟩ ⟨hξ, hτ⟩ ↦
      hbox_sub ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hτ⟩
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hg.mono hK_sub)
    have hs_mem : Ioo (t₀ - δ₁) (t₀ + δ₁) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hf_meas : ∀ᶠ τ in 𝓝 t₀,
        AEStronglyMeasurable (fun ξ ↦ f ξ τ) (volume.restrict (Ι (a t₀) (b t₀))) := by
      filter_upwards [hs_mem] with τ hτ
      exact (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hK_sub ⟨uIoc_subset_uIcc hξ, ⟨hτ.1.le, hτ.2.le⟩⟩).aestronglyMeasurable
        measurableSet_uIoc
    have hf_int : IntervalIntegrable (fun ξ ↦ f ξ t₀) volume (a t₀) (b t₀) :=
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hsub ⟨hξ, rfl⟩).intervalIntegrable
    have hg_meas : AEStronglyMeasurable (fun ξ ↦ g ξ t₀) (volume.restrict (Ι (a t₀) (b t₀))) :=
      (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hsub ⟨uIoc_subset_uIcc hξ, rfl⟩).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι (a t₀) (b t₀) →
        ∀ τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), ‖g ξ τ‖ ≤ C :=
      Filter.Eventually.of_forall fun ξ hξ τ hτ ↦
        hC (ξ, τ) ⟨uIoc_subset_uIcc hξ, ⟨hτ.1.le, hτ.2.le⟩⟩
    have h_diff_ae : ∀ᵐ ξ ∂volume, ξ ∈ Ι (a t₀) (b t₀) →
        ∀ τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁), HasDerivAt (fun τ' ↦ f ξ τ') (g ξ τ) τ :=
      Filter.Eventually.of_forall fun ξ hξ τ hτ ↦
        hderiv (ξ, τ) (hK_sub ⟨uIoc_subset_uIcc hξ, ⟨hτ.1.le, hτ.2.le⟩⟩)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_mem hf_meas hf_int hg_meas h_bound intervalIntegrable_const h_diff_ae).2
  have h_upper := hasDerivAt_intervalIntegral_endpoint hU (hsub ⟨right_mem_uIcc, rfl⟩) hb hf
  have h_lower := hasDerivAt_intervalIntegral_endpoint hU (hsub ⟨left_mem_uIcc, rfl⟩) ha hf
  have h_split :
      (fun τ ↦ ∫ ξ in (a τ)..(b τ), f ξ τ) =ᶠ[𝓝 t₀]
        fun τ ↦ (∫ ξ in (a t₀)..(b t₀), f ξ τ) +
          (∫ ξ in (b t₀)..(b τ), f ξ τ) - ∫ ξ in (a t₀)..(a τ), f ξ τ := by
    filter_upwards [ha.continuousAt (Metric.ball_mem_nhds (a t₀) hδ₁_pos),
      hb.continuousAt (Metric.ball_mem_nhds (b t₀) hδ₁_pos),
      Metric.ball_mem_nhds t₀ hδ₁_pos] with τ hτa hτb hτt
    have hτ_mem : τ ∈ Icc (t₀ - δ₁) (t₀ + δ₁) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτt; exact ⟨by linarith, by linarith⟩
    have ha_mem : a τ ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) := by
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτa
      exact ⟨by linarith [min_le_left (a t₀) (b t₀)], by linarith [le_max_left (a t₀) (b t₀)]⟩
    have hb_mem : b τ ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) := by
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτb
      exact ⟨by linarith [min_le_right (a t₀) (b t₀)], by linarith [le_max_right (a t₀) (b t₀)]⟩
    have ha₀_mem : a t₀ ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) :=
      ⟨by linarith [min_le_left (a t₀) (b t₀)], by linarith [le_max_left (a t₀) (b t₀)]⟩
    have hb₀_mem : b t₀ ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) :=
      ⟨by linarith [min_le_right (a t₀) (b t₀)], by linarith [le_max_right (a t₀) (b t₀)]⟩
    have hint_between : ∀ {u v},
        u ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) →
        v ∈ Icc (min (a t₀) (b t₀) - δ₁) (max (a t₀) (b t₀) + δ₁) →
        IntervalIntegrable (fun ξ ↦ f ξ τ) volume u v := fun hu hv ↦
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hbox_sub ⟨uIcc_subset_Icc hu hv hξ, hτ_mem⟩).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_between ha_mem ha₀_mem) (hint_between ha₀_mem hb₀_mem)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_between ha_mem hb₀_mem) (hint_between hb₀_mem hb_mem)
    have hswap := intervalIntegral.integral_symm (a t₀) (a τ) (μ := volume) (f := fun ξ ↦ f ξ τ)
    linarith
  have h_deriv_eq :
      (∫ ξ in (a t₀)..(b t₀), g ξ t₀) + f (b t₀) t₀ * b' - f (a t₀) t₀ * a' =
        f (b t₀) t₀ * b' - f (a t₀) t₀ * a' + ∫ ξ in (a t₀)..(b t₀), g ξ t₀ := by ring
  rw [← h_deriv_eq]
  exact ((h_fixed.add h_upper).sub h_lower).congr_of_eventuallyEq h_split

/-- Moving-endpoint Leibniz rule specialized to a constant lower endpoint `z`. -/
theorem hasDerivAt_intervalIntegral_moving_right {U : Set (ℝ × ℝ)} {z : ℝ} {b : ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {b' t₀ : ℝ}
    (hU : IsOpen U) (hsub : uIcc z (b t₀) ×ˢ {t₀} ⊆ U)
    (hb : HasDerivAt b b' t₀)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hg : ContinuousOn (Function.uncurry g) U)
    (hderiv : ∀ q ∈ U, HasDerivAt (fun τ ↦ f q.1 τ) (g q.1 q.2) q.2) :
    HasDerivAt (fun τ ↦ ∫ ξ in z..(b τ), f ξ τ)
      (f (b t₀) t₀ * b' + ∫ ξ in z..(b t₀), g ξ t₀) t₀ := by
  simpa using hasDerivAt_intervalIntegral_moving hU hsub (hasDerivAt_const t₀ z) hb hf hg hderiv

/-! ### 6. Two-Dimensional Triangular Inverse Function Theorem -/

private noncomputable def triangularLinearEquiv {L : ℝ × ℝ →L[ℝ] ℝ} {φ_z φ_t : ℝ}
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((1 / φ_z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-φ_t / φ_z) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_eval : ∀ dz dt : ℝ, L (dz, dt) = φ_z * dz + φ_t * dt := fun dz dt ↦ by
    have hsplit : (dz, dt) = dz • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, L.map_add, L.map_smul, L.map_smul, hLz, hLt, smul_eq_mul, smul_eq_mul]; ring
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun ⟨dz, dt⟩ ↦ by ext <;> simp [fwd, bwd, hL_eval]; field_simp [hφz]; ring)
    (fun ⟨dx, dt⟩ ↦ by ext <;> simp [fwd, bwd, hL_eval]; field_simp [hφz]; ring)

private theorem triangularLinearEquiv_coe {L : ℝ × ℝ →L[ℝ] ℝ} {φ_z φ_t : ℝ}
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0) :
    ((triangularLinearEquiv hLz hLt hφz : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨dz, dt⟩
  ext <;> simp [triangularLinearEquiv]

private theorem triangularLinearEquiv_symm_fst {L : ℝ × ℝ →L[ℝ] ℝ} {φ_z φ_t : ℝ}
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0) :
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (((triangularLinearEquiv hLz hLt hφz).symm : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
          (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      (1 / φ_z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-φ_t / φ_z) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hsymm : ∀ p : ℝ × ℝ,
      (triangularLinearEquiv hLz hLt hφz).symm p =
        ((1 / φ_z) * p.1 + (-φ_t / φ_z) * p.2, p.2) := by
    intro ⟨dx, dt⟩
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have hL_eval : ∀ dz dt : ℝ, L (dz, dt) = φ_z * dz + φ_t * dt := fun dz dt ↦ by
      have hsplit : (dz, dt) = dz • ((1 : ℝ), (0 : ℝ)) + dt • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, L.map_add, L.map_smul, L.map_smul, hLz, hLt, smul_eq_mul, smul_eq_mul]; ring
    ext <;> simp [triangularLinearEquiv, hL_eval]
    field_simp [hφz]; ring
  apply ContinuousLinearMap.ext
  intro ⟨dx, dt⟩
  simp [hsymm]

/-- Two-dimensional triangular inverse function theorem. -/
theorem hasStrictFDerivAt_triangular_inv {φ ψ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {z₀ t₀ φ_z φ_t : ℝ}
    (hφ : HasStrictFDerivAt (Function.uncurry φ) L (z₀, t₀))
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0)
    (hinv₀ : ψ (φ z₀ t₀) t₀ = z₀)
    (hψ_cont : ContinuousAt (Function.uncurry ψ) (φ z₀ t₀, t₀))
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (φ z₀ t₀, t₀), φ (ψ q.1 q.2) q.2 = q.1) :
    HasStrictFDerivAt (Function.uncurry ψ)
      ((1 / φ_z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-φ_t / φ_z) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (φ z₀ t₀, t₀) := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := triangularLinearEquiv hLz hLt hφz
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (φ p.1 p.2, p.2)
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (ψ q.1 q.2, q.2)
  have hG0 : G (φ z₀ t₀, t₀) = (z₀, t₀) := by simp [G, hinv₀]
  have hF_deriv : HasStrictFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (G (φ z₀ t₀, t₀)) := by
    rw [hG0, triangularLinearEquiv_coe hLz hLt hφz]
    exact hφ.prodMk (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₀, t₀)))
  have hG_deriv : HasStrictFDerivAt G (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (φ z₀ t₀, t₀) :=
    hF_deriv.of_local_left_inverse (hψ_cont.prodMk continuousAt_snd)
      (hinv.mono fun q hq ↦ by ext <;> simp [F, G, hq])
  have h_fst : HasStrictFDerivAt (fun q ↦ (G q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      (φ z₀ t₀, t₀) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.comp (φ z₀ t₀, t₀) hG_deriv
  rwa [triangularLinearEquiv_symm_fst hLz hLt hφz] at h_fst

/-- Spatial partial derivative `ψ_x(φ(z₀, t₀), t₀) = 1 / φ_z` from the 2D triangular inverse
function theorem. -/
theorem hasDerivAt_triangular_inv_space {φ ψ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {z₀ t₀ φ_z φ_t : ℝ}
    (hφ : HasStrictFDerivAt (Function.uncurry φ) L (z₀, t₀))
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0)
    (hinv₀ : ψ (φ z₀ t₀) t₀ = z₀)
    (hψ_cont : ContinuousAt (Function.uncurry ψ) (φ z₀ t₀, t₀))
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (φ z₀ t₀, t₀), φ (ψ q.1 q.2) q.2 = q.1) :
    HasDerivAt (fun x ↦ ψ x t₀) (1 / φ_z) (φ z₀ t₀) := by
  have hStrict := hasStrictFDerivAt_triangular_inv hφ hLz hLt hφz hinv₀ hψ_cont hinv
  have hcomp : HasDerivAt (Function.uncurry ψ ∘ fun x ↦ (x, t₀))
      (((1 / φ_z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-φ_t / φ_z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0)) (φ z₀ t₀) :=
    hStrict.hasFDerivAt.comp_hasDerivAt (φ z₀ t₀)
      (HasDerivAt.prodMk (hasDerivAt_id' (φ z₀ t₀)) (hasDerivAt_const (φ z₀ t₀) t₀))
  simpa [Function.comp_def, Function.uncurry] using hcomp

/-- Time partial derivative `ψ_t(φ(z₀, t₀), t₀) = -φ_t / φ_z` from the 2D triangular inverse
function theorem. -/
theorem hasDerivAt_triangular_inv_time {φ ψ : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {z₀ t₀ φ_z φ_t : ℝ}
    (hφ : HasStrictFDerivAt (Function.uncurry φ) L (z₀, t₀))
    (hLz : L (1, 0) = φ_z) (hLt : L (0, 1) = φ_t) (hφz : φ_z ≠ 0)
    (hinv₀ : ψ (φ z₀ t₀) t₀ = z₀)
    (hψ_cont : ContinuousAt (Function.uncurry ψ) (φ z₀ t₀, t₀))
    (hinv : ∀ᶠ q : ℝ × ℝ in 𝓝 (φ z₀ t₀, t₀), φ (ψ q.1 q.2) q.2 = q.1) :
    HasDerivAt (fun τ ↦ ψ (φ z₀ t₀) τ) (-φ_t / φ_z) t₀ := by
  have hStrict := hasStrictFDerivAt_triangular_inv hφ hLz hLt hφz hinv₀ hψ_cont hinv
  have hcomp : HasDerivAt (Function.uncurry ψ ∘ fun τ ↦ (φ z₀ t₀, τ))
      (((1 / φ_z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-φ_t / φ_z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)) t₀ :=
    hStrict.hasFDerivAt.comp_hasDerivAt t₀
      (HasDerivAt.prodMk (hasDerivAt_const t₀ (φ z₀ t₀)) (hasDerivAt_id' t₀))
  simpa [Function.comp_def, Function.uncurry] using hcomp

end Papers.arxiv_2501_08746

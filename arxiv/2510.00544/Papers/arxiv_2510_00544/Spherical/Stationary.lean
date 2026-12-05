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

public import Papers.arxiv_2510_00544.Spherical.Geometry
public import Papers.arxiv_2510_00544.Variational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Curves in $\mathbb{S}^2$

Intrinsic variational $\alpha$-stationarity for `sphEnergy`, $C^2$ polar lifting away from
$\{N, -N\}$, and intrinsic and coordinate Euler–Lagrange equations in `Sphere2`.

## Main declarations

* `IsSphericalStationaryOn`, `isSphericalStationaryOn_def`, `IsSphericalStationary`,
  `isSphericalStationary_def`, `isSphericalStationaryOn_imp_polar`: intrinsic variational
  $\alpha$-stationarity on compact and arbitrary intervals and transfer to polar variations.
* `contDiffAt_sphPsi`, `sphPsi_ne_poles_of_mem_Ioo`, `exists_sphPsi_lift`: $C^2$ regularity,
  pole avoidance, and global $C^2$ polar lifting away from $\{N, -N\}$.
* `isSphericalStationaryOn_iff_curvature`, `isSphericalStationaryOn_sphPsi_iff_coord`,
  `isSphericalStationary_iff_curvature`: intrinsic and coordinate Euler–Lagrange
  characterizations $\kappa = \alpha \langle \mathbf{n}, \xi \rangle / d$.

## Source correspondence

* `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`):
  Section 3.1 (Euler–Lagrange equations for `\label{en-s}`, coordinate curvature equation, and
  Proposition `\label{s-p1}` / Eq. `\label{el-s1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Ambient Euclidean and Calculus Helpers -/

private lemma inner_euc3 (x y : Euc3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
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

private lemma continuousAt_cross {f g : ℝ → Euc3} {s : ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) :
    ContinuousAt (fun τ ↦ (f τ).cross (g τ)) s := by
  have hc : ∀ i : Fin 3, ContinuousAt (fun τ ↦ f τ i) s :=
    fun i ↦ (euc3CoordCLM i).continuous.continuousAt.comp hf
  have kd : ∀ i : Fin 3, ContinuousAt (fun τ ↦ g τ i) s :=
    fun i ↦ (euc3CoordCLM i).continuous.continuousAt.comp hg
  rw [show (fun τ ↦ (f τ).cross (g τ)) = fun τ ↦
      (f τ 1 * g τ 2 - f τ 2 * g τ 1) • (!₂[1, 0, 0] : Euc3) +
      (f τ 2 * g τ 0 - f τ 0 * g τ 2) • (!₂[0, 1, 0] : Euc3) +
      (f τ 0 * g τ 1 - f τ 1 * g τ 0) • (!₂[0, 0, 1] : Euc3) from
    funext fun τ ↦ by rw [cross_euc3, euc3_eq_basis_sum]]
  exact (((((hc 1).mul (kd 2)).sub ((hc 2).mul (kd 1))).smul continuousAt_const).add
    ((((hc 2).mul (kd 0)).sub ((hc 0).mul (kd 2))).smul continuousAt_const)).add
    ((((hc 0).mul (kd 1)).sub ((hc 1).mul (kd 0))).smul continuousAt_const)

private lemma contDiffAt_coord {γ : ℝ → Sphere2} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1 i) t := (euc3CoordCLM i).contDiff.contDiffAt.comp t hγ

private lemma hasDerivAt_and_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨(hf.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt⟩

private lemma hasDerivAt_partial_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {ε t : ℝ} (hf : DifferentiableAt ℝ f (ε, t)) :
    HasDerivAt (fun s ↦ f (s, t)) (fderiv ℝ f (ε, t) (1, 0)) ε :=
  hf.hasFDerivAt.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε t))

private lemma hasDerivAt_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {ε t : ℝ} (hf : DifferentiableAt ℝ f (ε, t)) :
    HasDerivAt (fun s ↦ f (ε, s)) (fderiv ℝ f (ε, t) (0, 1)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))

private lemma contDiffAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} {m n : ℕ∞ω} (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n)
    (v : ℝ × ℝ) : ContDiffAt ℝ m (fun q ↦ fderiv ℝ f q v) p :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp p (hf.fderiv_right hmn)

private lemma schwarz_partial_eq {f : ℝ × ℝ → ℝ} {ε t : ℝ} (hf : ContDiffAt ℝ 2 f (ε, t)) :
    HasDerivAt (fun s ↦ fderiv ℝ f (ε, s) (1, 0))
      (fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) (ε, t) (1, 0)) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (ε, t) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hs1 : HasDerivAt (fun s ↦ (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ f (ε, s)))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ (fderiv ℝ f) (ε, t) (0, 1))) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_partial_snd hfd)
  have h2 : HasFDerivAt (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ f q))
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ f) (ε, t))) (ε, t) :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (ε, t) hfd.hasFDerivAt
  refine hs1.congr_deriv ?_
  have h2f : fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) (ε, t) =
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ f) (ε, t)) := by
    simpa [ContinuousLinearMap.apply_apply] using h2.fderiv
  rw [h2f]
  simpa [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Composition of `sphPsi` with $C^2$ polar coordinates $(u, v)$ is $C^2$ in ambient
$\mathbb{R}^3$. -/
theorem contDiffAt_sphPsi {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    ContDiffAt ℝ 2 (fun s ↦ (sphPsi (u s) (v s)).val.1) t := by
  rw [show (fun s ↦ (sphPsi (u s) (v s)).val.1) =
      fun s ↦ (Real.sin (u s) * Real.cos (v s)) • (!₂[1, 0, 0] : Euc3) +
        (Real.sin (u s) * Real.sin (v s)) • (!₂[0, 1, 0] : Euc3) +
        Real.cos (u s) • (!₂[0, 0, 1] : Euc3) from
    funext fun s ↦ by rw [coe_sphPsi]; exact euc3_eq_basis_sum _ _ _]
  exact (((hu.sin.mul hv.cos).smul contDiffAt_const).add
    ((hu.sin.mul hv.sin).smul contDiffAt_const)).add (hu.cos.smul contDiffAt_const)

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

private lemma deriv_eq_of_eq_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {a b : ℝ} (hab : a < b) (heq : ∀ s ∈ Set.Icc a b, f₁ s = f₂ s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (h1 : DifferentiableAt ℝ f₁ t)
    (h2 : DifferentiableAt ℝ f₂ t) : deriv f₁ t = deriv f₂ t := by
  have hud := uniqueDiffOn_Icc hab t ht
  exact (h1.hasDerivAt.hasDerivWithinAt.derivWithin hud).symm.trans
    ((h2.hasDerivAt.hasDerivWithinAt.congr heq (heq t ht)).derivWithin hud)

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

/-- For polar angle $u \in (0, \pi)$, the point $\Psi(u, v) \in \mathbb{S}^2$ avoids both poles
`sphNorthPole` and `-sphNorthPole`. -/
theorem sphPsi_ne_poles_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) (v : ℝ) :
    sphPsi u v ≠ sphNorthPole ∧ sphPsi u v ≠ -sphNorthPole := by
  have h1 : -1 < Real.cos u := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hu.1.le, hu.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hu.2
  have h2 : Real.cos u < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  refine ⟨fun h ↦ h2.ne ?_, fun h ↦ h1.ne ?_⟩
  · simpa [coe_sphPsi] using congrArg (fun p : Sphere2 ↦ (p.val : Euc3) 2) h
  · simpa [coe_sphPsi, SpaceForm.SphereSpace.coe_val_neg] using
      congrArg (fun p : Sphere2 ↦ (p.val : Euc3) 2) h.symm

private lemma sphCurve_eq_on_Ioo {γ₁ γ₂ : ℝ → Sphere2} {a b : ℝ}
    (h_eq : ∀ s ∈ Set.Icc a b, γ₁ s = γ₂ s) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    sphSpeed γ₁ t = sphSpeed γ₂ t ∧ sphNormal γ₁ t = sphNormal γ₂ t ∧
      sphCurvature γ₁ t = sphCurvature γ₂ t := by
  have hev : (fun s ↦ (γ₁ s).val.1) =ᶠ[𝓝 t] fun s ↦ (γ₂ s).val.1 :=
    eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      congrArg (fun p : Sphere2 ↦ p.val.1) (h_eq s (Ioo_subset_Icc_self hs))
  simp only [sphCurvature_def, sphNormal_def, sphSpeed_def, hev.deriv_eq, hev.deriv.deriv_eq,
    h_eq t (Ioo_subset_Icc_self ht), and_self]

/-! ### 1. Variational Stationarity, Polar Lifting, and Euler–Lagrange Equations -/

/-- A curve $\gamma : \mathbb{R} \to \mathbb{S}^2$ is $\alpha$-stationary on $[a, b]$ ($a < b$) if
it avoids $\{N, -N\}$, is regular and $C^2$ on $[a, b]$, and every fixed-endpoint $C^2$ variation
$\Gamma : \mathbb{R} \to \mathbb{R} \to \mathbb{S}^2$ with $\Gamma(0, \cdot) = \gamma$ on $[a, b]$
has vanishing first variation of `sphEnergy α · a b` at $\varepsilon = 0$. -/
def IsSphericalStationaryOn (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) : Prop :=
  a < b ∧ (∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
  (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
  (∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t) ∧
  ∀ Γ : ℝ → ℝ → Sphere2,
    (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t)) →
    (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) →
    (∀ ε, Γ ε a = γ a) →
    (∀ ε, Γ ε b = γ b) →
    HasDerivAt (fun ε ↦ sphEnergy α (Γ ε) a b) 0 0

/-- Definitional unfolding of `IsSphericalStationaryOn`. -/
theorem isSphericalStationaryOn_def (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) :
    IsSphericalStationaryOn α γ a b ↔
      a < b ∧ (∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
      (∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t) ∧
      ∀ Γ : ℝ → ℝ → Sphere2,
        (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t)) →
        (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) →
        (∀ ε, Γ ε a = γ a) →
        (∀ ε, Γ ε b = γ b) →
        HasDerivAt (fun ε ↦ sphEnergy α (Γ ε) a b) 0 0 := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{S}^2$ is $\alpha$-stationary on $I \subseteq
\mathbb{R}$ if it avoids $\{N, -N\}$, is regular and $C^2$ on $I$, and is $\alpha$-stationary on
every compact subinterval $[a, b] \subseteq I$ ($a < b$). -/
def IsSphericalStationary (α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
  (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
  (∀ t ∈ I, 0 < sphSpeed γ t) ∧
  ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → IsSphericalStationaryOn α γ a b

/-- Definitional unfolding of `IsSphericalStationary`. -/
theorem isSphericalStationary_def (α : ℝ) (γ : ℝ → Sphere2) (I : Set ℝ) :
    IsSphericalStationary α γ I ↔
      (∀ t ∈ I, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
      (∀ t ∈ I, 0 < sphSpeed γ t) ∧
      ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → IsSphericalStationaryOn α γ a b := Iff.rfl

/-- Smooth $C^2$ polar lifting on $\mathbb{S}^2$: any $C^2$ curve $\gamma : \mathbb{R} \to
\mathbb{S}^2$ avoiding $\{N, -N\}$ on a convex interval $I$ ($t_0 \in I$) admits $C^2$ coordinate
functions $u, v : \mathbb{R} \to \mathbb{R}$ on $I$ with $u(t) \in (0, \pi)$ and
$\gamma(t) = \Psi(u(t), v(t))$ for all $t \in I$. -/
theorem exists_sphPsi_lift {γ : ℝ → Sphere2} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hpoles : ∀ t ∈ I, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) :
    ∃ u v : ℝ → ℝ, (∀ t ∈ I, ContDiffAt ℝ 2 u t) ∧ (∀ t ∈ I, ContDiffAt ℝ 2 v t) ∧
      (∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi) ∧ (∀ t ∈ I, γ t = sphPsi (u t) (v t)) := by
  let x : ℝ → ℝ := fun s ↦ (γ s).val.1 0
  let y : ℝ → ℝ := fun s ↦ (γ s).val.1 1
  let z : ℝ → ℝ := fun s ↦ (γ s).val.1 2
  have hnorm_sq : ∀ s : ℝ, x s ^ 2 + y s ^ 2 + z s ^ 2 = 1 := fun s ↦ by
    simpa [x, y, z] using (norm_sq_euc3 (γ s).val.1).symm.trans (by rw [(γ s).norm_val, one_pow])
  have hz_mem : ∀ t ∈ I, z t ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun t ht ↦ coord_two_mem_Ioo_of_ne_poles (hpoles t ht).1 (hpoles t ht).2
  let u : ℝ → ℝ := fun s ↦ Real.arccos (z s)
  have hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi :=
    fun t ht ↦ arccos_mem_Ioo_of_mem_Ioo (hz_mem t ht)
  have hu_cd : ∀ t ∈ I, ContDiffAt ℝ 2 u t := fun t ht ↦
    (Real.contDiffAt_arccos (hz_mem t ht).1.ne' (hz_mem t ht).2.ne).comp t
      (contDiffAt_coord (hγ t ht) 2)
  obtain ⟨u₀, hu₀, v₀, hv₀_eq⟩ := exists_sphPsi_eq_of_ne_poles (hpoles t₀ ht₀).1 (hpoles t₀ ht₀).2
  have hu₀_eq : u₀ = u t₀ := by
    dsimp only [u, z]; rw [← hv₀_eq, coe_sphPsi, sphPsiVec_apply_two]
    exact (Real.arccos_cos hu₀.1.le hu₀.2.le).symm
  let f : ℝ → ℝ := fun s ↦ (x s * deriv y s - y s * deriv x s) / (x s ^ 2 + y s ^ 2)
  have hxy_pos : ∀ s : ℝ, z s ∈ Set.Ioo (-1 : ℝ) 1 → 0 < x s ^ 2 + y s ^ 2 :=
    fun s hz ↦ by have h1 := hnorm_sq s; nlinarith [hz.1, hz.2]
  have hf_cd_nhds : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s := fun t ht ↦ by
    have hz_n := (contDiffAt_coord (hγ t ht) 2).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (hz_mem t ht))
    refine (Filter.Eventually.and hz_n (Filter.Eventually.and
      ((contDiffAt_coord (hγ t ht) 0).eventually (by simp))
      ((contDiffAt_coord (hγ t ht) 1).eventually (by simp)))).mono fun s ⟨hzs, hxs, hys⟩ ↦
      (((hxs.of_le (by norm_num)).mul (hys.derivWithin (m := 1) le_rfl)).sub
        ((hys.of_le (by norm_num)).mul (hxs.derivWithin (m := 1) le_rfl))).div
        (((hxs.of_le (by norm_num)).pow 2).add ((hys.of_le (by norm_num)).pow 2))
        (hxy_pos s hzs).ne'
  have hf_cont_I : ContinuousOn f I :=
    fun t ht ↦ (hf_cd_nhds t ht).self_of_nhds.continuousAt.continuousWithinAt
  let v : ℝ → ℝ := fun t ↦ v₀ + ∫ s in t₀..t, f s
  have hv_ball : ∀ t ∈ I, ∃ δ > 0, ∀ s ∈ Metric.ball t δ, HasDerivAt v (f s) s := fun t ht ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf_cd_nhds t ht)
    have hf_cb : ContinuousOn f (Metric.ball t δ) :=
      fun s hs ↦ (@hball s hs).continuousAt.continuousWithinAt
    refine ⟨δ, hδ, fun s hs ↦ (intervalIntegral.integral_hasDerivAt_right
      ((hf_cont_I.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable.trans
        (hf_cb.mono ((convex_ball t δ).ordConnected.uIcc_subset
          (Metric.mem_ball_self hδ) hs)).intervalIntegrable)
      (hf_cb.stronglyMeasurableAtFilter isOpen_ball s hs)
      (@hball s hs).continuousAt).const_add v₀⟩
  have hv_cd : ∀ t ∈ I, ContDiffAt ℝ 2 v t := fun t ht ↦ by
    obtain ⟨δ, hδ, hball⟩ := hv_ball t ht
    exact contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f s),
        ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, fun s hs ↦ by
          convert (@hball s hs).hasFDerivAt; ext; simp⟩,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp t
          (hf_cd_nhds t ht).self_of_nhds⟩
  let r : ℝ → ℝ := fun s ↦ Real.sin (u s)
  have hr_pos : ∀ t ∈ I, 0 < r t := fun t ht ↦ Real.sin_pos_of_mem_Ioo (hu_mem t ht)
  have hr_sq_all : ∀ s : ℝ, r s ^ 2 = x s ^ 2 + y s ^ 2 := fun s ↦ by
    have hle : |z s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [hnorm_sq s, sq_nonneg (x s), sq_nonneg (y s)]
    have hcos : Real.cos (u s) = z s := Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hsin_sq : Real.sin (u s) ^ 2 = 1 - Real.cos (u s) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u s)]
    rw [show r s = Real.sin (u s) from rfl, hsin_sq, hcos]; linarith [hnorm_sq s]
  let g : ℝ → ℝ := fun s ↦ (x s * Real.cos (v s) + y s * Real.sin (v s)) / r s
  have hg_deriv : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    obtain ⟨δ, hδ, hball⟩ := hv_ball t ht
    have hv_d := @hball t (Metric.mem_ball_self hδ)
    have hx_d := ((contDiffAt_coord (hγ t ht) 0).differentiableAt (by norm_num)).hasDerivAt
    have hy_d := ((contDiffAt_coord (hγ t ht) 1).differentiableAt (by norm_num)).hasDerivAt
    have hr_d0 := (Real.hasDerivAt_sin (u t)).comp t
      ((hu_cd t ht).differentiableAt (by norm_num)).hasDerivAt
    have hr_d : HasDerivAt r (Real.cos (u t) * deriv u t) t := hr_d0
    have hr_ne : r t ≠ 0 := (hr_pos t ht).ne'
    have hrr' : r t * (Real.cos (u t) * deriv u t) = x t * deriv x t + y t * deriv y t := by
      have h1 : deriv (fun s ↦ r s ^ 2) t = 2 * r t * (Real.cos (u t) * deriv u t) := by
        have hd := (hr_d0.mul hr_d0).deriv
        rw [show (Real.sin ∘ u) * (Real.sin ∘ u) = fun s ↦ r s ^ 2 from
          funext fun s ↦ (sq (Real.sin (u s))).symm] at hd
        change deriv (fun s ↦ r s ^ 2) t =
          Real.cos (u t) * deriv u t * r t + r t * (Real.cos (u t) * deriv u t) at hd
        rw [hd]; ring
      have h2 : deriv (fun s ↦ x s ^ 2 + y s ^ 2) t =
          2 * x t * deriv x t + 2 * y t * deriv y t := by
        have hd := ((hx_d.mul hx_d).add (hy_d.mul hy_d)).deriv
        rw [show x * x + y * y = fun s ↦ x s ^ 2 + y s ^ 2 from
          funext fun s ↦ by simp [sq]] at hd
        rw [hd]; ring
      rw [funext hr_sq_all, h2] at h1; linarith
    have hf_mul : (x t ^ 2 + y t ^ 2) * f t = x t * deriv y t - y t * deriv x t := by
      dsimp only [f]; exact mul_div_cancel₀ _ (hr_sq_all t ▸ pow_ne_zero 2 hr_ne)
    have hnum : ((deriv x t * Real.cos (v t) + x t * (-Real.sin (v t) * f t) +
        (deriv y t * Real.sin (v t) + y t * (Real.cos (v t) * f t))) * r t -
        (x t * Real.cos (v t) + y t * Real.sin (v t)) * (Real.cos (u t) * deriv u t)) /
        r t ^ 2 = 0 := by
      rw [div_eq_zero_iff]; left
      have hnum' : (deriv x t * Real.cos (v t) + deriv y t * Real.sin (v t)) *
          (x t ^ 2 + y t ^ 2) + (y t * Real.cos (v t) - x t * Real.sin (v t)) *
          ((x t ^ 2 + y t ^ 2) * f t) - (x t * Real.cos (v t) + y t * Real.sin (v t)) *
          (x t * deriv x t + y t * deriv y t) = 0 := by rw [hf_mul]; ring
      have h1 : (deriv x t * Real.cos (v t) + x t * (-Real.sin (v t) * f t) +
          (deriv y t * Real.sin (v t) + y t * (Real.cos (v t) * f t))) * r t ^ 2 -
          (x t * Real.cos (v t) + y t * Real.sin (v t)) *
          (r t * (Real.cos (u t) * deriv u t)) = 0 := by
        rw [hr_sq_all t, hrr']; linear_combination hnum'
      exact (mul_eq_zero.mp (by linear_combination h1 :
        r t * ((deriv x t * Real.cos (v t) + x t * (-Real.sin (v t) * f t) +
          (deriv y t * Real.sin (v t) + y t * (Real.cos (v t) * f t))) * r t -
          (x t * Real.cos (v t) + y t * Real.sin (v t)) * (Real.cos (u t) * deriv u t)) =
          0)).resolve_left hr_ne
    exact hnum ▸ ((hx_d.mul ((Real.hasDerivAt_cos (v t)).comp t hv_d)).add
      (hy_d.mul ((Real.hasDerivAt_sin (v t)).comp t hv_d))).div hr_d hr_ne
  have hg_t₀ : g t₀ = 1 := by
    dsimp only [g, x, y, r]
    rw [show v t₀ = v₀ by simp [v], ← hv₀_eq, coe_sphPsi, sphPsiVec_apply_zero,
      sphPsiVec_apply_one, hu₀_eq]
    calc (Real.sin (u t₀) * Real.cos v₀ * Real.cos v₀ +
          Real.sin (u t₀) * Real.sin v₀ * Real.sin v₀) / Real.sin (u t₀)
        = Real.sin (u t₀) * (Real.cos v₀ ^ 2 + Real.sin v₀ ^ 2) / Real.sin (u t₀) := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, div_self (hr_pos t₀ ht₀).ne']
  refine ⟨u, v, hu_cd, hv_cd, hu_mem, fun t ht ↦ ?_⟩
  have hdot : x t * Real.cos (v t) + y t * Real.sin (v t) = r t :=
    (div_eq_one_iff_eq (hr_pos t ht).ne').mp
      ((isConst_of_hasDerivAt_eq_zero hI hg_deriv ht ht₀).trans hg_t₀)
  have hsq : (x t - r t * Real.cos (v t)) ^ 2 + (y t - r t * Real.sin (v t)) ^ 2 = 0 := by
    calc _ = (x t ^ 2 + y t ^ 2) + r t ^ 2 * (Real.cos (v t) ^ 2 + Real.sin (v t) ^ 2) -
          2 * r t * (x t * Real.cos (v t) + y t * Real.sin (v t)) := by ring
      _ = 0 := by rw [← hr_sq_all t, Real.cos_sq_add_sin_sq, hdot]; ring
  ext i; fin_cases i
  · change x t = r t * Real.cos (v t); nlinarith [sq_nonneg (y t - r t * Real.sin (v t))]
  · change y t = r t * Real.sin (v t); nlinarith [sq_nonneg (x t - r t * Real.cos (v t))]
  · change z t = Real.cos (u t); exact (Real.cos_arccos (hz_mem t ht).1.le (hz_mem t ht).2.le).symm

private lemma polarCurvatureBracket_sin_eq_iff {α : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hu_mem : u t ∈ Set.Ioo 0 Real.pi)
    (hsp : 0 < sphSpeed (fun s ↦ sphPsi (u s) (v s)) t)
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    polarCurvatureBracket α Real.sin Real.cos (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0 ↔
      sphCurvature (fun s ↦ sphPsi (u s) (v s)) t =
        α * (deriv v t * Real.sin (u t)) /
          (u t * sphSpeed (fun s ↦ sphPsi (u s) (v s)) t) := by
  obtain ⟨hu₁, hu₂⟩ := hasDerivAt_and_deriv hu; obtain ⟨hv₁, hv₂⟩ := hasDerivAt_and_deriv hv
  rw [polarCurvatureBracket_def,
    sphCurvature_sphPsi (fun _ ↦ rfl)
      ((hu.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num))
      ((hv.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num))
      hu₂.differentiableAt hv₂.differentiableAt]
  set R := sphSpeed (fun s ↦ sphPsi (u s) (v s)) t
  have hRsq : R ^ 2 = deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2 := by
    rw [show R = sphSpeed (fun s ↦ sphPsi (u s) (v s)) t from rfl,
      sphSpeed_sphPsi (fun _ ↦ rfl) hu₁.differentiableAt hv₁.differentiableAt]
    exact Real.sq_sqrt (by positivity)
  have hu_ne : u t ≠ 0 := hu_mem.1.ne'; have hR_ne : R ≠ 0 := hsp.ne'
  constructor
  · intro h; rw [div_eq_div_iff (pow_ne_zero 3 hR_ne) (mul_ne_zero hu_ne hR_ne)]
    linear_combination -R * h - α * (deriv v t * Real.sin (u t)) * R * hRsq
  · intro h; rw [div_eq_div_iff (pow_ne_zero 3 hR_ne) (mul_ne_zero hu_ne hR_ne)] at h
    have h1 : R * (α * Real.sin (u t) * deriv v t * R ^ 2 +
        u t * (deriv v t * Real.cos (u t) * (2 * deriv u t ^ 2 + Real.sin (u t) ^ 2 *
          deriv v t ^ 2) + Real.sin (u t) * (deriv u t * deriv (deriv v) t -
          deriv (deriv u) t * deriv v t))) = 0 := by linear_combination -h
    have h2 := (mul_eq_zero.mp h1).resolve_left hR_ne
    rw [hRsq] at h2; linear_combination h2

/-- Every $\alpha$-stationary curve on $[a, b]$ induces a polar-stationary coordinate lift
$(u, v)$ for `polarEnergy α Real.sin`. -/
theorem isSphericalStationaryOn_imp_polar {α a b : ℝ} {γ : ℝ → Sphere2}
    (hstat : IsSphericalStationaryOn α γ a b) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (huv : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo 0 Real.pi ∧ γ t = sphPsi (u t) (v t)) :
    IsPolarStationary α Real.sin u v a b := by
  obtain ⟨hab, -, -, -, hvar⟩ := (isSphericalStationaryOn_def α γ a b).mp hstat
  intro η ζ hη hζ hηa hηb hζa hζb
  let Γ : ℝ → ℝ → Sphere2 := fun ε t ↦ sphPsi (u t + ε * η t) (v t + ε * ζ t)
  have hΓ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t) :=
    fun t ht ↦ by
      have huε : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u p.2 + p.1 * η p.2) (0, t) :=
        ((hu t ht).comp (0, t) contDiffAt_snd).add
          (contDiffAt_fst.mul (hη.contDiffAt.comp (0, t) contDiffAt_snd))
      have hvε : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ v p.2 + p.1 * ζ p.2) (0, t) :=
        ((hv t ht).comp (0, t) contDiffAt_snd).add
          (contDiffAt_fst.mul (hζ.contDiffAt.comp (0, t) contDiffAt_snd))
      have hfun : (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) =
          (fun q : ℝ × ℝ ↦ sphPsiVec q.1 q.2) ∘
            fun p : ℝ × ℝ ↦ (u p.2 + p.1 * η p.2, v p.2 + p.1 * ζ p.2) :=
        funext fun _ ↦ coe_sphPsi _ _
      rw [hfun]
      exact (contDiff_sphPsiVec.of_le le_top).contDiffAt.comp (0, t) (huε.prodMk hvε)
  have hΓ : HasDerivAt (fun ε ↦ sphEnergy α (Γ ε) a b) 0 0 := hvar Γ hΓ_cd
    (fun t ht ↦ by dsimp only [Γ]; simp only [zero_mul, add_zero]; exact (huv t ht).2.symm)
    (fun ε ↦ by
      dsimp only [Γ]; simp only [hηa, hζa, mul_zero, add_zero]
      exact (huv a (left_mem_Icc.mpr hab.le)).2.symm)
    (fun ε ↦ by
      dsimp only [Γ]; simp only [hηb, hζb, mul_zero, add_zero]
      exact (huv b (right_mem_Icc.mpr hab.le)).2.symm)
  have hu_c : ContinuousOn u (Set.Icc a b) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hcont : Continuous (fun p : ℝ × ↥(Set.Icc a b) ↦ u p.2 + p.1 * η p.2) :=
    ((continuousOn_iff_continuous_domRestrict.mp hu_c).comp continuous_snd).add
      (continuous_fst.mul (hη.continuous.comp
        (continuous_snd (X := ℝ) (Y := ↥(Set.Icc a b))).subtype_val))
  have hsub : ({(0 : ℝ)} ×ˢ (univ : Set ↥(Set.Icc a b))) ⊆
      (fun p : ℝ × ↥(Set.Icc a b) ↦ u p.2 + p.1 * η p.2) ⁻¹' Set.Ioo 0 Real.pi := by
    rintro ⟨ε, t⟩ ⟨hε, -⟩; rcases mem_singleton_iff.mp hε with rfl
    simpa only [mem_preimage, zero_mul, add_zero] using (huv t.1 t.2).1
  obtain ⟨U, W, hUo, -, h0U, hW, hUW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_univ
      (isOpen_Ioo.preimage hcont) hsub
  refine hΓ.congr_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds (h0U rfl)) fun ε hε ↦ ?_)
  have huε_d : DifferentiableOn ℝ (fun t ↦ u t + ε * η t) (Set.Icc a b) := fun t ht ↦
    (((hu t ht).differentiableAt (by norm_num)).add
      ((hη.differentiable (by norm_num) t).const_mul ε)).differentiableWithinAt
  have hvε_d : DifferentiableOn ℝ (fun t ↦ v t + ε * ζ t) (Set.Icc a b) := fun t ht ↦
    (((hv t ht).differentiableAt (by norm_num)).add
      ((hζ.differentiable (by norm_num) t).const_mul ε)).differentiableWithinAt
  have heq := sphEnergy_sphPsi α hab.le (γ := Γ ε) (fun _ _ ↦ rfl)
    (fun t ht ↦ hUW (Set.mk_mem_prod hε (hW (mem_univ (⟨t, ht⟩ : ↥(Set.Icc a b)))))) huε_d hvε_d
  dsimp only
  rw [polarEnergy_def]
  simp_rw [polarLagrangian_def, polarSpeedSq_def]
  exact heq.symm

private lemma exists_variation_tube {a b : ℝ} {γ : ℝ → Sphere2} {Γ : ℝ → ℝ → Sphere2}
    (hab : a < b)
    (hpoles : ∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole)
    (hγ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t)
    (hΓ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t))
    (hΓ0 : ∀ t ∈ Set.Icc a b, Γ 0 t = γ t) :
    ∃ (δ : ℝ) (Wt : Set ℝ), 0 < δ ∧ IsOpen Wt ∧ Set.Icc a b ⊆ Wt ∧
      ∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt,
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) p ∧
        (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
        0 < ‖fderiv ℝ (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) p (0, 1)‖ := by
  let G : ℝ × ℝ → Euc3 := fun q ↦ (Γ q.1 q.2).val.1
  let S : Set (ℝ × ℝ) :=
    {p | ContDiffAt ℝ 2 G p ∧ G p 2 ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < ‖fderiv ℝ G p (0, 1)‖}
  have hsub : ({(0 : ℝ)} ×ˢ Set.Icc a b) ⊆ interior S := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩; rcases mem_singleton_iff.mp hε with rfl
    rw [mem_interior_iff_mem_nhds]
    have hGt := hΓ_cd t ht
    have h1 : ∀ᶠ p in 𝓝 (0, t), ContDiffAt ℝ 2 G p := hGt.eventually (by simp)
    have hz0 : G (0, t) 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      dsimp only [G]; rw [hΓ0 t ht]
      exact coord_two_mem_Ioo_of_ne_poles (hpoles t ht).1 (hpoles t ht).2
    have h2 : ∀ᶠ p in 𝓝 (0, t), G p 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
      ((euc3CoordCLM 2).continuous.continuousAt.comp hGt.continuousAt).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hz0)
    have hsp0 : 0 < ‖fderiv ℝ G (0, t) (0, 1)‖ := by
      have hd := hasDerivAt_partial_snd (hGt.differentiableAt (by norm_num))
      rw [← hd.deriv, deriv_eq_of_eq_on_Icc hab
        (fun s hs ↦ congrArg (fun p : Sphere2 ↦ p.val.1) (hΓ0 s hs)) ht hd.differentiableAt
        ((hγ_cd t ht).differentiableAt (by norm_num)), ← sphSpeed_def]
      exact hreg t ht
    have h3 : ∀ᶠ p in 𝓝 (0, t), 0 < ‖fderiv ℝ G p (0, 1)‖ :=
      ((contDiffAt_fderiv_apply hGt (m := 1) le_rfl (0, 1)).continuousAt.norm).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hsp0)
    exact Filter.mem_of_superset (h1.and (h2.and h3)) fun p ⟨hp1, hp2, hp3⟩ ↦ ⟨hp1, hp2, hp3⟩
  obtain ⟨Uε, Wt, hUε, hWt, h0U, hIccW, hUW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc isOpen_interior hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUε 0 (h0U rfl)
  refine ⟨δ, Wt, hδ, hWt, hIccW, fun p hp ↦ interior_subset (hUW ⟨hball ?_, hp.2⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact hp.1

private lemma polarCurvatureBracket_eq_zero_of_curvature {α a b : ℝ} {γ : ℝ → Sphere2}
    {u v : ℝ → ℝ} (hab : a < b)
    (hγ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t)
    (hcurv : ∀ t ∈ Set.Icc a b,
      sphCurvature γ t = α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole)
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo 0 Real.pi)
    (hlift : ∀ t ∈ Set.Icc a b, γ t = sphPsi (u t) (v t)) :
    (∀ t ∈ Set.Icc a b, 0 < polarSpeedSq Real.sin (u t) (deriv u t) (deriv v t)) ∧
    ∀ t ∈ Set.Icc a b,
      polarCurvatureBracket α Real.sin Real.cos (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0 := by
  have hsp_ψ : ∀ s ∈ Set.Icc a b, 0 < sphSpeed (fun τ ↦ sphPsi (u τ) (v τ)) s := fun s hs ↦ by
    have hsp_eq : sphSpeed (fun τ ↦ sphPsi (u τ) (v τ)) s = sphSpeed γ s := by
      simp only [sphSpeed_def]
      rw [deriv_eq_of_eq_on_Icc hab
        (fun τ hτ ↦ congrArg (fun p : Sphere2 ↦ p.val.1) (hlift τ hτ).symm) hs
        ((contDiffAt_sphPsi (hu s hs) (hv s hs)).differentiableAt (by norm_num))
        ((hγ_cd s hs).differentiableAt (by norm_num))]
    exact hsp_eq ▸ hreg s hs
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [polarSpeedSq_def]; have h := hsp_ψ t ht
    rw [sphSpeed_sphPsi (fun _ ↦ rfl) ((hu t ht).differentiableAt (by norm_num))
      ((hv t ht).differentiableAt (by norm_num))] at h
    exact Real.sqrt_pos.mp h
  · have hbr_Ioo : ∀ s ∈ Set.Ioo a b,
        polarCurvatureBracket α Real.sin Real.cos (u s) (deriv u s) (deriv (deriv u) s)
          (deriv v s) (deriv (deriv v) s) = 0 := fun s hs ↦ by
      have hsIcc := Ioo_subset_Icc_self hs
      obtain ⟨-, hn_eq, hcurv_eq⟩ := sphCurve_eq_on_Ioo hlift hs
      rw [polarCurvatureBracket_sin_eq_iff (hu_mem s hsIcc) (hsp_ψ s hsIcc) (hu s hsIcc)
          (hv s hsIcc), ← hcurv_eq, hcurv s hsIcc, hn_eq, hlift s hsIcc,
        inner_sphNormal_sphRayTangent_sphPsi (fun _ ↦ rfl) (hu_mem s hsIcc)
          ((hu s hsIcc).differentiableAt (by norm_num))
          ((hv s hsIcc).differentiableAt (by norm_num)),
        dist_sphPsi_northPole (hu_mem s hsIcc).1.le (hu_mem s hsIcc).2.le]
      ring
    have hu0 : ContinuousOn u (Set.Icc a b) := fun s hs ↦ (hu s hs).continuousAt.continuousWithinAt
    have hu1 : ContinuousOn (deriv u) (Set.Icc a b) := fun s hs ↦
      ((hu s hs).derivWithin (m := 1) le_rfl).continuousAt.continuousWithinAt
    have hu2 : ContinuousOn (deriv (deriv u)) (Set.Icc a b) := fun s hs ↦
      (((hu s hs).derivWithin (m := 1) le_rfl).derivWithin (m := 0)
        le_rfl).continuousAt.continuousWithinAt
    have hv1 : ContinuousOn (deriv v) (Set.Icc a b) := fun s hs ↦
      ((hv s hs).derivWithin (m := 1) le_rfl).continuousAt.continuousWithinAt
    have hv2 : ContinuousOn (deriv (deriv v)) (Set.Icc a b) := fun s hs ↦
      (((hv s hs).derivWithin (m := 1) le_rfl).derivWithin (m := 0)
        le_rfl).continuousAt.continuousWithinAt
    have hB_cont : ContinuousOn (fun s ↦ polarCurvatureBracket α Real.sin Real.cos (u s)
        (deriv u s) (deriv (deriv u) s) (deriv v s) (deriv (deriv v) s)) (Set.Icc a b) := by
      simp_rw [polarCurvatureBracket_def]
      have hs := Real.continuous_sin.continuousOn.comp hu0 (mapsTo_univ _ _)
      have hc := Real.continuous_cos.continuousOn.comp hu0 (mapsTo_univ _ _)
      exact (((continuousOn_const.mul hs).mul hv1).mul
        ((hu1.pow 2).add ((hs.pow 2).mul (hv1.pow 2)))).add
        (hu0.mul (((hv1.mul hc).mul ((continuousOn_const.mul (hu1.pow 2)).add
          ((hs.pow 2).mul (hv1.pow 2)))).add (hs.mul ((hu1.mul hv2).sub (hu2.mul hv1)))))
    exact eq_zero_on_convex_of_eq_zero_on_interior (convex_Icc a b)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, b, right_mem_Icc.mpr hab.le, by linarith⟩ hB_cont
      (fun s hs ↦ by rw [interior_Icc] at hs; exact hbr_Ioo s hs) ht

private lemma variation_angle_lift {a b δ : ℝ} {Wt : Set ℝ} {Xp Yp : ℝ × ℝ → ℝ} {v : ℝ → ℝ}
    (hab : a < b) (hδ : 0 < δ) (hWt : IsOpen Wt) (hIccW : Set.Icc a b ⊆ Wt)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hX_cd : ∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt, ContDiffAt ℝ 2 Xp p)
    (hY_cd : ∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt, ContDiffAt ℝ 2 Yp p)
    (hXY_sq : ∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt, Xp p ^ 2 + Yp p ^ 2 = 1)
    (hXY_a : ∀ ε ∈ Set.Ioo (-δ) δ, Xp (ε, a) = Real.cos (v a) ∧ Yp (ε, a) = Real.sin (v a))
    (hXY_0 : ∀ t ∈ Set.Icc a b, Xp (0, t) = Real.cos (v t) ∧ Yp (0, t) = Real.sin (v t)) :
    ∃ Fp : ℝ × ℝ → ℝ,
      (∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt, ContDiffAt ℝ 1 Fp p) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s ↦ v a + ∫ τ in a..s, Fp (ε, τ)) (Fp (ε, t)) t) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
        Xp (ε, t) = Real.cos (v a + ∫ τ in a..t, Fp (ε, τ)) ∧
        Yp (ε, t) = Real.sin (v a + ∫ τ in a..t, Fp (ε, τ))) ∧
      (∀ t ∈ Set.Icc a b, deriv (fun s ↦ v a + ∫ τ in a..s, Fp (0, τ)) t = deriv v t) := by
  let W : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Wt
  let Fp : ℝ × ℝ → ℝ := fun q ↦ Xp q * fderiv ℝ Yp q (0, 1) - Yp q * fderiv ℝ Xp q (0, 1)
  have hF_cd : ∀ p ∈ W, ContDiffAt ℝ 1 Fp p := fun p hp ↦
    (((hX_cd p hp).of_le (by norm_num)).mul
      (contDiffAt_fderiv_apply (hY_cd p hp) (m := 1) le_rfl (0, 1))).sub
      (((hY_cd p hp).of_le (by norm_num)).mul
        (contDiffAt_fderiv_apply (hX_cd p hp) (m := 1) le_rfl (0, 1)))
  have hF_cont_t : ∀ ε ∈ Set.Ioo (-δ) δ, ContinuousOn (fun τ ↦ Fp (ε, τ)) Wt := fun ε hε τ hτ ↦
    ((hF_cd (ε, τ) ⟨hε, hτ⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  let V : ℝ → ℝ → ℝ := fun ε t ↦ v a + ∫ τ in a..t, Fp (ε, τ)
  have hV_t_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, HasDerivAt (V ε) (Fp (ε, t)) t :=
    fun ε hε t ht ↦ (intervalIntegral.integral_hasDerivAt_right
      (((hF_cont_t ε hε).mono
        ((Set.Icc_subset_Icc_right ht.2).trans hIccW)).intervalIntegrable_of_Icc ht.1)
      ((hF_cont_t ε hε).stronglyMeasurableAtFilter hWt t (hIccW ht))
      ((hF_cont_t ε hε).continuousAt (hWt.mem_nhds (hIccW ht)))).const_add (v a)
  refine ⟨Fp, hF_cd, hV_t_deriv, fun ε hε ↦ ?_, fun t ht ↦ ?_⟩
  · let g : ℝ → ℝ := fun t ↦ Xp (ε, t) * Real.cos (V ε t) + Yp (ε, t) * Real.sin (V ε t)
    have hg_a : g a = 1 := by
      dsimp only [g]
      rw [(hXY_a ε hε).1, (hXY_a ε hε).2, show V ε a = v a by simp [V]]
      linarith [Real.cos_sq_add_sin_sq (v a)]
    have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g 0 t := fun t ht ↦ by
      have hp : (ε, t) ∈ W := ⟨hε, hIccW ht⟩
      have hx_d := hasDerivAt_partial_snd ((hX_cd (ε, t) hp).differentiableAt (by norm_num))
      have hy_d := hasDerivAt_partial_snd ((hY_cd (ε, t) hp).differentiableAt (by norm_num))
      have hv_d := hV_t_deriv ε hε t ht
      have hxy_d : Xp (ε, t) * fderiv ℝ Xp (ε, t) (0, 1) +
          Yp (ε, t) * fderiv ℝ Yp (ε, t) (0, 1) = 0 := by
        have h1 := ((hx_d.pow 2).add (hy_d.pow 2)).deriv
        change deriv (fun s ↦ Xp (ε, s) ^ 2 + Yp (ε, s) ^ 2) t = _ at h1
        have hev : (fun s ↦ Xp (ε, s) ^ 2 + Yp (ε, s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (hWt.mem_nhds (hIccW ht)) fun s hs ↦ hXY_sq (ε, s) ⟨hε, hs⟩
        rw [hev.deriv_eq, deriv_const] at h1; norm_num at h1; linarith
      refine ((hx_d.mul hv_d.cos).add (hy_d.mul hv_d.sin)).congr_deriv ?_; dsimp only [Fp]
      have hsq := hXY_sq (ε, t) hp
      linear_combination (Real.cos (V ε t) * Xp (ε, t) + Real.sin (V ε t) * Yp (ε, t)) * hxy_d -
        (Real.cos (V ε t) * fderiv ℝ Xp (ε, t) (0, 1) +
          Real.sin (V ε t) * fderiv ℝ Yp (ε, t) (0, 1)) * hsq
    intro t ht
    have hg_t : g t = 1 :=
      (isConst_of_hasDerivAt_eq_zero (convex_Icc a b) hg_deriv ht (left_mem_Icc.mpr hab.le)).trans
        hg_a
    have hsq : (Xp (ε, t) - Real.cos (V ε t)) ^ 2 + (Yp (ε, t) - Real.sin (V ε t)) ^ 2 = 0 := by
      calc _ = (Xp (ε, t) ^ 2 + Yp (ε, t) ^ 2) + (Real.cos (V ε t) ^ 2 + Real.sin (V ε t) ^ 2) -
            2 * g t := by dsimp only [g]; ring
        _ = 0 := by rw [hXY_sq (ε, t) ⟨hε, hIccW ht⟩, Real.cos_sq_add_sin_sq, hg_t]; ring
    exact ⟨by nlinarith [sq_nonneg (Yp (ε, t) - Real.sin (V ε t))],
      by nlinarith [sq_nonneg (Xp (ε, t) - Real.cos (V ε t))]⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hp0 : (0, t) ∈ W := ⟨h0_mem, hIccW ht⟩
    rw [(hV_t_deriv 0 h0_mem t ht).deriv]
    have hv_d := ((hv t ht).differentiableAt (by norm_num)).hasDerivAt
    have hx_d := hasDerivAt_partial_snd ((hX_cd (0, t) hp0).differentiableAt (by norm_num))
    have hy_d := hasDerivAt_partial_snd ((hY_cd (0, t) hp0).differentiableAt (by norm_num))
    have hdx_eq : fderiv ℝ Xp (0, t) (0, 1) = -Real.sin (v t) * deriv v t := by
      rw [← hx_d.deriv, deriv_eq_of_eq_on_Icc hab (fun s hs ↦ (hXY_0 s hs).1) ht
        hx_d.differentiableAt hv_d.cos.differentiableAt, hv_d.cos.deriv]
    have hdy_eq : fderiv ℝ Yp (0, t) (0, 1) = Real.cos (v t) * deriv v t := by
      rw [← hy_d.deriv, deriv_eq_of_eq_on_Icc hab (fun s hs ↦ (hXY_0 s hs).2) ht
        hy_d.differentiableAt hv_d.sin.differentiableAt, hv_d.sin.deriv]
    dsimp only [Fp]; rw [(hXY_0 t ht).1, (hXY_0 t ht).2, hdx_eq, hdy_eq]
    linear_combination deriv v t * Real.cos_sq_add_sin_sq (v t)

private noncomputable def varUp (Γ : ℝ → ℝ → Sphere2) (q : ℝ × ℝ) : ℝ :=
  Real.arccos ((Γ q.1 q.2).val.1 2)

private noncomputable def varXp (Γ : ℝ → ℝ → Sphere2) (q : ℝ × ℝ) : ℝ :=
  (Γ q.1 q.2).val.1 0 / Real.sin (varUp Γ q)

private noncomputable def varYp (Γ : ℝ → ℝ → Sphere2) (q : ℝ × ℝ) : ℝ :=
  (Γ q.1 q.2).val.1 1 / Real.sin (varUp Γ q)

private lemma varUp_mem_Ioo {Γ : ℝ → ℝ → Sphere2} {p : ℝ × ℝ}
    (hz : (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    varUp Γ p ∈ Set.Ioo 0 Real.pi :=
  arccos_mem_Ioo_of_mem_Ioo hz

private lemma varUp_contDiffAt {Γ : ℝ → ℝ → Sphere2} {p : ℝ × ℝ}
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) p)
    (hz : (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (varUp Γ) p :=
  (Real.contDiffAt_arccos hz.1.ne' hz.2.ne).comp
    (g := Real.arccos) (f := fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1 2) p
    ((euc3CoordCLM 2).contDiff.contDiffAt.comp p hΓ)

private lemma varXY_contDiffAt {Γ : ℝ → ℝ → Sphere2} {p : ℝ × ℝ}
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) p)
    (hz : (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (varXp Γ) p ∧ ContDiffAt ℝ 2 (varYp Γ) p := by
  have hU := varUp_contDiffAt hΓ hz
  have hsne : Real.sin (varUp Γ p) ≠ 0 := (Real.sin_pos_of_mem_Ioo (varUp_mem_Ioo hz)).ne'
  exact ⟨((euc3CoordCLM 0).contDiff.contDiffAt.comp p hΓ).div hU.sin hsne,
    ((euc3CoordCLM 1).contDiff.contDiffAt.comp p hΓ).div hU.sin hsne⟩

private lemma varXY_sq_add_sq {Γ : ℝ → ℝ → Sphere2} {p : ℝ × ℝ}
    (hz : (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    varXp Γ p ^ 2 + varYp Γ p ^ 2 = 1 := by
  have hnorm : (Γ p.1 p.2).val.1 0 ^ 2 + (Γ p.1 p.2).val.1 1 ^ 2 +
      (Γ p.1 p.2).val.1 2 ^ 2 = 1 :=
    (norm_sq_euc3 (Γ p.1 p.2).val.1).symm.trans (by rw [(Γ p.1 p.2).norm_val, one_pow])
  have hcos : Real.cos (varUp Γ p) = (Γ p.1 p.2).val.1 2 :=
    Real.cos_arccos hz.1.le hz.2.le
  have hsin_sq : Real.sin (varUp Γ p) ^ 2 =
      (Γ p.1 p.2).val.1 0 ^ 2 + (Γ p.1 p.2).val.1 1 ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (varUp Γ p),
      show Real.cos (varUp Γ p) ^ 2 = (Γ p.1 p.2).val.1 2 ^ 2 by rw [hcos]]
  have hsne : Real.sin (varUp Γ p) ≠ 0 := (Real.sin_pos_of_mem_Ioo (varUp_mem_Ioo hz)).ne'
  dsimp only [varXp, varYp]
  field_simp [hsne]
  linarith

private lemma varPolar_psi_eq {Γ : ℝ → ℝ → Sphere2} {p : ℝ × ℝ} {θ : ℝ}
    (hz : (Γ p.1 p.2).val.1 2 ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : varXp Γ p = Real.cos θ) (hy : varYp Γ p = Real.sin θ) :
    Γ p.1 p.2 = sphPsi (varUp Γ p) θ := by
  have hsne : Real.sin (varUp Γ p) ≠ 0 := (Real.sin_pos_of_mem_Ioo (varUp_mem_Ioo hz)).ne'
  ext i
  fin_cases i
  · change (Γ p.1 p.2).val.1 0 = Real.sin (varUp Γ p) * Real.cos θ
    rw [← hx]
    exact (mul_div_cancel₀ _ hsne).symm
  · change (Γ p.1 p.2).val.1 1 = Real.sin (varUp Γ p) * Real.sin θ
    rw [← hy]
    exact (mul_div_cancel₀ _ hsne).symm
  · change (Γ p.1 p.2).val.1 2 = Real.cos (varUp Γ p)
    exact (Real.cos_arccos hz.1.le hz.2.le).symm

private lemma varPolar_speed_pos {a b ε t : ℝ} {Γ : ℝ → ℝ → Sphere2} {Up : ℝ × ℝ → ℝ}
    {V : ℝ → ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (hU_d : DifferentiableAt ℝ (fun s ↦ Up (ε, s)) t) (hV_d : HasDerivAt V (deriv V t) t)
    (hG_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) (ε, t))
    (hG_pos : 0 < ‖fderiv ℝ (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).val.1) (ε, t) (0, 1)‖)
    (hΓ_psi : ∀ s ∈ Set.Icc a b, Γ ε s = sphPsi (Up (ε, s)) (V s)) :
    0 < polarSpeedSq Real.sin (Up (ε, t)) (deriv (fun s ↦ Up (ε, s)) t) (deriv V t) := by
  have hG_d := hasDerivAt_partial_snd (hG_cd.differentiableAt (by norm_num))
  have hψ_d : DifferentiableAt ℝ (fun s ↦ (sphPsi (Up (ε, s)) (V s)).val.1) t := by
    have hcomp : (fun s ↦ (sphPsi (Up (ε, s)) (V s)).val.1) =
        (fun q : ℝ × ℝ ↦ sphPsiVec q.1 q.2) ∘ fun s ↦ (Up (ε, s), V s) :=
      funext fun _ ↦ coe_sphPsi _ _
    rw [hcomp]
    exact (contDiff_sphPsiVec.differentiable (by simp) _).comp t
      (hU_d.prodMk hV_d.differentiableAt)
  have hdeq := deriv_eq_of_eq_on_Icc hab
    (fun s hs ↦ congrArg (fun p : Sphere2 ↦ p.val.1) (hΓ_psi s hs)) ht
    hG_d.differentiableAt hψ_d
  have hsp_pos : 0 < sphSpeed (fun s ↦ sphPsi (Up (ε, s)) (V s)) t := by
    rw [sphSpeed_def, ← hdeq, hG_d.deriv]
    exact hG_pos
  rw [sphSpeed_sphPsi (fun _ ↦ rfl) hU_d hV_d.differentiableAt] at hsp_pos
  rw [polarSpeedSq_def]
  exact Real.sqrt_pos.mp hsp_pos

private lemma exists_variation_polar_lift {a b : ℝ} {γ : ℝ → Sphere2} {u v : ℝ → ℝ}
    {Γ : ℝ → ℝ → Sphere2} (hab : a < b)
    (hpoles : ∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole)
    (hγ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t)
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo 0 Real.pi)
    (hlift : ∀ t ∈ Set.Icc a b, γ t = sphPsi (u t) (v t))
    (hΓ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t))
    (hΓ0 : ∀ t ∈ Set.Icc a b, Γ 0 t = γ t) (hΓa : ∀ ε, Γ ε a = γ a) (hΓb : ∀ ε, Γ ε b = γ b) :
    ∃ (δ : ℝ) (Wt : Set ℝ) (Up Fp : ℝ × ℝ → ℝ),
      0 < δ ∧ IsOpen Wt ∧ Set.Icc a b ⊆ Wt ∧
      (∀ p ∈ Set.Ioo (-δ) δ ×ˢ Wt, Up p ∈ Set.Ioo 0 Real.pi ∧
        ContDiffAt ℝ 2 Up p ∧ ContDiffAt ℝ 1 Fp p) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s ↦ v a + ∫ τ in a..s, Fp (ε, τ)) (Fp (ε, t)) t) ∧
      (∀ ε : ℝ, ∀ t ∈ ({a, b} : Set ℝ), Up (ε, t) = u t) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
        Γ ε t = sphPsi (Up (ε, t)) (v a + ∫ τ in a..t, Fp (ε, τ))) ∧
      (∀ t ∈ Set.Icc a b, Up (0, t) = u t ∧ deriv (fun s ↦ Up (0, s)) t = deriv u t ∧
        deriv (fun s ↦ v a + ∫ τ in a..s, Fp (0, τ)) t = deriv v t) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
        0 < polarSpeedSq Real.sin (Up (ε, t)) (deriv (fun s ↦ Up (ε, s)) t)
          (deriv (fun s ↦ v a + ∫ τ in a..s, Fp (ε, τ)) t)) := by
  obtain ⟨δ, Wt, hδ, hWt, hIccW, htube⟩ := exists_variation_tube hab hpoles hγ_cd hreg hΓ_cd hΓ0
  let W : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Wt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hU_mem : ∀ p ∈ W, varUp Γ p ∈ Set.Ioo 0 Real.pi :=
    fun p hp ↦ varUp_mem_Ioo (htube p hp).2.1
  have hU_cd : ∀ p ∈ W, ContDiffAt ℝ 2 (varUp Γ) p :=
    fun p hp ↦ varUp_contDiffAt (htube p hp).1 (htube p hp).2.1
  have hX_cd : ∀ p ∈ W, ContDiffAt ℝ 2 (varXp Γ) p :=
    fun p hp ↦ (varXY_contDiffAt (htube p hp).1 (htube p hp).2.1).1
  have hY_cd : ∀ p ∈ W, ContDiffAt ℝ 2 (varYp Γ) p :=
    fun p hp ↦ (varXY_contDiffAt (htube p hp).1 (htube p hp).2.1).2
  have hXY_sq : ∀ p ∈ W, varXp Γ p ^ 2 + varYp Γ p ^ 2 = 1 :=
    fun p hp ↦ varXY_sq_add_sq (htube p hp).2.1
  have hU_end : ∀ ε : ℝ, ∀ t ∈ ({a, b} : Set ℝ), varUp Γ (ε, t) = u t := fun ε t ht ↦ by
    rcases ht with hta | htb
    · rw [hta]; have ha := left_mem_Icc.mpr hab.le
      dsimp only [varUp]; rw [hΓa ε, hlift a ha, coe_sphPsi, sphPsiVec_apply_two]
      exact Real.arccos_cos (hu_mem a ha).1.le (hu_mem a ha).2.le
    · rw [htb]; have hb := right_mem_Icc.mpr hab.le
      dsimp only [varUp]; rw [hΓb ε, hlift b hb, coe_sphPsi, sphPsiVec_apply_two]
      exact Real.arccos_cos (hu_mem b hb).1.le (hu_mem b hb).2.le
  have hU0 : ∀ t ∈ Set.Icc a b, varUp Γ (0, t) = u t := fun t ht ↦ by
    dsimp only [varUp]; rw [hΓ0 t ht, hlift t ht, coe_sphPsi, sphPsiVec_apply_two]
    exact Real.arccos_cos (hu_mem t ht).1.le (hu_mem t ht).2.le
  have hUt0 : ∀ t ∈ Set.Icc a b, deriv (fun s ↦ varUp Γ (0, s)) t = deriv u t := fun t ht ↦
    deriv_eq_of_eq_on_Icc hab hU0 ht
      (hasDerivAt_partial_snd ((hU_cd (0, t) ⟨h0_mem, hIccW ht⟩).differentiableAt
        (by norm_num))).differentiableAt ((hu t ht).differentiableAt (by norm_num))
  have hXY_at : ∀ ε t, t ∈ Set.Icc a b → Γ ε t = γ t → varUp Γ (ε, t) = u t →
      varXp Γ (ε, t) = Real.cos (v t) ∧ varYp Γ (ε, t) = Real.sin (v t) := fun ε t ht hΓt hUt ↦ by
    have hsne : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem t ht)).ne'
    refine ⟨?_, ?_⟩
    · dsimp only [varXp]; rw [hUt, hΓt, hlift t ht, coe_sphPsi, sphPsiVec_apply_zero]
      exact mul_div_cancel_left₀ _ hsne
    · dsimp only [varYp]; rw [hUt, hΓt, hlift t ht, coe_sphPsi, sphPsiVec_apply_one]
      exact mul_div_cancel_left₀ _ hsne
  obtain ⟨Fp, hF_cd, hV_t_deriv, hXY_cs, hVt0⟩ := variation_angle_lift hab hδ hWt hIccW hv hX_cd
    hY_cd hXY_sq (fun ε _ ↦ hXY_at ε a (left_mem_Icc.mpr hab.le) (hΓa ε) (hU_end ε a (Or.inl rfl)))
    (fun t ht ↦ hXY_at 0 t ht (hΓ0 t ht) (hU0 t ht))
  have hΓ_psi : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      Γ ε t = sphPsi (varUp Γ (ε, t)) (v a + ∫ τ in a..t, Fp (ε, τ)) := fun ε hε t ht ↦
    varPolar_psi_eq (htube (ε, t) ⟨hε, hIccW ht⟩).2.1
      (hXY_cs ε hε t ht).1 (hXY_cs ε hε t ht).2
  refine ⟨δ, Wt, varUp Γ, Fp, hδ, hWt, hIccW, fun p hp ↦ ⟨hU_mem p hp, hU_cd p hp, hF_cd p hp⟩,
    hV_t_deriv, hU_end, hΓ_psi, fun t ht ↦ ⟨hU0 t ht, hUt0 t ht, hVt0 t ht⟩, fun ε hε t ht ↦ ?_⟩
  have hp : (ε, t) ∈ W := ⟨hε, hIccW ht⟩
  have hU_d := hasDerivAt_partial_snd ((hU_cd (ε, t) hp).differentiableAt (by norm_num))
  have hV_d := hV_t_deriv ε hε t ht
  exact varPolar_speed_pos hab ht hU_d.differentiableAt (by rw [hV_d.deriv]; exact hV_d)
    (htube (ε, t) hp).1 (htube (ε, t) hp).2.2 (hΓ_psi ε hε)

private lemma hasDerivAt_sphEnergy_of_curvature {α a b : ℝ} {γ : ℝ → Sphere2}
    (hab : a < b)
    (hpoles : ∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole)
    (hγ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t)
    (hcurv : ∀ t ∈ Set.Icc a b,
      sphCurvature γ t = α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole)
    {Γ : ℝ → ℝ → Sphere2}
    (hΓ_cd : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).val.1) (0, t))
    (hΓ0 : ∀ t ∈ Set.Icc a b, Γ 0 t = γ t) (hΓa : ∀ ε, Γ ε a = γ a) (hΓb : ∀ ε, Γ ε b = γ b) :
    HasDerivAt (fun ε ↦ sphEnergy α (Γ ε) a b) 0 0 := by
  obtain ⟨u, v, hu, hv, hu_mem, hlift⟩ :=
    exists_sphPsi_lift (convex_Icc a b) (left_mem_Icc.mpr hab.le) hpoles hγ_cd
  obtain ⟨hreg_uv, hbr_uv⟩ :=
    polarCurvatureBracket_eq_zero_of_curvature hab hγ_cd hreg hcurv hu hv hu_mem hlift
  obtain ⟨δ, Wt, Up, Fp, hδ, hWt, hIccW, hWF, hV_t_deriv, hU_end, hΓ_psi, h0_eq, hreg_ε⟩ :=
    exists_variation_polar_lift hab hpoles hγ_cd hreg hu hv hu_mem hlift hΓ_cd hΓ0 hΓa hΓb
  let W : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ Wt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hIcc_W : Set.Ioo (-δ) δ ×ˢ Set.Icc a b ⊆ W := Set.prod_mono Subset.rfl hIccW
  let U : ℝ → ℝ → ℝ := fun ε t ↦ Up (ε, t)
  let V : ℝ → ℝ → ℝ := fun ε t ↦ v a + ∫ τ in a..t, Fp (ε, τ)
  let Vt_ε : ℝ → ℝ → ℝ := fun ε t ↦ fderiv ℝ Fp (ε, t) (1, 0)
  let ζ : ℝ → ℝ := fun t ↦ ∫ τ in a..t, Vt_ε 0 τ
  have hF_cont_t : ∀ ε ∈ Set.Ioo (-δ) δ, ContinuousOn (fun τ ↦ Fp (ε, τ)) Wt := fun ε hε τ hτ ↦
    (((hWF (ε, τ) ⟨hε, hτ⟩).2.2).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hUt_eq : ∀ p ∈ W, deriv (U p.1) p.2 = fderiv ℝ Up p (0, 1) := fun p hp ↦
    (hasDerivAt_partial_snd ((hWF p hp).2.1.differentiableAt (by norm_num))).deriv
  have hVtε_W : ContinuousOn (fun p : ℝ × ℝ ↦ Vt_ε p.1 p.2) W := fun p hp ↦
    (contDiffAt_fderiv_apply (hWF p hp).2.2 (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
      (1, 0)).continuousAt.continuousWithinAt
  have hζ_b : ζ b = 0 := by
    have hr₀ : 0 < δ / 2 := half_pos hδ
    have hcb : ∀ ε ∈ Metric.closedBall (0 : ℝ) (δ / 2), ε ∈ Set.Ioo (-δ) δ := fun ε hε ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hε
      exact ⟨by linarith, by linarith⟩
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hVtε_W.mono (Set.prod_mono hcb hIccW))
    have hVtε0_c : ContinuousOn (Vt_ε 0) (Set.Icc a b) :=
      (hVtε_W.mono hIcc_W).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨h0_mem, ht⟩
    have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := a) (b := b) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) (δ / 2))
      (F := fun ε τ ↦ Fp (ε, τ)) (F' := Vt_ε) (bound := fun _ ↦ M) (Metric.ball_mem_nhds 0 hr₀)
      (eventually_nhds_iff.mpr ⟨Metric.ball 0 (δ / 2), fun ε hε ↦ by
        rw [uIoc_of_le hab.le]
        exact ((hF_cont_t ε (hcb ε (Metric.ball_subset_closedBall hε))).mono
          (Ioc_subset_Icc_self.trans hIccW)).aestronglyMeasurable measurableSet_Ioc,
        Metric.isOpen_ball, Metric.mem_ball_self hr₀⟩)
      (((hF_cont_t 0 h0_mem).mono hIccW).intervalIntegrable_of_Icc hab.le)
      (by rw [uIoc_of_le hab.le]
          exact (hVtε0_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Filter.Eventually.of_forall fun τ hτ ε hε ↦ by
        rw [uIoc_of_le hab.le] at hτ
        exact hM (ε, τ) ⟨Metric.ball_subset_closedBall hε, Ioc_subset_Icc_self hτ⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun τ hτ ε hε ↦ by
        rw [uIoc_of_le hab.le] at hτ
        exact hasDerivAt_partial_fst ((hWF (ε, τ) ⟨hcb ε (Metric.ball_subset_closedBall hε),
          hIccW (Ioc_subset_Icc_self hτ)⟩).2.2.differentiableAt one_ne_zero))
    have hVb_d : HasDerivAt (fun ε ↦ V ε b) (ζ b) 0 := hparam.2.const_add (v a)
    have hb := right_mem_Icc.mpr hab.le
    have hsne : Real.sin (u b) ≠ 0 := (Real.sin_pos_of_mem_Ioo (hu_mem b hb)).ne'
    have hcos_ev : (fun ε ↦ Real.cos (V ε b)) =ᶠ[𝓝 0] fun _ ↦ (γ b).val.1 0 / Real.sin (u b) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun ε hε ↦ by
        have h0 := congrArg (fun p : Sphere2 ↦ p.val.1 0) ((hΓb ε).symm.trans (hΓ_psi ε hε b hb))
        rw [coe_sphPsi, sphPsiVec_apply_zero, hU_end ε b (Or.inr rfl)] at h0
        exact (eq_div_iff hsne).mpr (by linarith)
    have hsin_ev : (fun ε ↦ Real.sin (V ε b)) =ᶠ[𝓝 0] fun _ ↦ (γ b).val.1 1 / Real.sin (u b) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun ε hε ↦ by
        have h1 := congrArg (fun p : Sphere2 ↦ p.val.1 1) ((hΓb ε).symm.trans (hΓ_psi ε hε b hb))
        rw [coe_sphPsi, sphPsiVec_apply_one, hU_end ε b (Or.inr rfl)] at h1
        exact (eq_div_iff hsne).mpr (by linarith)
    have h1 := hVb_d.cos.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hcos_ev)
    have h2 := hVb_d.sin.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hsin_ev)
    exact sq_eq_zero_iff.mp (by have := Real.sin_sq_add_cos_sq (V 0 b); nlinarith [sq_nonneg (ζ b)])
  have hpol_d : HasDerivAt (fun ε ↦ polarEnergy α Real.sin (U ε) (V ε) a b) 0 0 :=
    hasDerivAt_polarEnergy_of_polarCurvatureBracket_eq_zero α hab hδ Real.contDiff_sin
      Real.hasDerivAt_sin hu hv (fun t ht ↦ (hu_mem t ht).1) hreg_uv hbr_uv
      (fun t ht ↦ (h0_eq t ht).1) (fun t ht ↦ (h0_eq t ht).2.1) (fun t ht ↦ (h0_eq t ht).2.2)
      (fun ε hε t ht ↦ (hWF (ε, t) ⟨hε, hIccW ht⟩).1.1) hreg_ε
      (fun p hp ↦ (hWF p (hIcc_W hp)).2.1.continuousAt.continuousWithinAt)
      (ContinuousOn.congr (fun p hp ↦ (contDiffAt_fderiv_apply (hWF p (hIcc_W hp)).2.1 (m := 1)
        le_rfl (0, 1)).continuousAt.continuousWithinAt) fun p hp ↦ hUt_eq p (hIcc_W hp))
      (ContinuousOn.congr (fun p hp ↦ (hWF p (hIcc_W hp)).2.2.continuousAt.continuousWithinAt)
        fun p hp ↦ (hV_t_deriv p.1 hp.1 p.2 hp.2).deriv)
      (fun p hp ↦ (contDiffAt_fderiv_apply (hWF p (hIcc_W hp)).2.1 (m := 1) le_rfl
        (1, 0)).continuousAt.continuousWithinAt)
      (fun p hp ↦ (contDiffAt_fderiv_apply (contDiffAt_fderiv_apply (hWF p (hIcc_W hp)).2.1 (m := 1)
        le_rfl (0, 1)) (m := 0) (by norm_num) (1, 0)).continuousAt.continuousWithinAt)
      (hVtε_W.mono hIcc_W)
      (fun ε hε t ht ↦ hasDerivAt_partial_fst
        ((hWF (ε, t) ⟨hε, hIccW ht⟩).2.1.differentiableAt (by norm_num)))
      (fun ε hε t ht ↦ (hasDerivAt_partial_fst ((contDiffAt_fderiv_apply
        (hWF (ε, t) ⟨hε, hIccW ht⟩).2.1 (m := 1) le_rfl (0, 1)).differentiableAt
          one_ne_zero)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hε)
            fun s hs ↦ hUt_eq (s, t) ⟨hs, hIccW ht⟩))
      (fun ε hε t ht ↦ (hasDerivAt_partial_fst ((hWF (ε, t) ⟨hε, hIccW ht⟩).2.2.differentiableAt
        one_ne_zero)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hε)
          fun s hs ↦ (hV_t_deriv s hs t ht).deriv))
      (fun _ _ ↦ rfl)
      (fun t ht ↦ (schwarz_partial_eq (hWF (0, t) ⟨h0_mem, hIccW ht⟩).2.1).hasDerivWithinAt)
      (fun t ht ↦ by
        have hVt0_W : ContinuousOn (Vt_ε 0) Wt :=
          hVtε_W.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨h0_mem, hτ⟩
        exact (intervalIntegral.integral_hasDerivAt_right
          ((hVt0_W.mono (Set.Icc_subset_Icc_right ht.2 |>.trans hIccW)).intervalIntegrable_of_Icc
            ht.1)
          (hVt0_W.stronglyMeasurableAtFilter hWt t (hIccW ht))
          (hVt0_W.continuousAt (hWt.mem_nhds (hIccW ht)))).hasDerivWithinAt)
      ((hasDerivAt_partial_fst ((hWF (0, a) ⟨h0_mem,
        hIccW (left_mem_Icc.mpr hab.le)⟩).2.1.differentiableAt
        (by norm_num))).unique ((hasDerivAt_const (0 : ℝ) (u a)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ε ↦ hU_end ε a (Or.inl rfl))))
      ((hasDerivAt_partial_fst ((hWF (0, b) ⟨h0_mem,
        hIccW (right_mem_Icc.mpr hab.le)⟩).2.1.differentiableAt
        (by norm_num))).unique ((hasDerivAt_const (0 : ℝ) (u b)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ε ↦ hU_end ε b (Or.inr rfl))))
      (by simp [ζ]) hζ_b
  refine hpol_d.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem)
    fun ε hε ↦ ?_)
  have hU_d : DifferentiableOn ℝ (U ε) (Set.Icc a b) := fun t ht ↦
    (hasDerivAt_partial_snd ((hWF (ε, t) ⟨hε, hIccW ht⟩).2.1.differentiableAt
      (by norm_num))).differentiableAt.differentiableWithinAt
  have hV_d : DifferentiableOn ℝ (V ε) (Set.Icc a b) := fun t ht ↦
    (hV_t_deriv ε hε t ht).differentiableAt.differentiableWithinAt
  simpa only [polarEnergy_def, polarLagrangian_def, polarSpeedSq_def] using
    sphEnergy_sphPsi α hab.le (hΓ_psi ε hε) (fun t ht ↦ (hWF (ε, t) ⟨hε, hIccW ht⟩).1) hU_d hV_d

/-- Intrinsic Euler–Lagrange curvature characterization of `IsSphericalStationaryOn` on `[a, b]`:
`IsSphericalStationaryOn α γ a b` holds if and only if `a < b`, $\gamma$ avoids $\{N, -N\}$, is
regular and $C^2$ on $[a, b]$, and
$\kappa(t) = \alpha \langle \mathbf{n}(t), \xi(\gamma(t)) \rangle / d(\gamma(t), N)$ for all
$t \in [a, b]$. -/
theorem isSphericalStationaryOn_iff_curvature (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) :
    IsSphericalStationaryOn α γ a b ↔
      a < b ∧ (∀ t ∈ Set.Icc a b, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
      (∀ t ∈ Set.Icc a b, 0 < sphSpeed γ t) ∧
      ∀ t ∈ Set.Icc a b,
        sphCurvature γ t =
          α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole := by
  constructor
  · intro hstat_on
    obtain ⟨hab, hpoles, hγ_cd, hreg, -⟩ := (isSphericalStationaryOn_def α γ a b).mp hstat_on
    refine ⟨hab, hpoles, hγ_cd, hreg, fun t ht ↦ ?_⟩
    obtain ⟨u, v, hu, hv, hu_mem, hlift⟩ :=
      exists_sphPsi_lift (convex_Icc a b) (left_mem_Icc.mpr hab.le) hpoles hγ_cd
    have hstat := isSphericalStationaryOn_imp_polar hstat_on hu hv
      (fun s hs ↦ ⟨hu_mem s hs, hlift s hs⟩)
    have hsp_ψ : ∀ s ∈ Set.Icc a b, 0 < sphSpeed (fun τ ↦ sphPsi (u τ) (v τ)) s :=
      fun s hs ↦ by
        have hsp_eq : sphSpeed (fun τ ↦ sphPsi (u τ) (v τ)) s = sphSpeed γ s := by
          simp only [sphSpeed_def]
          rw [deriv_eq_of_eq_on_Icc hab
            (fun τ hτ ↦ congrArg (fun p : Sphere2 ↦ p.val.1) (hlift τ hτ).symm) hs
            ((contDiffAt_sphPsi (hu s hs) (hv s hs)).differentiableAt (by norm_num))
            ((hγ_cd s hs).differentiableAt (by norm_num))]
        exact hsp_eq ▸ hreg s hs
    have hbr := (isPolarStationary_iff_polarCurvatureBracket α hab Real.contDiff_sin
      Real.hasDerivAt_sin hu hv (fun s hs ↦ (hu_mem s hs).1)
      (fun s hs ↦ Real.sin_pos_of_mem_Ioo (hu_mem s hs)) (fun s hs ↦ by
        rw [polarSpeedSq_def]; have h := hsp_ψ s hs
        rw [sphSpeed_sphPsi (fun _ ↦ rfl) ((hu s hs).differentiableAt (by norm_num))
          ((hv s hs).differentiableAt (by norm_num))] at h
        exact Real.sqrt_pos.mp h)).mp hstat
    have hcurv_Ioo : ∀ s ∈ Set.Ioo a b,
        sphCurvature γ s = α * ⟪sphNormal γ s, sphRayTangent (γ s)⟫ / dist (γ s) sphNorthPole :=
      fun s hs ↦ by
        have hsIcc := Ioo_subset_Icc_self hs
        obtain ⟨-, hn_eq, hce⟩ := sphCurve_eq_on_Ioo hlift hs
        have hxi_s := inner_sphNormal_sphRayTangent_sphPsi (fun _ ↦ rfl) (hu_mem s hsIcc)
          ((hu s hsIcc).differentiableAt (by norm_num))
          ((hv s hsIcc).differentiableAt (by norm_num))
        rw [← hlift s hsIcc, ← hn_eq] at hxi_s
        rw [hce, (polarCurvatureBracket_sin_eq_iff (hu_mem s hsIcc) (hsp_ψ s hsIcc)
          (hu s hsIcc) (hv s hsIcc)).mp (hbr s hsIcc), hxi_s,
          hlift s hsIcc, dist_sphPsi_northPole (hu_mem s hsIcc).1.le (hu_mem s hsIcc).2.le]; ring
    have hcont : ContinuousOn (fun s ↦ sphCurvature γ s -
        α * ⟪sphNormal γ s, sphRayTangent (γ s)⟫ / dist (γ s) sphNorthPole) (Set.Icc a b) := by
      intro s hs; obtain ⟨hd0, hd1⟩ := hasDerivAt_and_deriv (hγ_cd s hs)
      have hspd_c : ContinuousAt (sphSpeed γ) s := by
        rw [show sphSpeed γ = fun τ ↦ ‖deriv (fun σ ↦ (γ σ).val.1) τ‖ from
          funext (sphSpeed_def γ)]; exact hd1.continuousAt.norm
      have hn_c : ContinuousAt (sphNormal γ) s := by
        rw [show sphNormal γ = fun τ ↦ (sphSpeed γ τ)⁻¹ •
          (deriv (fun σ ↦ (γ σ).val.1) τ).cross (γ τ).val.1 from funext (sphNormal_def γ)]
        exact (hspd_c.inv₀ (hreg s hs).ne').smul
          (continuousAt_cross hd1.continuousAt hd0.continuousAt)
      have hk_c : ContinuousAt (sphCurvature γ) s := by
        rw [show sphCurvature γ = fun τ ↦
          ⟪deriv (deriv (fun σ ↦ (γ σ).val.1)) τ, sphNormal γ τ⟫ / sphSpeed γ τ ^ 2 from
          funext (sphCurvature_def γ)]
        exact ((((hγ_cd s hs).derivWithin (m := 1) le_rfl).derivWithin
          (m := 0) le_rfl).continuousAt.inner hn_c).div
          (hspd_c.pow 2) (pow_ne_zero 2 (hreg s hs).ne')
      have hdist_mem : dist (γ s) sphNorthPole ∈ Set.Ioo 0 Real.pi := by
        rw [dist_sphNorthPole]
        exact arccos_mem_Ioo_of_mem_Ioo
          (coord_two_mem_Ioo_of_ne_poles (hpoles s hs).1 (hpoles s hs).2)
      have hdist_c : ContinuousAt (fun τ ↦ dist (γ τ) sphNorthPole) s := by
        simp_rw [dist_sphNorthPole]
        exact Real.continuous_arccos.continuousAt.comp
          ((euc3CoordCLM 2).continuous.continuousAt.comp hd0.continuousAt)
      have hxi_c : ContinuousAt (fun τ ↦ sphRayTangent (γ τ)) s := by
        simp only [sphRayTangent_def, coe_sphNorthPole]
        simp_rw [show ∀ τ, ⟪(γ τ).val.1, !₂[0, 0, 1]⟫ = euc3CoordCLM 2 (γ τ).val.1 from
          fun τ ↦ by simp [euc3CoordCLM, inner_euc3]]
        exact ((Real.continuous_sin.continuousAt.comp hdist_c).inv₀
          (Real.sin_pos_of_mem_Ioo hdist_mem).ne').smul
          ((((euc3CoordCLM 2).continuous.continuousAt.comp hd0.continuousAt).smul
            hd0.continuousAt).sub continuousAt_const)
      exact (hk_c.sub ((continuousAt_const.mul (hn_c.inner hxi_c)).div hdist_c
        hdist_mem.1.ne')).continuousWithinAt
    exact sub_eq_zero.mp (eq_zero_on_convex_of_eq_zero_on_interior (convex_Icc a b)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, b, right_mem_Icc.mpr hab.le, by linarith⟩ hcont
      (fun s hs ↦ by rw [interior_Icc] at hs; exact sub_eq_zero.mpr (hcurv_Ioo s hs)) ht)
  · rintro ⟨hab, hpoles, hγ_cd, hreg, hcurv⟩
    exact (isSphericalStationaryOn_def α γ a b).mpr ⟨hab, hpoles, hγ_cd, hreg,
      fun _ hΓ_cd hΓ0 hΓa hΓb ↦
        hasDerivAt_sphEnergy_of_curvature hab hpoles hγ_cd hreg hcurv hΓ_cd hΓ0 hΓa hΓb⟩

/-- Coordinate curvature characterization of `IsSphericalStationaryOn` along
$\gamma(t) = \Psi(u(t), v(t))$. -/
theorem isSphericalStationaryOn_sphPsi_iff_coord
    (α : ℝ) {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo 0 Real.pi)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < sphSpeed (fun s ↦ sphPsi (u s) (v s)) t) :
    IsSphericalStationaryOn α (fun s ↦ sphPsi (u s) (v s)) a b ↔
      ∀ t ∈ Set.Icc a b,
        sphCurvature (fun s ↦ sphPsi (u s) (v s)) t =
          α * (deriv v t * Real.sin (u t)) /
            (u t * sphSpeed (fun s ↦ sphPsi (u s) (v s)) t) := by
  rw [isSphericalStationaryOn_iff_curvature]
  refine ⟨fun ⟨_, _, _, _, h⟩ t ht ↦ ?_, fun h ↦ ⟨hab,
    fun t ht ↦ sphPsi_ne_poles_of_mem_Ioo (hu_mem t ht) (v t),
    fun t ht ↦ contDiffAt_sphPsi (hu t ht) (hv t ht), hreg, fun t ht ↦ ?_⟩⟩ <;>
  · have ht_eq := h t ht; have hut := hu_mem t ht
    rw [inner_sphNormal_sphRayTangent_sphPsi (fun _ ↦ rfl) hut
        ((hu t ht).differentiableAt (by norm_num)) ((hv t ht).differentiableAt (by norm_num)),
      dist_sphPsi_northPole hut.1.le hut.2.le] at *
    rw [ht_eq]; ring

/-- Intrinsic Euler–Lagrange curvature characterization of `IsSphericalStationary` on any
nondegenerate convex interval $I$. -/
theorem isSphericalStationary_iff_curvature (α : ℝ) (γ : ℝ → Sphere2) {I : Set ℝ}
    (hI : Convex ℝ I) (hI_ne : I.Nontrivial) :
    IsSphericalStationary α γ I ↔
      (∀ t ∈ I, γ t ≠ sphNorthPole ∧ γ t ≠ -sphNorthPole) ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).val.1) t) ∧
      (∀ t ∈ I, 0 < sphSpeed γ t) ∧
      ∀ t ∈ I,
        sphCurvature γ t =
          α * ⟪sphNormal γ t, sphRayTangent (γ t)⟫ / dist (γ t) sphNorthPole := by
  constructor
  · rintro ⟨hpoles, hγ_cd, hreg, hon⟩
    refine ⟨hpoles, hγ_cd, hreg, fun t ht ↦ ?_⟩
    obtain ⟨s, hs, hst⟩ := hI_ne.exists_ne t
    exact ((isSphericalStationaryOn_iff_curvature α γ (min s t) (max s t)).mp
      (hon (min s t) (max s t) (min_lt_max.mpr hst)
        (hI.ordConnected.uIcc_subset hs ht))).2.2.2.2 t right_mem_uIcc
  · rintro ⟨hpoles, hγ_cd, hreg, hcurv⟩
    exact ⟨hpoles, hγ_cd, hreg, fun a b hab hsub ↦
      (isSphericalStationaryOn_iff_curvature α γ a b).mpr
        ⟨hab, fun t ht ↦ hpoles t (hsub ht), fun t ht ↦ hγ_cd t (hsub ht),
          fun t ht ↦ hreg t (hsub ht), fun t ht ↦ hcurv t (hsub ht)⟩⟩

end Papers.arxiv_2510_00544

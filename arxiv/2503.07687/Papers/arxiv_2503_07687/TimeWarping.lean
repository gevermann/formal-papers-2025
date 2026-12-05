module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2503_07687.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Topology.Separation.InvFunOn

/-!
# Time Warping Group, Fourier Parameterization, and Interpolation Operator

Formalization of Section 2.4 of `arXiv:2503.07687v1`: the diffeomorphism group $\mathcal{D}_\psi$
on $[0, 1]$ (`IsTimeWarp`, `TimeWarpTangent`), Fourier displacement basis $b_w$ and compositional
warps $\psi_a$ (`fourierWarpBasis`, `warpStep`, `warpFunc`, `thetaParamSet`, `thetaOpenSet`),
Gaussian-weighted interpolation (`warpMatrix`, `warpTransform`), and the $\sigma \to 0^+$ limit
with its near-zero counterexample at $L = 2, t = 1/8$.
-/

public section

open Filter Set Topology
open scoped Matrix Kronecker

namespace Papers.arxiv_2503_07687

/-! ### Time-Warping Diffeomorphism Group -/

section TimeWarpGroup

/-- Non-degenerate $C^1$ time-warping diffeomorphisms on `[0, 1]`:
$\mathcal{D}_\psi = \{g \in C^1([0, 1]) : g(0) = 0,\, g(1) = 1,\, g' > 0\}$. -/
def IsTimeWarp (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin g (Set.Icc 0 1) t

lemma isTimeWarp_def (g : ℝ → ℝ) : IsTimeWarp g = (ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
    g 0 = 0 ∧ g 1 = 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin g (Set.Icc 0 1) t) := by rfl

@[simp] lemma isTimeWarp_iff {g : ℝ → ℝ} : IsTimeWarp g ↔ ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
    g 0 = 0 ∧ g 1 = 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin g (Set.Icc 0 1) t := by rfl

lemma IsTimeWarp.contDiffOn {g : ℝ → ℝ} (hg : IsTimeWarp g) :
    ContDiffOn ℝ 1 g (Set.Icc 0 1) := by exact hg.1
lemma IsTimeWarp.map_zero {g : ℝ → ℝ} (hg : IsTimeWarp g) : g 0 = 0 := by exact hg.2.1
lemma IsTimeWarp.map_one {g : ℝ → ℝ} (hg : IsTimeWarp g) : g 1 = 1 := by exact hg.2.2.1
lemma IsTimeWarp.derivWithin_pos {g : ℝ → ℝ} (hg : IsTimeWarp g) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < derivWithin g (Set.Icc 0 1) t := by exact hg.2.2.2 t ht

/-- Tangent space $\mathsf{TM}_g = \{h \in C^1([0, 1]) : h(0) = h(1) = 0\}$ to
$\mathcal{D}_\psi$. -/
def TimeWarpTangent (h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 0

lemma timeWarpTangent_def (h : ℝ → ℝ) :
    TimeWarpTangent h = (ContDiffOn ℝ 1 h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 0) := by rfl

@[simp] lemma timeWarpTangent_iff {h : ℝ → ℝ} :
    TimeWarpTangent h ↔ ContDiffOn ℝ 1 h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 0 := by rfl

lemma isTimeWarp_id : IsTimeWarp (id : ℝ → ℝ) := by
  refine ⟨contDiff_id.contDiffOn, rfl, rfl, fun t ht ↦ ?_⟩
  rw [derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one t ht)]; exact zero_lt_one

lemma IsTimeWarp.strictMonoOn {g : ℝ → ℝ} (hg : IsTimeWarp g) : StrictMonoOn g (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg.contDiffOn.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact hg.derivWithin_pos (Ioo_subset_Icc_self hx)

lemma IsTimeWarp.mapsTo_Icc {g : ℝ → ℝ} (hg : IsTimeWarp g) :
    Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht ↦
  ⟨by simpa [hg.map_zero] using hg.strictMonoOn.monotoneOn (by simp) ht ht.1,
    by simpa [hg.map_one] using hg.strictMonoOn.monotoneOn ht (by simp) ht.2⟩

lemma IsTimeWarp.surjOn_Icc {g : ℝ → ℝ} (hg : IsTimeWarp g) :
    Set.SurjOn g (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hiv := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg.contDiffOn.continuousOn
  rwa [hg.map_zero, hg.map_one] at hiv

lemma IsTimeWarp.bijOn_Icc {g : ℝ → ℝ} (hg : IsTimeWarp g) :
    Set.BijOn g (Set.Icc 0 1) (Set.Icc 0 1) :=
  ⟨hg.mapsTo_Icc, hg.strictMonoOn.injOn, hg.surjOn_Icc⟩

lemma IsTimeWarp.comp {g₁ g₂ : ℝ → ℝ} (hg₁ : IsTimeWarp g₁) (hg₂ : IsTimeWarp g₂) :
    IsTimeWarp (g₁ ∘ g₂) := by
  refine ⟨hg₁.contDiffOn.comp hg₂.contDiffOn hg₂.mapsTo_Icc,
    by simp [hg₂.map_zero, hg₁.map_zero], by simp [hg₂.map_one, hg₁.map_one], fun t ht ↦ ?_⟩
  rw [derivWithin_comp t (hg₁.contDiffOn.differentiableOn one_ne_zero (g₂ t) (hg₂.mapsTo_Icc ht))
    (hg₂.contDiffOn.differentiableOn one_ne_zero t ht) hg₂.mapsTo_Icc]
  exact mul_pos (hg₁.derivWithin_pos (hg₂.mapsTo_Icc ht)) (hg₂.derivWithin_pos ht)

theorem IsTimeWarp.exists_inv {g : ℝ → ℝ} (hg : IsTimeWarp g) :
    ∃ h : ℝ → ℝ, IsTimeWarp h ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, h (g t) = t) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, g (h s) = s) := by
  let h : ℝ → ℝ := Function.invFunOn g (Set.Icc 0 1)
  have hmaps : Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun s hs ↦ Function.invFunOn_mem (hg.surjOn_Icc hs)
  have hright : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (h s) = s :=
    fun s hs ↦ Function.invFunOn_eq (hg.surjOn_Icc hs)
  have hleft : ∀ t ∈ Set.Icc (0 : ℝ) 1, h (g t) = t :=
    fun t ht ↦ hg.strictMonoOn.injOn.leftInvOn_invFunOn ht
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    have hc := ContinuousOn.continuousOn_invFunOn_image_of_isCompact
      hg.contDiffOn.continuousOn isCompact_Icc Subset.rfl hg.strictMonoOn.injOn (by simp)
    rwa [hg.bijOn_Icc.image_eq] at hc
  have hh_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, h s ∈ Set.Ioo (0 : ℝ) 1 := fun s hs ↦ by
    have hm := hmaps (Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne hm.1 fun h0 ↦ hs.1.ne' ?_, lt_of_le_of_ne hm.2 fun h1 ↦ hs.2.ne ?_⟩
    · rw [← hright s (Ioo_subset_Icc_self hs), ← h0, hg.map_zero]
    · rw [← hright s (Ioo_subset_Icc_self hs), h1, hg.map_one]
  let J : ℕ → ℝ → ℝ := fun j ↦
    if j = 0 then h else fun s ↦ (derivWithin g (Set.Icc 0 1) (h s))⁻¹
  have hJ1_cont : ContinuousOn (J 1) (Set.Icc 0 1) := by
    change ContinuousOn (fun s ↦ (derivWithin g (Set.Icc 0 1) (h s))⁻¹) (Set.Icc 0 1)
    exact ((hg.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp
      hh_cont hmaps).inv₀ fun s hs ↦ (hg.derivWithin_pos (hmaps hs)).ne'
  have hJc : ∀ j ≤ 1, ContinuousOn (J j) (Set.Icc 0 1) := fun j hj ↦
    (Nat.le_one_iff_eq_zero_or_eq_one.mp hj).elim (fun h0 ↦ by simpa [J, h0] using hh_cont)
      (fun h1 ↦ h1 ▸ hJ1_cont)
  have hJd : ∀ j < 1, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (J j) (J (j + 1) s) s := by
    intro j hj s hs
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    have hs_mem := hh_Ioo s hs
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (h s) := Icc_mem_nhds hs_mem.1 hs_mem.2
    have hderiv_g : HasDerivAt g (derivWithin g (Set.Icc 0 1) (h s)) (h s) := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact ((hg.contDiffOn.differentiableOn one_ne_zero (h s)
        (Ioo_subset_Icc_self hs_mem)).differentiableAt hnhds).hasDerivAt
    simpa [J] using HasDerivAt.of_local_left_inverse
      (hh_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)) hderiv_g
      (hg.derivWithin_pos (Ioo_subset_Icc_self hs_mem)).ne'
      (Filter.Eventually.mono (Icc_mem_nhds hs.1 hs.2) hright)
  refine ⟨h, ⟨TauCeti.contDiffOn_Icc_of_continuous_jet (fun _ _ ↦ by simp [J]) hJc hJd,
    by simpa [hg.map_zero] using hleft 0 (by simp),
    by simpa [hg.map_one] using hleft 1 (by simp), fun s hs ↦ ?_⟩, hleft, hright⟩
  have hdw := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hh_cont hJ1_cont (hJd 0 one_pos) hs
  rw [hdw.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp only [J, one_ne_zero, ↓reduceIte, inv_pos]; exact hg.derivWithin_pos (hmaps hs)

end TimeWarpGroup

/-! ### Fourier Basis and Compositional Warping Parameterization -/

section FourierWarp

/-- Fourier displacement basis $b_w(t) = \frac{\sin(w \pi t)}{w \pi}$ for $w \ge 1$,
extended by $0$ at $w = 0$. -/
noncomputable def fourierWarpBasis (w : ℕ) (t : ℝ) : ℝ :=
  if w = 0 then 0 else Real.sin ((w : ℝ) * Real.pi * t) / ((w : ℝ) * Real.pi)

lemma fourierWarpBasis_def (w : ℕ) (t : ℝ) : fourierWarpBasis w t =
    if w = 0 then 0 else Real.sin ((w : ℝ) * Real.pi * t) / ((w : ℝ) * Real.pi) := by rfl

@[simp] lemma fourierWarpBasis_zero_index (t : ℝ) : fourierWarpBasis 0 t = 0 := by
  simp [fourierWarpBasis_def]
lemma fourierWarpBasis_of_ne_zero {w : ℕ} (hw : w ≠ 0) (t : ℝ) :
    fourierWarpBasis w t = Real.sin ((w : ℝ) * Real.pi * t) / ((w : ℝ) * Real.pi) := by
  simp [fourierWarpBasis_def, hw]
@[simp] lemma fourierWarpBasis_zero (w : ℕ) : fourierWarpBasis w 0 = 0 := by
  by_cases hw : w = 0 <;> simp [fourierWarpBasis_def, hw]
@[simp] lemma fourierWarpBasis_one (w : ℕ) : fourierWarpBasis w 1 = 0 := by
  by_cases hw : w = 0 <;> simp [fourierWarpBasis_def, hw, Real.sin_nat_mul_pi]

lemma hasDerivAt_fourierWarpBasis {w : ℕ} (hw : 1 ≤ w) (t : ℝ) :
    HasDerivAt (fourierWarpBasis w) (Real.cos ((w : ℝ) * Real.pi * t)) t := by
  have hw0 : w ≠ 0 := by omega
  have hc0 : (w : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hw0) Real.pi_ne_zero
  rw [show fourierWarpBasis w = fun x ↦ Real.sin ((w : ℝ) * Real.pi * x) / ((w : ℝ) * Real.pi)
    from funext (fourierWarpBasis_of_ne_zero hw0)]
  exact (((Real.hasDerivAt_sin ((w : ℝ) * Real.pi * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ((w : ℝ) * Real.pi))).div_const
    ((w : ℝ) * Real.pi)).congr_deriv (mul_div_cancel_right₀ _ hc0)

lemma abs_deriv_fourierWarpBasis_le_one (w : ℕ) (t : ℝ) : |deriv (fourierWarpBasis w) t| ≤ 1 := by
  by_cases hw : w = 0
  · subst hw; simp [show fourierWarpBasis 0 = 0 from funext fourierWarpBasis_zero_index]
  · rw [(hasDerivAt_fourierWarpBasis (Nat.one_le_iff_ne_zero.mpr hw) t).deriv]
    exact Real.abs_cos_le_one _

lemma contDiff_fourierWarpBasis (w : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (fourierWarpBasis w) := by
  by_cases hw : w = 0
  · subst hw; rw [show fourierWarpBasis 0 = 0 from funext fourierWarpBasis_zero_index]
    exact contDiff_const
  · rw [show fourierWarpBasis w = fun x ↦ Real.sin ((w : ℝ) * Real.pi * x) / ((w : ℝ) * Real.pi)
      from funext (fourierWarpBasis_of_ne_zero hw)]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _

lemma timeWarpTangent_fourierWarpBasis (w : ℕ) : TimeWarpTangent (fourierWarpBasis w) :=
  ⟨(contDiff_fourierWarpBasis w).contDiffOn, fourierWarpBasis_zero w, fourierWarpBasis_one w⟩

/-- Single displacement layer $\psi_{d,a}(t) = t + \sum_{w=1}^W a_w b_w(t)$ (Eq. `eq:psi_def`). -/
noncomputable def warpStep {W : ℕ} (a : Fin W → ℝ) (t : ℝ) : ℝ :=
  t + ∑ w : Fin W, a w * fourierWarpBasis (w.1 + 1) t

lemma warpStep_def {W : ℕ} (a : Fin W → ℝ) (t : ℝ) :
    warpStep a t = t + ∑ w : Fin W, a w * fourierWarpBasis (w.1 + 1) t := by rfl

@[simp] lemma warpStep_zero_param {W : ℕ} (t : ℝ) : warpStep (0 : Fin W → ℝ) t = t := by
  simp [warpStep_def]
@[simp] lemma warpStep_zero {W : ℕ} (a : Fin W → ℝ) : warpStep a 0 = 0 := by simp [warpStep_def]
@[simp] lemma warpStep_one {W : ℕ} (a : Fin W → ℝ) : warpStep a 1 = 1 := by simp [warpStep_def]

lemma hasDerivAt_warpStep {W : ℕ} (a : Fin W → ℝ) (t : ℝ) : HasDerivAt (warpStep a)
    (1 + ∑ w : Fin W, a w * Real.cos (((w.1 + 1 : ℕ) : ℝ) * Real.pi * t)) t := by
  rw [show warpStep a = fun x ↦ x + ∑ w : Fin W, a w * fourierWarpBasis (w.1 + 1) x from
    funext (warpStep_def a)]
  exact (hasDerivAt_id t).add (.fun_sum fun w _ ↦
    (hasDerivAt_fourierWarpBasis (Nat.succ_pos w.1) t).const_mul (a w))

lemma one_sub_sum_abs_le_deriv_warpStep {W : ℕ} (a : Fin W → ℝ) (t : ℝ) :
    1 - ∑ w : Fin W, |a w| ≤ deriv (warpStep a) t := by
  rw [(hasDerivAt_warpStep a t).deriv]
  have hsum : |∑ w : Fin W, a w * Real.cos (((w.1 + 1 : ℕ) : ℝ) * Real.pi * t)| ≤
      ∑ w : Fin W, |a w| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  linarith [(abs_le.mp hsum).1]

lemma contDiff_warpStep {W : ℕ} (a : Fin W → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (warpStep a) := by
  rw [show warpStep a = fun x ↦ x + ∑ w : Fin W, a w * fourierWarpBasis (w.1 + 1) x from
    funext (warpStep_def a)]
  exact contDiff_id.add (.sum fun w _ ↦ contDiff_const.mul (contDiff_fourierWarpBasis _))

lemma continuous_warpStep_eval {W : ℕ} :
    Continuous (fun p : (Fin W → ℝ) × ℝ ↦ warpStep p.1 p.2) := by
  simp only [warpStep_def]
  exact continuous_snd.add (continuous_finsetSum Finset.univ fun w _ ↦
    ((continuous_apply w).comp continuous_fst).mul
      ((contDiff_fourierWarpBasis (w.1 + 1) (n := 0)).continuous.comp continuous_snd))

lemma warpStep_isTimeWarp_of_sum_abs_lt_one {W : ℕ} {a : Fin W → ℝ}
    (ha : ∑ w : Fin W, |a w| < 1) : IsTimeWarp (warpStep a) := by
  refine ⟨(contDiff_warpStep a).contDiffOn, warpStep_zero a, warpStep_one a, fun t ht ↦ ?_⟩
  rw [(hasDerivAt_warpStep a t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
    ← (hasDerivAt_warpStep a t).deriv]
  linarith [one_sub_sum_abs_le_deriv_warpStep a t]

lemma warpStep_monotoneOn_of_sum_abs_le_one {W : ℕ} {a : Fin W → ℝ}
    (ha : ∑ w : Fin W, |a w| ≤ 1) : MonotoneOn (warpStep a) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (contDiff_warpStep a (n := 1)).continuous.continuousOn
    ((contDiff_warpStep a (n := 1)).differentiable one_ne_zero).differentiableOn fun x _ ↦ ?_
  linarith [one_sub_sum_abs_le_deriv_warpStep a x]

/-- Compositional time-warping map $\psi_a = \psi_{D,a} \circ \dots \circ \psi_{1,a}$
(Eq. `eq:psi_def`). -/
noncomputable def warpFunc {D W : ℕ} (a : Fin D → Fin W → ℝ) (t : ℝ) : ℝ :=
  Fin.foldl D (fun acc d ↦ warpStep (a d) acc) t

lemma warpFunc_def {D W : ℕ} (a : Fin D → Fin W → ℝ) (t : ℝ) :
    warpFunc a t = Fin.foldl D (fun acc d ↦ warpStep (a d) acc) t := by rfl

lemma warpFunc_zero_depth {W : ℕ} (a : Fin 0 → Fin W → ℝ) (t : ℝ) : warpFunc a t = t := by
  simp [warpFunc_def, Fin.foldl_zero]

lemma warpFunc_succ_last {D W : ℕ} (a : Fin (D + 1) → Fin W → ℝ) (t : ℝ) :
    warpFunc a t = warpStep (a (Fin.last D)) (warpFunc (fun d ↦ a d.castSucc) t) := by
  simp [warpFunc_def, Fin.foldl_succ_last]

@[simp] lemma warpFunc_zero_param {D W : ℕ} : warpFunc (0 : Fin D → Fin W → ℝ) = id := by
  ext t; induction D with
  | zero => exact warpFunc_zero_depth _ t
  | succ D ih =>
    rw [warpFunc_succ_last, Pi.zero_apply,
      show (fun d : Fin D ↦ (0 : Fin (D + 1) → Fin W → ℝ) d.castSucc) = 0 from by rfl, ih]
    simp

@[simp] lemma warpFunc_zero {D W : ℕ} (a : Fin D → Fin W → ℝ) : warpFunc a 0 = 0 := by
  induction D with
  | zero => exact warpFunc_zero_depth a 0
  | succ D ih => rw [warpFunc_succ_last, ih (fun d ↦ a d.castSucc), warpStep_zero]

@[simp] lemma warpFunc_one {D W : ℕ} (a : Fin D → Fin W → ℝ) : warpFunc a 1 = 1 := by
  induction D with
  | zero => exact warpFunc_zero_depth a 1
  | succ D ih => rw [warpFunc_succ_last, ih (fun d ↦ a d.castSucc), warpStep_one]

lemma warpFunc_contDiff {D W : ℕ} (a : Fin D → Fin W → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (warpFunc a) := by
  induction D with
  | zero => rw [show warpFunc a = id from funext (warpFunc_zero_depth a)]; exact contDiff_id
  | succ D ih =>
    rw [show warpFunc a = warpStep (a (Fin.last D)) ∘ warpFunc (fun d ↦ a d.castSucc) from
      funext (warpFunc_succ_last a)]
    exact (contDiff_warpStep _).comp (ih _)

lemma continuous_warpFunc_eval {D W : ℕ} :
    Continuous (fun p : (Fin D → Fin W → ℝ) × ℝ ↦ warpFunc p.1 p.2) := by
  induction D with
  | zero =>
    simpa [show (fun p : (Fin 0 → Fin W → ℝ) × ℝ ↦ warpFunc p.1 p.2) = Prod.snd from
      funext fun p ↦ warpFunc_zero_depth p.1 p.2] using continuous_snd
  | succ D ih =>
    rw [show (fun p : (Fin (D + 1) → Fin W → ℝ) × ℝ ↦ warpFunc p.1 p.2) =
      fun p ↦ warpStep (p.1 (Fin.last D)) (warpFunc (fun d ↦ p.1 d.castSucc) p.2) from
        funext fun p ↦ warpFunc_succ_last p.1 p.2]
    refine continuous_warpStep_eval.comp (Continuous.prodMk ?_ (ih.comp (Continuous.prodMk ?_ ?_)))
    · exact (continuous_apply (Fin.last D)).comp continuous_fst
    · exact continuous_pi fun d : Fin D ↦ (continuous_apply d.castSucc).comp continuous_fst
    · exact continuous_snd

/-- Closed parameter set $\Theta = \{a \in \mathbb{R}^{D \times W} : \forall d,
\sum_{w=1}^W |a^d_w| \le 1\}$. -/
def thetaParamSet (D W : ℕ) : Set (Fin D → Fin W → ℝ) :=
  {a | ∀ d : Fin D, ∑ w : Fin W, |a d w| ≤ 1}
lemma thetaParamSet_def (D W : ℕ) :
    thetaParamSet D W = {a | ∀ d : Fin D, ∑ w : Fin W, |a d w| ≤ 1} := by rfl
@[simp] lemma mem_thetaParamSet {D W : ℕ} {a : Fin D → Fin W → ℝ} :
    a ∈ thetaParamSet D W ↔ ∀ d : Fin D, ∑ w : Fin W, |a d w| ≤ 1 := by rfl

/-- Strict-interior parameter set $\{a \in \mathbb{R}^{D \times W} : \forall d,
\sum_{w=1}^W |a^d_w| < 1\}$ guaranteeing $\psi_a \in \mathcal{D}_\psi$. -/
def thetaOpenSet (D W : ℕ) : Set (Fin D → Fin W → ℝ) :=
  {a | ∀ d : Fin D, ∑ w : Fin W, |a d w| < 1}
lemma thetaOpenSet_def (D W : ℕ) :
    thetaOpenSet D W = {a | ∀ d : Fin D, ∑ w : Fin W, |a d w| < 1} := by rfl
@[simp] lemma mem_thetaOpenSet {D W : ℕ} {a : Fin D → Fin W → ℝ} :
    a ∈ thetaOpenSet D W ↔ ∀ d : Fin D, ∑ w : Fin W, |a d w| < 1 := by rfl

lemma thetaOpenSet_subset_thetaParamSet (D W : ℕ) :
    thetaOpenSet D W ⊆ thetaParamSet D W := fun _ ha d ↦ (ha d).le

theorem warpFunc_isTimeWarp_of_mem_thetaOpenSet {D W : ℕ} {a : Fin D → Fin W → ℝ}
    (ha : a ∈ thetaOpenSet D W) : IsTimeWarp (warpFunc a) := by
  induction D with
  | zero => rw [show warpFunc a = id from funext (warpFunc_zero_depth a)]; exact isTimeWarp_id
  | succ D ih =>
    rw [show warpFunc a = warpStep (a (Fin.last D)) ∘ warpFunc (fun d ↦ a d.castSucc) from
      funext (warpFunc_succ_last a)]
    exact (warpStep_isTimeWarp_of_sum_abs_lt_one (ha (Fin.last D))).comp
      (ih fun d ↦ ha d.castSucc)

theorem warpFunc_monotoneOn_of_mem_thetaParamSet {D W : ℕ} {a : Fin D → Fin W → ℝ}
    (ha : a ∈ thetaParamSet D W) : MonotoneOn (warpFunc a) (Set.Icc 0 1) := by
  induction D with
  | zero => intro x _ y _ hxy; simpa [warpFunc_zero_depth] using hxy
  | succ D ih =>
    rw [show warpFunc a = warpStep (a (Fin.last D)) ∘ warpFunc (fun d ↦ a d.castSucc) from
      funext (warpFunc_succ_last a)]
    have hm := ih fun d ↦ ha d.castSucc
    exact (warpStep_monotoneOn_of_sum_abs_le_one (ha (Fin.last D))).comp hm fun t ht ↦
      ⟨by simpa using hm (by simp) ht ht.1, by simpa using hm ht (by simp) ht.2⟩

theorem warpFunc_mapsTo_Icc_of_mem_thetaParamSet {D W : ℕ} {a : Fin D → Fin W → ℝ}
    (ha : a ∈ thetaParamSet D W) : Set.MapsTo (warpFunc a) (Set.Icc 0 1) (Set.Icc 0 1) :=
  fun t ht ↦ have hm := warpFunc_monotoneOn_of_mem_thetaParamSet ha
  ⟨by simpa using hm (by simp) ht ht.1, by simpa using hm ht (by simp) ht.2⟩

/-- Sharpness at the boundary of `thetaParamSet`: taking $D = W = 1$ and $a^0_0 = -1$ gives
$a \in \Theta$, yet $\psi_a'(0) = 0$ and $\psi_a \notin \mathcal{D}_\psi$. -/
theorem thetaParamSet_boundary_deriv_zero :
    let a : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
    a ∈ thetaParamSet 1 1 ∧ deriv (warpFunc a) 0 = 0 ∧ ¬ IsTimeWarp (warpFunc a) := by
  intro a
  have heq : warpFunc a = warpStep (a 0) := by
    ext t; rw [warpFunc_succ_last]; simp [Fin.last, warpFunc_zero_depth]
  have hd0 : deriv (warpFunc a) 0 = 0 := by
    rw [heq, (hasDerivAt_warpStep (a 0) 0).deriv]; simp [a]
  refine ⟨fun d ↦ by simp [a], hd0, fun htw ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdw := ((warpFunc_contDiff a (n := 1)).differentiable one_ne_zero 0
    ).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0)
  linarith [htw.derivWithin_pos h0]

end FourierWarp

/-! ### Gaussian-Weighted Linear Interpolation Operator -/

section InterpOperator

/-- Normalized grid sampling time $t_l = (l + 1) / L$ for 0-based index `l : Fin L`. -/
noncomputable def gridTime (L : ℕ) (l : Fin L) : ℝ := ((l.1 : ℝ) + 1) / (L : ℝ)
lemma gridTime_def (L : ℕ) (l : Fin L) : gridTime L l = ((l.1 : ℝ) + 1) / (L : ℝ) := by rfl

lemma gridTime_mem_Icc {L : ℕ} (hL : 0 < L) (l : Fin L) : gridTime L l ∈ Set.Icc (0 : ℝ) 1 :=
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  ⟨div_nonneg (by positivity) hLpos.le, (div_le_one hLpos).mpr (by exact_mod_cast l.isLt)⟩

/-- Interpolation offset $c_l(t) = t - t_l$. -/
noncomputable def interpOffset (L : ℕ) (l : Fin L) (t : ℝ) : ℝ := t - gridTime L l
lemma interpOffset_def (L : ℕ) (l : Fin L) (t : ℝ) :
    interpOffset L l t = t - gridTime L l := by rfl
lemma continuous_interpOffset (L : ℕ) (l : Fin L) : Continuous (interpOffset L l) := by
  exact continuous_id.sub continuous_const

/-- Gaussian softmax interpolation weight
$w_l(\sigma, t) = \exp(-c_l(t)^2 / (2\sigma^2)) / \sum_{l'} \exp(-c_{l'}(t)^2 / (2\sigma^2))$. -/
noncomputable def interpWeight (L : ℕ) (σ t : ℝ) (l : Fin L) : ℝ :=
  Real.exp (-interpOffset L l t ^ 2 / (2 * σ ^ 2)) /
    ∑ l' : Fin L, Real.exp (-interpOffset L l' t ^ 2 / (2 * σ ^ 2))

lemma interpWeight_def (L : ℕ) (σ t : ℝ) (l : Fin L) :
    interpWeight L σ t l = Real.exp (-interpOffset L l t ^ 2 / (2 * σ ^ 2)) /
      ∑ l' : Fin L, Real.exp (-interpOffset L l' t ^ 2 / (2 * σ ^ 2)) := by rfl

private lemma interpWeight_denom_pos {L : ℕ} (hL : 0 < L) (σ t : ℝ) :
    0 < ∑ l' : Fin L, Real.exp (-interpOffset L l' t ^ 2 / (2 * σ ^ 2)) := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma interpWeight_nonneg (L : ℕ) (σ t : ℝ) (l : Fin L) : 0 ≤ interpWeight L σ t l := by
  rw [interpWeight_def]
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

lemma interpWeight_le_one (L : ℕ) (σ t : ℝ) (l : Fin L) : interpWeight L σ t l ≤ 1 := by
  rw [interpWeight_def]
  exact div_le_one_of_le₀ (Finset.single_le_sum
    (fun m _ ↦ (Real.exp_pos (-interpOffset L m t ^ 2 / (2 * σ ^ 2))).le) (Finset.mem_univ l))
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

lemma sum_interpWeight {L : ℕ} (hL : 0 < L) (σ t : ℝ) :
    ∑ l : Fin L, interpWeight L σ t l = 1 := by
  simp_rw [interpWeight_def, ← Finset.sum_div]; exact div_self (interpWeight_denom_pos hL σ t).ne'

lemma continuousOn_interpWeight {L : ℕ} (hL : 0 < L) (l : Fin L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ interpWeight L p.1 p.2 l) ({σ : ℝ | σ ≠ 0} ×ˢ Set.univ) := by
  have hterm : ∀ m : Fin L, ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.exp (-interpOffset L m p.2 ^ 2 / (2 * p.1 ^ 2)))
      ({σ : ℝ | σ ≠ 0} ×ˢ Set.univ) := fun m ↦
    ContinuousOn.rexp (ContinuousOn.div
      (((continuous_interpOffset L m).comp continuous_snd).continuousOn.pow 2 |>.neg)
      (continuousOn_const.mul (continuousOn_fst.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.1))
  exact (hterm l).div (continuousOn_finsetSum Finset.univ fun m _ ↦ hterm m)
    fun p _ ↦ (interpWeight_denom_pos hL p.1 p.2).ne'

lemma continuous_interpWeight {L : ℕ} (hL : 0 < L) (σ : ℝ) (l : Fin L) :
    Continuous (fun t : ℝ ↦ interpWeight L σ t l) := by
  have hterm : ∀ m : Fin L,
      Continuous (fun t : ℝ ↦ Real.exp (-interpOffset L m t ^ 2 / (2 * σ ^ 2))) := fun m ↦
    Real.continuous_exp.comp (((continuous_interpOffset L m).pow 2).neg.div_const (2 * σ ^ 2))
  exact (hterm l).div (continuous_finsetSum Finset.univ fun m _ ↦ hterm m)
    fun t ↦ (interpWeight_denom_pos hL σ t).ne'

/-- Matrix representation of $\mathcal{T}_{g,\sigma}$ (Eq. `eq:transformation_warping`). -/
noncomputable def warpMatrix (L : ℕ) (g : ℝ → ℝ) (σ κ : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    interpWeight L σ (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
      if 0 < j.1 then
        let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        interpWeight L σ (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
      else 0

lemma warpMatrix_def (L : ℕ) (g : ℝ → ℝ) (σ κ : ℝ) :
    warpMatrix L g σ κ = Matrix.of fun i j ↦
      interpWeight L σ (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
        if 0 < j.1 then
          let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
          interpWeight L σ (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
        else 0 := by rfl

@[simp] lemma warpMatrix_apply (L : ℕ) (g : ℝ → ℝ) (σ κ : ℝ) (i j : Fin L) :
    warpMatrix L g σ κ i j =
      interpWeight L σ (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
        if 0 < j.1 then
          let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
          interpWeight L σ (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
        else 0 := by rfl

private lemma sum_shift_right_mul {L : ℕ} (c x : Fin L → ℝ) :
    (∑ j : Fin L, (if 0 < j.1 then
        c ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ else 0) * x j) =
      ∑ l : Fin L, c l * (if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0) := by
  cases L with
  | zero => simp
  | succ M =>
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_last, lt_irrefl, ↓reduceIte, ↓reduceDIte,
      zero_mul, zero_add, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.succ_pos l.1, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel, Fin.val_castSucc]
    split_ifs with hlt'
    · rfl
    · exact False.elim (hlt' (Nat.succ_lt_succ l.2))

theorem warpMatrix_mulVec_eq {L : ℕ} (g : ℝ → ℝ) (σ κ : ℝ) (x : Fin L → ℝ) (i : Fin L) :
    (warpMatrix L g σ κ *ᵥ x) i =
      ∑ l : Fin L, interpWeight L σ (g (gridTime L i)) l *
        (x l + κ * interpOffset L l (g (gridTime L i)) *
          ((if h : l.1 + 1 < L then x ⟨l.1 + 1, h⟩ else 0) - x l)) := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [warpMatrix_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_shift_right_mul (fun l ↦
    interpWeight L σ (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))) x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; ring

lemma continuous_warpMatrix {L D W : ℕ} (hL : 0 < L) (σ κ : ℝ) :
    Continuous (fun a : Fin D → Fin W → ℝ ↦ warpMatrix L (warpFunc a) σ κ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [warpMatrix_apply]
  have hgi : Continuous (fun a : Fin D → Fin W → ℝ ↦ warpFunc a (gridTime L i)) :=
    continuous_warpFunc_eval.comp (continuous_id.prodMk continuous_const)
  have hw := fun m ↦ (continuous_interpWeight hL σ m).comp hgi
  have hc := fun m ↦ (continuous_interpOffset L m).comp hgi
  refine ((hw j).mul (continuous_const.sub (continuous_const.mul (hc j)))).add ?_
  split_ifs
  · exact (hw _).mul (continuous_const.mul (hc _))
  · exact continuous_const

theorem abs_warpMatrix_apply_le_of_mem_Icc {L : ℕ} (hL : 0 < L) {g : ℝ → ℝ}
    (σ κ : ℝ) {i j : Fin L} (hg : g (gridTime L i) ∈ Set.Icc (0 : ℝ) 1) :
    |warpMatrix L g σ κ i j| ≤ 1 + 2 * |κ| := by
  have hoff : ∀ m : Fin L, |interpOffset L m (g (gridTime L i))| ≤ 1 := fun m ↦ by
    have hm := gridTime_mem_Icc hL m; rw [interpOffset_def]
    exact abs_le.mpr ⟨by linarith [hg.1, hm.2], by linarith [hg.2, hm.1]⟩
  have hw_le : ∀ m : Fin L, |interpWeight L σ (g (gridTime L i)) m| ≤ 1 := fun m ↦ by
    rw [abs_of_nonneg (interpWeight_nonneg L σ _ m)]; exact interpWeight_le_one L σ _ m
  have hterm : ∀ m : Fin L, |interpWeight L σ (g (gridTime L i)) m *
      (κ * interpOffset L m (g (gridTime L i)))| ≤ |κ| := fun m ↦ by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (hw_le m) (mul_le_mul_of_nonneg_left (hoff m) (abs_nonneg _))
      (by positivity) zero_le_one).trans_eq (by ring)
  have h1 : |interpWeight L σ (g (gridTime L i)) j *
      (1 - κ * interpOffset L j (g (gridTime L i)))| ≤ 1 + |κ| := by
    rw [abs_mul]
    have hab : |1 - κ * interpOffset L j (g (gridTime L i))| ≤ 1 + |κ| :=
      (abs_sub _ _).trans (by rw [abs_one, abs_mul]; nlinarith [hoff j, abs_nonneg κ])
    exact (mul_le_mul_of_nonneg_left hab (abs_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) (hw_le j))
  rw [warpMatrix_apply]; refine (abs_add_le _ _).trans ?_
  split_ifs
  · exact (add_le_add h1 (hterm _)).trans_eq (by ring)
  · simp only [abs_zero, add_zero]; linarith [h1, abs_nonneg κ]

/-- Channel-wise lifted temporal warping operator $\mathcal{T}_{\psi_a, \sigma}$ acting on
multivariate atoms in `EuclideanSpace ℝ (Fin L × Fin P)`. -/
noncomputable def warpTransform (P : ℕ) {L D W : ℕ} (σ κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin D → Fin W → ℝ) :
    EuclideanSpace ℝ (Fin L × Fin P) :=
  (warpMatrix L (warpFunc a) σ κ ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)).toEuclideanLin φ

lemma warpTransform_def (P : ℕ) {L D W : ℕ} (σ κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin D → Fin W → ℝ) : warpTransform P σ κ φ a =
      (warpMatrix L (warpFunc a) σ κ ⊗ₖ (1 : Matrix (Fin P) (Fin P) ℝ)).toEuclideanLin φ := by
  rfl

lemma warpTransform_add (P : ℕ) {L D W : ℕ} (σ κ : ℝ)
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin D → Fin W → ℝ) :
    warpTransform P σ κ (φ₁ + φ₂) a =
      warpTransform P σ κ φ₁ a + warpTransform P σ κ φ₂ a := by simp [warpTransform_def, map_add]

lemma warpTransform_smul (P : ℕ) {L D W : ℕ} (σ κ c : ℝ)
    (φ : EuclideanSpace ℝ (Fin L × Fin P)) (a : Fin D → Fin W → ℝ) :
    warpTransform P σ κ (c • φ) a = c • warpTransform P σ κ φ a := by
  simp [warpTransform_def, map_smul]

end InterpOperator

/-! ### Pointwise $\sigma \to 0^+$ Limit and Counterexample Near Zero -/

section InterpLimit

/-- Pointwise $\sigma \to 0^+$ limit of `interpWeight L σ t l`: uniform weights over all
grid indices minimizing $|t - t_m|$. -/
noncomputable def limitInterpWeight (L : ℕ) (t : ℝ) (l : Fin L) : ℝ :=
  @ite ℝ (∀ m : Fin L, |interpOffset L l t| ≤ |interpOffset L m t|) (Classical.propDecidable _)
    ((@Finset.card (Fin L) (@Finset.filter (Fin L)
      (fun m : Fin L ↦ ∀ k : Fin L, |interpOffset L m t| ≤ |interpOffset L k t|)
      (fun _ ↦ Classical.propDecidable _) Finset.univ) : ℝ)⁻¹) 0

lemma limitInterpWeight_def (L : ℕ) (t : ℝ) (l : Fin L) : limitInterpWeight L t l =
    @ite ℝ (∀ m : Fin L, |interpOffset L l t| ≤ |interpOffset L m t|) (Classical.propDecidable _)
      ((@Finset.card (Fin L) (@Finset.filter (Fin L)
        (fun m : Fin L ↦ ∀ k : Fin L, |interpOffset L m t| ≤ |interpOffset L k t|)
        (fun _ ↦ Classical.propDecidable _) Finset.univ) : ℝ)⁻¹) 0 := by rfl

private lemma limitInterpWeight_eq_of_set {L : ℕ} (t : ℝ) (l : Fin L) (S : Finset (Fin L))
    [Decidable (l ∈ S)]
    (hS : ∀ m : Fin L, m ∈ S ↔ ∀ k : Fin L, |interpOffset L m t| ≤ |interpOffset L k t|) :
    limitInterpWeight L t l = if l ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [limitInterpWeight_def]
  split_ifs
  · congr 3; ext m; simp [hS m]
  · exact False.elim (by rename_i h1 h2; exact h2 ((hS l).mpr h1))
  · exact False.elim (by rename_i h1 h2; exact h1 ((hS l).mp h2))
  · rfl

/-- Pointwise $\sigma \to 0^+$ limit of `warpMatrix L g σ κ`. -/
noncomputable def limitWarpMatrix (L : ℕ) (g : ℝ → ℝ) (κ : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    limitInterpWeight L (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
      if 0 < j.1 then
        let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        limitInterpWeight L (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
      else 0

lemma limitWarpMatrix_def (L : ℕ) (g : ℝ → ℝ) (κ : ℝ) : limitWarpMatrix L g κ = Matrix.of fun i j ↦
    limitInterpWeight L (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
      if 0 < j.1 then
        let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        limitInterpWeight L (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
      else 0 := by rfl

@[simp] lemma limitWarpMatrix_apply (L : ℕ) (g : ℝ → ℝ) (κ : ℝ) (i j : Fin L) :
    limitWarpMatrix L g κ i j =
      limitInterpWeight L (g (gridTime L i)) j * (1 - κ * interpOffset L j (g (gridTime L i))) +
        if 0 < j.1 then
          let l : Fin L := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
          limitInterpWeight L (g (gridTime L i)) l * (κ * interpOffset L l (g (gridTime L i)))
        else 0 := by rfl

theorem tendsto_interpWeight_everywhere {L : ℕ} (hL : 0 < L) (t : ℝ) (l : Fin L) :
    Tendsto (fun σ ↦ interpWeight L σ t l) (𝓝[≠] 0) (𝓝 (limitInterpWeight L t l)) := by
  classical
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let d : Fin L → ℝ := fun m ↦ interpOffset L m t ^ 2
  let S : Finset (Fin L) := Finset.univ.filter fun m : Fin L ↦
    ∀ k : Fin L, |interpOffset L m t| ≤ |interpOffset L k t|
  let dMin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hdMin_le : ∀ m : Fin L, dMin ≤ d m := fun m ↦ Finset.inf'_le d (Finset.mem_univ m)
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hmem_S : ∀ m : Fin L, m ∈ S ↔ d m = dMin := fun m ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hm ↦ le_antisymm ((sq_le_sq.mpr (hm m₀)).trans hm₀.symm.le) (hdMin_le m),
      fun hm k ↦ sq_le_sq.mp (by simpa [d, hm] using hdMin_le k)⟩
  have hS_ne : S.Nonempty := ⟨m₀, (hmem_S m₀).mpr hm₀.symm⟩
  let term : Fin L → ℝ → ℝ := fun m σ ↦ Real.exp (-(d m - dMin) / (2 * σ ^ 2))
  have heq : ∀ σ : ℝ, σ ≠ 0 → interpWeight L σ t l = term l σ / ∑ m : Fin L, term m σ :=
    fun σ hσ ↦ by
      have hc_ne : Real.exp (dMin / (2 * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
      rw [interpWeight_def, ← mul_div_mul_right _ _ hc_ne, Finset.sum_mul]
      congr 1
      · rw [← Real.exp_add]; congr 1; dsimp [d]; ring
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [← Real.exp_add]; congr 1; dsimp [d]; ring
  have hterm : ∀ m : Fin L,
      Tendsto (term m) (𝓝[≠] 0) (𝓝 (if m ∈ S then (1 : ℝ) else 0)) := fun m ↦ by
    by_cases hm : m ∈ S
    · simp [hm, term, (hmem_S m).mp hm]
    · simp only [hm, ↓reduceIte, term]
      have hpos : 0 < d m - dMin :=
        sub_pos.mpr (lt_of_le_of_ne (hdMin_le m) (Ne.symm ((hmem_S m).not.mp hm)))
      have hsq : Tendsto (fun σ : ℝ ↦ 2 * σ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_mul (2 : ℝ) :
            Tendsto (fun σ : ℝ ↦ 2 * σ ^ 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun σ hσ ↦ mul_pos two_pos (sq_pos_of_ne_zero hσ))
      have hbot : Tendsto (fun σ : ℝ ↦ -(d m - dMin) / (2 * σ ^ 2)) (𝓝[≠] 0) atBot := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
      exact Real.tendsto_exp_atBot.comp hbot
  have hsum : Tendsto (fun σ ↦ ∑ m : Fin L, term m σ) (𝓝[≠] 0) (𝓝 (S.card : ℝ)) := by
    simpa using tendsto_finsetSum Finset.univ fun m _ ↦ hterm m
  have hdiv := (hterm l).div hsum (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')
  refine (hdiv.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ (heq σ hσ).symm)).trans ?_
  rw [limitInterpWeight_eq_of_set t l S (fun m ↦ by simp [S])]; split_ifs <;> simp [div_eq_mul_inv]

theorem tendsto_interpWeight_nhdsGT {L : ℕ} (hL : 0 < L) (t : ℝ) (l : Fin L) :
    Tendsto (fun σ ↦ interpWeight L σ t l) (𝓝[>] 0) (𝓝 (limitInterpWeight L t l)) :=
  (tendsto_interpWeight_everywhere hL t l).mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.ne')

theorem tendsto_warpMatrix {L : ℕ} (hL : 0 < L) (g : ℝ → ℝ) (κ : ℝ) (i j : Fin L) :
    Tendsto (fun σ ↦ warpMatrix L g σ κ i j) (𝓝[≠] 0) (𝓝 (limitWarpMatrix L g κ i j)) := by
  simp only [warpMatrix_apply, limitWarpMatrix_apply]
  refine ((tendsto_interpWeight_everywhere hL (g (gridTime L i)) j).mul_const _).add ?_
  split_ifs
  · exact (tendsto_interpWeight_everywhere hL (g (gridTime L i)) _).mul_const _
  · exact tendsto_const_nhds

private lemma strict_offset_of_mem_Ioo {L : ℕ} {t : ℝ} {l : Fin L}
    (hlo : (l.1 : ℝ) + 1 - 1 / 2 < (L : ℝ) * t)
    (hhi : (L : ℝ) * t < (l.1 : ℝ) + 1 + 1 / 2) {m : Fin L} (hm : m ≠ l) :
    |interpOffset L l t| < |interpOffset L m t| := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Fin.pos l)
  have hsep : (1 : ℝ) ≤ |(m.1 : ℝ) + 1 - ((l.1 : ℝ) + 1)| := by
    have hne : m.1 ≠ l.1 := Fin.val_ne_iff.mpr hm
    rcases (by omega : m.1 + 1 ≤ l.1 ∨ l.1 + 1 ≤ m.1) with h | h
    · have h' : (m.1 : ℝ) + 1 ≤ l.1 := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have h' : (l.1 : ℝ) + 1 ≤ m.1 := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hlt_l : |(L : ℝ) * t - ((l.1 : ℝ) + 1)| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgt_m : 1 / 2 < |(L : ℝ) * t - ((m.1 : ℝ) + 1)| := by
    have htri := abs_sub_le ((m.1 : ℝ) + 1) ((L : ℝ) * t) ((l.1 : ℝ) + 1)
    rw [abs_sub_comm ((m.1 : ℝ) + 1) ((L : ℝ) * t)] at htri; linarith
  have hsc : ∀ k : Fin L, (L : ℝ) * |interpOffset L k t| = |(L : ℝ) * t - ((k.1 : ℝ) + 1)| :=
    fun k ↦ by
      rw [← abs_of_pos hLpos, ← abs_mul, abs_of_pos hLpos]
      congr 1; simp [interpOffset_def, gridTime_def, mul_sub, mul_div_cancel₀ _ hLpos.ne']
  exact (mul_lt_mul_iff_right₀ hLpos).mp (by rw [hsc l, hsc m]; exact hlt_l.trans hgt_m)

theorem limitInterpWeight_eq_one_of_mem_Ioo {L : ℕ} {t : ℝ} {l : Fin L}
    (hlo : (l.1 : ℝ) + 1 - 1 / 2 < (L : ℝ) * t)
    (hhi : (L : ℝ) * t < (l.1 : ℝ) + 1 + 1 / 2) : limitInterpWeight L t l = 1 := by
  have hl_min : ∀ m : Fin L, |interpOffset L l t| ≤ |interpOffset L m t| := fun m ↦
    (eq_or_ne m l).elim (fun h ↦ h ▸ le_rfl) fun hm ↦ (strict_offset_of_mem_Ioo hlo hhi hm).le
  have hS : ∀ m : Fin L, m ∈ ({l} : Finset (Fin L)) ↔
      ∀ k : Fin L, |interpOffset L m t| ≤ |interpOffset L k t| := fun m ↦ by
    simp only [Finset.mem_singleton]
    refine ⟨fun hm ↦ hm ▸ hl_min, fun hm ↦ by_contradiction fun hne ↦
      not_le.mpr (strict_offset_of_mem_Ioo hlo hhi hne) (hm l)⟩
  rw [limitInterpWeight_eq_of_set t l {l} hS]; simp

theorem limitInterpWeight_eq_zero_of_mem_Ioo_ne {L : ℕ} {t : ℝ} {l m : Fin L}
    (hlo : (l.1 : ℝ) + 1 - 1 / 2 < (L : ℝ) * t)
    (hhi : (L : ℝ) * t < (l.1 : ℝ) + 1 + 1 / 2) (hm : m ≠ l) :
    limitInterpWeight L t m = 0 := by
  rw [limitInterpWeight_def]
  split_ifs with h
  · exact absurd (h l) (not_le.mpr (strict_offset_of_mem_Ioo hlo hhi hm))
  · rfl

/-- Counterexample near $0$: for $L = 2, t = 1/8$, $2 \cdot (1/8) = 1/4 \notin (1 - 1/2, 1 + 1/2)$,
yet `interpWeight 2 σ (1 / 8) 0 → 1` as `σ → 0⁺`, refuting $w_l(\sigma, t) \to
\mathbf{1}_{(l - 1/2, l + 1/2)}(L t)$. -/
theorem not_tendsto_interpWeight_indicator_near_zero :
    (2 : ℝ) * (1 / 8) ∉ Set.Ioo ((1 : ℝ) - 1 / 2) (1 + 1 / 2) ∧
      Tendsto (fun σ ↦ interpWeight 2 σ (1 / 8) 0) (𝓝[>] 0) (𝓝 1) ∧
      ¬ Tendsto (fun σ ↦ interpWeight 2 σ (1 / 8) 0) (𝓝[>] 0)
        (𝓝 (Set.indicator (Set.Ioo ((1 : ℝ) - 1 / 2) (1 + 1 / 2)) (fun _ ↦ (1 : ℝ))
          ((2 : ℝ) * (1 / 8)))) := by
  have hnot : (2 : ℝ) * (1 / 8) ∉ Set.Ioo ((1 : ℝ) - 1 / 2) (1 + 1 / 2) := by norm_num
  have h01 : |interpOffset 2 0 (1 / 8)| < |interpOffset 2 1 (1 / 8)| := by
    simp only [interpOffset_def, gridTime_def]; norm_num
  have hS : ∀ m : Fin 2, m ∈ ({0} : Finset (Fin 2)) ↔
      ∀ k : Fin 2, |interpOffset 2 m (1 / 8)| ≤ |interpOffset 2 k (1 / 8)| := fun m ↦ by
    fin_cases m
    · exact ⟨fun _ k ↦ by fin_cases k <;> [exact le_rfl; exact h01.le],
        fun _ ↦ Finset.mem_singleton_self 0⟩
    · exact ⟨fun h ↦ absurd (Finset.mem_singleton.mp h) (by decide),
        fun h ↦ absurd (h 0) (not_le_of_gt h01)⟩
  have hlim : limitInterpWeight 2 (1 / 8) 0 = 1 := by
    rw [limitInterpWeight_eq_of_set (1 / 8) 0 {0} hS]; simp
  have htend : Tendsto (fun σ ↦ interpWeight 2 σ (1 / 8) 0) (𝓝[>] 0) (𝓝 1) := by
    simpa only [hlim] using tendsto_interpWeight_nhdsGT (L := 2) Nat.zero_lt_two (1 / 8) 0
  refine ⟨hnot, htend, fun hind ↦ ?_⟩
  rw [Set.indicator_of_notMem hnot] at hind
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact one_ne_zero (tendsto_nhds_unique htend hind)

end InterpLimit

end Papers.arxiv_2503_07687

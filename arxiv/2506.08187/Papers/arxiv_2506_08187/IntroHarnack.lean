module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga,
   "Geometric aspects of the Harnack Inequality for a nonlocal heat equation", arXiv:2506.08187,
   https://arxiv.org/abs/2506.08187. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeat.Defs
public import PaperLib.Analysis.FractionalEvolution.PoissonHeatEvolution
import PaperLib.Analysis.PDE.FractionalHeat.PrincipalValue
import PaperLib.Analysis.PDE.FractionalHeat.AbelPoisson
import PaperLib.Analysis.PDE.FractionalHeat.Widder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Introductory Carrier Bridges, Counterexamples, and Exponential Harnack Bound

Formalization and mathematical verification of the introductory carrier bridges, sign-convention
analysis, counterexamples to the literal constants in Theorems 1.1 and 1.2, and the repaired
exponential Harnack bound in Section 1 of Mateusz Dembny and Mikołaj Sierżęga, *Geometric aspects
of the Harnack Inequality for a nonlocal heat equation*, `arXiv:2506.08187v1`, proved under
standard Lean axioms.

This module connects the canonical one-dimensional fractional heat carriers
`FractionalEvolution.IsFracHeatHalfSolutionOn`,
`FractionalEvolution.IsFracHeatHalfStrongSolutionOn`, and
`FractionalEvolution.IsFracHeatHalfStrongSolutionGlobal` with the principal-value carriers
`TauCeti.PDE.IsClassicalFracHeatSolution1D`, `TauCeti.PDE.IsStrongFracHeatSolution1D`, and
`TauCeti.PDE.IsGlobalStrongFracHeatSolution1D`, and establishes:
1. Equivalence bridges showing that nonnegative solutions under either formulation are classical
   (and strong) solutions with Widder convolution representation on every sub-strip
   $\mathbb{R} \times [\tau, T)$.
2. Analysis of the sign discrepancy in the displayed principal-value formula of equation `(1.1)`
   (`main.tex`, line 124) via `paperMisprintedHalfLaplacian1D` and `counterexample_eq11_sign`.
3. Disproof of the literal `-1 / (2 t)` constant in Theorem 1.1 (`main.tex`, lines 137–143) on the
   shifted Cauchy–Poisson heat kernel (`theorem1_1_refutation`, `not_theorem1_1_strong`) and a
   non-degenerate witness inhabiting all standing hypotheses (`theorem1_1_standing_hyps_witness`).
   The sharp `-2 / t` nonlocal Li–Yau lower bound is proved in `IntroLiYau.lean`.
4. Disproof of the literal $\sqrt{t_1 / t_2}$ prefactor in Theorem 1.2 (`\label{ZW2}`, `main.tex`,
   lines 146–152) for every constant $C \in \mathbb{R}$ (`theorem1_2_refutation`,
   `not_theorem1_2_globalStrong`), together with the repaired Harnack lower bound with prefactor
   $t_1 / t_2$ and explicit constant $C = 1$ (`weberZacherHarnack_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08187

open MeasureTheory ProbabilityTheory FractionalEvolution PaperLib.PDE Set Filter
open scoped Real Topology

/-! ### Carrier bridges between `FractionalEvolution` and `TauCeti.PDE` -/

/-- Agreement between the subordinated Cauchy–Poisson heat kernel on $\mathbb{R}$ and the
one-dimensional algebraic Cauchy heat kernel for all $t \ge 0$. -/
theorem cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    cauchyPoissonHeatKernel t x = cauchyHeatKernel1D x t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [cauchyPoissonHeatKernel_of_nonpos le_rfl, cauchyHeatKernel1D_zero_right]
  · rw [cauchyPoissonHeatKernel_real_of_pos ht_pos, cauchyHeatKernel1D_eq_div ht_pos.ne']

/-- Every locally integrable nonnegative function on $\mathbb{R}$ whose symmetric second-difference
kernel is integrable at some point $x \in \mathbb{R}$ belongs to the Cauchy $(1 + y^2)^{-1}$ tail
space. -/
theorem memCauchyTail1D_of_integrable_secondDiff_nonneg {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hnn : ∀ y : ℝ, 0 ≤ f y) {x : ℝ}
    (hsd : Integrable (secondDiffKernel1D f x)) :
    MemCauchyTail1D f := by
  rw [← LocallyIntegrable.integrableOn_pvExterior1D_one_iff_memCauchyTail1D hf_loc x,
    pvExterior1D_eq_union zero_le_one x]
  have hsd_ioi : IntegrableOn (secondDiffKernel1D f x) (Ioi 1) volume :=
    ((integrable_secondDiffKernel1D_iff_integrableOn_Ioi f x).mp hsd).mono_set
      (Ioi_subset_Ioi zero_le_one)
  have hrpow : IntegrableOn (fun h : ℝ ↦ h ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hdom : IntegrableOn (fun h : ℝ ↦ secondDiffKernel1D f x h +
      (2 * |f x| + |f x|) * h ^ (-2 : ℝ)) (Ioi 1) volume :=
    hsd_ioi.add (hrpow.const_mul _)
  have hf_meas : AEStronglyMeasurable f volume := hf_loc.aestronglyMeasurable
  have hinv_meas : AEStronglyMeasurable (fun h : ℝ ↦ (h ^ 2)⁻¹) (volume.restrict (Ioi 1)) :=
    (ContinuousOn.inv₀ (by fun_prop) fun h (hh : 1 < h) ↦
      pow_ne_zero 2 (zero_lt_one.trans hh).ne').aestronglyMeasurable measurableSet_Ioi
  have hsub_mp : MeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    have hcomp : (fun y : ℝ ↦ x - y) = (fun z ↦ x + z) ∘ Neg.neg :=
      funext fun y ↦ sub_eq_add_neg x y
    rw [hcomp]
    exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hright_shift : IntegrableOn (fun h : ℝ ↦ (f x - f (x + h)) / h ^ 2) (Ioi 1) volume := by
    refine hdom.mono' ?_ ?_
    · refine (((aestronglyMeasurable_const (b := f x)).sub (hf_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume x).quasiMeasurePreserving)).restrict.mul
        hinv_meas).congr (Filter.Eventually.of_forall fun h ↦ ?_)
      simp [div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh : 1 < h)
      have hh0 : 0 < h := zero_lt_one.trans hh
      have hrp : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh0.le, Real.rpow_natCast]
      rw [Real.norm_eq_abs, secondDiffKernel1D_def, hrp]
      have hfx1 : 0 ≤ f (x + h) := hnn (x + h)
      have hfx2 : 0 ≤ f (x - h) := hnn (x - h)
      have habs : |f x - f (x + h)| ≤ |f x| + (f (x + h) + f (x - h)) := by
        calc |f x - f (x + h)| ≤ |f x| + |f (x + h)| := abs_sub _ _
          _ = |f x| + f (x + h) := by rw [abs_of_nonneg hfx1]
          _ ≤ |f x| + (f (x + h) + f (x - h)) := by linarith
      rw [abs_div, abs_of_pos (sq_pos_of_pos hh0)]
      calc |f x - f (x + h)| / h ^ 2
          ≤ (|f x| + (f (x + h) + f (x - h))) / h ^ 2 := by gcongr
        _ = (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 + (2 * f x + |f x|) * (h ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv]
          ring
        _ ≤ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 + (2 * |f x| + |f x|) * (h ^ 2)⁻¹ := by
          gcongr
          exact le_abs_self (f x)
  have hleft_shift : IntegrableOn (fun h : ℝ ↦ (f x - f (x - h)) / h ^ 2) (Ioi 1) volume := by
    refine hdom.mono' ?_ ?_
    · refine (((aestronglyMeasurable_const (b := f x)).sub
        (hf_meas.comp_quasiMeasurePreserving hsub_mp.quasiMeasurePreserving)).restrict.mul
        hinv_meas).congr (Filter.Eventually.of_forall fun h ↦ ?_)
      simp [div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh : 1 < h)
      have hh0 : 0 < h := zero_lt_one.trans hh
      have hrp : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hh0.le, Real.rpow_natCast]
      rw [Real.norm_eq_abs, secondDiffKernel1D_def, hrp]
      have hfx1 : 0 ≤ f (x + h) := hnn (x + h)
      have hfx2 : 0 ≤ f (x - h) := hnn (x - h)
      have habs : |f x - f (x - h)| ≤ |f x| + (f (x + h) + f (x - h)) := by
        calc |f x - f (x - h)| ≤ |f x| + |f (x - h)| := abs_sub _ _
          _ = |f x| + f (x - h) := by rw [abs_of_nonneg hfx2]
          _ ≤ |f x| + (f (x + h) + f (x - h)) := by linarith
      rw [abs_div, abs_of_pos (sq_pos_of_pos hh0)]
      calc |f x - f (x - h)| / h ^ 2
          ≤ (|f x| + (f (x + h) + f (x - h))) / h ^ 2 := by gcongr
        _ = (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 + (2 * f x + |f x|) * (h ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv]
          ring
        _ ≤ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 + (2 * |f x| + |f x|) * (h ^ 2)⁻¹ := by
          gcongr
          exact le_abs_self (f x)
  refine IntegrableOn.union ?_ ?_
  · have himg : (fun y : ℝ ↦ x - y) ⁻¹' Ioi 1 = Iio (x - 1) := by
      ext y; simp only [mem_preimage, mem_Ioi, mem_Iio, lt_sub_comm]
    have hcomp := (hsub_mp.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft x).measurableEmbedding
      (f := fun h : ℝ ↦ (f x - f (x - h)) / h ^ 2) (s := Ioi 1)).mpr hleft_shift
    rw [himg] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Iio
    simp only [Function.comp_apply, sub_sub_cancel, sq_abs]
  · have hmp : MeasurePreserving (fun y : ℝ ↦ y - x) volume volume :=
      measurePreserving_sub_right volume x
    have himg : (fun y : ℝ ↦ y - x) ⁻¹' Ioi 1 = Ioi (x + 1) := by
      ext y; simp only [mem_preimage, mem_Ioi, lt_sub_iff_add_lt, add_comm]
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight x).measurableEmbedding
      (f := fun h : ℝ ↦ (f x - f (x + h)) / h ^ 2) (s := Ioi 1)).mpr hright_shift
    rw [himg] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    have hsub : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    simp only [Function.comp_apply, add_sub_cancel, sq_abs, hsub]

/-- Every nonnegative solution of $\partial_t u + (-\Delta)^{1/2} u = 0$ on
$\mathbb{R} \times (0, T)$ in the symmetric second-difference formulation is a classical
principal-value fractional heat solution. -/
theorem isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T)
    (hnn : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 ≤ u x t) :
    IsClassicalFracHeatSolution1D u T := by
  rw [isFracHeatHalfSolutionOn_iff] at hu
  rcases hu with ⟨_, hcont, hdiff, hderiv_cont, hc2, _, hsd, hpde⟩
  rw [isClassicalFracHeatSolution1D_iff]
  refine ⟨hcont, hc2, ⟨hdiff, hderiv_cont⟩, fun x t ht ↦ ?_⟩
  let f : ℝ → ℝ := fun y ↦ u y t
  have hf_loc : LocallyIntegrable f volume := (hc2 t ht).continuous.locallyIntegrable
  have hf_tail : MemCauchyTail1D f :=
    memCauchyTail1D_of_integrable_secondDiff_nonneg hf_loc (fun y ↦ hnn y t ht) (hsd x t ht)
  have hf_sd_ioi : IntegrableOn (fun h ↦ (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (Ioi 0)
      volume := by
    have h1 := (integrable_secondDiffKernel1D_iff_integrableOn_Ioi f x).mp (hsd x t ht)
    exact h1.congr_fun (fun h _ ↦ secondDiffKernel1D_def f x h) measurableSet_Ioi
  have hpv := hasPVHalfLaplacian1DAt_of_integrableOn_secondDiff hf_loc hf_tail hf_sd_ioi
  have heq_int : (-Real.pi⁻¹ * ∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) =
      -deriv (fun s ↦ u x s) t := by
    have hcongr : (∫ h in Ioi 0, (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) =
        halfLaplacian1D f x := by
      rw [halfLaplacian1D_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ (secondDiffKernel1D_def f x h).symm
    rw [hcongr, halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D (hsd x t ht)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h0 := hpde x t ht
    have hfrac : fracLaplacian1D (1 / 2) f x = -deriv (fun s ↦ u x s) t := by linarith
    calc -Real.pi⁻¹ * (-Real.pi * fracLaplacian1D (1 / 2) f x)
        = fracLaplacian1D (1 / 2) f x := by field_simp [hpi]
      _ = -deriv (fun s ↦ u x s) t := hfrac
  rwa [heq_int] at hpv

/-- Every nonnegative strong solution on $\mathbb{R} \times [0, T)$ in the `FractionalEvolution`
formulation is a strong principal-value fractional heat solution on $\mathbb{R} \times [0, T)$. -/
theorem isFracHeatHalfStrongSolutionOn_to_isStrongFracHeatSolution1D {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfStrongSolutionOn u T)
    (hnn : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 ≤ u x t) :
    IsStrongFracHeatSolution1D u 0 T := by
  have hcl := isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hu.1 hnn
  rw [isStrongFracHeatSolution1D_iff]
  exact ⟨hu.2, ⟨hcl.differentiableAt_time, hcl.continuousOn_deriv_time⟩, hcl.hasPVHalfLaplacian1DAt⟩

/-- Every nonnegative global strong solution on $\mathbb{R} \times [0, \infty)$ in the
`FractionalEvolution` formulation is a global strong principal-value fractional heat solution. -/
theorem isFracHeatHalfStrongSolutionGlobal_to_isGlobalStrongFracHeatSolution1D {u : ℝ → ℝ → ℝ}
    (hu : IsFracHeatHalfStrongSolutionGlobal u)
    (hnn : ∀ x : ℝ, ∀ t : ℝ, 0 < t → 0 ≤ u x t) :
    IsGlobalStrongFracHeatSolution1D u 0 := by
  rw [isGlobalStrongFracHeatSolution1D_iff]
  intro T hT
  exact isFracHeatHalfStrongSolutionOn_to_isStrongFracHeatSolution1D (hu T hT)
    fun x t ht ↦ hnn x t ht.1

/-- Every nonnegative strong principal-value fractional heat solution on $\mathbb{R} \times [0, T)$
is automatically smooth in space-time on $\mathbb{R} \times (0, T)$, hence a classical solution. -/
theorem isStrongFracHeatSolution1D_zero_to_isClassicalFracHeatSolution1D {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsStrongFracHeatSolution1D u 0 T)
    (hnn : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 ≤ u x t) :
    IsClassicalFracHeatSolution1D u T := by
  by_cases hT : 0 < T
  · have hnn_ico : ∀ x : ℝ, ∀ t ∈ Ico 0 T, 0 ≤ u x t := by
      intro x t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · have hcont_t : ContinuousOn (fun s ↦ u x s) (Ico 0 T) := by
          have hpair : ContinuousOn (fun s : ℝ ↦ (x, s)) (Ico 0 T) := by fun_prop
          exact hu.continuousOn.comp hpair fun s hs ↦ ⟨trivial, hs⟩
        have htend : Tendsto (fun s ↦ u x s) (𝓝[>] 0) (𝓝 (u x 0)) := by
          have hwithin := hcont_t.continuousWithinAt ⟨le_rfl, hT⟩
          exact hwithin.mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self)
        exact ge_of_tendsto htend
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun s hs ↦ hnn x s hs)
      · exact hnn x t ⟨ht_pos, ht.2⟩
    have hsmooth : IsSmoothFracHeatSolution1D u T :=
      isSmoothFracHeatSolution1D_iff.mpr
        ⟨contDiffOn_of_isStrongFracHeatSolution1D_of_nonneg hu hnn_ico, hu.hasPVHalfLaplacian1DAt⟩
    exact hsmooth.isClassicalFracHeatSolution1D
  · have hIoo : Ioo (0 : ℝ) T = ∅ := Ioo_eq_empty hT
    simp [isClassicalFracHeatSolution1D_iff, hIoo]

/-- The time-shifted Cauchy heat kernel $u(x, t) = k(x, t + 1)$ is a positive global strong
fractional heat solution under both canonical formulations. -/
theorem shiftedCauchyKernel_globalStrong :
    let u : ℝ → ℝ → ℝ := fun x t ↦ cauchyHeatKernel1D x (t + 1)
    IsGlobalStrongFracHeatSolution1D u 0 ∧
      IsFracHeatHalfStrongSolutionGlobal u ∧
      ∀ x t : ℝ, 0 ≤ t → 0 < u x t := by
  intro u
  have hpos : ∀ x t : ℝ, 0 ≤ t → 0 < u x t := fun x t ht ↦
    cauchyHeatKernel1D_pos (by linarith) x
  have hglob_fe : IsFracHeatHalfStrongSolutionGlobal u := by
    rw [isFracHeatHalfStrongSolutionGlobal_iff]
    intro T hT
    have hshift := isFracHeatHalfStrongSolutionGlobal_cauchyPoissonHeatKernel_shift 0 zero_lt_one
      T hT
    simp only [sub_zero] at hshift
    rw [isFracHeatHalfStrongSolutionOn_iff] at hshift ⊢
    rcases hshift with ⟨hsol, hcont_ico⟩
    rw [isFracHeatHalfSolutionOn_iff] at hsol ⊢
    rcases hsol with ⟨_, hcont, hdiff, hderiv_cont, hc2, hxx_cont, hsd, hpde⟩
    let u₀ : ℝ → ℝ → ℝ := fun x t ↦ cauchyPoissonHeatKernel (t + 1) x
    have heq_gt : ∀ x s : ℝ, -1 < s → u x s = u₀ x s := by
      intro x s hs
      dsimp [u, u₀]
      rw [cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D (by linarith)]
    have heq_deriv : ∀ x t : ℝ, 0 < t → deriv (fun s ↦ u x s) t = deriv (fun s ↦ u₀ x s) t := by
      intro x t ht
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with s hs
      exact heq_gt x s hs
    refine ⟨⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hcont.congr fun p hp ↦ heq_gt p.1 p.2 (by linarith [hp.2.1])
    · intro x t ht
      refine (hdiff x t ht).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (by linarith [ht.1] : (-1 : ℝ) < t)] with s hs
      exact heq_gt x s hs
    · exact hderiv_cont.congr fun p hp ↦ heq_deriv p.1 p.2 hp.2.1
    · intro t ht
      have hslice : (fun y ↦ u y t) = fun y ↦ u₀ y t :=
        funext fun y ↦ heq_gt y t (by linarith [ht.1])
      rw [hslice]
      exact hc2 t ht
    · refine hxx_cont.congr fun p hp ↦ ?_
      have hslice : (fun y ↦ u y p.2) = fun y ↦ u₀ y p.2 :=
        funext fun y ↦ heq_gt y p.2 (by linarith [hp.2.1])
      rw [hslice]
    · intro x t ht
      have hslice : (fun y ↦ u y t) = fun y ↦ u₀ y t :=
        funext fun y ↦ heq_gt y t (by linarith [ht.1])
      rw [hslice]
      exact hsd x t ht
    · intro x t ht
      have hslice : (fun y ↦ u y t) = fun y ↦ u₀ y t :=
        funext fun y ↦ heq_gt y t (by linarith [ht.1])
      rw [heq_deriv x t ht.1, hslice]
      exact hpde x t ht
    · exact hcont_ico.congr fun p hp ↦ heq_gt p.1 p.2 (by linarith [hp.2.1])
  exact ⟨isFracHeatHalfStrongSolutionGlobal_to_isGlobalStrongFracHeatSolution1D hglob_fe
    fun x t ht ↦ (hpos x t ht.le).le, hglob_fe, hpos⟩

/-! ### Principal-value sign discrepancy in the displayed half-Laplacian formula -/

/-- Literal operator
$-\frac{1}{\pi}\mathrm{P.V.}\int_{\mathbb{R}} \frac{f(x) - f(y)}{|x - y|^2}\,dy$ containing an
extra minus sign relative to the positive half-Laplacian `TauCeti.PDE.pvHalfLaplacian1D`. -/
@[expose] def paperMisprintedHalfLaplacian1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -pvHalfLaplacian1D f x

/-- Unapplied unfolding equation for `paperMisprintedHalfLaplacian1D`. -/
theorem paperMisprintedHalfLaplacian1D_def :
    paperMisprintedHalfLaplacian1D = fun f x ↦ -pvHalfLaplacian1D f x := rfl

/-- Pointwise evaluation of `paperMisprintedHalfLaplacian1D`. -/
@[simp, grind =]
theorem paperMisprintedHalfLaplacian1D_apply (f : ℝ → ℝ) (x : ℝ) :
    paperMisprintedHalfLaplacian1D f x = -pvHalfLaplacian1D f x := rfl

/-- On the positive global strong solution $u(x, t) = k(x, t + 1)$, the canonical half-Laplacian
satisfies $\partial_t u + (-\Delta)^{1/2} u = 0$ everywhere for $t > 0$, whereas replacing
$(-\Delta)^{1/2}$ by `paperMisprintedHalfLaplacian1D` violates the evolution equation at
$(x, t) = (0, 1)$. -/
theorem counterexample_eq11_sign :
    let u : ℝ → ℝ → ℝ := fun x t ↦ cauchyHeatKernel1D x (t + 1)
    IsGlobalStrongFracHeatSolution1D u 0 ∧
      IsFracHeatHalfStrongSolutionGlobal u ∧
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) ∧
      (∀ x t : ℝ, 0 < t → deriv (fun s ↦ u x s) t + pvHalfLaplacian1D (fun y ↦ u y t) x = 0) ∧
      deriv (fun s ↦ u 0 s) 1 + paperMisprintedHalfLaplacian1D (fun y ↦ u y 1) 0 ≠ 0 := by
  intro u
  obtain ⟨hstrong, hfe, hpos⟩ := shiftedCauchyKernel_globalStrong
  refine ⟨hstrong, hfe, hpos, fun x t ht ↦ hstrong.fracHeat_eq x ht, ?_⟩
  have heq1 := hstrong.fracHeat_eq 0 zero_lt_one
  have hpv : pvHalfLaplacian1D (fun y ↦ u y 1) 0 = 1 / (4 * Real.pi) := by
    have h := pvHalfLaplacian1D_cauchyHeatKernel1D (by norm_num : (0 : ℝ) < 2) 0 0
    simp only [sub_zero] at h
    dsimp [u]
    norm_num at h ⊢
    rw [h]
    ring
  rw [paperMisprintedHalfLaplacian1D_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpv_pos : 0 < pvHalfLaplacian1D (fun y ↦ u y 1) 0 := by
    rw [hpv]
    positivity
  linarith

/-! ### Nonlocal Li–Yau inequality: refutation of `-1 / (2 t)` and witness -/

/-- Counterexample on the positive global strong solution $u(x, t) = k(x, t + 1)$ showing that
$-(-\Delta)^{1/2} \log u(0, 2) = -2 / 3 < -1 / (2 \cdot 2)$. -/
theorem theorem1_1_refutation :
    let u : ℝ → ℝ → ℝ := fun x t ↦ cauchyHeatKernel1D x (t + 1)
    IsGlobalStrongFracHeatSolution1D u 0 ∧
      IsFracHeatHalfStrongSolutionGlobal u ∧
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) ∧
      -pvHalfLaplacian1D (fun y ↦ Real.log (u y 2)) 0 < -1 / (2 * 2) := by
  intro u
  obtain ⟨hstrong, hfe, hpos⟩ := shiftedCauchyKernel_globalStrong
  refine ⟨hstrong, hfe, hpos, ?_⟩
  have hlog := pvHalfLaplacian1D_log_cauchyHeatKernel1D (by norm_num : (0 : ℝ) < 3) 0 0
  simp only [sub_zero] at hlog
  have hu2 : (fun y ↦ Real.log (u y 2)) = fun y ↦ Real.log (cauchyHeatKernel1D y 3) := by
    ext y; dsimp [u]; norm_num
  rw [hu2, hlog]
  norm_num

/-- Universal disproof of the literal $-1 / (2 t)$ logarithmic half-Laplacian bound for positive
strong solutions on $\mathbb{R} \times [0, T)$ under both canonical strong-solution predicates. -/
theorem not_theorem1_1_strong :
    (¬ ∀ (u : ℝ → ℝ → ℝ) (T : ℝ), 0 < T → IsStrongFracHeatSolution1D u 0 T →
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t) →
      ∀ x : ℝ, ∀ t ∈ Ioo 0 T, -1 / (2 * t) ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x) ∧
    (¬ ∀ (u : ℝ → ℝ → ℝ) (T : ℝ), IsFracHeatHalfStrongSolutionOn u T →
      (∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t) →
      ∀ x : ℝ, ∀ t ∈ Ioo 0 T, -1 / (2 * t) ≤ -pvHalfLaplacian1D (fun y ↦ Real.log (u y t)) x) := by
  obtain ⟨hstrong, hfe, hpos, hlt⟩ := theorem1_1_refutation
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have hle := hall _ 3 (by norm_num) (hstrong.isStrongFracHeatSolution1D (by norm_num))
      (fun x t ht ↦ hpos x t ht.1.le) 0 2 ⟨by norm_num, by norm_num⟩
    linarith
  · have hle := hall _ 3 (hfe 3 (by norm_num))
      (fun x t ht ↦ hpos x t ht.1.le) 0 2 ⟨by norm_num, by norm_num⟩
    linarith

/-- Non-degenerate standing-hypothesis witness: the shifted Cauchy heat kernel is a positive global
strong fractional heat solution that is genuinely nonconstant in both space and time. -/
theorem theorem1_1_standing_hyps_witness :
    ∃ u : ℝ → ℝ → ℝ,
      IsGlobalStrongFracHeatSolution1D u 0 ∧
      IsFracHeatHalfStrongSolutionGlobal u ∧
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) ∧
      u 0 1 ≠ u 1 1 ∧
      u 0 1 ≠ u 0 2 := by
  refine ⟨fun x t ↦ cauchyHeatKernel1D x (t + 1), ?_⟩
  obtain ⟨hstrong, hfe, hpos⟩ := shiftedCauchyKernel_globalStrong
  refine ⟨hstrong, hfe, hpos, ?_, ?_⟩
  · dsimp only
    rw [cauchyHeatKernel1D_eq_div (by norm_num), cauchyHeatKernel1D_eq_div (by norm_num)]
    intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at h
    linarith
  · dsimp only
    rw [cauchyHeatKernel1D_eq_div (by norm_num), cauchyHeatKernel1D_eq_div (by norm_num)]
    intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at h
    linarith

/-! ### Exponential Harnack inequality: refutation of $\sqrt{t_1 / t_2}$ and $t_1 / t_2$ repair -/

/-- Counterexample on the positive global strong solution $u(x, t) = k(x, t + 1)$ refuting the
$\sqrt{t_1 / t_2}$ prefactor for every constant $C \in \mathbb{R}$. -/
theorem theorem1_2_refutation :
    let u : ℝ → ℝ → ℝ := fun x t ↦ cauchyHeatKernel1D x (t + 1)
    IsGlobalStrongFracHeatSolution1D u 0 ∧
      IsFracHeatHalfStrongSolutionGlobal u ∧
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) ∧
      ∀ C : ℝ, ∃ t₂ : ℝ, 1 < t₂ ∧
        u 0 t₂ / u 0 1 <
          Real.sqrt (1 / t₂) * Real.exp (-C * (1 + |(0 : ℝ) - 0| ^ 2 / (t₂ - 1) ^ 2)) := by
  intro u
  obtain ⟨hstrong, hfe, hpos⟩ := shiftedCauchyKernel_globalStrong
  refine ⟨hstrong, hfe, hpos, fun C ↦ ?_⟩
  let t₂ : ℝ := 4 * Real.exp (2 * C) + 1
  have hexp_pos : 0 < Real.exp (2 * C) := Real.exp_pos _
  have ht₂_gt1 : 1 < t₂ := by dsimp [t₂]; linarith
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans ht₂_gt1
  refine ⟨t₂, ht₂_gt1, ?_⟩
  have hlhs : u 0 t₂ / u 0 1 = 2 / (t₂ + 1) := by
    dsimp [u]
    rw [cauchyHeatKernel1D_zero_left (by linarith), cauchyHeatKernel1D_zero_left (by norm_num)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, show t₂ + 1 ≠ 0 by linarith]
    ring
  have hrhs_simp : Real.sqrt (1 / t₂) * Real.exp (-C * (1 + |(0 : ℝ) - 0| ^ 2 / (t₂ - 1) ^ 2)) =
      Real.sqrt (1 / t₂) * Real.exp (-C) := by
    simp
  rw [hlhs, hrhs_simp]
  have hsq_lt : (2 / (t₂ + 1)) ^ 2 < (Real.sqrt (1 / t₂) * Real.exp (-C)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, show (2 : ℕ) * (-C) = -(2 * C) by
      push_cast; ring, Real.exp_neg]
    have h4 : (1 / t₂) * (Real.exp (2 * C))⁻¹ = 4 / (t₂ * (t₂ - 1)) := by
      have ht2_sub : t₂ - 1 = 4 * Real.exp (2 * C) := by dsimp [t₂]; ring
      rw [ht2_sub]
      field_simp [ht₂_pos.ne', hexp_pos.ne']
    rw [h4, div_pow]
    have hden1 : 0 < (t₂ + 1) ^ 2 := by positivity
    have hden2 : 0 < t₂ * (t₂ - 1) := mul_pos ht₂_pos (sub_pos.mpr ht₂_gt1)
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- Universal disproof of the $\sqrt{t_1 / t_2}$ Harnack inequality on global strong positive
solutions on $\mathbb{R} \times [0, \infty)$ under both canonical strong-solution predicates
(even allowing $C$ to depend on $u$, which immediately implies the uniform-$C$ negation). -/
theorem not_theorem1_2_globalStrong :
    (¬ ∀ u : ℝ → ℝ → ℝ, IsGlobalStrongFracHeatSolution1D u 0 →
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) →
      ∃ C : ℝ, 0 < C ∧ ∀ t₁ t₂ x₁ x₂ : ℝ, 0 < t₁ → t₁ < t₂ →
        Real.sqrt (t₁ / t₂) * Real.exp (-C * (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤
          u x₂ t₂ / u x₁ t₁) ∧
    (¬ ∀ u : ℝ → ℝ → ℝ, IsFracHeatHalfStrongSolutionGlobal u →
      (∀ x t : ℝ, 0 ≤ t → 0 < u x t) →
      ∃ C : ℝ, 0 < C ∧ ∀ t₁ t₂ x₁ x₂ : ℝ, 0 < t₁ → t₁ < t₂ →
        Real.sqrt (t₁ / t₂) * Real.exp (-C * (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤
          u x₂ t₂ / u x₁ t₁) := by
  obtain ⟨hstrong, hfe, hpos, href⟩ := theorem1_2_refutation
  refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨C, _, hC⟩ := hall _ hstrong hpos
    obtain ⟨t₂, ht₂, hlt⟩ := href C
    have hle := hC 1 t₂ 0 0 zero_lt_one ht₂
    linarith
  · obtain ⟨C, _, hC⟩ := hall _ hfe hpos
    obtain ⟨t₂, ht₂, hlt⟩ := href C
    have hle := hC 1 t₂ 0 0 zero_lt_one ht₂
    linarith

/-- Repaired exponential Harnack lower bound with sharp time prefactor $t_1 / t_2$ and explicit
constant $C = 1$ for every positive classical fractional heat solution on
$\mathbb{R} \times (0, T)$. -/
theorem weberZacherHarnack_repaired {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < T) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * Real.exp (-(1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ := by
  let E : ℝ := Real.exp (-(1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2))
  have htau_bound : ∀ τ ∈ Ioo 0 t₁, ((t₁ - τ) / (t₂ - τ)) * E ≤ u x₂ t₂ / u x₁ t₁ := by
    intro τ hτ
    let s₁ : ℝ := t₁ - τ
    let s₂ : ℝ := t₂ - τ
    have hs₁ : 0 < s₁ := sub_pos.mpr hτ.2
    have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
    have hv : IsStrongFracHeatSolution1D u τ T := hu.isStrongFracHeatSolution1D hτ.1
    have hv_nn : ∀ z : ℝ, ∀ r ∈ Ico τ T, 0 ≤ u z r := fun z r hr ↦
      (hpos z r ⟨lt_of_lt_of_le hτ.1 hr.1, hr.2⟩).le
    have hu1_eq : u x₁ t₁ = ∫ z, cauchyHeatKernel1D (x₁ - z) s₁ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x₁
        ⟨hτ.2, ht₁₂.trans ht₂⟩
    have hu2_eq : u x₂ t₂ = ∫ z, cauchyHeatKernel1D (x₂ - z) s₂ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x₂
        ⟨hτ.2.trans ht₁₂, ht₂⟩
    have hu1_int : Integrable (fun z ↦ cauchyHeatKernel1D (x₁ - z) s₁ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl hτ.2
        (ht₁₂.trans ht₂) x₁
    have hu2_int : Integrable (fun z ↦ cauchyHeatKernel1D (x₂ - z) s₂ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl
        (hτ.2.trans ht₁₂) ht₂ x₂
    have hker : ∀ z : ℝ,
        ((s₁ / s₂) * E) * cauchyHeatKernel1D (x₁ - z) s₁ ≤ cauchyHeatKernel1D (x₂ - z) s₂ := by
      intro z
      let a : ℝ := x₁ - z
      let d : ℝ := x₂ - x₁
      have hdiff_s : s₂ - s₁ = t₂ - t₁ := by dsimp [s₁, s₂]; ring
      have hs_sq_diff : 0 < s₂ ^ 2 - s₁ ^ 2 := by nlinarith
      have hquad : s₁ ^ 2 * (s₂ ^ 2 - s₁ ^ 2) * (a + d) ^ 2 ≤
          (s₂ ^ 2 - s₁ ^ 2) * s₂ ^ 2 * a ^ 2 + s₁ ^ 2 * s₂ ^ 2 * d ^ 2 := by
        have hsq : 0 ≤ ((s₂ ^ 2 - s₁ ^ 2) * a - s₁ ^ 2 * d) ^ 2 := sq_nonneg _
        linarith [show ((s₂ ^ 2 - s₁ ^ 2) * s₂ ^ 2 * a ^ 2 + s₁ ^ 2 * s₂ ^ 2 * d ^ 2) -
            s₁ ^ 2 * (s₂ ^ 2 - s₁ ^ 2) * (a + d) ^ 2 =
            ((s₂ ^ 2 - s₁ ^ 2) * a - s₁ ^ 2 * d) ^ 2 by ring]
      have hnum : s₁ ^ 2 * (s₂ ^ 2 + (x₂ - z) ^ 2) * (s₂ ^ 2 - s₁ ^ 2) ≤
          s₂ ^ 2 * (s₁ ^ 2 + (x₁ - z) ^ 2) * ((s₂ ^ 2 - s₁ ^ 2) + d ^ 2) := by
        have had : x₂ - z = a + d := by dsimp [a, d]; ring
        rw [had, show x₁ - z = a from rfl]
        have hextra : s₁ ^ 2 * s₂ ^ 2 * d ^ 2 ≤ s₂ ^ 2 * (s₁ ^ 2 + a ^ 2) * d ^ 2 := by
          have : s₂ ^ 2 * (s₁ ^ 2 + a ^ 2) * d ^ 2 - s₁ ^ 2 * s₂ ^ 2 * d ^ 2 =
              (s₂ * a * d) ^ 2 := by ring
          linarith [sq_nonneg (s₂ * a * d)]
        linarith [show s₁ ^ 2 * (s₂ ^ 2 + (a + d) ^ 2) * (s₂ ^ 2 - s₁ ^ 2) =
            s₁ ^ 2 * s₂ ^ 2 * (s₂ ^ 2 - s₁ ^ 2) + s₁ ^ 2 * (s₂ ^ 2 - s₁ ^ 2) * (a + d) ^ 2 by
              ring,
          show s₂ ^ 2 * (s₁ ^ 2 + a ^ 2) * ((s₂ ^ 2 - s₁ ^ 2) + d ^ 2) =
            s₁ ^ 2 * s₂ ^ 2 * (s₂ ^ 2 - s₁ ^ 2) + (s₂ ^ 2 - s₁ ^ 2) * s₂ ^ 2 * a ^ 2 +
              s₂ ^ 2 * (s₁ ^ 2 + a ^ 2) * d ^ 2 by ring]
      have hrat1 : s₁ ^ 2 * (s₂ ^ 2 + (x₂ - z) ^ 2) ≤
          s₂ ^ 2 * (s₁ ^ 2 + (x₁ - z) ^ 2) * (1 + d ^ 2 / (s₂ ^ 2 - s₁ ^ 2)) := by
        have h1d : 1 + d ^ 2 / (s₂ ^ 2 - s₁ ^ 2) =
            (s₂ ^ 2 - s₁ ^ 2 + d ^ 2) / (s₂ ^ 2 - s₁ ^ 2) := by
          field_simp [hs_sq_diff.ne']
        rw [h1d, ← mul_div_assoc, le_div_iff₀ hs_sq_diff]
        exact hnum
      have hsub_le : (s₂ - s₁) ^ 2 ≤ s₂ ^ 2 - s₁ ^ 2 := by nlinarith
      have hrat2 : 1 + d ^ 2 / (s₂ ^ 2 - s₁ ^ 2) ≤
          Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2) := by
        have hd_le : d ^ 2 / (s₂ ^ 2 - s₁ ^ 2) ≤ |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2 := by
          rw [sq_abs, ← hdiff_s]
          dsimp [d]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr hs₁₂)) hsub_le
        have hexp := Real.add_one_le_exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)
        linarith
      have hrat3 : s₁ ^ 2 * (s₂ ^ 2 + (x₂ - z) ^ 2) ≤
          s₂ ^ 2 * (s₁ ^ 2 + (x₁ - z) ^ 2) * Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2) :=
        hrat1.trans (mul_le_mul_of_nonneg_left hrat2 (by positivity))
      rw [cauchyHeatKernel1D_eq_div hs₁.ne', cauchyHeatKernel1D_eq_div hs₂.ne']
      dsimp [E]
      rw [Real.exp_neg]
      have hd1 : 0 < Real.pi * (s₁ ^ 2 + (x₁ - z) ^ 2) := mul_pos Real.pi_pos (by positivity)
      have hd2 : 0 < Real.pi * (s₂ ^ 2 + (x₂ - z) ^ 2) := mul_pos Real.pi_pos (by positivity)
      have hexp_pos : 0 < Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2) := Real.exp_pos _
      have hlhs_eq : (s₁ / s₂ * (Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2))⁻¹) *
            (s₁ / (Real.pi * (s₁ ^ 2 + (x₁ - z) ^ 2))) =
          (s₁ ^ 2) / (s₂ * Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2) *
            (Real.pi * (s₁ ^ 2 + (x₁ - z) ^ 2))) := by
        field_simp [hs₂.ne', hexp_pos.ne', hd1.ne']
      rw [hlhs_eq, div_le_div_iff₀ (by positivity) hd2]
      calc s₁ ^ 2 * (Real.pi * (s₂ ^ 2 + (x₂ - z) ^ 2))
          = Real.pi * (s₁ ^ 2 * (s₂ ^ 2 + (x₂ - z) ^ 2)) := by ring
        _ ≤ Real.pi * (s₂ ^ 2 * (s₁ ^ 2 + (x₁ - z) ^ 2) *
              Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) :=
            mul_le_mul_of_nonneg_left hrat3 Real.pi_pos.le
        _ = s₂ * (s₂ * Real.exp (1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2) *
              (Real.pi * (s₁ ^ 2 + (x₁ - z) ^ 2))) := by ring
    have hint_le : ((s₁ / s₂) * E) * u x₁ t₁ ≤ u x₂ t₂ := by
      rw [hu1_eq, hu2_eq, ← integral_const_mul]
      refine integral_mono (hu1_int.const_mul _) hu2_int fun z ↦ ?_
      have h := mul_le_mul_of_nonneg_right (hker z)
        (hv_nn z τ ⟨le_rfl, (hτ.2.trans ht₁₂).trans ht₂⟩)
      simpa [mul_assoc] using h
    exact (le_div_iff₀ (hpos x₁ t₁ ⟨ht₁, ht₁₂.trans ht₂⟩)).mpr hint_le
  have htend : Tendsto (fun τ : ℝ ↦ ((t₁ - τ) / (t₂ - τ)) * E) (𝓝[>] 0) (𝓝 ((t₁ / t₂) * E)) := by
    have ht₂_pos : 0 < t₂ := ht₁.trans ht₁₂
    have hc : ContinuousAt (fun τ : ℝ ↦ ((t₁ - τ) / (t₂ - τ)) * E) 0 := by
      refine (ContinuousAt.div (continuousAt_const.sub continuousAt_id)
        (continuousAt_const.sub continuousAt_id) ?_).mul continuousAt_const
      simp [ht₂_pos.ne']
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend
    (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₁) fun τ hτ ↦ htau_bound τ hτ)

/-- Repaired exponential Harnack lower bound on `FractionalEvolution.IsFracHeatHalfSolutionOn`. -/
theorem weberZacherHarnack_repaired_isFracHeatHalfSolutionOn {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < T) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * Real.exp (-(1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ :=
  weberZacherHarnack_repaired
    (isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hu fun z s hs ↦ (hpos z s hs).le)
    hpos ht₁ ht₁₂ ht₂ x₁ x₂

/-- Repaired exponential Harnack lower bound for positive global strong solutions on
$\mathbb{R} \times [0, \infty)$. -/
theorem weberZacherHarnack_repaired_globalStrong {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalStrongFracHeatSolution1D u 0)
    (hpos : ∀ x t : ℝ, 0 < t → 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * Real.exp (-(1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ := by
  have hT : 0 < t₂ + 1 := by linarith
  have hcl := isStrongFracHeatSolution1D_zero_to_isClassicalFracHeatSolution1D
    (hu.isStrongFracHeatSolution1D hT) fun x t ht ↦ (hpos x t ht.1).le
  exact weberZacherHarnack_repaired hcl (fun x t ht ↦ hpos x t ht.1) ht₁ ht₁₂ (by linarith) x₁ x₂

/-- Repaired exponential Harnack lower bound for positive global strong solutions on
`FractionalEvolution.IsFracHeatHalfStrongSolutionGlobal`. -/
theorem weberZacherHarnack_repaired_isFracHeatHalfStrongSolutionGlobal {u : ℝ → ℝ → ℝ}
    (hu : IsFracHeatHalfStrongSolutionGlobal u)
    (hpos : ∀ x t : ℝ, 0 < t → 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (x₁ x₂ : ℝ) :
    (t₁ / t₂) * Real.exp (-(1 + |x₂ - x₁| ^ 2 / (t₂ - t₁) ^ 2)) ≤ u x₂ t₂ / u x₁ t₁ :=
  weberZacherHarnack_repaired_globalStrong
    (isFracHeatHalfStrongSolutionGlobal_to_isGlobalStrongFracHeatSolution1D hu
      fun x t ht ↦ (hpos x t ht).le)
    hpos ht₁ ht₁₂ x₁ x₂

end Papers.arxiv_2506_08187

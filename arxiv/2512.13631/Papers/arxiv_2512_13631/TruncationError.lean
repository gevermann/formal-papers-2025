module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.SpectralDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.Approximation.Jackson.Basic
import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Summability.Kernels
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Spectral Differentiation Error Bounds and Lemma 5.1 Truncation Error

This module formalizes the 1D Fourier spectral differentiation error estimates and lifts them via
`nodalTruncationError_eq_diff_errors` to the 2D Torus Time-Spectral Method nodal truncation error
bounds (Lemma 5.1 of He, Li, and Ekici, `arXiv:2512.13631v1`) under standard Lean axioms:

* **Part A**: De la Vallée Poussin approximation and the sharp 1D $C^s$ ($s \ge 2$) differentiation
  error bound with a logarithmic factor (`spectralDiff_error_Cs_log_1d`).
* **Part B**: Fourier aliasing tail bound (`spectralDiff_error_le_tail_fourier`) and the 1D
  $C^{s+1}$ ($s \ge 2$) algebraic bound without a logarithmic factor
  (`spectralDiff_error_Cs_succ_1d`).
* **Part C**: Strip-analyticity (`IsStripAnalytic`), Cauchy contour-shift Fourier decay
  (`norm_fourierCoeff_le_exp_of_strip_analytic`), and 1D spectral differentiation rates
  (`spectralDiff_error_analytic_1d`, `spectralDiff_error_analytic_sub_half_1d`).
* **Part D**: 2D Lemma 5.1 nodal truncation error bounds (`lemma_5_1_algebraic_Cs_log`,
  `lemma_5_1_algebraic_Cs_succ`, `lemma_5_1_spectral_half_rho`,
  `lemma_5_1_spectral_sub_half_rho`, `lemma_5_1_spectral_wider_strip`).
-/

namespace Papers.arxiv_2512_13631

open Filter Topology

noncomputable section

public section

/-! ### Part A: De la Vallée Poussin mean and 1D $C^s$ ($s \ge 2$) bound -/

private lemma fourier_two_pi_coe (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast; field_simp [hpi]

private def vpMean {T : ℝ} [Fact (0 < T)] (m : ℕ) (f : C(AddCircle T, ℂ)) :
    C(AddCircle T, ℂ) :=
  (2 : ℂ) • AddCircle.circleCesaroMeanContinuousMap (2 * m) f -
    AddCircle.circleCesaroMeanContinuousMap m f

private lemma norm_vpMean_le {T : ℝ} [Fact (0 < T)] (m : ℕ) (f : C(AddCircle T, ℂ)) :
    ‖vpMean m f‖ ≤ 3 * ‖f‖ := by
  have h1 := AddCircle.norm_circleCesaroMeanContinuousMap_le (2 * m) f
  have h2 := AddCircle.norm_circleCesaroMeanContinuousMap_le m f
  calc ‖vpMean m f‖
      ≤ ‖(2 : ℂ) • AddCircle.circleCesaroMeanContinuousMap (2 * m) f‖ +
          ‖AddCircle.circleCesaroMeanContinuousMap m f‖ := norm_sub_le _ _
    _ = 2 * ‖AddCircle.circleCesaroMeanContinuousMap (2 * m) f‖ +
          ‖AddCircle.circleCesaroMeanContinuousMap m f‖ := by
        rw [norm_smul, Complex.norm_ofNat]
    _ ≤ 3 * ‖f‖ := by linarith

private lemma circleCesaroMeanContinuousMap_eq_sum {T : ℝ} [Fact (0 < T)] (N : ℕ)
    (f : C(AddCircle T, ℂ)) :
    AddCircle.circleCesaroMeanContinuousMap N f =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        (((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fourierCoeff (f : AddCircle T → ℂ) k) •
          fourier (T := T) k := by
  ext x
  rw [AddCircle.coe_circleCesaroMeanContinuousMap, AddCircle.circleCesaroMean_eq_sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma circleCesaroMeanContinuousMap_mem_trigPolySubspace {T : ℝ} [Fact (0 < T)]
    {N : ℕ} (hN : 1 ≤ N) (f : C(AddCircle T, ℂ)) :
    AddCircle.circleCesaroMeanContinuousMap N f ∈ AddCircle.trigPolySubspace T (N - 1) := by
  rw [circleCesaroMeanContinuousMap_eq_sum]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_Ioo] at hk
  exact AddCircle.fourier_mem_trigPolySubspace (by rw [abs_le]; omega)

private lemma vpMean_mem_trigPolySubspace {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (f : C(AddCircle T, ℂ)) :
    vpMean m f ∈ AddCircle.trigPolySubspace T (2 * m - 1) :=
  Submodule.sub_mem _
    (Submodule.smul_mem _ _ (circleCesaroMeanContinuousMap_mem_trigPolySubspace (by omega) f))
    (AddCircle.trigPolySubspace_mono (by omega : m - 1 ≤ 2 * m - 1)
      (circleCesaroMeanContinuousMap_mem_trigPolySubspace hm f))

private lemma fourierCoeff_continuous_add {T : ℝ} [Fact (0 < T)] (f g : C(AddCircle T, ℂ))
    (k : ℤ) :
    fourierCoeff ((f + g : C(AddCircle T, ℂ)) : AddCircle T → ℂ) k =
      fourierCoeff (f : AddCircle T → ℂ) k + fourierCoeff (g : AddCircle T → ℂ) k := by
  simp only [fourierCoeff_eq_intervalIntegral _ k 0]
  have hint : ∀ u : C(AddCircle T, ℂ), IntervalIntegrable
      (fun x : ℝ ↦ fourier (-k) (x : AddCircle T) • u x) MeasureTheory.volume 0 (0 + T) :=
    fun u ↦ (((fourier (-k)).continuous.comp (AddCircle.continuous_mk' T)).smul
      (u.continuous.comp (AddCircle.continuous_mk' T))).intervalIntegrable _ _
  have hfun : (fun x : ℝ ↦ fourier (-k) (x : AddCircle T) • (f + g) x) =
      fun x : ℝ ↦ fourier (-k) (x : AddCircle T) • f x +
        fourier (-k) (x : AddCircle T) • g x := by
    ext x; simp only [ContinuousMap.add_apply, smul_add]
  rw [hfun, intervalIntegral.integral_add (hint f) (hint g), smul_add]

private lemma fourierCoeff_continuous_smul {T : ℝ} [Fact (0 < T)] (c : ℂ)
    (f : C(AddCircle T, ℂ)) (k : ℤ) :
    fourierCoeff ((c • f : C(AddCircle T, ℂ)) : AddCircle T → ℂ) k =
      c * fourierCoeff (f : AddCircle T → ℂ) k := by
  simp only [fourierCoeff_eq_intervalIntegral _ k 0]
  have hfun : (fun x : ℝ ↦ fourier (-k) (x : AddCircle T) • (c • f) x) =
      fun x : ℝ ↦ c • (fourier (-k) (x : AddCircle T) • f x) := by
    ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
  rw [hfun, intervalIntegral.integral_smul, smul_comm, smul_eq_mul]

private lemma vpMean_add {T : ℝ} [Fact (0 < T)] (m : ℕ) (f g : C(AddCircle T, ℂ)) :
    vpMean m (f + g) = vpMean m f + vpMean m g := by
  have hces : ∀ N : ℕ, AddCircle.circleCesaroMeanContinuousMap N (f + g) =
      AddCircle.circleCesaroMeanContinuousMap N f +
        AddCircle.circleCesaroMeanContinuousMap N g := fun N ↦ by
    simp only [circleCesaroMeanContinuousMap_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fourierCoeff_continuous_add, mul_add, add_smul]
  simp only [vpMean, hces, smul_add]; abel

private lemma vpMean_smul {T : ℝ} [Fact (0 < T)] (m : ℕ) (c : ℂ) (f : C(AddCircle T, ℂ)) :
    vpMean m (c • f) = c • vpMean m f := by
  have hces : ∀ N : ℕ, AddCircle.circleCesaroMeanContinuousMap N (c • f) =
      c • AddCircle.circleCesaroMeanContinuousMap N f := fun N ↦ by
    simp only [circleCesaroMeanContinuousMap_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCoeff_continuous_smul, smul_smul]; congr 1; ring
  simp only [vpMean, hces, smul_sub, smul_comm c (2 : ℂ)]

private lemma circleCesaroMeanContinuousMap_fourier {T : ℝ} [Fact (0 < T)] (N : ℕ) (k : ℤ) :
    AddCircle.circleCesaroMeanContinuousMap N (fourier (T := T) k) =
      if |k| < (N : ℤ) then
        ((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) • fourier (T := T) k
      else 0 := by
  rw [circleCesaroMeanContinuousMap_eq_sum]
  have hfc : ∀ j : ℤ, fourierCoeff (fourier (T := T) k : AddCircle T → ℂ) j =
      if j = k then 1 else 0 := fun j ↦ by
    simpa [Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := T) k) j
  simp_rw [hfc]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact absurd (Finset.mem_Ioo.mpr (abs_lt.mp hk)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by intro rfl; exact hk (abs_lt.mpr (Finset.mem_Ioo.mp hj))
    simp [hjk]

private lemma vpMean_fourier {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : |k| ≤ (m : ℤ)) :
    vpMean m (fourier (T := T) k) = fourier (T := T) k := by
  simp only [vpMean, circleCesaroMeanContinuousMap_fourier]
  have hk2m : |k| < ((2 * m : ℕ) : ℤ) := by omega
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [hk2m, ite_true]
  by_cases hkm : |k| < (m : ℤ)
  · simp only [hkm, ite_true, smul_smul, ← sub_smul]
    have hcoeff : (2 : ℂ) * ((1 - |(k : ℝ)| / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) -
        ((1 - |(k : ℝ)| / (m : ℝ) : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hmne]; ring
    rw [hcoeff, one_smul]
  · simp only [hkm, ite_false, sub_zero, smul_smul]
    have habs : |(k : ℝ)| = (m : ℝ) := by exact_mod_cast (by omega : |k| = (m : ℤ))
    have hcoeff : (2 : ℂ) * ((1 - |(k : ℝ)| / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      rw [habs]; push_cast; field_simp [hmne]; ring
    rw [hcoeff, one_smul]

private lemma vpMean_eq_self_of_mem {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    {P : C(AddCircle T, ℂ)} (hP : P ∈ AddCircle.trigPolySubspace T m) :
    vpMean m P = P := by
  rw [AddCircle.trigPolySubspace_def] at hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨k, hk, rfl⟩
    exact vpMean_fourier hm (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)))
  · conv_lhs => rw [show (0 : C(AddCircle T, ℂ)) = (0 : ℂ) • (0 : C(AddCircle T, ℂ)) by simp]
    rw [vpMean_smul, zero_smul]
  · intro x y _ _ hx hy; rw [vpMean_add, hx, hy]
  · intro c x _ hx; rw [vpMean_smul, hx]

private lemma norm_sub_vpMean_le {T : ℝ} [Fact (0 < T)] {m : ℕ} (hm : 1 ≤ m)
    (f : C(AddCircle T, ℂ)) :
    ‖f - vpMean m f‖ ≤ 4 * AddCircle.bestTrigError m f := by
  obtain ⟨P, hP_mem, hP_eq⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq m f
  have hsub : vpMean m (f - P) = vpMean m f - vpMean m P := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ P, vpMean_add, vpMean_smul, neg_one_smul,
      ← sub_eq_add_neg]
  have hrew : f - vpMean m f = (f - P) - vpMean m (f - P) := by
    rw [hsub, vpMean_eq_self_of_mem hm hP_mem]; abel
  calc ‖f - vpMean m f‖
      = ‖(f - P) - vpMean m (f - P)‖ := by rw [hrew]
    _ ≤ ‖f - P‖ + ‖vpMean m (f - P)‖ := norm_sub_le _ _
    _ ≤ ‖f - P‖ + 3 * ‖f - P‖ := by gcongr; exact norm_vpMean_le m (f - P)
    _ = 4 * AddCircle.bestTrigError m f := by rw [hP_eq]; ring

private lemma hasDerivAt_circleCesaroMean_liftPeriodic {T : ℝ} [Fact (0 < T)] (N : ℕ)
    {F : ℝ → ℂ} (hper : Function.Periodic F T) (hF : ContDiff ℝ 1 F) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        AddCircle.circleCesaroMeanContinuousMap N
          (AddCircle.liftPeriodic (T := T) F hper hF.continuous) (s : AddCircle T))
      (AddCircle.circleCesaroMeanContinuousMap N
        (AddCircle.liftPeriodic (T := T) (deriv F) hper.deriv
          (hF.continuous_deriv le_rfl)) (t : AddCircle T)) t := by
  set f := AddCircle.liftPeriodic (T := T) F hper hF.continuous
  set f' := AddCircle.liftPeriodic (T := T) (deriv F) hper.deriv (hF.continuous_deriv le_rfl)
  have hfc : ∀ k : ℤ, fourierCoeff (f' : AddCircle T → ℂ) k =
      (2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ)) * fourierCoeff (f : AddCircle T → ℂ) k := by
    intro k
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f (y : AddCircle T)) (f' (x : AddCircle T)) x := by
      intro x
      have hfun : (fun y : ℝ ↦ f (y : AddCircle T)) = F :=
        funext fun y ↦ AddCircle.liftPeriodic_coe F hper hF.continuous y
      rw [hfun, AddCircle.liftPeriodic_coe]
      exact (hF.differentiable one_ne_zero x).hasDerivAt
    simpa [smul_eq_mul] using TauCeti.fourierCoeff_of_hasDerivAt hd f'.continuous k
  have hfun : (fun s : ℝ ↦ AddCircle.circleCesaroMeanContinuousMap N f (s : AddCircle T)) =
      fun s : ℝ ↦ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        (((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fourierCoeff (f : AddCircle T → ℂ) k) *
          fourier (T := T) k (s : AddCircle T) := by
    ext s
    rw [circleCesaroMeanContinuousMap_eq_sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  have hval : AddCircle.circleCesaroMeanContinuousMap N f' (t : AddCircle T) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        (((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fourierCoeff (f : AddCircle T → ℂ) k) *
          (2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ) *
            fourier (T := T) k (t : AddCircle T)) := by
    rw [circleCesaroMeanContinuousMap_eq_sum]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hfc k]; ring
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_fourier (T := T) k t).const_mul _

private lemma deriv_vpMean_liftPeriodic {T : ℝ} [Fact (0 < T)] (m : ℕ)
    {F : ℝ → ℂ} (hper : Function.Periodic F T) (hF : ContDiff ℝ 1 F) (t : ℝ) :
    deriv (fun s : ℝ ↦
      vpMean m (AddCircle.liftPeriodic (T := T) F hper hF.continuous) (s : AddCircle T)) t =
    vpMean m (AddCircle.liftPeriodic (T := T) (deriv F) hper.deriv
      (hF.continuous_deriv le_rfl)) (t : AddCircle T) :=
  (((hasDerivAt_circleCesaroMean_liftPeriodic (2 * m) hper hF t).const_mul (2 : ℂ)).sub
    (hasDerivAt_circleCesaroMean_liftPeriodic m hper hF t)).deriv

private lemma spectralDiff_exact_trigPoly (K : ℕ) {P : C(AddCircle (2 * Real.pi), ℂ)}
    (hP : P ∈ AddCircle.trigPolySubspace (2 * Real.pi) K) (l : Fin (2 * K + 1)) :
    (∑ p : Fin (2 * K + 1),
      (spectralDiffMatrix (2 * K + 1) l p : ℂ) *
        P (collocNode (2 * K + 1) p : AddCircle (2 * Real.pi))) =
      deriv (fun s : ℝ ↦ P (s : AddCircle (2 * Real.pi))) (collocNode (2 * K + 1) l) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [AddCircle.trigPolySubspace_def] at hP
  have hhas : ∃ d : ℂ,
      HasDerivAt (fun s : ℝ ↦ P (s : AddCircle (2 * Real.pi))) d (collocNode (2 * K + 1) l) ∧
      (∑ p : Fin (2 * K + 1),
        (spectralDiffMatrix (2 * K + 1) l p : ℂ) *
          P (collocNode (2 * K + 1) p : AddCircle (2 * Real.pi))) = d := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨Complex.I * (k : ℂ) *
        fourier (T := 2 * Real.pi) k (collocNode (2 * K + 1) l : AddCircle (2 * Real.pi)), ?_, ?_⟩
      · convert hasDerivAt_fourier (T := 2 * Real.pi) k (collocNode (2 * K + 1) l) using 1
        push_cast; field_simp [hpi]
      · simp_rw [fourier_two_pi_coe]
        exact spectralDiffMatrix_mulVec_exp_mode K k (abs_le.mpr hk) l
    · exact ⟨0, hasDerivAt_const _ _, by simp⟩
    · rintro x y _ _ ⟨dx, hdx, hex⟩ ⟨dy, hdy, hey⟩
      exact ⟨dx + dy, hdx.add hdy, by
        simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib, hex, hey]⟩
    · rintro c x _ ⟨dx, hdx, hex⟩
      refine ⟨c * dx, hdx.const_mul c, ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [← hex, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  obtain ⟨d, hd, heq⟩ := hhas
  rw [hd.deriv, heq]

private lemma iteratedDeriv_ofReal_comp {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g) :
    ∀ j ≤ k, ∀ x : ℝ,
      iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) x = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  intro j
  induction j with
  | zero => intro _ x; simp
  | succ j ih =>
    intro hj x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) =
        fun t : ℝ ↦ ((iteratedDeriv j g t : ℝ) : ℂ) := funext fun t ↦ ih (by omega) t
    rw [hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      (hg.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < k))) x
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma norm_liftPeriodic_le {T : ℝ} [Fact (0 < T)] {F : ℝ → ℂ}
    (hper : Function.Periodic F T) (hcont : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, ‖F x‖ ≤ M) :
    ‖AddCircle.liftPeriodic (T := T) F hper hcont‖ ≤ M := by
  rw [ContinuousMap.norm_le _ hM0]
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  change ‖AddCircle.liftPeriodic (T := T) F hper hcont (x : AddCircle T)‖ ≤ M
  rw [AddCircle.liftPeriodic_coe]
  exact hM x

/-- **1D $C^s$ ($s \ge 2$) spectral differentiation error bound (with logarithmic factor)**:
there is a universal constant `C ≥ 0` depending only on `s` such that for any `2π`-periodic
`C^s` function `g : ℝ → ℝ` with `|g^{(s)}| ≤ M` and any odd `N ≥ 3`, the spectral differentiation
error at every collocation node is bounded by `C * M * (1 + log N) * N ^ (1 - s)`. -/
theorem spectralDiff_error_Cs_log_1d {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : ℝ → ℝ} {M : ℝ},
        Function.Periodic g (2 * Real.pi) →
        ContDiff ℝ s g →
        (∀ x : ℝ, |iteratedDeriv s g x| ≤ M) →
        ∀ {N : ℕ}, Odd N → 3 ≤ N → ∀ l : Fin N,
          |(∑ p : Fin N, spectralDiffMatrix N l p * g (collocNode N p)) -
            deriv g (collocNode N l)| ≤
            C * M * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (1 - (s : ℤ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let A : ℝ := 2 * (2 + Real.sqrt 2) * (2 * Real.pi)
  have hA : 0 ≤ A := by positivity
  refine ⟨2 * (4 * A) ^ s + 4 * (4 * A) ^ (s - 1), by positivity, ?_⟩
  intro g M hper hg hM N hN h3 l
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  obtain ⟨K, rfl⟩ := hN
  let m : ℕ := (K + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hNpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let G : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hperG : Function.Periodic G (2 * Real.pi) := fun x ↦ by simp [G, hper x]
  have hGs : ContDiff ℝ s G := Complex.ofRealCLM.contDiff.comp hg
  have hG1 : ContDiff ℝ 1 G := hGs.of_le (by exact_mod_cast (show 1 ≤ s by omega))
  have hG'_s : ContDiff ℝ (s - 1 : ℕ) (deriv G) := by
    have hs' : ContDiff ℝ ((s - 1 + 1 : ℕ) : WithTop ℕ∞) G := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    exact (contDiff_succ_iff_deriv.mp hs').2.2
  set f := AddCircle.liftPeriodic (T := 2 * Real.pi) G hperG hG1.continuous
  set f' := AddCircle.liftPeriodic (T := 2 * Real.pi) (deriv G) hperG.deriv
    (hG1.continuous_deriv le_rfl)
  set P := vpMean m f
  have hexact := spectralDiff_exact_trigPoly K
    (AddCircle.trigPolySubspace_mono (by omega : 2 * m - 1 ≤ K)
      (vpMean_mem_trigPolySubspace hm1 f)) l
  have hderivG : deriv G (collocNode (2 * K + 1) l) =
      ((deriv g (collocNode (2 * K + 1) l) : ℝ) : ℂ) := by
    simpa [G, iteratedDeriv_one] using
      iteratedDeriv_ofReal_comp hg 1 (by omega) (collocNode (2 * K + 1) l)
  have hsplit : (((∑ p : Fin (2 * K + 1),
        spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
        deriv g (collocNode (2 * K + 1) l) : ℝ) : ℂ) =
      (∑ p : Fin (2 * K + 1),
        (spectralDiffMatrix (2 * K + 1) l p : ℂ) *
          (f - P) (collocNode (2 * K + 1) p : AddCircle (2 * Real.pi))) +
      (vpMean m f' - f') (collocNode (2 * K + 1) l : AddCircle (2 * Real.pi)) := by
    push_cast; rw [← hderivG]
    rw [deriv_vpMean_liftPeriodic m hperG hG1 (collocNode (2 * K + 1) l)] at hexact
    have hsum_sub :
        (∑ p : Fin (2 * K + 1),
          (spectralDiffMatrix (2 * K + 1) l p : ℂ) *
            (f - P) (collocNode (2 * K + 1) p : AddCircle (2 * Real.pi))) =
        (∑ p : Fin (2 * K + 1),
          (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (g (collocNode (2 * K + 1) p) : ℂ)) -
        vpMean m f' (collocNode (2 * K + 1) l : AddCircle (2 * Real.pi)) := by
      rw [← hexact, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp only [ContinuousMap.sub_apply, f, AddCircle.liftPeriodic_coe, G]; ring
    simp only [ContinuousMap.sub_apply, Pi.sub_apply, f', AddCircle.liftPeriodic_coe] at hsum_sub ⊢
    linear_combination -hsum_sub
  have htri :
      |(∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
          deriv g (collocNode (2 * K + 1) l)| ≤
        (∑ p : Fin (2 * K + 1), |spectralDiffMatrix (2 * K + 1) l p|) * ‖f - P‖ +
        ‖f' - vpMean m f'‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((f - P).norm_coe_le_norm _) (abs_nonneg _)
    · rw [← norm_neg, ← ContinuousMap.neg_apply, neg_sub]
      exact (f' - vpMean m f').norm_coe_le_norm _
  have hratio : A / ((m : ℝ) + 1) ≤ 4 * A / ((2 * K + 1 : ℕ) : ℝ) := by
    have hN4m : ((2 * K + 1 : ℕ) : ℝ) ≤ 4 * ((m : ℝ) + 1) := by
      exact_mod_cast (by omega : 2 * K + 1 ≤ 4 * (m + 1))
    rw [div_le_div_iff₀ hmpos hNpos]; nlinarith
  have hbound_s : ‖AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv s G)
      (hperG.iteratedDeriv s) (hGs.continuous_iteratedDeriv s le_rfl)‖ ≤ M :=
    norm_liftPeriodic_le _ _ hM0 fun x ↦ by
      rw [iteratedDeriv_ofReal_comp hg s le_rfl x, Complex.norm_real, Real.norm_eq_abs]; exact hM x
  have hbound_s1 : ‖AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv (s - 1) (deriv G))
      (hperG.deriv.iteratedDeriv (s - 1)) (hG'_s.continuous_iteratedDeriv (s - 1) le_rfl)‖ ≤ M :=
    norm_liftPeriodic_le _ _ hM0 fun x ↦ by
      rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ s),
        iteratedDeriv_ofReal_comp hg s le_rfl x, Complex.norm_real, Real.norm_eq_abs]
      exact hM x
  have herr_f : ‖f - P‖ ≤ 4 * (4 * A) ^ s * M * ((2 * K + 1 : ℕ) : ℝ) ^ (-(s : ℤ)) := by
    have h2 := AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv (T := 2 * Real.pi)
      s m hperG hGs
    calc ‖f - P‖ ≤ 4 * AddCircle.bestTrigError m f := norm_sub_vpMean_le hm1 f
      _ ≤ 4 * ((A / ((m : ℝ) + 1)) ^ s * M) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left hbound_s (by positivity))
      _ ≤ 4 * ((4 * A / ((2 * K + 1 : ℕ) : ℝ)) ^ s * M) := by gcongr
      _ = 4 * (4 * A) ^ s * M * ((2 * K + 1 : ℕ) : ℝ) ^ (-(s : ℤ)) := by
          rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  have herr_f' : ‖f' - vpMean m f'‖ ≤
      4 * (4 * A) ^ (s - 1) * M * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
    have h2 := AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv (T := 2 * Real.pi)
      (s - 1) m hperG.deriv hG'_s
    have h4 : (4 * A / ((2 * K + 1 : ℕ) : ℝ)) ^ (s - 1) =
        (4 * A) ^ (s - 1) * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
      rw [div_pow, div_eq_mul_inv, show (1 : ℤ) - (s : ℤ) = -((s - 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
    calc ‖f' - vpMean m f'‖ ≤ 4 * AddCircle.bestTrigError m f' := norm_sub_vpMean_le hm1 f'
      _ ≤ 4 * ((A / ((m : ℝ) + 1)) ^ (s - 1) * M) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left hbound_s1 (by positivity))
      _ ≤ 4 * ((4 * A / ((2 * K + 1 : ℕ) : ℝ)) ^ (s - 1) * M) := by gcongr
      _ = 4 * (4 * A) ^ (s - 1) * M * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by rw [h4]; ring
  have hrow := spectralDiffMatrix_row_abs_sum_le (N := 2 * K + 1) ⟨K, rfl⟩ h3 l
  have hlog_nn : 0 ≤ Real.log ((2 * K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1))
  have hzmul : ((2 * K + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ (-(s : ℤ)) =
      ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
    rw [← zpow_one_add₀ (ne_of_gt hNpos), sub_eq_add_neg]
  have hterm1 : (∑ p : Fin (2 * K + 1), |spectralDiffMatrix (2 * K + 1) l p|) * ‖f - P‖ ≤
      2 * (4 * A) ^ s * M * (1 + Real.log ((2 * K + 1 : ℕ) : ℝ)) *
        ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
    calc _ ≤ (((2 * K + 1 : ℕ) : ℝ) / 2 * (1 + Real.log ((2 * K + 1 : ℕ) : ℝ))) *
              (4 * (4 * A) ^ s * M * ((2 * K + 1 : ℕ) : ℝ) ^ (-(s : ℤ))) :=
            mul_le_mul hrow herr_f (norm_nonneg _) (by positivity)
      _ = 2 * (4 * A) ^ s * M * (1 + Real.log ((2 * K + 1 : ℕ) : ℝ)) *
            (((2 * K + 1 : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ (-(s : ℤ))) := by ring
      _ = _ := by rw [hzmul]
  have hterm2 : ‖f' - vpMean m f'‖ ≤
      4 * (4 * A) ^ (s - 1) * M * (1 + Real.log ((2 * K + 1 : ℕ) : ℝ)) *
        ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
    refine herr_f'.trans ?_
    have h1le : (1 : ℝ) ≤ 1 + Real.log ((2 * K + 1 : ℕ) : ℝ) := by linarith
    have hz : 0 ≤ ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by positivity
    calc 4 * (4 * A) ^ (s - 1) * M * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ))
        = 4 * (4 * A) ^ (s - 1) * M * 1 * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by ring
      _ ≤ _ := by gcongr
  linarith [htri]

/-! ### Part B: Fourier aliasing tail bound and 1D $C^{s+1}$ ($s \ge 2$) bound -/

private lemma two_pi_interval_pos : (0 : ℝ) < 0 + 2 * Real.pi := by positivity

/-- **1D Fourier aliasing tail bound**: for a `2π`-periodic `C^1` function `g : ℝ → ℝ` whose
derivative Fourier series is absolutely summable, the spectral differentiation error on the odd
grid `N = 2K + 1` is bounded by twice the tail `∑_{|k| > K} |k| * ‖c_k‖`. -/
theorem spectralDiff_error_le_tail_fourier {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g)
    (hsum : Summable fun k : ℤ ↦
      |(k : ℝ)| * ‖fourierCoeffOn (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
        (fun t : ℝ ↦ (g t : ℂ)) k‖)
    (K : ℕ) (l : Fin (2 * K + 1)) :
    |(∑ p : Fin (2 * K + 1),
        spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
      deriv g (collocNode (2 * K + 1) l)| ≤
      2 * ∑' k : ℤ, if (K : ℤ) < |k| then
        |(k : ℝ)| * ‖fourierCoeffOn (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
          (fun t : ℝ ↦ (g t : ℂ)) k‖
      else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let c : ℤ → ℂ := fun k ↦ fourierCoeffOn two_pi_interval_pos (fun t : ℝ ↦ (g t : ℂ)) k
  let G : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hperG : Function.Periodic G (2 * Real.pi) := fun x ↦ by simp [G, hper x]
  have hG1 : ContDiff ℝ 1 G := Complex.ofRealCLM.contDiff.comp hg
  set f := AddCircle.liftPeriodic (T := 2 * Real.pi) G hperG hG1.continuous
  set f' := AddCircle.liftPeriodic (T := 2 * Real.pi) (deriv G) hperG.deriv
    (hG1.continuous_deriv le_rfl)
  have hfc_f : ∀ k : ℤ, fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) k = c k := fun k ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 f k]
    have hfun : (fun x : ℝ ↦ f (x : AddCircle (2 * Real.pi))) = fun t : ℝ ↦ (g t : ℂ) :=
      funext fun x ↦ AddCircle.liftPeriodic_coe G hperG hG1.continuous x
    simp only [c, hfun]
  have hfc_f' : ∀ k : ℤ,
      fourierCoeff (f' : AddCircle (2 * Real.pi) → ℂ) k = Complex.I * (k : ℂ) * c k := fun k ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ f (y : AddCircle (2 * Real.pi)))
        (f' (x : AddCircle (2 * Real.pi))) x := fun x ↦ by
      have hfun : (fun y : ℝ ↦ f (y : AddCircle (2 * Real.pi))) = G :=
        funext fun y ↦ AddCircle.liftPeriodic_coe G hperG hG1.continuous y
      rw [hfun, AddCircle.liftPeriodic_coe]
      exact (hG1.differentiable one_ne_zero x).hasDerivAt
    have h1 := TauCeti.fourierCoeff_of_hasDerivAt hd f'.continuous k
    rw [hfc_f k, smul_eq_mul] at h1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [h1]; push_cast; field_simp [hpi]
  have hsum_c_norm : Summable fun k : ℤ ↦ ‖c k‖ := by
    have hpt0 : Summable (fun k : ℤ ↦ if k = 0 then ‖c 0‖ else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum.add hpt0)
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ite_false, add_zero]
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith [norm_nonneg (c k)]
  have hsum_f : Summable (fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ)) := by
    have hfun : fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) = c := funext hfc_f
    rw [hfun]
    exact hsum_c_norm.of_norm
  have hsum_f' : Summable (fourierCoeff (f' : AddCircle (2 * Real.pi) → ℂ)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun k : ℤ ↦ ‖fourierCoeff (f' : AddCircle (2 * Real.pi) → ℂ) k‖) =
        fun k : ℤ ↦ |(k : ℝ)| * ‖c k‖ := funext fun k ↦ by
      rw [hfc_f' k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rwa [hnorm]
  have hhas_f := hasSum_fourier_series_of_summable hsum_f
  have hhas_f' := hasSum_fourier_series_of_summable hsum_f'
  have hhas_eval : ∀ θ : ℝ,
      HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) (g θ : ℂ) :=
    fun θ ↦ by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, hfc_f,
        fourier_two_pi_coe, f, AddCircle.liftPeriodic_coe, G] using
        (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * Real.pi))).hasSum hhas_f
  have hhas_deriv : ∀ θ : ℝ,
      HasSum (fun k : ℤ ↦ Complex.I * (k : ℂ) * c k *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) ((deriv g θ : ℝ) : ℂ) := fun θ ↦ by
    have hd : deriv G θ = ((deriv g θ : ℝ) : ℂ) := by
      simpa [G, iteratedDeriv_one] using iteratedDeriv_ofReal_comp hg 1 le_rfl θ
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, hfc_f',
      fourier_two_pi_coe, f', AddCircle.liftPeriodic_coe, hd] using
      (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * Real.pi))).hasSum hhas_f'
  have hhas_diff :
      HasSum (fun k : ℤ ↦
          c k * (Complex.I * (centeredMod K k : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))))
        (∑ p : Fin (2 * K + 1),
          (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (g (collocNode (2 * K + 1) p) : ℂ)) := by
    have hfin := hasSum_sum (s := Finset.univ) fun p : Fin (2 * K + 1) ↦ fun _ ↦
      (hhas_eval (collocNode (2 * K + 1) p)).mul_left (spectralDiffMatrix (2 * K + 1) l p : ℂ)
    convert hfin using 1
    ext k
    rw [← spectralDiffMatrix_mulVec_exp_alias K k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hhas_err := hhas_diff.sub (hhas_deriv (collocNode (2 * K + 1) l))
  have hsum_tail_rhs : Summable fun k : ℤ ↦
      if (K : ℤ) < |k| then 2 * (|(k : ℝ)| * ‖c k‖) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · positivity) (hsum.mul_left 2)
  have hterm_le : ∀ k : ℤ,
      ‖c k * (Complex.I * (centeredMod K k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))) -
        Complex.I * (k : ℂ) * c k *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))‖ ≤
        if (K : ℤ) < |k| then 2 * (|(k : ℝ)| * ‖c k‖) else 0 := by
    intro k
    have hfac :
        c k * (Complex.I * (centeredMod K k : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))) -
          Complex.I * (k : ℂ) * c k *
            Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
        c k * Complex.I * ((centeredMod K k - k : ℤ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) := by
      push_cast; ring
    have hexp_norm :
        ‖Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ) =
          (((k : ℝ) * collocNode (2 * K + 1) l : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      hexp_norm, mul_one]
    split_ifs with hk
    · have hcm : |(centeredMod K k : ℝ)| ≤ |(k : ℝ)| := by
        have h1 := abs_centeredMod_le K k
        exact_mod_cast (by omega : |centeredMod K k| ≤ |k|)
      have hdiff_le : |((centeredMod K k - k : ℤ) : ℝ)| ≤ 2 * |(k : ℝ)| := by
        push_cast; linarith [abs_sub (centeredMod K k : ℝ) (k : ℝ)]
      nlinarith [norm_nonneg (c k)]
    · rw [centeredMod_eq_self K k (by omega), sub_self, Int.cast_zero, abs_zero, mul_zero]
  have hsum_err_norm : Summable fun k : ℤ ↦
      ‖c k * (Complex.I * (centeredMod K k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))) -
        Complex.I * (k : ℂ) * c k *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_tail_rhs
  have hcast :
      |(∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
        deriv g (collocNode (2 * K + 1) l)| =
      ‖(∑ p : Fin (2 * K + 1),
          (spectralDiffMatrix (2 * K + 1) l p : ℂ) * (g (collocNode (2 * K + 1) p) : ℂ)) -
        ((deriv g (collocNode (2 * K + 1) l) : ℝ) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; congr 1; push_cast; rfl
  rw [hcast, ← hhas_err.tsum_eq]
  calc ‖∑' k : ℤ, _‖
      ≤ ∑' k : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hsum_err_norm
    _ ≤ ∑' k : ℤ, if (K : ℤ) < |k| then 2 * (|(k : ℝ)| * ‖c k‖) else 0 :=
        hsum_err_norm.tsum_le_tsum hterm_le hsum_tail_rhs
    _ = 2 * ∑' k : ℤ, if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0 := by
        rw [← tsum_mul_left]; congr 1; ext k; split_ifs <;> ring

private def posTailEquiv (K : ℕ) : ℕ ≃ {k : ℤ // (K : ℤ) < k} where
  toFun m := ⟨((m + K + 1 : ℕ) : ℤ), by omega⟩
  invFun x := (x.1 - (K : ℤ) - 1).toNat
  left_inv m := by dsimp only; omega
  right_inv x := by rcases x with ⟨k, hk⟩; ext; dsimp only; omega

private def negTailEquiv (K : ℕ) : ℕ ≃ {k : ℤ // k < -(K : ℤ)} where
  toFun m := ⟨-((m + K + 1 : ℕ) : ℤ), by omega⟩
  invFun x := (-x.1 - (K : ℤ) - 1).toNat
  left_inv m := by dsimp only; omega
  right_inv x := by rcases x with ⟨k, hk⟩; ext; dsimp only; omega

private lemma tsum_int_tail_eq_two_mul (K : ℕ) (h : ℕ → ℝ)
    (hh : Summable fun m : ℕ ↦ h (m + K + 1)) :
    Summable (fun k : ℤ ↦ if (K : ℤ) < |k| then h k.natAbs else 0) ∧
    (∑' k : ℤ, if (K : ℤ) < |k| then h k.natAbs else 0) = 2 * ∑' m : ℕ, h (m + K + 1) := by
  have hpos_comp : (fun m : ℕ ↦ h (posTailEquiv K m).1.natAbs) = fun m ↦ h (m + K + 1) :=
    funext fun m ↦ by dsimp only [posTailEquiv, Equiv.coe_fn_mk]; rw [Int.natAbs_natCast]
  have hneg_comp : (fun m : ℕ ↦ h (negTailEquiv K m).1.natAbs) = fun m ↦ h (m + K + 1) :=
    funext fun m ↦ by
      dsimp only [negTailEquiv, Equiv.coe_fn_mk]; rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_pos : Summable (Set.indicator {k : ℤ | (K : ℤ) < k} fun k ↦ h k.natAbs) := by
    rw [← summable_subtype_iff_indicator]
    exact ((posTailEquiv K).summable_iff (f := fun x : {k : ℤ // (K : ℤ) < k} ↦ h x.1.natAbs)).mp
      (by simpa [Function.comp_def, hpos_comp] using hh)
  have hsum_neg : Summable (Set.indicator {k : ℤ | k < -(K : ℤ)} fun k ↦ h k.natAbs) := by
    rw [← summable_subtype_iff_indicator]
    exact ((negTailEquiv K).summable_iff (f := fun x : {k : ℤ // k < -(K : ℤ)} ↦ h x.1.natAbs)).mp
      (by simpa [Function.comp_def, hneg_comp] using hh)
  have hsplit : (fun k : ℤ ↦ if (K : ℤ) < |k| then h k.natAbs else 0) =
      Set.indicator {k : ℤ | (K : ℤ) < k} (fun k ↦ h k.natAbs) +
      Set.indicator {k : ℤ | k < -(K : ℤ)} (fun k ↦ h k.natAbs) := by
    ext k
    simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq]
    by_cases hp : (K : ℤ) < k
    · have h1 : (K : ℤ) < |k| := by rw [abs_of_nonneg (by omega)]; exact hp
      have h2 : ¬ (k < -(K : ℤ)) := by omega
      simp [hp, h1, h2]
    · by_cases hn : k < -(K : ℤ)
      · have h1 : (K : ℤ) < |k| := by rw [abs_of_neg (by omega)]; omega
        simp [hp, hn, h1]
      · have h1 : ¬ ((K : ℤ) < |k|) := by
          rw [not_lt, abs_le]; omega
        simp [hp, hn, h1]
  rw [hsplit]
  refine ⟨hsum_pos.add hsum_neg, ?_⟩
  change (∑' k : ℤ,
    (Set.indicator {k : ℤ | (K : ℤ) < k} (fun k ↦ h k.natAbs) k +
      Set.indicator {k : ℤ | k < -(K : ℤ)} (fun k ↦ h k.natAbs) k)) = _
  rw [hsum_pos.tsum_add hsum_neg, ← tsum_subtype {k : ℤ | (K : ℤ) < k} (fun k ↦ h k.natAbs),
    ← tsum_subtype {k : ℤ | k < -(K : ℤ)} (fun k ↦ h k.natAbs)]
  have ht1 : (∑' x : {k : ℤ // (K : ℤ) < k}, h x.1.natAbs) = ∑' m : ℕ, h (m + K + 1) := by
    rw [← (posTailEquiv K).tsum_eq]; exact congr_arg tsum hpos_comp
  have ht2 : (∑' x : {k : ℤ // k < -(K : ℤ)}, h x.1.natAbs) = ∑' m : ℕ, h (m + K + 1) := by
    rw [← (negTailEquiv K).tsum_eq]; exact congr_arg tsum hneg_comp
  change (∑' x : {k : ℤ // (K : ℤ) < k}, h x.1.natAbs) +
      (∑' x : {k : ℤ // k < -(K : ℤ)}, h x.1.natAbs) = _
  rw [ht1, ht2, two_mul]

private lemma inv_pow_le_telescope {s r : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) :
    1 / (r : ℝ) ^ s ≤
      (1 / ((r - 1 : ℕ) : ℝ) ^ (s - 1) - 1 / (r : ℝ) ^ (s - 1)) / ((s - 1 : ℕ) : ℝ) := by
  set p : ℕ := s - 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := ((r - 1 : ℕ) : ℝ)
  set b : ℝ := (r : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : 0 < b := by positivity
  have hab : a ≤ b := Nat.cast_le.mpr (by omega)
  have hb_sub : b - a = 1 := by
    simp only [a, b, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  have hgeom : b ^ p - a ^ p = ∑ j ∈ Finset.range p, b ^ j * a ^ (p - 1 - j) := by
    have h := geom_sum₂_mul b a p
    rw [hb_sub, mul_one] at h; exact h.symm
  have hge : (p : ℝ) * a ^ (p - 1) ≤ b ^ p - a ^ p := by
    rw [hgeom]
    have hterm : ∀ j ∈ Finset.range p, a ^ (p - 1) ≤ b ^ j * a ^ (p - 1 - j) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      calc a ^ (p - 1) = a ^ j * a ^ (p - 1 - j) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ ≤ b ^ j * a ^ (p - 1 - j) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ha_pos) hab j) (by positivity)
    calc (p : ℝ) * a ^ (p - 1) = ∑ _ ∈ Finset.range p, a ^ (p - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hmul : (p : ℝ) * a ^ p ≤ b * (b ^ p - a ^ p) := by
    have h1 : a ^ p = a * a ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    calc (p : ℝ) * a ^ p = ((p : ℝ) * a) * a ^ (p - 1) := by rw [h1]; ring
      _ ≤ ((p : ℝ) * b) * a ^ (p - 1) := by gcongr
      _ = b * ((p : ℝ) * a ^ (p - 1)) := by ring
      _ ≤ b * (b ^ p - a ^ p) := mul_le_mul_of_nonneg_left hge (le_of_lt hb_pos)
  rw [show s = p + 1 by omega]
  change 1 / b ^ (p + 1) ≤ (1 / a ^ p - 1 / b ^ p) / (p : ℝ)
  rw [le_div_iff₀ hp_pos, div_sub_div _ _ (by positivity) (by positivity), one_mul, mul_one,
    div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
  nlinarith [pow_pos ha_pos p, pow_pos hb_pos p]

private lemma tail_inv_pow_summable_and_le {s K : ℕ} (hs : 2 ≤ s) (hK : 1 ≤ K) :
    Summable (fun m : ℕ ↦ 1 / ((m + K + 1 : ℕ) : ℝ) ^ s) ∧
    (∑' m : ℕ, 1 / ((m + K + 1 : ℕ) : ℝ) ^ s) ≤
      1 / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)) := by
  have hpartial : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, 1 / ((m + K + 1 : ℕ) : ℝ) ^ s ≤
        1 / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)) := by
    intro N
    have htele : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, 1 / ((m + K + 1 : ℕ) : ℝ) ^ s ≤
          (1 / (K : ℝ) ^ (s - 1) - 1 / ((M + K : ℕ) : ℝ) ^ (s - 1)) / ((s - 1 : ℕ) : ℝ) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hstep := inv_pow_le_telescope hs (show 2 ≤ M + K + 1 by omega)
        rw [show M + K + 1 - 1 = M + K by omega] at hstep
        rw [show M + 1 + K = M + K + 1 by omega]
        have hdiv : ((s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        linarith [show (1 / (K : ℝ) ^ (s - 1) - 1 / ((M + K : ℕ) : ℝ) ^ (s - 1)) /
            ((s - 1 : ℕ) : ℝ) +
          (1 / ((M + K : ℕ) : ℝ) ^ (s - 1) - 1 / ((M + K + 1 : ℕ) : ℝ) ^ (s - 1)) /
            ((s - 1 : ℕ) : ℝ) =
          (1 / (K : ℝ) ^ (s - 1) - 1 / ((M + K + 1 : ℕ) : ℝ) ^ (s - 1)) /
            ((s - 1 : ℕ) : ℝ) by field_simp [hdiv]; ring]
    have hnn : 0 ≤ 1 / ((N + K : ℕ) : ℝ) ^ (s - 1) := by positivity
    calc ∑ m ∈ Finset.range N, 1 / ((m + K + 1 : ℕ) : ℝ) ^ s
        ≤ (1 / (K : ℝ) ^ (s - 1) - 1 / ((N + K : ℕ) : ℝ) ^ (s - 1)) / ((s - 1 : ℕ) : ℝ) :=
          htele N
      _ ≤ (1 / (K : ℝ) ^ (s - 1)) / ((s - 1 : ℕ) : ℝ) := by gcongr; linarith
      _ = 1 / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)) := by rw [div_div, mul_comm]
  have hsum := summable_of_sum_range_le (fun _ ↦ by positivity) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- **1D $C^{s+1}$ ($s \ge 2$) spectral differentiation error bound (no logarithmic factor)**:
there is a universal constant `C ≥ 0` depending only on `s` such that for any `2π`-periodic
`C^{s+1}` function `g : ℝ → ℝ` with `|g^{(s+1)}| ≤ M` and any odd `N ≥ 3`, the spectral
differentiation error is bounded by `C * M * N ^ (1 - s)`. -/
theorem spectralDiff_error_Cs_succ_1d {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : ℝ → ℝ} {M : ℝ},
        Function.Periodic g (2 * Real.pi) →
        ContDiff ℝ (s + 1 : ℕ) g →
        (∀ x : ℝ, |iteratedDeriv (s + 1) g x| ≤ M) →
        ∀ {N : ℕ}, Odd N → 3 ≤ N → ∀ l : Fin N,
          |(∑ p : Fin N, spectralDiffMatrix N l p * g (collocNode N p)) -
            deriv g (collocNode N l)| ≤
            C * M * (N : ℝ) ^ (1 - (s : ℤ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨4 * (3 : ℝ) ^ (s - 1) / ((s - 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro g M hper hg hM N hN h3 l
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  obtain ⟨K, rfl⟩ := hN
  have hK1 : 1 ≤ K := by omega
  let G : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hperG : Function.Periodic G (2 * Real.pi) := fun x ↦ by simp [G, hper x]
  have hGs1 : ContDiff ℝ (s + 1 : ℕ) G := Complex.ofRealCLM.contDiff.comp hg
  let c : ℤ → ℂ := fun k ↦ fourierCoeffOn two_pi_interval_pos G k
  have hc_bound : ∀ k : ℤ, k ≠ 0 → |(k : ℝ)| * ‖c k‖ ≤ M * (1 / (k.natAbs : ℝ) ^ s) := by
    intro k hk
    have hiter := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hGs1 hperG 0 k
      (j := s + 1) le_rfl
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hcoef : (2 * Real.pi * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (k : ℂ) := by push_cast; field_simp [hpi]
    rw [hcoef] at hiter
    have hnorm_lhs : ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos)
        (iteratedDeriv (s + 1) G) k‖ ≤ M :=
      TauCeti.norm_fourierCoeffOn_le _ (fun x _ ↦ by
        rw [iteratedDeriv_ofReal_comp hg (s + 1) le_rfl x, Complex.norm_real, Real.norm_eq_abs]
        exact hM x) k
    rw [hiter, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast] at hnorm_lhs
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs] at hnorm_lhs ⊢
    have hpos : (0 : ℝ) < (k.natAbs : ℝ) ^ s := by
      have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      positivity
    rw [pow_succ, mul_assoc] at hnorm_lhs
    calc (k.natAbs : ℝ) * ‖c k‖
        = ((k.natAbs : ℝ) ^ s * ((k.natAbs : ℝ) * ‖c k‖)) / (k.natAbs : ℝ) ^ s := by
          field_simp [ne_of_gt hpos]
      _ ≤ M / (k.natAbs : ℝ) ^ s := div_le_div_of_nonneg_right hnorm_lhs (le_of_lt hpos)
      _ = M * (1 / (k.natAbs : ℝ) ^ s) := by ring
  obtain ⟨htail_nat_sum, htail_nat_le⟩ := tail_inv_pow_summable_and_le hs hK1
  obtain ⟨htail_int_sum, htail_int_eq⟩ :=
    tsum_int_tail_eq_two_mul K (fun r ↦ 1 / (r : ℝ) ^ s) htail_nat_sum
  have hsum_all_0 : Summable fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ s :=
    (summable_nat_add_iff 1).mp (tail_inv_pow_summable_and_le hs (K := 1) le_rfl).1
  have hsum_int_all :=
    (tsum_int_tail_eq_two_mul 0 (fun r ↦ 1 / (r : ℝ) ^ s) (by simpa using hsum_all_0)).1
  have hsum_kc : Summable fun k : ℤ ↦ |(k : ℝ)| * ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_int_all.mul_left M)
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [Nat.cast_zero, abs_pos.mpr hk, ite_true]; exact hc_bound k hk
  have halias := spectralDiff_error_le_tail_fourier hper
    (hg.of_le (by exact_mod_cast (show 1 ≤ s + 1 by omega))) hsum_kc K l
  have htail_le :
      (∑' k : ℤ, if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0) ≤
        2 * M / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)) := by
    have hsum_lhs : Summable fun k : ℤ ↦ if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0 :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by
          split_ifs
          · exact le_rfl
          · positivity) hsum_kc
    have hpt : ∀ k : ℤ,
        (if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0) ≤
          M * (if (K : ℤ) < |k| then 1 / (k.natAbs : ℝ) ^ s else 0) := fun k ↦ by
      split_ifs with hk
      · have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; omega
        exact hc_bound k hk0
      · simp
    calc _ ≤ ∑' k : ℤ, M * (if (K : ℤ) < |k| then 1 / (k.natAbs : ℝ) ^ s else 0) :=
            hsum_lhs.tsum_le_tsum hpt (htail_int_sum.mul_left M)
      _ = M * (2 * ∑' m : ℕ, 1 / ((m + K + 1 : ℕ) : ℝ) ^ s) := by
          rw [tsum_mul_left, htail_int_eq]
      _ ≤ M * (2 * (1 / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)))) := by gcongr
      _ = 2 * M / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1)) := by ring
  have hinvK : 1 / (K : ℝ) ^ (s - 1) ≤
      (3 : ℝ) ^ (s - 1) * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by
    have h1 : 1 / (K : ℝ) ≤ 3 / ((2 * K + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * K + 1 ≤ 3 * K)
    have h2 := pow_le_pow_left₀ (by positivity) h1 (s - 1)
    rw [one_div_pow, div_pow, div_eq_mul_inv] at h2
    rwa [show (1 : ℤ) - (s : ℤ) = -((s - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  calc |(∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
        deriv g (collocNode (2 * K + 1) l)|
      ≤ 2 * (2 * M / (((s - 1 : ℕ) : ℝ) * (K : ℝ) ^ (s - 1))) :=
        halias.trans (mul_le_mul_of_nonneg_left htail_le (by norm_num))
    _ = 4 * M / ((s - 1 : ℕ) : ℝ) * (1 / (K : ℝ) ^ (s - 1)) := by ring
    _ ≤ 4 * M / ((s - 1 : ℕ) : ℝ) *
          ((3 : ℝ) ^ (s - 1) * ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ))) := by gcongr
    _ = 4 * (3 : ℝ) ^ (s - 1) / ((s - 1 : ℕ) : ℝ) * M *
          ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (s : ℤ)) := by ring

/-! ### Part C: Strip-analytic Cauchy contour shift and 1D spectral rates -/

/-- A `2π`-periodic function `F : ℂ → ℂ` is strip-analytic of half-width `ρ` and uniform bound `M`
if it is holomorphic and bounded by `M` on the open horizontal strip `{z : ℂ | |z.im| < ρ}`. -/
def IsStripAnalytic (ρ M : ℝ) (F : ℂ → ℂ) : Prop :=
  Function.Periodic F (2 * Real.pi : ℂ) ∧
  DifferentiableOn ℂ F {z : ℂ | |z.im| < ρ} ∧
  ∀ z : ℂ, |z.im| < ρ → ‖F z‖ ≤ M

theorem isStripAnalytic_iff {ρ M : ℝ} {F : ℂ → ℂ} :
    IsStripAnalytic ρ M F ↔
      Function.Periodic F (2 * Real.pi : ℂ) ∧
      DifferentiableOn ℂ F {z : ℂ | |z.im| < ρ} ∧
      ∀ z : ℂ, |z.im| < ρ → ‖F z‖ ≤ M := by
  rfl

/-- **Cauchy strip Fourier coefficient decay**: if `F : ℂ → ℂ` is `2π`-periodic, holomorphic on
`{|Im z| < ρ}`, and bounded there by `M`, then `‖c_k(F)‖ ≤ M * exp(-ρ * |k|)` for every `k : ℤ`. -/
theorem norm_fourierCoeff_le_exp_of_strip_analytic {ρ M : ℝ} {F : ℂ → ℂ}
    (hρ : 0 < ρ) (hF : IsStripAnalytic ρ M F) (k : ℤ) :
    ‖fourierCoeffOn (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
      (fun x : ℝ ↦ F x) k‖ ≤ M * Real.exp (-ρ * |(k : ℝ)|) := by
  obtain ⟨hper, hdiff, hbdd⟩ := hF
  have hbound_r : ∀ r : ℝ, 0 < r → r < ρ →
      ‖fourierCoeffOn two_pi_interval_pos (fun x : ℝ ↦ F x) k‖ ≤
        M * Real.exp (-r * |(k : ℝ)|) := by
    intro r hr0 hrρ
    let s : ℝ := if 0 ≤ k then -r else r
    have hs_abs : |s| = r := by dsimp only [s]; split_ifs <;> simp [abs_of_pos hr0]
    have hks : (k : ℝ) * s = -r * |(k : ℝ)| := by
      dsimp only [s]
      split_ifs with hk
      · rw [abs_of_nonneg (by exact_mod_cast hk)]; ring
      · rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hk))]; ring
    let H : ℂ → ℂ := fun z ↦ F z * Complex.exp (-Complex.I * (k : ℂ) * z)
    have hrect_sub : Set.uIcc (0 : ℝ) (2 * Real.pi) ×ℂ Set.uIcc (0 : ℝ) s ⊆
        {ζ : ℂ | |ζ.im| < ρ} := fun ζ hζ ↦ by
      have him := Set.mem_uIcc.mp hζ.2
      have hle : |ζ.im| ≤ |s| := by
        rw [abs_le]
        rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
      exact lt_of_le_of_lt (hle.trans_eq hs_abs) hrρ
    have hH_diff : DifferentiableOn ℂ H
        (Set.uIcc ((0 : ℂ).re) (((2 * Real.pi : ℂ) + (s : ℂ) * Complex.I).re) ×ℂ
         Set.uIcc ((0 : ℂ).im) (((2 * Real.pi : ℂ) + (s : ℂ) * Complex.I).im)) := by
      have hre : ((2 * Real.pi : ℂ) + (s : ℂ) * Complex.I).re = 2 * Real.pi := by simp
      have him : ((2 * Real.pi : ℂ) + (s : ℂ) * Complex.I).im = s := by simp
      rw [Complex.zero_re, Complex.zero_im, hre, him]
      exact (hdiff.mono hrect_sub).mul
        (Complex.differentiable_exp.comp
          (differentiable_id.const_mul (-Complex.I * (k : ℂ)))).differentiableOn
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      (0 : ℂ) ((2 * Real.pi : ℂ) + (s : ℂ) * Complex.I) hH_diff
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_zero] at hcauchy
    have hvert : ∀ y : ℝ, H (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        H ((y : ℂ) * Complex.I) := fun y ↦ by
      simp only [H, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hFper : F (2 * Real.pi + (y : ℂ) * Complex.I) = F ((y : ℂ) * Complex.I) := by
        rw [add_comm]; exact hper ((y : ℂ) * Complex.I)
      have hexp : Complex.exp (-Complex.I * (k : ℂ) * (2 * Real.pi + (y : ℂ) * Complex.I)) =
          Complex.exp (-Complex.I * (k : ℂ) * ((y : ℂ) * Complex.I)) := by
        rw [show -Complex.I * (k : ℂ) * (2 * Real.pi + (y : ℂ) * Complex.I) =
            -Complex.I * (k : ℂ) * ((y : ℂ) * Complex.I) +
              ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hFper, hexp]
    have hshift : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), H (x : ℂ)) =
        ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), H ((x : ℂ) + (s : ℂ) * Complex.I) := by
      simp only [zero_mul, add_zero, zero_add] at hcauchy
      rw [intervalIntegral.integral_congr fun y _ ↦ hvert y] at hcauchy
      linear_combination hcauchy
    have hfc_eq : fourierCoeffOn two_pi_interval_pos (fun x : ℝ ↦ F x) k =
        (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), H (x : ℂ) := by
      rw [fourierCoeffOn_eq_integral]
      simp only [zero_add, sub_zero, Complex.real_smul, smul_eq_mul, one_div]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [fourier_coe_apply]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) /
          (((0 : ℝ) + 2 * Real.pi - 0 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
        congr 1; push_cast; field_simp [hpi]; ring
      rw [hexp]; simp only [H]; ring
    rw [hfc_eq, hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_H : ∀ x ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖H ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M * Real.exp (-r * |(k : ℝ)|) := fun x _ ↦ by
      simp only [H, norm_mul]
      have him_lt : |((x : ℂ) + (s : ℂ) * Complex.I).im| < ρ := by simp [hs_abs, hrρ]
      have hexp_norm : ‖Complex.exp (-Complex.I * (k : ℂ) * ((x : ℂ) + (s : ℂ) * Complex.I))‖ =
          Real.exp (-r * |(k : ℝ)|) := by
        rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im, hks]
      rw [hexp_norm]
      exact mul_le_mul_of_nonneg_right (hbdd _ him_lt) (Real.exp_nonneg _)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_H
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    calc (2 * Real.pi)⁻¹ * ‖∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), H ((x : ℂ) + (s : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-r * |(k : ℝ)|) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M * Real.exp (-r * |(k : ℝ)|) := by field_simp [Real.two_pi_pos.ne']
  have htend : Tendsto (fun r : ℝ ↦ M * Real.exp (-r * |(k : ℝ)|)) (𝓝[<] ρ)
      (𝓝 (M * Real.exp (-ρ * |(k : ℝ)|))) :=
    (Continuous.tendsto (by fun_prop) ρ).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT hρ] with r hr; exact hbound_r r hr.1 hr.2)

private lemma contDiff_one_of_stripAnalytic {ρ M : ℝ} {g : ℝ → ℝ} {F : ℂ → ℂ}
    (hρ : 0 < ρ) (hF : IsStripAnalytic ρ M F) (hgF : ∀ x : ℝ, F x = (g x : ℂ)) :
    Function.Periodic g (2 * Real.pi) ∧ ContDiff ℝ 1 g := by
  refine ⟨fun x ↦ Complex.ofReal_injective (by
    rw [← hgF, ← hgF, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact hF.1 (x : ℂ)), ?_⟩
  have hopen : IsOpen {z : ℂ | |z.im| < ρ} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hcdR : ContDiffOn ℝ 1 F {z : ℂ | |z.im| < ρ} :=
    (hF.2.1.contDiffOn hopen).restrict_scalars ℝ
  have hcomp : ContDiff ℝ 1 (fun x : ℝ ↦ F (x : ℂ)) :=
    hcdR.comp_contDiff Complex.ofRealCLM.contDiff (fun x ↦ by simp [hρ])
  rw [show g = fun x : ℝ ↦ Complex.reCLM (F (x : ℂ)) from funext fun x ↦ by simp [hgF x]]
  exact Complex.reCLM.contDiff.comp hcomp

private lemma tail_geom_mul_summable_and_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    Summable (fun m : ℕ ↦ ((m + K + 1 : ℕ) : ℝ) * r ^ (m + K + 1)) ∧
    (∑' m : ℕ, ((m + K + 1 : ℕ) : ℝ) * r ^ (m + K + 1)) ≤
      r ^ (K + 1) * (2 * ((2 * K + 1 : ℕ) : ℝ) / (1 - r) ^ 2) := by
  have h1 : HasSum (fun m : ℕ ↦ (m : ℝ) * r ^ m) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])
  have h2 : HasSum (fun m : ℕ ↦ ((K + 1 : ℕ) : ℝ) * r ^ m)
      (((K + 1 : ℕ) : ℝ) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hcomb : HasSum (fun m : ℕ ↦ ((m + K + 1 : ℕ) : ℝ) * r ^ (m + K + 1))
      (r ^ (K + 1) * (r / (1 - r) ^ 2 + ((K + 1 : ℕ) : ℝ) * (1 - r)⁻¹)) := by
    convert (h1.add h2).mul_left (r ^ (K + 1)) using 1
    ext m; rw [show m + K + 1 = (K + 1) + m by omega, pow_add]; push_cast; ring
  refine ⟨hcomb.summable, ?_⟩
  rw [hcomb.tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrew : ((K + 1 : ℕ) : ℝ) * (1 - r)⁻¹ =
      ((K + 1 : ℕ) : ℝ) * (1 - r) / (1 - r) ^ 2 := by field_simp [ne_of_gt h1r]
  rw [hrew, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hK1 : ((K + 1 : ℕ) : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  have h1le : (1 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hterm : ((K + 1 : ℕ) : ℝ) * (1 - r) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
    calc ((K + 1 : ℕ) : ℝ) * (1 - r) ≤ ((K + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith
      _ ≤ ((2 * K + 1 : ℕ) : ℝ) := by linarith
  linarith

/-- **1D spectral differentiation error (half-width rate `ρ / 2` with linear prefactor)**:
for a strip-analytic function of half-width `ρ > 0` and bound `M ≥ 0`, there is a constant
`C ≥ 0` depending only on `ρ` and `M` such that for all odd `N ≥ 3`, the spectral differentiation
error is bounded by `C * N * exp(-(ρ / 2) * N)`. -/
theorem spectralDiff_error_analytic_1d {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : ℝ → ℝ} {F : ℂ → ℂ},
        IsStripAnalytic ρ M F →
        (∀ x : ℝ, F x = (g x : ℂ)) →
        ∀ {N : ℕ}, Odd N → 3 ≤ N → ∀ l : Fin N,
          |(∑ p : Fin N, spectralDiffMatrix N l p * g (collocNode N p)) -
            deriv g (collocNode N l)| ≤
            C * (N : ℝ) * Real.exp (-(ρ / 2) * (N : ℝ)) := by
  let r : ℝ := Real.exp (-ρ)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨8 * M / (1 - r) ^ 2, by positivity, ?_⟩
  intro g F hF hgF N hN _ l
  obtain ⟨hper, hg1⟩ := contDiff_one_of_stripAnalytic hρ hF hgF
  obtain ⟨K, rfl⟩ := hN
  let c : ℤ → ℂ := fun k ↦ fourierCoeffOn two_pi_interval_pos (fun t : ℝ ↦ (g t : ℂ)) k
  have hc_le : ∀ k : ℤ, |(k : ℝ)| * ‖c k‖ ≤ M * ((k.natAbs : ℝ) * r ^ k.natAbs) := fun k ↦ by
    have hbd := norm_fourierCoeff_le_exp_of_strip_analytic hρ hF k
    rw [show (fun t : ℝ ↦ F t) = fun t : ℝ ↦ (g t : ℂ) from funext hgF] at hbd
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hrpow : Real.exp (-ρ * |(k : ℝ)|) = r ^ k.natAbs := by
      rw [habs, ← Real.exp_nat_mul]; congr 1; ring
    rw [hrpow] at hbd
    rw [habs]; nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  obtain ⟨htail_nat_sum, htail_nat_le⟩ := tail_geom_mul_summable_and_le hr0 hr1 K
  obtain ⟨htail_int_sum, htail_int_eq⟩ :=
    tsum_int_tail_eq_two_mul K (fun n ↦ (n : ℝ) * r ^ n) htail_nat_sum
  have hsum_int_0 := (tsum_int_tail_eq_two_mul 0 (fun n ↦ (n : ℝ) * r ^ n)
    (tail_geom_mul_summable_and_le hr0 hr1 0).1).1
  have hsum_kc : Summable fun k : ℤ ↦ |(k : ℝ)| * ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_int_0.mul_left M)
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [Nat.cast_zero, abs_pos.mpr hk, ite_true]; exact hc_le k
  have halias := spectralDiff_error_le_tail_fourier hper hg1 hsum_kc K l
  have hsum_lhs : Summable fun k : ℤ ↦ if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · positivity) hsum_kc
  have htail_le :
      (∑' k : ℤ, if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0) ≤
        2 * M * (r ^ (K + 1) * (2 * ((2 * K + 1 : ℕ) : ℝ) / (1 - r) ^ 2)) := by
    have hpt : ∀ k : ℤ,
        (if (K : ℤ) < |k| then |(k : ℝ)| * ‖c k‖ else 0) ≤
          M * (if (K : ℤ) < |k| then (k.natAbs : ℝ) * r ^ k.natAbs else 0) := fun k ↦ by
      split_ifs
      · exact hc_le k
      · simp
    calc _ ≤ ∑' k : ℤ, M * (if (K : ℤ) < |k| then (k.natAbs : ℝ) * r ^ k.natAbs else 0) :=
            hsum_lhs.tsum_le_tsum hpt (htail_int_sum.mul_left M)
      _ = M * (2 * ∑' m : ℕ, ((m + K + 1 : ℕ) : ℝ) * r ^ (m + K + 1)) := by
          rw [tsum_mul_left, htail_int_eq]
      _ ≤ M * (2 * (r ^ (K + 1) * (2 * ((2 * K + 1 : ℕ) : ℝ) / (1 - r) ^ 2))) := by gcongr
      _ = _ := by ring
  have hexp_le : r ^ (K + 1) ≤ Real.exp (-(ρ / 2) * ((2 * K + 1 : ℕ) : ℝ)) := by
    rw [show r ^ (K + 1) = Real.exp (-ρ * ((K + 1 : ℕ) : ℝ)) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((2 * K + 1 : ℕ) : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * (K + 1))
    nlinarith
  calc |(∑ p : Fin (2 * K + 1),
          spectralDiffMatrix (2 * K + 1) l p * g (collocNode (2 * K + 1) p)) -
        deriv g (collocNode (2 * K + 1) l)|
      ≤ 2 * (2 * M * (r ^ (K + 1) * (2 * ((2 * K + 1 : ℕ) : ℝ) / (1 - r) ^ 2))) :=
        halias.trans (mul_le_mul_of_nonneg_left htail_le (by norm_num))
    _ = 8 * M / (1 - r) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) * r ^ (K + 1) := by ring
    _ ≤ 8 * M / (1 - r) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) *
          Real.exp (-(ρ / 2) * ((2 * K + 1 : ℕ) : ℝ)) := by gcongr

/-- **1D spectral differentiation error (pure exponential sub-half-width rate `ρ' < ρ / 2`)**:
for any `ρ' < ρ / 2`, the linear prefactor `N` can be absorbed into the exponential decay. -/
theorem spectralDiff_error_analytic_sub_half_1d {ρ M ρ' : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hρ' : ρ' < ρ / 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : ℝ → ℝ} {F : ℂ → ℂ},
        IsStripAnalytic ρ M F →
        (∀ x : ℝ, F x = (g x : ℂ)) →
        ∀ {N : ℕ}, Odd N → 3 ≤ N → ∀ l : Fin N,
          |(∑ p : Fin N, spectralDiffMatrix N l p * g (collocNode N p)) -
            deriv g (collocNode N l)| ≤
            C * Real.exp (-ρ' * (N : ℝ)) := by
  obtain ⟨C₀, hC₀, h1d⟩ := spectralDiff_error_analytic_1d hρ hM
  set δ : ℝ := ρ / 2 - ρ'
  have hδ : 0 < δ := sub_pos.mpr hρ'
  refine ⟨C₀ / δ, by positivity, ?_⟩
  intro g F hF hgF N hN h3 l
  have hbd := h1d hF hgF hN h3 l
  have habsorb : (N : ℝ) * Real.exp (-(ρ / 2) * (N : ℝ)) ≤
      (1 / δ) * Real.exp (-ρ' * (N : ℝ)) := by
    have hexp_ge : δ * (N : ℝ) ≤ Real.exp (δ * (N : ℝ)) := by
      linarith [Real.add_one_le_exp (δ * (N : ℝ))]
    rw [show Real.exp (-ρ' * (N : ℝ)) =
        Real.exp (δ * (N : ℝ)) * Real.exp (-(ρ / 2) * (N : ℝ)) by
      rw [← Real.exp_add]; congr 1; simp only [δ]; ring]
    calc (N : ℝ) * Real.exp (-(ρ / 2) * (N : ℝ))
        = (1 / δ) * (δ * (N : ℝ)) * Real.exp (-(ρ / 2) * (N : ℝ)) := by
          field_simp [ne_of_gt hδ]
      _ ≤ (1 / δ) * Real.exp (δ * (N : ℝ)) * Real.exp (-(ρ / 2) * (N : ℝ)) := by gcongr
      _ = _ := by ring
  calc |(∑ p : Fin N, spectralDiffMatrix N l p * g (collocNode N p)) -
          deriv g (collocNode N l)|
      ≤ C₀ * ((N : ℝ) * Real.exp (-(ρ / 2) * (N : ℝ))) := by linarith
    _ ≤ C₀ * ((1 / δ) * Real.exp (-ρ' * (N : ℝ))) := mul_le_mul_of_nonneg_left habsorb hC₀
    _ = C₀ / δ * Real.exp (-ρ' * (N : ℝ)) := by ring

/-! ### Part D: 2D Lemma 5.1 nodal truncation error theorems -/

private lemma norm_nodalTruncationError_le {n n₁ n₂ : ℕ} {ω₁ ω₂ B₁ B₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (hd1 : ∀ m l b, DifferentiableAt ℝ (fun θ ↦ qStar θ (collocNode n₂ m) b) (collocNode n₁ l))
    (hd2 : ∀ m l b, DifferentiableAt ℝ (fun θ ↦ qStar (collocNode n₁ l) θ b) (collocNode n₂ m))
    (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    (he1 : ∀ m l a, |(∑ p : Fin n₁, spectralDiffMatrix n₁ l p *
        qStar (collocNode n₁ p) (collocNode n₂ m) a) -
        deriv (fun θ ↦ qStar θ (collocNode n₂ m) a) (collocNode n₁ l)| ≤ B₁)
    (he2 : ∀ m l a, |(∑ r : Fin n₂, spectralDiffMatrix n₂ m r *
        qStar (collocNode n₁ l) (collocNode n₂ r) a) -
        deriv (fun θ ↦ qStar (collocNode n₁ l) θ a) (collocNode n₂ m)| ≤ B₂) :
    ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ |ω₁| * B₁ + |ω₂| * B₂ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rintro ⟨⟨m, l⟩, a⟩
  rw [Real.norm_eq_abs, nodalTruncationError_eq_diff_errors hq m l a]
  have hpi1 : deriv (fun θ ↦ qStar θ (collocNode n₂ m)) (collocNode n₁ l) a =
      deriv (fun θ ↦ qStar θ (collocNode n₂ m) a) (collocNode n₁ l) :=
    congr_fun (hasDerivAt_pi.mpr fun b ↦ (hd1 m l b).hasDerivAt).deriv a
  have hpi2 : deriv (fun θ ↦ qStar (collocNode n₁ l) θ) (collocNode n₂ m) a =
      deriv (fun θ ↦ qStar (collocNode n₁ l) θ a) (collocNode n₂ m) :=
    congr_fun (hasDerivAt_pi.mpr fun b ↦ (hd2 m l b).hasDerivAt).deriv a
  rw [hpi1, hpi2]
  calc |ω₁ * _ + ω₂ * _|
      ≤ |ω₁ * _| + |ω₂ * _| := abs_add_le _ _
    _ = |ω₁| * |_| + |ω₂| * |_| := by rw [abs_mul, abs_mul]
    _ ≤ |ω₁| * B₁ + |ω₂| * B₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (he1 m l a) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (he2 m l a) (abs_nonneg _))

private lemma one_add_log_le_two_mul_log {N : ℕ} (h3 : 3 ≤ N) :
    1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hN : Real.exp 1 < (N : ℝ) := by
    have h3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    linarith [Real.exp_one_lt_d9]
  have h1 : 1 < Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hN
  linarith

/-- **Lemma 5.1 (sharp $C^s$ algebraic truncation error bound with logarithmic factor)**:
if `qStar` solves the 2-torus invariance equation and each coordinate slice is `C^s` (`s ≥ 2`)
with `s`-th derivative uniformly bounded by `M`, then for all odd `n₁, n₂ ≥ 3`,
`‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C * (n₁^(1 - s) * log n₁ + n₂^(1 - s) * log n₂)`. -/
theorem lemma_5_1_algebraic_Cs_log {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ s (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ s (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
        ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤
          C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
               (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)) := by
  obtain ⟨C_s, hCs, h1d⟩ := spectralDiff_error_Cs_log_1d hs
  have hper := isDoublyPeriodic_iff.mp (solvesTorusInvariance_iff.mp hq).1
  let M' : ℝ := max M 0
  let C : ℝ := 2 * C_s * M' * (|ω₁| + |ω₂|)
  refine ⟨C, by positivity, ?_⟩
  intro n₁ n₂ ho₁ ho₂ h3₁ h3₂
  have hlog₁ : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₁))
  have hlog₂ : 0 ≤ Real.log (n₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₂))
  have hbd := norm_nodalTruncationError_le hq
    (fun m l b ↦ (h1 (collocNode n₂ m) b).differentiable (by exact_mod_cast (by omega : s ≠ 0)) _)
    (fun m l b ↦ (h2 (collocNode n₁ l) b).differentiable (by exact_mod_cast (by omega : s ≠ 0)) _)
    (B₁ := 2 * C_s * M' * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ)))
    (B₂ := 2 * C_s * M' * ((n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)))
    (by positivity) (by positivity)
    (fun m l a ↦ (h1d (fun θ ↦ congr_fun (hper.1 (collocNode n₂ m) θ) a)
      (h1 (collocNode n₂ m) a) (fun θ ↦ (hM1 θ (collocNode n₂ m) a).trans (le_max_left M 0))
      ho₁ h3₁ l).trans (by
        have hlg := one_add_log_le_two_mul_log h3₁
        have hp : 0 ≤ (n₁ : ℝ) ^ (1 - (s : ℤ)) := by positivity
        calc C_s * M' * (1 + Real.log (n₁ : ℝ)) * (n₁ : ℝ) ^ (1 - (s : ℤ))
            ≤ C_s * M' * (2 * Real.log (n₁ : ℝ)) * (n₁ : ℝ) ^ (1 - (s : ℤ)) := by gcongr
          _ = _ := by ring))
    (fun m l a ↦ (h1d (fun θ ↦ congr_fun (hper.2 (collocNode n₁ l) θ) a)
      (h2 (collocNode n₁ l) a) (fun θ ↦ (hM2 (collocNode n₁ l) θ a).trans (le_max_left M 0))
      ho₂ h3₂ m).trans (by
        have hlg := one_add_log_le_two_mul_log h3₂
        have hp : 0 ≤ (n₂ : ℝ) ^ (1 - (s : ℤ)) := by positivity
        calc C_s * M' * (1 + Real.log (n₂ : ℝ)) * (n₂ : ℝ) ^ (1 - (s : ℤ))
            ≤ C_s * M' * (2 * Real.log (n₂ : ℝ)) * (n₂ : ℝ) ^ (1 - (s : ℤ)) := by gcongr
          _ = _ := by ring))
  refine hbd.trans ?_
  have h1nn : 0 ≤ (n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) := by positivity
  have h2nn : 0 ≤ (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ) := by positivity
  have hCM : 0 ≤ 2 * C_s * M' := by positivity
  calc |ω₁| * (2 * C_s * M' * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ))) +
        |ω₂| * (2 * C_s * M' * ((n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)))
      ≤ |ω₁| * (2 * C_s * M' *
          ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
           (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ))) +
        |ω₂| * (2 * C_s * M' *
          ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
           (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ))) := by
        gcongr <;> linarith
    _ = C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
             (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)) := by
        simp only [C]; ring

/-- **Lemma 5.1 ($C^{s+1}$ algebraic truncation error bound without logarithmic factor)**:
if `qStar` solves the 2-torus invariance equation and each coordinate slice is `C^{s+1}` (`s ≥ 2`)
with `(s+1)`-th derivative uniformly bounded by `M`, then for all odd `n₁, n₂ ≥ 3`,
`‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C * (n₁^(1 - s) + n₂^(1 - s))`. -/
theorem lemma_5_1_algebraic_Cs_succ {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
        ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤
          C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ))) := by
  obtain ⟨C_s, hCs, h1d⟩ := spectralDiff_error_Cs_succ_1d hs
  have hper := isDoublyPeriodic_iff.mp (solvesTorusInvariance_iff.mp hq).1
  let M' : ℝ := max M 0
  let C : ℝ := C_s * M' * (|ω₁| + |ω₂|)
  refine ⟨C, by positivity, ?_⟩
  intro n₁ n₂ ho₁ ho₂ h3₁ h3₂
  have hbd := norm_nodalTruncationError_le hq
    (fun m l b ↦ (h1 (collocNode n₂ m) b).differentiable
      (by exact_mod_cast (by omega : s + 1 ≠ 0)) _)
    (fun m l b ↦ (h2 (collocNode n₁ l) b).differentiable
      (by exact_mod_cast (by omega : s + 1 ≠ 0)) _)
    (B₁ := C_s * M' * (n₁ : ℝ) ^ (1 - (s : ℤ)))
    (B₂ := C_s * M' * (n₂ : ℝ) ^ (1 - (s : ℤ)))
    (by positivity) (by positivity)
    (fun m l a ↦ h1d (fun θ ↦ congr_fun (hper.1 (collocNode n₂ m) θ) a)
      (h1 (collocNode n₂ m) a) (fun θ ↦ (hM1 θ (collocNode n₂ m) a).trans (le_max_left M 0))
      ho₁ h3₁ l)
    (fun m l a ↦ h1d (fun θ ↦ congr_fun (hper.2 (collocNode n₁ l) θ) a)
      (h2 (collocNode n₁ l) a) (fun θ ↦ (hM2 (collocNode n₁ l) θ a).trans (le_max_left M 0))
      ho₂ h3₂ m)
  refine hbd.trans ?_
  have h1nn : 0 ≤ (n₁ : ℝ) ^ (1 - (s : ℤ)) := by positivity
  have h2nn : 0 ≤ (n₂ : ℝ) ^ (1 - (s : ℤ)) := by positivity
  have hCM : 0 ≤ C_s * M' := by positivity
  calc |ω₁| * (C_s * M' * (n₁ : ℝ) ^ (1 - (s : ℤ))) +
        |ω₂| * (C_s * M' * (n₂ : ℝ) ^ (1 - (s : ℤ)))
      ≤ |ω₁| * (C_s * M' * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ)))) +
        |ω₂| * (C_s * M' * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ)))) := by
        gcongr <;> linarith
    _ = C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ))) := by
        simp only [C]; ring

/-- **Lemma 5.1 (spectral truncation error at exact half-width rate `ρ / 2`, linear prefactor)**:
if `qStar` solves the 2-torus invariance equation and every coordinate slice extends to a
strip-analytic function of half-width `ρ > 0` bounded by `M ≥ 0`, then for all odd `n₁, n₂ ≥ 3`,
`‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C * (n₁ * exp(-(ρ/2) n₁) + n₂ * exp(-(ρ/2) n₂))`. -/
theorem lemma_5_1_spectral_half_rho {n : ℕ} {ω₁ ω₂ ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
        ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤
          C * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
               (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ))) := by
  obtain ⟨C₀, hC₀, h1d⟩ := spectralDiff_error_analytic_1d hρ hM
  let C : ℝ := C₀ * (|ω₁| + |ω₂|)
  refine ⟨C, by positivity, ?_⟩
  intro n₁ n₂ ho₁ ho₂ h3₁ h3₂
  have hbd := norm_nodalTruncationError_le hq
    (fun m l b ↦ by
      obtain ⟨F, hF, hgF⟩ := h1 (collocNode n₂ m) b
      exact (contDiff_one_of_stripAnalytic hρ hF hgF).2.differentiable one_ne_zero _)
    (fun m l b ↦ by
      obtain ⟨F, hF, hgF⟩ := h2 (collocNode n₁ l) b
      exact (contDiff_one_of_stripAnalytic hρ hF hgF).2.differentiable one_ne_zero _)
    (B₁ := C₀ * (n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)))
    (B₂ := C₀ * (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)))
    (by positivity) (by positivity)
    (fun m l a ↦ by obtain ⟨F, hF, hgF⟩ := h1 (collocNode n₂ m) a; exact h1d hF hgF ho₁ h3₁ l)
    (fun m l a ↦ by obtain ⟨F, hF, hgF⟩ := h2 (collocNode n₁ l) a; exact h1d hF hgF ho₂ h3₂ m)
  refine hbd.trans ?_
  have h1nn : 0 ≤ (n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) := by positivity
  have h2nn : 0 ≤ (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)) := by positivity
  calc |ω₁| * (C₀ * (n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ))) +
        |ω₂| * (C₀ * (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)))
      = |ω₁| * (C₀ * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)))) +
        |ω₂| * (C₀ * ((n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)))) := by ring
    _ ≤ |ω₁| * (C₀ * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
          (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)))) +
        |ω₂| * (C₀ * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
          (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)))) := by
        gcongr <;> linarith
    _ = C * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
             (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ))) := by
        simp only [C]; ring

/-- **Lemma 5.1 (spectral truncation error at any sub-half-width exponential rate `ρ' < ρ / 2`)**:
for every `0 < ρ' < ρ / 2`, there exists `C ≥ 0` such that for all odd `n₁, n₂ ≥ 3`,
`‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C * exp(-ρ' * min n₁ n₂)`. -/
theorem lemma_5_1_spectral_sub_half_rho {n : ℕ} {ω₁ ω₂ ρ M ρ' : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hρ'0 : 0 < ρ') (hρ' : ρ' < ρ / 2)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
        ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤
          C * Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, h1d⟩ := spectralDiff_error_analytic_sub_half_1d hρ hM hρ'
  let C : ℝ := C₀ * (|ω₁| + |ω₂|)
  refine ⟨C, by positivity, ?_⟩
  intro n₁ n₂ ho₁ ho₂ h3₁ h3₂
  have hbd := norm_nodalTruncationError_le hq
    (fun m l b ↦ by
      obtain ⟨F, hF, hgF⟩ := h1 (collocNode n₂ m) b
      exact (contDiff_one_of_stripAnalytic hρ hF hgF).2.differentiable one_ne_zero _)
    (fun m l b ↦ by
      obtain ⟨F, hF, hgF⟩ := h2 (collocNode n₁ l) b
      exact (contDiff_one_of_stripAnalytic hρ hF hgF).2.differentiable one_ne_zero _)
    (B₁ := C₀ * Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)))
    (B₂ := C₀ * Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)))
    (by positivity) (by positivity)
    (fun m l a ↦ by
      obtain ⟨F, hF, hgF⟩ := h1 (collocNode n₂ m) a
      refine (h1d hF hgF ho₁ h3₁ l).trans ?_
      have hmin : ((min n₁ n₂ : ℕ) : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr (Nat.min_le_left n₁ n₂)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀)
    (fun m l a ↦ by
      obtain ⟨F, hF, hgF⟩ := h2 (collocNode n₁ l) a
      refine (h1d hF hgF ho₂ h3₂ m).trans ?_
      have hmin : ((min n₁ n₂ : ℕ) : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr (Nat.min_le_right n₁ n₂)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀)
  refine hbd.trans_eq ?_
  simp only [C]; ring

/-- **Lemma 5.1 (pure exponential rate `ρ / 2` on a strictly wider analytic strip `ρ₀ > ρ`)**:
if every coordinate slice extends to a strip-analytic function of half-width `ρ₀ > ρ`, then
`‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C * exp(-(ρ / 2) * min n₁ n₂)`. -/
theorem lemma_5_1_spectral_wider_strip {n : ℕ} {ω₁ ω₂ ρ ρ₀ M : ℝ}
    (hρ : 0 < ρ) (hρ₀ : ρ < ρ₀) (hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)} {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ₀ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ₀ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
        ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤
          C * Real.exp (-(ρ / 2) * ((min n₁ n₂ : ℕ) : ℝ)) :=
  lemma_5_1_spectral_sub_half_rho (by linarith) hM (by linarith) (by linarith) hq h1 h2

end

end

end Papers.arxiv_2512_13631

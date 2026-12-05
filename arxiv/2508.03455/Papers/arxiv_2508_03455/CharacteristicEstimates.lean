module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2508_03455.CompositionEstimates
public import Papers.arxiv_2508_03455.Defs
import Papers.arxiv_2508_03455.PeriodicSobolev
import Papers.arxiv_2508_03455.BellPolynomials
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Composition and Sobolev Stability Estimates in $H^s(\mathbb{T})$

This module establishes diffeomorphism properties, $L^2(\mathbb{T})$ Jacobian bounds,
weak Faà di Bruno chain rules, and $H^s(\mathbb{T})$ / weighted $H^s(\mathbb{T})$ stability
estimates for $X_{\Delta t}^1[f \circ w](x) = x - f(w(x))\Delta t$ in `arXiv:2508.03455v2`
under standard Lean axioms (Lemma A.3; see `CharacteristicPerturbation.lean` for Lemma A.4).

## Main declarations

* `Papers.arxiv_2508_03455.deriv_approxCharLift_bounds`, `strictMono_approxCharLift`,
  `bijective_approxCharLift`, `bijective_approxChar_of_cfl`: bi-Lipschitz bounds and
  bijectivity under $\Delta t\, |f|_{1,\infty}\, |w|_{1,\infty} \le 1/2$.
* `Papers.arxiv_2508_03455.memLp_two_comp_approxChar`, `lpNormT_two_comp_approxChar_le`,
  `periodicIteratedDeriv_comp_approxChar_ae`, `MemPeriodicHs.comp_approxChar`,
  `charCompBoundPoly`, `hsStarNorm_comp_approxChar_le`, `charCompWeightedPoly`,
  `hsWeightedNorm_comp_approxChar_le`: Jacobian estimate, weak Faà di Bruno
  chain rule, $\|\cdot\|_{s,2,*}$ stability, and weighted stability.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Appendix A.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

/-! ### 1. Helpers, characteristic bi-Lipschitz bijectivity, and $L^2$ pullback -/

private theorem ae_unitAddCircle_of_ae_Ioc'' {P : UnitAddCircle → Prop}
    (h : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Ioc 0 (0 + 1)), P (t : UnitAddCircle)) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), P x := by
  filter_upwards [((measurePreserving_subtype_coe measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc 1)).quasiMeasurePreserving.ae h] with x hx
  simpa [AddCircle.coe_equivIoc] using hx

private theorem contDiff_iteratedDeriv_nat'' {j m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + j : ℕ) f) : ContDiff ℝ m (iteratedDeriv j f) := by
  have hc (i : ℕ) : iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
    ext x; simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  exact ⟨fun i _ ↦ hc i ▸ hf.1 (i + j) (by omega), fun i _ ↦ hc i ▸ hf.2 (i + j) (by omega)⟩

private theorem memLp_mul_of_memLp_top_le' {p : ℝ≥0∞} (hp : 0 < p) {u v : UnitAddCircle → ℝ}
    {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hu : MemLp u ∞ (volume : Measure UnitAddCircle))
    (hv : MemLp v p (volume : Measure UnitAddCircle)) (h1 : lpNormT ∞ u ≤ Mu)
    (h2 : lpNormT p v ≤ Mv) : MemLp (fun x ↦ u x * v x) p (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ u x * v x) ≤ Mu * Mv := by
  have he := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (μ := (volume : Measure UnitAddCircle))
    (φ := u) (f := v) p hp
  refine ⟨memLp_iff.mpr (he.trans_lt (ENNReal.mul_lt_top (memLp_iff.mp hu) (memLp_iff.mp hv))), ?_⟩
  rw [lpNormT_def, ← toReal_eLpNorm] at h1 h2 ⊢
  exact ((ENNReal.toReal_mono (ENNReal.mul_ne_top (memLp_iff.mp hu).ne (memLp_iff.mp hv).ne)
    he).trans_eq ENNReal.toReal_mul).trans (mul_le_mul h1 h2 ENNReal.toReal_nonneg hMu)

private theorem memLp_finset_sum' {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι)
    {f : ι → UnitAddCircle → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lpNormT p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha' := hf a (Finset.mem_insert_self a t)
      rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x by
        ext x; exact Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨ha'.add ht.1, (lpNormT_add_le hp ha').trans (by linarith [ht.2])⟩

private theorem contDiff_approxCharLift {s : ℕ} (hs : 1 ≤ s) {dt : ℝ} {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) :
    ContDiff ℝ (s - 1 : ℕ) (approxCharLift dt (f ∘ w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact (show approxCharLift dt (f ∘ w) = fun x ↦ x - (f ∘ periodicLift w) x * dt by
    ext x; simp [approxCharLift_apply, periodicLift_apply]) ▸ contDiff_id.sub (((memWInftyR_succ_iff
    m f |>.mp hf).1.comp (contDiff_periodicLift_of_memPeriodicHs hs hw)).mul contDiff_const)

private theorem hasDerivAt_comp_periodicLift {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) (r : ℝ) :
    HasDerivAt (f ∘ periodicLift w)
      (deriv f (w (r : UnitAddCircle)) * periodicDeriv w (r : UnitAddCircle)) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hf1 : ContDiff ℝ 1 f :=
    ((memWInftyR_succ_iff m f).mp hf).1.of_le (by exact_mod_cast (by omega : 1 ≤ m))
  have hw1 : ContDiff ℝ 1 (periodicLift w) := (contDiff_periodicLift_of_memPeriodicHs
    (by omega : 1 ≤ m + 1) hw).of_le (by exact_mod_cast (by omega : 1 ≤ m))
  simpa [periodicLift_apply, periodicDeriv_coe] using ((hf1.differentiable
    one_ne_zero _).hasDerivAt).comp r ((hw1.differentiable one_ne_zero _).hasDerivAt)

private theorem hasDerivAt_approxCharLift {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) (x : ℝ) : HasDerivAt
    (approxCharLift dt (f ∘ w)) (1 - deriv f (w (x : UnitAddCircle)) * periodicDeriv w
      (x : UnitAddCircle) * dt) x := (show (id - fun y ↦ (f ∘ periodicLift w) y * dt) =
    approxCharLift dt (f ∘ w) by ext r; simp [approxCharLift_apply, periodicLift_apply]) ▸
    (hasDerivAt_id x).sub ((hasDerivAt_comp_periodicLift hs hf hw x).mul_const dt)

/-- Pointwise derivative bounds $1 - a \le \partial_x X_{\Delta t}^1[f \circ w](x) \le 1 + a$
and $1/2 \le \partial_x X_{\Delta t}^1[f \circ w](x) \le 3/2$ under CFL. -/
theorem deriv_approxCharLift_bounds {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (x : ℝ) :
    (1 - dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ deriv (approxCharLift dt (f ∘ w)) x ∧
      deriv (approxCharLift dt (f ∘ w)) x ≤ 1 + dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w)
    ∧ (1 / 2 ≤ deriv (approxCharLift dt (f ∘ w)) x ∧
      deriv (approxCharLift dt (f ∘ w)) x ≤ 3 / 2) := by
  rw [(hasDerivAt_approxCharLift hs hf hw x).deriv]
  have h1 := iteratedDeriv_one (f := f) ▸
    abs_iteratedDeriv_le_wInftySeminormR (by omega : 1 < s) hf (w (x : UnitAddCircle))
  have h2 : |periodicDeriv w (x : UnitAddCircle)| ≤ sobolevSeminormT 1 ∞ w :=
    periodicDeriv_def w ▸ sobolevSeminormT_def 1 ∞ w ▸ abs_le_lpNormT_top_of_continuous
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : 1 < s) hw) _
  have hprod : |deriv f (w (x : UnitAddCircle)) * periodicDeriv w (x : UnitAddCircle) * dt| ≤
      dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt0]; exact (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (abs_nonneg _) (wInftySeminormR_nonneg 1 f)) hdt0).trans_eq (by ring)
  obtain ⟨_, _⟩ := abs_le.mp hprod; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Strict monotonicity of `approxCharLift dt (f ∘ w)` under the CFL bound. -/
theorem strictMono_approxCharLift {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    StrictMono (approxCharLift dt (f ∘ w)) :=
  strictMono_of_hasDerivAt_pos (fun x ↦ hasDerivAt_approxCharLift hs hf hw x) fun x ↦ by
    have h := (deriv_approxCharLift_bounds hs hdt0 hf hw hcfl x).2.1
    rw [(hasDerivAt_approxCharLift hs hf hw x).deriv] at h; linarith

/-- Bijectivity of `approxCharLift dt (f ∘ w) : ℝ → ℝ` under the CFL bound. -/
theorem bijective_approxCharLift {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    Function.Bijective (approxCharLift dt (f ∘ w)) := by
  refine ⟨(strictMono_approxCharLift hs hdt0 hf hw hcfl).injective, fun y ↦ ?_⟩
  set F := approxCharLift dt (f ∘ w); set n : ℤ := ⌈|y - F 0|⌉ + 1
  have hper (k : ℤ) : F k = F 0 + k := by
    simpa [F] using AddCircle.lift_add_int_mul (approxCharLift_add_one dt (f ∘ w)) 0 k
  have habs := abs_le.mp (show |y - F 0| ≤ (n : ℝ) by
    dsimp [n]; push_cast; linarith [Int.le_ceil |y - F 0|])
  have h0m := hper (-n); push_cast at h0m; have h0p := hper n
  have := Int.ceil_nonneg (abs_nonneg (y - F 0))
  exact (intermediate_value_Icc (by exact_mod_cast (by omega : -n ≤ n) : (-(n : ℝ)) ≤ n)
    (contDiff_approxCharLift (by omega) hf hw).continuous.continuousOn
    ⟨by linarith [habs.1], by linarith [habs.2]⟩).imp fun _ h ↦ h.2

/-- Bijectivity of `approxChar dt (f ∘ w) : UnitAddCircle → UnitAddCircle`. -/
theorem bijective_approxChar_of_cfl {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    Function.Bijective (approxChar dt (f ∘ w)) :=
  AddCircle.bijective_of_lift (strictMono_approxCharLift hs hdt0 hf hw hcfl)
    (contDiff_approxCharLift (by omega) hf hw).continuous
    (fun x ↦ approxCharLift_add_one dt (f ∘ w) x) (fun x ↦ (coe_approxCharLift dt (f ∘ w) x).symm)

private theorem eLpNorm_comp_approxChar_add_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ} {dt : ℝ}
    {w φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) (c : UnitAddCircle)
    {lb : ℝ} (hlb0 : 0 < lb) (hlb : ∀ x : ℝ,
      lb ≤ 1 - deriv f (w (x : UnitAddCircle)) * periodicDeriv w (x : UnitAddCircle) * dt) :
    eLpNorm (fun x ↦ φ (approxChar dt (f ∘ w) x + c)) 2 (volume : Measure UnitAddCircle) ≤
      ((ENNReal.ofReal lb)⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal) *
        eLpNorm (fun y ↦ φ (y + c)) 2 (volume : Measure UnitAddCircle) :=
  eLpNorm_comp_le_of_map_le_smul (g := fun y ↦ φ (y + c))
    (AddCircle.continuous_of_lift (contDiff_approxCharLift (by omega) hf hw).continuous
      fun x ↦ (coe_approxCharLift dt (f ∘ w) x).symm).measurable.aemeasurable
    (AddCircle.map_volume_le_of_lift (fun x ↦ hasDerivAt_approxCharLift hs hf hw x)
      (fun x ↦ approxCharLift_add_one dt (f ∘ w) x)
      (fun x ↦ (coe_approxCharLift dt (f ∘ w) x).symm) hlb0 hlb) 2

/-- Shifted characteristic composition preserves $L^2(\mathbb{T})$ membership. -/
theorem memLp_two_comp_approxChar_add {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {w φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (c : UnitAddCircle)
    (hφ : MemLp φ 2 (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ φ (approxChar dt (f ∘ w) x + c)) 2 (volume : Measure UnitAddCircle) :=
  memLp_iff.mpr ((eLpNorm_comp_approxChar_add_le hs hf hw c (φ := φ)
    (by norm_num : (0 : ℝ) < 1 / 2) fun x ↦ by
      have hbd := (deriv_approxCharLift_bounds hs hdt0 hf hw hcfl x).2.1
      rwa [(hasDerivAt_approxCharLift hs hf hw x).deriv] at hbd).trans_lt
    (ENNReal.mul_lt_top (by simp [ENNReal.rpow_lt_top_of_nonneg])
      (memLp_iff.mp ((memLp_translate_iff φ c).mpr hφ))))

/-- Composition with `approxChar dt (f ∘ w)` preserves $L^2(\mathbb{T})$. -/
theorem memLp_two_comp_approxChar {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ}
    {w φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (hφ : MemLp φ 2 (volume : Measure UnitAddCircle)) :
    MemLp (φ ∘ approxChar dt (f ∘ w)) 2 (volume : Measure UnitAddCircle) := by
  simpa only [Function.comp_def, add_zero] using
    memLp_two_comp_approxChar_add hs hdt0 hf hw hcfl 0 hφ

/-- Shifted $L^2(\mathbb{T})$ Jacobian bound. -/
theorem lpNormT_two_comp_approxChar_add_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {w φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (c : UnitAddCircle)
    (hφ : MemLp φ 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 (fun x ↦ φ (approxChar dt (f ∘ w) x + c)) ≤
      (1 + 2 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w) * lpNormT 2 φ := by
  set a := dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w
  have ha0 : 0 ≤ a := by positivity [wInftySeminormR_nonneg 1 f, sobolevSeminormT_nonneg 1 ∞ w]
  have h1a : 0 < 1 - a := by linarith
  have he := eLpNorm_comp_approxChar_add_le hs hf hw c (φ := φ) h1a fun x ↦ by
    have h := (deriv_approxCharLift_bounds hs hdt0 hf hw hcfl x).1.1
    rwa [(hasDerivAt_approxCharLift hs hf hw x).deriv] at h
  have hinv : (Real.sqrt (1 - a))⁻¹ ≤ 1 + 2 * a := by
    rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr h1a)]
    have : 1 ≤ (Real.sqrt (1 - a) * (1 + 2 * a)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1a.le]; nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - a)) (by linarith : 0 ≤ 1 + 2 * a)]
  have hrpow : ((ENNReal.ofReal (1 - a))⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal).toReal =
      (Real.sqrt (1 - a))⁻¹ := by
    rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← ENNReal.toReal_rpow,
      ← ENNReal.ofReal_inv_of_pos h1a, ENNReal.toReal_ofReal (by positivity),
      Real.inv_rpow h1a.le, Real.sqrt_eq_rpow]
  rw [← lpNormT_translate 2 φ c, lpNormT_def, lpNormT_def, ← toReal_eLpNorm, ← toReal_eLpNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h1a).ne')).ne
      (memLp_iff.mp ((memLp_translate_iff φ c).mpr hφ)).ne) he).trans ?_
  rw [ENNReal.toReal_mul, hrpow]; exact mul_le_mul_of_nonneg_right
    (by simpa [a, mul_assoc] using hinv) ENNReal.toReal_nonneg

/-- $L^2(\mathbb{T})$ Jacobian bound:
$\|\phi \circ X_{\Delta t}^1[f \circ w]\|_{0,2} \le
(1 + 2 \Delta t |f|_{1,\infty} |w|_{1,\infty}) \|\phi\|_{0,2}$. -/
theorem lpNormT_two_comp_approxChar_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {w φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (hφ : MemLp φ 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 (φ ∘ approxChar dt (f ∘ w)) ≤
      (1 + 2 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w) * lpNormT 2 φ := by
  simpa only [Function.comp_def, add_zero] using
    lpNormT_two_comp_approxChar_add_le hs hdt0 hf hw hcfl 0 hφ

/-! ### 2. Weak Faà di Bruno formula and $H^s(\mathbb{T})$ closure under `approxChar` -/

private theorem iteratedDeriv_approxCharLift_of_le {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {dt : ℝ} {u : UnitAddCircle → ℝ} (hu : ContDiff ℝ m (periodicLift u)) (r : ℝ) :
    iteratedDeriv j (approxCharLift dt u) r =
      (if j = 1 then (1 : ℝ) else 0) - dt * iteratedDeriv j (periodicLift u) r := by
  have hid : iteratedDeriv j (fun t : ℝ ↦ t ^ 1) r = if j = 1 then 1 else 0 := by
    rw [iteratedDeriv_pow]; rcases eq_or_lt_of_le hj1 with rfl | hgt
    · simp
    · simp [show j ≠ 1 by omega, Nat.descFactorial_of_lt hgt]
  have hc1 : ContDiff ℝ j (fun t : ℝ ↦ t ^ 1) := contDiff_id.pow 1
  rw [show approxCharLift dt u = (fun t : ℝ ↦ t ^ 1) - fun t : ℝ ↦ dt * periodicLift u t by
      ext t; simp [approxCharLift_apply, periodicLift_apply, mul_comm],
    iteratedDeriv_sub hc1.contDiffAt
      ((contDiff_const.mul (hu.of_le (by exact_mod_cast hjm))).contDiffAt),
    hid, iteratedDeriv_const_mul_field]

private theorem continuous_bellPoly_char {s k : ℕ} (hk : 2 ≤ k) (hks : k ≤ s) (dt : ℝ)
    {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) : Continuous (fun x ↦ bellPoly s k
      (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)) := by
  rw [show (fun x ↦ bellPoly s k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) -
        dt * periodicIteratedDeriv j u x)) = fun x ↦ ∑ α ∈ bellIndices s k, bellCoeff s α *
      ∏ j : Fin s, ((if j.1 + 1 = 1 then (1 : ℝ) else 0) -
        dt * periodicIteratedDeriv (j.1 + 1) u x) ^ α j by ext x; simp [bellPoly_def]]
  refine continuous_finsetSum (bellIndices s k) fun α hα ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
  rcases eq_or_ne (α j) 0 with h0 | hne; · simp only [h0, pow_zero]; exact continuous_const
  · have : j.1 + 1 ≤ s - k + 1 := by
      by_contra hgt; push Not at hgt; exact hne (apply_eq_zero_of_mem_bellIndices_of_lt hα hgt)
    exact (continuous_const.sub (continuous_const.mul
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : j.1 + 1 < s) hu))).pow _

private theorem memPeriodicHs_and_ae_comp_approxChar {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    MemPeriodicHs s (v ∘ approxChar dt (f ∘ w)) ∧
      (periodicIteratedDeriv s (v ∘ approxChar dt (f ∘ w)) =ᵐ[volume]
        fun x ↦ ∑ k ∈ Finset.Icc 1 s,
          periodicIteratedDeriv k v (approxChar dt (f ∘ w) x) * bellPoly s k (fun j ↦
            (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j (f ∘ w) x)) := by
  set u := f ∘ w; have hu := MemPeriodicHs.comp_memWInftyR hs hf hw
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  obtain ⟨hv_cd, hv_ac, _⟩ := (memPeriodicHs_succ_iff m v).mp hv
  obtain ⟨hu_cd, hu_ac, hu_lp⟩ := (memPeriodicHs_succ_iff m u).mp hu
  let G := periodicLift v; let H := approxCharLift dt u
  have hHm := contDiff_approxCharLift (dt := dt) (by omega : 1 ≤ m + 1) hf hw
  have hH_mono : Monotone H := (strictMono_approxCharLift hs hdt0 hf hw hcfl).monotone
  have hu01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hHm_eq : iteratedDeriv m H = fun t ↦ (if m = 1 then (1 : ℝ) else 0) -
      dt * iteratedDeriv m (periodicLift u) t :=
    funext fun t ↦ iteratedDeriv_approxCharLift_of_le (by omega) le_rfl hu_cd t
  have hHae : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 (0 + 1)),
      HasDerivAt (iteratedDeriv m H) (iteratedDeriv (m + 1) H t) t ∧
        iteratedDeriv (m + 1) H t = -dt * iteratedDeriv (m + 1) (periodicLift u) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hu_ac 0 1 zero_le_one).ae_differentiableAt] with t ht htI
    have hd : HasDerivAt (iteratedDeriv m H) (-dt * iteratedDeriv (m + 1) (periodicLift u) t) t :=
      hHm_eq ▸ ((hasDerivAt_const t _).sub ((ht (hu01 ▸
        ⟨htI.1.le, by linarith [htI.2]⟩)).hasDerivAt.const_mul dt)).congr_deriv
        (by rw [← iteratedDeriv_succ]; ring)
    exact ⟨by rwa [iteratedDeriv_succ, hd.deriv], by rw [iteratedDeriv_succ, hd.deriv]⟩
  have hG_ac (k : ℕ) (hk : k ∈ Finset.Icc 1 m) (c d : ℝ) (hcd : c ≤ d) :
      AbsolutelyContinuousOnInterval (iteratedDeriv k G) c d := by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | _; · exact hv_ac c d hcd
    exact (contDiff_iteratedDeriv_nat'' (hv_cd.of_le (by exact_mod_cast (by omega : 1 + k ≤ m)))
      ).contDiffOn.absolutelyContinuousOnInterval
  have hH_ac1 (a b : ℝ) := (hHm.of_le (by exact_mod_cast (by omega : 1 ≤ m))).contDiffOn
    |>.absolutelyContinuousOnInterval (a := a) (b := b)
  have hmap {a b : ℝ} (hab : a ≤ b) : MapsTo H (uIcc a b) (uIcc (H a) (H b)) := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht; rw [uIcc_of_le (hH_mono hab)]; exact ⟨hH_mono ht.1, hH_mono ht.2⟩
  obtain ⟨hac, hae_GH⟩ := iteratedDeriv_comp_weak_faaDiBruno (by omega) hv_cd hHm (fun a b hab ↦
      hHm_eq ▸ contDiffOn_const.absolutelyContinuousOnInterval.sub ((hu_ac a b hab).const_mul dt))
    (hHae.mono fun _ h ↦ h.1) (fun k hk a b hab ↦ (hG_ac k hk (H a) (H b)
      (hH_mono hab)).comp_monotoneOn (hH_ac1 a b) (hH_mono.monotoneOn _) (hmap hab)) fun k hk ↦ by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hG_ac k hk (H 0) (H 1) (hH_mono zero_le_one)).ae_hasDerivAt_comp_of_monotoneOn
      (hH_ac1 0 1) zero_le_one (hH_mono.monotoneOn _) (hu01 ▸ hmap zero_le_one)] with t ht htI
    have hd := ht (hu01 ▸ ⟨htI.1.le, by linarith [htI.2]⟩)
    rwa [smul_eq_mul, mul_comm, ← iteratedDeriv_succ, ← iteratedDeriv_one] at hd
  have hlift_c : periodicLift (v ∘ approxChar dt u) = G ∘ H := by ext r; simp [G, H]
  let term : ℕ → UnitAddCircle → ℝ := fun k x ↦ periodicIteratedDeriv k v (approxChar dt u x) *
    bellPoly (m + 1) k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)
  have hae_T : periodicIteratedDeriv (m + 1) (v ∘ approxChar dt u) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 (m + 1), term k x := by
    apply ae_unitAddCircle_of_ae_Ioc''; filter_upwards [hae_GH, hHae] with r hr_GH hr_H
    rw [periodicIteratedDeriv_coe, hlift_c, hr_GH]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [term]; rw [show iteratedDeriv k G (H r) = periodicIteratedDeriv k v (approxChar dt u ↑r)
      by dsimp [G, H]; rw [← coe_approxCharLift, periodicIteratedDeriv_coe]]
    congr 1; rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | _
    · rw [bellJet_one (by omega), bellPoly_one (by omega), hr_H.2, periodicIteratedDeriv_coe]
      simp [show m ≠ 0 by omega]
    · rw [bellJet_apply]; exact bellPoly_congr fun j hj1 _ ↦ by
        rw [iteratedDeriv_approxCharLift_of_le hj1 (by omega) hu_cd r, periodicIteratedDeriv_coe]
  have hXc := AddCircle.continuous_of_lift hHm.continuous fun r ↦ (coe_approxCharLift dt u r).symm
  have hsum := (memLp_finset_sum' one_le_two (Finset.Icc 1 (m + 1)) (f := term) fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact (show term 1 = fun x ↦ periodicIteratedDeriv 1 v (approxChar dt u x) *
        (-dt * periodicIteratedDeriv (m + 1) u x) by
          ext x; dsimp [term]; rw [bellPoly_one (by omega)]; simp [show m ≠ 0 by omega]) ▸
        (memLp_mul_of_memLp_top_le' zero_lt_two (lpNormT_nonneg ∞ _)
          (memLp_top_unitAddCircle_of_continuous ((continuous_periodicIteratedDeriv_of_memPeriodicHs
            (by omega : 1 < m + 1) hv).comp hXc)) (hu_lp.const_mul (-dt)) le_rfl le_rfl).1
    · exact (show term k = fun x ↦ bellPoly (m + 1) k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) -
          dt * periodicIteratedDeriv j u x) * periodicIteratedDeriv k v (approxChar dt u x) by
        ext x; dsimp [term]; ring) ▸ (memLp_mul_of_memLp_top_le' zero_lt_two (lpNormT_nonneg ∞ _)
        (memLp_top_unitAddCircle_of_continuous (continuous_bellPoly_char hk2 hkm dt hu))
        (memLp_two_comp_approxChar hs hdt0 hf hw hcfl (hv.memLp_periodicIteratedDeriv hkm))
        le_rfl le_rfl).1).1
  exact ⟨(memPeriodicHs_succ_iff m _).mpr ⟨hlift_c ▸ hv_cd.comp hHm, fun a b hab ↦
    hlift_c ▸ hac a b hab, hsum.ae_eq hae_T.symm⟩, hae_T⟩

/-- Almost-everywhere weak Faà di Bruno formula for
$\partial_x^s (v \circ X_{\Delta t}^1[f \circ w])$. -/
theorem periodicIteratedDeriv_comp_approxChar_ae {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    periodicIteratedDeriv s (v ∘ approxChar dt (f ∘ w)) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 s,
        periodicIteratedDeriv k v (approxChar dt (f ∘ w) x) * bellPoly s k (fun j ↦
          (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j (f ∘ w) x) :=
  (memPeriodicHs_and_ae_comp_approxChar hs hdt0 hf hv hw hcfl).2

/-- Weak Faà di Bruno formula for $x \mapsto v(X_{\Delta t}^1[f \circ w](x) + c)$. -/
theorem periodicIteratedDeriv_comp_approxChar_add_ae {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (c : UnitAddCircle) :
    periodicIteratedDeriv s (fun x ↦ v (approxChar dt (f ∘ w) x + c)) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 s,
        periodicIteratedDeriv k v (approxChar dt (f ∘ w) x + c) * bellPoly s k (fun j ↦
          (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j (f ∘ w) x) := by
  filter_upwards [periodicIteratedDeriv_comp_approxChar_ae hs hdt0 hf (hv.translate c) hw hcfl]
    with x hx; simpa [Function.comp_def, periodicIteratedDeriv_translate_unit] using hx

/-- Composition with `approxChar dt (f ∘ w)` preserves $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.comp_approxChar {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    MemPeriodicHs s (v ∘ approxChar dt (f ∘ w)) :=
  (memPeriodicHs_and_ae_comp_approxChar hs hdt0 hf hv hw hcfl).1

/-- Shifted characteristic composition preserves $H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.comp_approxChar_add {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (c : UnitAddCircle) : MemPeriodicHs s (fun x ↦ v (approxChar dt (f ∘ w) x + c)) :=
  (hv.translate c).comp_approxChar hs hdt0 hf hw hcfl

/-- Periodic-flux specialization of `MemPeriodicHs.comp_approxChar`. -/
theorem MemPeriodicHs.comp_approxChar_periodic {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    MemPeriodicHs s (v ∘ approxChar dt (periodicLift f ∘ w)) :=
  hv.comp_approxChar hs hdt0 (memWInftyR_periodicLift hf) hw (by simpa using hcfl)

/-- Periodic-flux specialization of `MemPeriodicHs.comp_approxChar_add`. -/
theorem MemPeriodicHs.comp_approxChar_add_periodic {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (c : UnitAddCircle) : MemPeriodicHs s (fun x ↦ v (approxChar dt (periodicLift f ∘ w) x + c)) :=
  hv.comp_approxChar_add hs hdt0 (memWInftyR_periodicLift hf) hw (by simpa using hcfl) c

/-! ### 3. Polynomial $H^s(\mathbb{T})$ and weighted stability -/

private noncomputable def charCompG (Rf Rw : ℝ) : ℝ := 4 * (1 + Rf ^ 2) * (1 + Rw ^ 2)
private noncomputable def charCompBs (s : ℕ) (Rf Rw : ℝ) : ℝ :=
  let c1 := 2 * compHsBoundPoly s Rw * (1 + Rf ^ 2)
  let atop := (2 : ℝ) ^ s * (1 + 2 * (1 + Rf ^ 2) * (1 + Rw ^ 2)) ^ s
  c1 + (∑ k ∈ Finset.Icc 2 (s - 1), 2 * bellPoly s k (fun _ ↦ 1) * (1 + c1) ^ k) +
    (charCompG Rf Rw + atop + charCompG Rf Rw * atop)

private theorem charCompG_pos (Rf Rw : ℝ) : 0 < charCompG Rf Rw := by dsimp [charCompG]; positivity
private theorem charCompBs_nonneg (s : ℕ) (Rf Rw : ℝ) : 0 ≤ charCompBs s Rf Rw := by
  have := (compHsBoundPoly_pos s Rw).le; have := (charCompG_pos Rf Rw).le
  have : 0 ≤ ∑ k ∈ Finset.Icc 2 (s - 1), 2 * bellPoly s k (fun _ ↦ 1) *
      (1 + 2 * compHsBoundPoly s Rw * (1 + Rf ^ 2)) ^ k :=
    Finset.sum_nonneg fun k _ ↦ by have := bellPoly_const_nonneg s k zero_le_one; positivity
  dsimp [charCompBs]; positivity

/-- Explicit positive monotone polynomial $C_{\mathrm{P}5}(\|f\|_{s,\infty}, \|w\|_{s,2,*})$
for characteristic composition stability in $H^s(\mathbb{T})$. -/
noncomputable def charCompBoundPoly (s : ℕ) (Rf Rw : ℝ) : ℝ := charCompG Rf Rw + charCompBs s Rf Rw

/-- Unfolding identity for `charCompBoundPoly`. -/
theorem charCompBoundPoly_def (s : ℕ) (Rf Rw : ℝ) :
    charCompBoundPoly s Rf Rw = 4 * (1 + Rf ^ 2) * (1 + Rw ^ 2) +
      (2 * compHsBoundPoly s Rw * (1 + Rf ^ 2) + (∑ k ∈ Finset.Icc 2 (s - 1), 2 * bellPoly s k
        (fun _ ↦ 1) * (1 + 2 * compHsBoundPoly s Rw * (1 + Rf ^ 2)) ^ k) + (4 * (1 + Rf ^ 2) *
        (1 + Rw ^ 2) + (2 : ℝ) ^ s * (1 + 2 * (1 + Rf ^ 2) * (1 + Rw ^ 2)) ^ s + 4 * (1 + Rf ^ 2)
        * (1 + Rw ^ 2) * ((2 : ℝ) ^ s * (1 + 2 * (1 + Rf ^ 2) * (1 + Rw ^ 2)) ^ s))) := by rfl

/-- Strict positivity of `charCompBoundPoly`. -/
theorem charCompBoundPoly_pos (s : ℕ) (Rf Rw : ℝ) : 0 < charCompBoundPoly s Rf Rw :=
  add_pos_of_pos_of_nonneg (charCompG_pos Rf Rw) (charCompBs_nonneg s Rf Rw)

/-- Monotonicity of `charCompBoundPoly` on $[0, \infty)^2$. -/
theorem charCompBoundPoly_mono (s : ℕ) {Rf₁ Rf₂ Rw₁ Rw₂ : ℝ} (_hRf : 0 ≤ Rf₁) (hf : Rf₁ ≤ Rf₂)
    (hRw : 0 ≤ Rw₁) (hw : Rw₁ ≤ Rw₂) :
    charCompBoundPoly s Rf₁ Rw₁ ≤ charCompBoundPoly s Rf₂ Rw₂ := by
  have := compHsBoundPoly_mono s hRw hw; have := (compHsBoundPoly_pos s Rw₁).le
  have := (compHsBoundPoly_pos s Rw₂).le; have : 1 + Rf₁ ^ 2 ≤ 1 + Rf₂ ^ 2 := by nlinarith
  have : 1 + Rw₁ ^ 2 ≤ 1 + Rw₂ ^ 2 := by nlinarith
  have : charCompG Rf₁ Rw₁ ≤ charCompG Rf₂ Rw₂ := by dsimp [charCompG]; gcongr
  have := (charCompG_pos Rf₁ Rw₁).le; have := (charCompG_pos Rf₂ Rw₂).le
  have hcm : (∑ k ∈ Finset.Icc 2 (s - 1), 2 * bellPoly s k (fun _ ↦ 1) * (1 + 2 *
      compHsBoundPoly s Rw₁ * (1 + Rf₁ ^ 2)) ^ k) ≤ ∑ k ∈ Finset.Icc 2 (s - 1), 2 * bellPoly s k
      (fun _ ↦ 1) * (1 + 2 * compHsBoundPoly s Rw₂ * (1 + Rf₂ ^ 2)) ^ k :=
    Finset.sum_le_sum fun k _ ↦ by
      have := bellPoly_const_nonneg s k zero_le_one
      have : 0 ≤ 1 + 2 * compHsBoundPoly s Rw₁ * (1 + Rf₁ ^ 2) := by positivity
      gcongr
  dsimp [charCompBoundPoly, charCompBs]; gcongr

/-- Bivariate `MvPolynomial (Fin 2) ℝ` representing `charCompBoundPoly`. -/
noncomputable def charCompMvPoly (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let sq0 := 1 + (MvPolynomial.X 0) ^ 2; let sq1 := 1 + (MvPolynomial.X 1) ^ 2
  let g := MvPolynomial.C 4 * sq0 * sq1; let c1 := MvPolynomial.C 2 * (1 + sq1 +
    ∑ k ∈ Finset.Icc 2 s, MvPolynomial.C (bellPoly s k (fun _ ↦ 1)) * sq1 ^ k) * sq0
  let cmid := ∑ k ∈ Finset.Icc 2 (s - 1), MvPolynomial.C (2 * bellPoly s k (fun _ ↦ 1)) *
    (1 + c1) ^ k
  let atop := MvPolynomial.C ((2 : ℝ) ^ s) * (1 + MvPolynomial.C 2 * sq0 * sq1) ^ s
  g + (c1 + cmid + (g + atop + g * atop))

private theorem eval_charCompMvPoly (s : ℕ) (Rf Rw : ℝ) :
    MvPolynomial.eval ![Rf, Rw] (charCompMvPoly s) = charCompBoundPoly s Rf Rw := by
  rw [charCompMvPoly, charCompBoundPoly_def, compHsBoundPoly_def]
  simp only [map_add, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Polynomial representation certificate for `charCompBoundPoly`. -/
theorem charCompBoundPoly_eq_mvPolynomial (s : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, (∀ Rf Rw : ℝ, 0 < MvPolynomial.eval ![Rf, Rw] P) ∧
      ∀ Rf Rw : ℝ, charCompBoundPoly s Rf Rw = MvPolynomial.eval ![Rf, Rw] P :=
  ⟨charCompMvPoly s, fun Rf Rw ↦ eval_charCompMvPoly s Rf Rw ▸ charCompBoundPoly_pos s Rf Rw,
    fun Rf Rw ↦ (eval_charCompMvPoly s Rf Rw).symm⟩

/-- Trivariate `MvPolynomial (Fin 3) ℝ` representing `charCompWeightedPoly`. -/
noncomputable def charCompWeightedMvPoly (s : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (2 + (MvPolynomial.X 0) ^ 2) * MvPolynomial.rename Fin.succ (charCompMvPoly s)

/-- Explicit positive monotone polynomial $C_{\mathrm{P}6}(C_{\Delta 1}, \|f\|_{s,\infty},
\|w\|_{s,2,*})$ for weighted $H^s(\mathbb{T})$ stability. -/
noncomputable def charCompWeightedPoly (s : ℕ) (CΔ1 Rf Rw : ℝ) : ℝ :=
  (2 + CΔ1 ^ 2) * charCompBoundPoly s Rf Rw

/-- Unfolding identity for `charCompWeightedPoly`. -/
theorem charCompWeightedPoly_def (s : ℕ) (CΔ1 Rf Rw : ℝ) :
    charCompWeightedPoly s CΔ1 Rf Rw = (2 + CΔ1 ^ 2) * charCompBoundPoly s Rf Rw := by rfl

/-- Strict positivity of `charCompWeightedPoly`. -/
theorem charCompWeightedPoly_pos (s : ℕ) (CΔ1 Rf Rw : ℝ) : 0 < charCompWeightedPoly s CΔ1 Rf Rw :=
  mul_pos (by positivity) (charCompBoundPoly_pos s Rf Rw)

/-- Monotonicity of `charCompWeightedPoly` on $[0, \infty)^3$. -/
theorem charCompWeightedPoly_mono (s : ℕ) {C₁ C₂ Rf₁ Rf₂ Rw₁ Rw₂ : ℝ} (_hC : 0 ≤ C₁)
    (hCC : C₁ ≤ C₂) (hRf : 0 ≤ Rf₁) (hf : Rf₁ ≤ Rf₂) (hRw : 0 ≤ Rw₁) (hw : Rw₁ ≤ Rw₂) :
    charCompWeightedPoly s C₁ Rf₁ Rw₁ ≤ charCompWeightedPoly s C₂ Rf₂ Rw₂ :=
  mul_le_mul (by nlinarith) (charCompBoundPoly_mono s hRf hf hRw hw)
    (charCompBoundPoly_pos s Rf₁ Rw₁).le (by positivity)

private theorem eval_charCompWeightedMvPoly (s : ℕ) (CΔ1 Rf Rw : ℝ) :
    MvPolynomial.eval ![CΔ1, Rf, Rw] (charCompWeightedMvPoly s) =
      charCompWeightedPoly s CΔ1 Rf Rw := by
  rw [charCompWeightedPoly_def, charCompWeightedMvPoly, map_mul, map_add, map_pow, map_ofNat,
    MvPolynomial.eval_X, MvPolynomial.eval_rename, show ((![CΔ1, Rf, Rw] : Fin 3 → ℝ) ∘
      Fin.succ) = ![Rf, Rw] by ext i; fin_cases i <;> rfl, eval_charCompMvPoly]
  simp [Matrix.cons_val_zero]

/-- Polynomial representation certificate for `charCompWeightedPoly`. -/
theorem charCompWeightedPoly_eq_mvPolynomial (s : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℝ, (∀ CΔ1 Rf Rw : ℝ, 0 < MvPolynomial.eval ![CΔ1, Rf, Rw] P) ∧
      ∀ CΔ1 Rf Rw : ℝ, charCompWeightedPoly s CΔ1 Rf Rw = MvPolynomial.eval ![CΔ1, Rf, Rw] P :=
  ⟨charCompWeightedMvPoly s, fun _ _ _ ↦ eval_charCompWeightedMvPoly s _ _ _ ▸
    charCompWeightedPoly_pos s _ _ _, fun _ _ _ ↦ (eval_charCompWeightedMvPoly s _ _ _).symm⟩

private theorem abs_periodicDeriv_comp_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    {w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hw : MemPeriodicHs s w) (x : UnitAddCircle) :
    |periodicIteratedDeriv 1 (f ∘ w) x| ≤ wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [periodicIteratedDeriv_coe, show periodicLift (f ∘ w) = f ∘ periodicLift w by
      ext t; simp [periodicLift_apply], iteratedDeriv_one,
    (hasDerivAt_comp_periodicLift hs hf hw r).deriv, abs_mul]
  exact mul_le_mul (iteratedDeriv_one (f := f) ▸ abs_iteratedDeriv_le_wInftySeminormR
      (by omega : 1 < s) hf (w (r : UnitAddCircle)))
    (periodicDeriv_def w ▸ sobolevSeminormT_def 1 ∞ w ▸ abs_le_lpNormT_top_of_continuous
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : 1 < s) hw) _)
    (abs_nonneg _) (wInftySeminormR_nonneg 1 f)

private theorem abs_periodicIteratedDeriv_le_two_hsStarNorm {m s : ℕ} (hms : m < s)
    {g : UnitAddCircle → ℝ} (hg : MemPeriodicHs s g) (x : UnitAddCircle) :
    |periodicIteratedDeriv m g x| ≤ 2 * hsStarNorm s g :=
  ((sobolevSeminormT_def m ∞ g ▸ abs_le_lpNormT_top_of_continuous
    (continuous_periodicIteratedDeriv_of_memPeriodicHs hms hg) x).trans
    (sobolevSeminormT_top_le_wInftyNormT (by omega : m ≤ s - 1) g)).trans
    (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hg)

private theorem lpNormT_two_and_sobolevSeminormT_comp_approxChar_le {s : ℕ} (hs : 2 ≤ s)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    lpNormT 2 (v ∘ approxChar dt (f ∘ w)) ≤
        (1 + charCompG (wInftyNormR s f) (hsStarNorm s w) * dt) * lpNormT 2 v ∧
      sobolevSeminormT s 2 (v ∘ approxChar dt (f ∘ w)) ≤ sobolevSeminormT s 2 v +
        charCompBs s (wInftyNormR s f) (hsStarNorm s w) * dt * hsStarNorm s v := by
  set Rf := wInftyNormR s f; set Rw := hsStarNorm s w; set Rv := hsStarNorm s v
  set u := f ∘ w; set X := approxChar dt u
  have hu := MemPeriodicHs.comp_memWInftyR hs hf hw; have hRv0 := hsStarNorm_nonneg s v
  have hprod : wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 2 * (1 + Rf ^ 2) * (1 + Rw ^ 2) :=
    (mul_le_mul ((wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s) f).trans
        (by nlinarith [sq_nonneg Rf] : Rf ≤ 1 + Rf ^ 2))
      (((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) w).trans
        (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hw)).trans
        (by nlinarith [sq_nonneg Rw] : 2 * Rw ≤ 2 * (1 + Rw ^ 2)))
      (sobolevSeminormT_nonneg 1 ∞ w) (by positivity)).trans_eq (by ring)
  set Gv := charCompG Rf Rw; set C1v := 2 * compHsBoundPoly s Rw * (1 + Rf ^ 2)
  set Av := (2 : ℝ) ^ s * (1 + 2 * (1 + Rf ^ 2) * (1 + Rw ^ 2)) ^ s
  have hG0 := (charCompG_pos Rf Rw).le; have hA0 : 0 ≤ Av := by dsimp [Av]; positivity
  have hC10 : 0 ≤ C1v := by have := (compHsBoundPoly_pos s Rw).le; dsimp [C1v]; positivity
  have h1G : 1 + 2 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 + Gv * dt := by
    have := mul_le_mul_of_nonneg_left hprod hdt0; dsimp [Gv, charCompG]; linarith
  refine ⟨(lpNormT_two_comp_approxChar_le hs hdt0 hf hw hcfl
    (by simpa using hv.memLp_periodicIteratedDeriv (Nat.zero_le s))).trans
    (mul_le_mul_of_nonneg_right h1G (lpNormT_nonneg 2 v)), ?_⟩
  have hu_bd : 2 * hsStarNorm s u ≤ C1v := by
    have := (hsStarNorm_comp_le hs hf hw).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg Rf] : Rf ≤ 1 + Rf ^ 2) (compHsBoundPoly_pos s Rw).le)
    dsimp [C1v]; linarith
  let term : ℕ → UnitAddCircle → ℝ := fun k x ↦ periodicIteratedDeriv k v (X x) *
    bellPoly s k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)
  have hmul (k : ℕ) (hk2 : 2 ≤ k) (hks : k ≤ s) {M : ℝ} (hM0 : 0 ≤ M) (hb : ∀ x, |bellPoly s k
      (fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)| ≤ M) :
      MemLp (term k) 2 (volume : Measure UnitAddCircle) ∧ lpNormT 2 (term k) ≤ M *
        ((1 + 2 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w) * sobolevSeminormT k 2 v) :=
    (show term k = fun x ↦ bellPoly s k (fun j ↦ (if j = 1 then (1 : ℝ) else 0) -
        dt * periodicIteratedDeriv j u x) * periodicIteratedDeriv k v (X x) by
      ext x; dsimp [term]; ring) ▸ memLp_mul_of_memLp_top_le' zero_lt_two hM0
      (memLp_top_unitAddCircle_of_continuous (continuous_bellPoly_char hk2 hks dt hu))
      (memLp_two_comp_approxChar hs hdt0 hf hw hcfl (hv.memLp_periodicIteratedDeriv hks))
      (lpNormT_top_le_of_forall_le hM0 hb) (sobolevSeminormT_def k 2 v ▸
        lpNormT_two_comp_approxChar_le hs hdt0 hf hw hcfl (hv.memLp_periodicIteratedDeriv hks))
  have ht1 : MemLp (term 1) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (term 1) ≤ C1v * dt * Rv := by
    have hXc := AddCircle.continuous_of_lift (contDiff_approxCharLift (by omega) hf hw).continuous
      fun r ↦ (coe_approxCharLift dt u r).symm
    have hsu : lpNormT 2 (fun x ↦ -dt * periodicIteratedDeriv s u x) ≤ dt * (C1v / 2) := by
      rw [lpNormT_const_smul, abs_neg, abs_of_nonneg hdt0, ← sobolevSeminormT_def s 2 u]
      exact mul_le_mul_of_nonneg_left
        ((sobolevSeminormT_le_hsStarNorm le_rfl hu).trans (by linarith)) hdt0
    obtain ⟨hm, hle⟩ := memLp_mul_of_memLp_top_le' zero_lt_two (mul_nonneg zero_le_two hRv0)
      (memLp_top_unitAddCircle_of_continuous ((continuous_periodicIteratedDeriv_of_memPeriodicHs
        (by omega : 1 < s) hv).comp hXc)) ((hu.memLp_periodicIteratedDeriv le_rfl).const_mul (-dt))
      (lpNormT_top_le_of_forall_le (mul_nonneg zero_le_two hRv0) fun x ↦
        abs_periodicIteratedDeriv_le_two_hsStarNorm (by omega) hv (X x)) hsu
    exact (show term 1 = fun x ↦ periodicIteratedDeriv 1 v (X x) *
        (-dt * periodicIteratedDeriv s u x) by
      ext x; dsimp [term]; rw [bellPoly_one (by omega)]; simp [show s ≠ 1 by omega]) ▸
      ⟨hm, hle.trans_eq (by ring)⟩
  have hts : MemLp (term s) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (term s) ≤ sobolevSeminormT s 2 v + (Gv + Av + Gv * Av) * dt * Rv := by
    have hbn : 0 ≤ 1 + Av * dt := add_nonneg zero_le_one (mul_nonneg hA0 hdt0)
    obtain ⟨hm, hle⟩ := hmul s hs le_rfl hbn fun x ↦ by
      dsimp [Av]; exact abs_bellPoly_self_char_le (by omega) hdt0 hdt1 (η := fun j ↦
        periodicIteratedDeriv j u x) (by simp) ((abs_periodicDeriv_comp_le hs hf hw x).trans hprod)
    have h12 : (1 + Av * dt) * (1 + Gv * dt) ≤ 1 + (Gv + Av + Gv * Av) * dt := by
      nlinarith [mul_nonneg hG0 hA0, mul_le_of_le_one_right hdt0 hdt1]
    have := hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1G (sobolevSeminormT_nonneg s 2 v)) hbn)
    have := mul_le_mul_of_nonneg_right h12 (sobolevSeminormT_nonneg s 2 v)
    have := mul_le_mul_of_nonneg_left (sobolevSeminormT_le_hsStarNorm le_rfl hv)
      (mul_nonneg (by positivity : 0 ≤ Gv + Av + Gv * Av) hdt0)
    exact ⟨hm, by linarith⟩
  have htmid : ∀ k ∈ Finset.Icc 2 (s - 1), MemLp (term k) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (term k) ≤ (2 * bellPoly s k (fun _ ↦ 1) * (1 + C1v) ^ k) * dt * Rv := fun k hk ↦ by
    obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    have hbn : 0 ≤ bellPoly s k (fun _ ↦ 1) * (1 + C1v) ^ k * dt := mul_nonneg
      (mul_nonneg (bellPoly_const_nonneg s k zero_le_one) (pow_nonneg (by linarith) k)) hdt0
    obtain ⟨hm, hle⟩ := hmul k hk2 (by omega) hbn fun x ↦ (abs_bellPoly_char_le hk2 hkm hdt0 hdt1
      hC10 (ξ := fun j ↦ (if j = 1 then (1 : ℝ) else 0) - dt * periodicIteratedDeriv j u x)
      (η := fun j ↦ periodicIteratedDeriv j u x) (by simp) (fun m hm2 _ ↦ by
        simp [show m ≠ 1 by omega]) fun m _ _ ↦ (abs_periodicIteratedDeriv_le_two_hsStarNorm
          (by omega) hu x).trans hu_bd).trans_eq (by rw [bellPoly_const s k (1 + C1v)])
    exact ⟨hm, (hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith :
      1 + 2 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 2) (sobolevSeminormT_le_hsStarNorm
      (by omega) hv) (sobolevSeminormT_nonneg k 2 v) zero_le_two) hbn)).trans_eq (by ring)⟩
  rw [sobolevSeminormT_def, lpNormT_def, ← toReal_eLpNorm, eLpNorm_congr_ae
    (periodicIteratedDeriv_comp_approxChar_ae hs hdt0 hf hv hw hcfl), toReal_eLpNorm, ← lpNormT_def]
  refine (memLp_finset_sum' one_le_two (Finset.Icc 1 s) fun k hk ↦ by
    obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk; rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact ht1.1
    · rcases eq_or_lt_of_le hks with rfl | _; · exact hts.1
      · exact (htmid k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩)).1).2.trans ?_
  rw [show Finset.Icc 1 s = insert 1 (insert s (Finset.Icc 2 (s - 1))) by ext k; simp; omega,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hms := Finset.sum_le_sum fun k hk ↦ (htmid k hk).2
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hms
  dsimp [charCompBs, Gv, C1v, Av] at hms ht1 hts ⊢; linarith [ht1.2, hts.2]

private theorem sqrt_pair_le_add_of_nonneg {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : c₁ ≤ a₁ + b₁) (h₂ : c₂ ≤ a₂ + b₂) :
    Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  set A := Real.sqrt (a₁ ^ 2 + a₂ ^ 2); set B := Real.sqrt (b₁ ^ 2 + b₂ ^ 2)
  have hA0 := Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2); have hB0 := Real.sqrt_nonneg (b₁ ^ 2 + b₂ ^ 2)
  have hA2 := Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + a₂ ^ 2)
  have hB2 := Real.sq_sqrt (by positivity : 0 ≤ b₁ ^ 2 + b₂ ^ 2)
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ A * B := by
    have : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow, hA2, hB2]; nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    by_cases h : 0 ≤ a₁ * b₁ + a₂ * b₂ <;> nlinarith [mul_nonneg hA0 hB0]
  rw [Real.sqrt_le_left (add_nonneg hA0 hB0)]
  nlinarith [pow_le_pow_left₀ hc₁ h₁ 2, pow_le_pow_left₀ hc₂ h₂ 2]

/-- Polynomial $H^s(\mathbb{T})$ stability of `v ∘ approxChar dt (f ∘ w)`. -/
theorem hsStarNorm_comp_approxChar_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsStarNorm s (v ∘ approxChar dt (f ∘ w)) ≤
      (1 + charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s w) * dt) * hsStarNorm s v := by
  set Gv := charCompG (wInftyNormR s f) (hsStarNorm s w); set Rv := hsStarNorm s v
  set Bv := charCompBs s (wInftyNormR s f) (hsStarNorm s w)
  have hG0 := (charCompG_pos (wInftyNormR s f) (hsStarNorm s w)).le
  have hB0 := charCompBs_nonneg s (wInftyNormR s f) (hsStarNorm s w)
  obtain ⟨hl2, hsemi⟩ :=
    lpNormT_two_and_sobolevSeminormT_comp_approxChar_le hs hdt0 hdt1 hf hv hw hcfl
  have hl2' : lpNormT 2 (v ∘ approxChar dt (f ∘ w)) ≤ lpNormT 2 v + Gv * dt * Rv := by
    have := (sobolevSeminormT_zero 2 v).symm.trans_le (sobolevSeminormT_le_hsStarNorm
      (Nat.zero_le s) hv); nlinarith [mul_nonneg hG0 hdt0]
  have hsq : Real.sqrt ((Gv * dt * Rv) ^ 2 + (Bv * dt * Rv) ^ 2) ≤ (Gv + Bv) * dt * Rv := by
    rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (add_nonneg hG0 hB0) hdt0)
      (hsStarNorm_nonneg s v))]; nlinarith [mul_nonneg hG0 hB0, sq_nonneg (dt * Rv)]
  have htri := (sqrt_pair_le_add_of_nonneg (lpNormT_nonneg 2 _) (sobolevSeminormT_nonneg s 2 _)
    hl2' hsemi).trans (add_le_add le_rfl hsq)
  rw [← hsStarNorm_def s (v ∘ approxChar dt (f ∘ w)), ← hsStarNorm_def s v] at htri
  exact htri.trans_eq (by change Rv + (Gv + Bv) * dt * Rv = (1 + (Gv + Bv) * dt) * Rv; ring)

/-- Shifted $H^s(\mathbb{T})$ stability. -/
theorem hsStarNorm_comp_approxChar_add_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (approxChar dt (f ∘ w) x + c)) ≤
      (1 + charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s w) * dt) * hsStarNorm s v := by
  simpa only [Function.comp_def, hsStarNorm_translate] using
    hsStarNorm_comp_approxChar_le hs hdt0 hdt1 hf (hv.translate c) hw hcfl

/-- $H^s(\mathbb{T})$ stability in terms of $\|w\|_{s,2}$. -/
theorem hsStarNorm_comp_approxChar_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f : ℝ → ℝ} {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsStarNorm s (v ∘ approxChar dt (f ∘ w)) ≤
      (1 + charCompBoundPoly s (wInftyNormR s f) (sobolevNormT s w) * dt) * hsStarNorm s v := by
  have hm := charCompBoundPoly_mono s (wInftyNormR_nonneg s f) le_rfl (hsStarNorm_nonneg s w)
    (hsStarNorm_le_sobolevNormT (by omega : 1 ≤ s) w)
  exact (hsStarNorm_comp_approxChar_le hs hdt0 hdt1 hf hv hw hcfl).trans (mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right hm hdt0]) (hsStarNorm_nonneg s v))

/-- Periodic-flux specialization of `hsStarNorm_comp_approxChar_le`. -/
theorem hsStarNorm_comp_approxChar_periodic_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsStarNorm s (v ∘ approxChar dt (periodicLift f ∘ w)) ≤
      (1 + charCompBoundPoly s (wInftyNormT s f) (hsStarNorm s w) * dt) * hsStarNorm s v :=
  wInftyNormR_periodicLift s f ▸ hsStarNorm_comp_approxChar_le hs hdt0 hdt1
    (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl)

/-- Periodic-flux specialization of `hsStarNorm_comp_approxChar_add_le`. -/
theorem hsStarNorm_comp_approxChar_add_periodic_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt ≤ 1) {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) (c : UnitAddCircle) :
    hsStarNorm s (fun x ↦ v (approxChar dt (periodicLift f ∘ w) x + c)) ≤
      (1 + charCompBoundPoly s (wInftyNormT s f) (hsStarNorm s w) * dt) * hsStarNorm s v :=
  wInftyNormR_periodicLift s f ▸ hsStarNorm_comp_approxChar_add_le hs hdt0 hdt1
    (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl) c

/-- Periodic-flux `sobolevNormT` bound. -/
theorem hsStarNorm_comp_approxChar_periodic_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1) {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f)
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w)
    (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsStarNorm s (v ∘ approxChar dt (periodicLift f ∘ w)) ≤
      (1 + charCompBoundPoly s (wInftyNormT s f) (sobolevNormT s w) * dt) * hsStarNorm s v :=
  wInftyNormR_periodicLift s f ▸ hsStarNorm_comp_approxChar_le_of_sobolevNormT hs hdt0 hdt1
    (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl)

/-- Weighted $H^s(\mathbb{T})$ stability of `v ∘ approxChar dt (f ∘ w)`. -/
theorem hsWeightedNorm_comp_approxChar_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ} (hh : 0 ≤ h)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsWeightedNorm s h dt (v ∘ approxChar dt (f ∘ w)) ≤ (1 + charCompWeightedPoly s CΔ1
      (wInftyNormR s f) (hsStarNorm s w) * dt) * hsWeightedNorm s h dt v := by
  set P := charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s w)
  set α := Real.sqrt (h ^ (2 * s) / dt); have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hCΔ1 : 0 ≤ CΔ1 := le_trans (by positivity) hratio
  have hP0 := (charCompBoundPoly_pos s (wInftyNormR s f) (hsStarNorm s w)).le
  have hαsq : α ^ 2 = h ^ (2 * s) / dt := Real.sq_sqrt (by positivity)
  obtain ⟨hl2, hsemi⟩ :=
    lpNormT_two_and_sobolevSeminormT_comp_approxChar_le hs hdt0.le hdt1 hf hv hw hcfl
  have hl2' : lpNormT 2 (v ∘ approxChar dt (f ∘ w)) ≤ lpNormT 2 v + P * dt * lpNormT 2 v := by
    have hGP : charCompG (wInftyNormR s f) (hsStarNorm s w) ≤ P :=
      le_add_of_nonneg_right (charCompBs_nonneg s (wInftyNormR s f) (hsStarNorm s w))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGP hdt0.le) (lpNormT_nonneg 2 v)
    linarith [hl2]
  have hsemi' : α * sobolevSeminormT s 2 (v ∘ approxChar dt (f ∘ w)) ≤
      α * sobolevSeminormT s 2 v + P * dt * (α * hsStarNorm s v) := by
    have hBP : charCompBs s (wInftyNormR s f) (hsStarNorm s w) ≤ P :=
      le_add_of_nonneg_left (charCompG_pos _ _).le
    have := mul_le_mul_of_nonneg_left hsemi hα0
    have := mul_le_mul_of_nonneg_right hBP (mul_nonneg hdt0.le (mul_nonneg hα0
      (hsStarNorm_nonneg s v)))
    linarith [show α * (charCompBs s (wInftyNormR s f) (hsStarNorm s w) * dt * hsStarNorm s v) =
      charCompBs s (wInftyNormR s f) (hsStarNorm s w) * (dt * (α * hsStarNorm s v)) by ring]
  have hw_eq (g : UnitAddCircle → ℝ) : hsWeightedNorm s h dt g = Real.sqrt (lpNormT 2 g ^ 2 +
      (α * sobolevSeminormT s 2 g) ^ 2) := by rw [hsWeightedNorm_def, mul_pow, hαsq]
  have htri := sqrt_pair_le_add_of_nonneg (lpNormT_nonneg 2 _)
    (mul_nonneg hα0 (sobolevSeminormT_nonneg s 2 _)) hl2' hsemi'
  rw [← hw_eq (v ∘ approxChar dt (f ∘ w)), ← hw_eq v] at htri
  have hrhs : Real.sqrt ((P * dt * lpNormT 2 v) ^ 2 + (P * dt * (α * hsStarNorm s v)) ^ 2) ≤
      P * dt * ((2 + CΔ1 ^ 2) * hsWeightedNorm s h dt v) := by
    rw [show (P * dt * lpNormT 2 v) ^ 2 + (P * dt * (α * hsStarNorm s v)) ^ 2 =
        (P * dt) ^ 2 * (lpNormT 2 v ^ 2 + (h ^ (2 * s) / dt) * hsStarNorm s v ^ 2) by
          simp only [mul_pow, hαsq]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hP0 hdt0.le)]
    exact mul_le_mul_of_nonneg_left ((sqrt_lpNormT_sq_add_weighted_hsStarNorm_sq_le s hh hdt0 hCΔ1
      hratio v).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (CΔ1 - 1 / 2)] :
        1 + CΔ1 ≤ 2 + CΔ1 ^ 2) (hsWeightedNorm_nonneg s h dt v))) (mul_nonneg hP0 hdt0.le)
  exact (htri.trans (add_le_add le_rfl hrhs)).trans_eq (by rw [charCompWeightedPoly_def]; ring)

/-- Shifted weighted $H^s(\mathbb{T})$ stability. -/
theorem hsWeightedNorm_comp_approxChar_add_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ} (hh : 0 ≤ h)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (c : UnitAddCircle) : hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (f ∘ w) x + c)) ≤
      (1 + charCompWeightedPoly s CΔ1 (wInftyNormR s f) (hsStarNorm s w) * dt) *
        hsWeightedNorm s h dt v := by
  simpa only [Function.comp_def, hsWeightedNorm_translate] using
    hsWeightedNorm_comp_approxChar_le hs hh hdt0 hdt1 hratio hf (hv.translate c) hw hcfl

/-- Weighted $H^s(\mathbb{T})$ stability in terms of $\|w\|_{s,2}$. -/
theorem hsWeightedNorm_comp_approxChar_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1) {f : ℝ → ℝ}
    {v w : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsWeightedNorm s h dt (v ∘ approxChar dt (f ∘ w)) ≤ (1 + charCompWeightedPoly s CΔ1
      (wInftyNormR s f) (sobolevNormT s w) * dt) * hsWeightedNorm s h dt v := by
  have hm := charCompWeightedPoly_mono s (le_trans (by positivity) hratio) le_rfl
    (wInftyNormR_nonneg s f) le_rfl (hsStarNorm_nonneg s w)
    (hsStarNorm_le_sobolevNormT (by omega) w)
  exact (hsWeightedNorm_comp_approxChar_le hs hh hdt0 hdt1 hratio hf hv hw hcfl).trans
    (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hm hdt0.le])
      (hsWeightedNorm_nonneg s h dt v))

/-- Periodic-flux specialization of `hsWeightedNorm_comp_approxChar_le`. -/
theorem hsWeightedNorm_comp_approxChar_periodic_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsWeightedNorm s h dt (v ∘ approxChar dt (periodicLift f ∘ w)) ≤ (1 + charCompWeightedPoly s CΔ1
      (wInftyNormT s f) (hsStarNorm s w) * dt) * hsWeightedNorm s h dt v :=
  wInftyNormR_periodicLift s f ▸ hsWeightedNorm_comp_approxChar_le hs hh hdt0 hdt1 hratio
    (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl)

/-- Periodic-flux specialization of `hsWeightedNorm_comp_approxChar_add_le`. -/
theorem hsWeightedNorm_comp_approxChar_add_periodic_le {s : ℕ} (hs : 2 ≤ s) {h dt CΔ1 : ℝ}
    (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2)
    (c : UnitAddCircle) : hsWeightedNorm s h dt (fun x ↦ v (approxChar dt (periodicLift f ∘ w)
      x + c)) ≤ (1 + charCompWeightedPoly s CΔ1 (wInftyNormT s f) (hsStarNorm s w) * dt) *
      hsWeightedNorm s h dt v :=
  wInftyNormR_periodicLift s f ▸ hsWeightedNorm_comp_approxChar_add_le hs hh hdt0 hdt1 hratio
    (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl) c

/-- Periodic-flux `sobolevNormT` bound. -/
theorem hsWeightedNorm_comp_approxChar_periodic_le_of_sobolevNormT {s : ℕ} (hs : 2 ≤ s)
    {h dt CΔ1 : ℝ} (hh : 0 ≤ h) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    {f v w : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hw : MemPeriodicHs s w) (hcfl : dt * sobolevSeminormT 1 ∞ f * sobolevSeminormT 1 ∞ w ≤ 1 / 2) :
    hsWeightedNorm s h dt (v ∘ approxChar dt (periodicLift f ∘ w)) ≤ (1 + charCompWeightedPoly s CΔ1
      (wInftyNormT s f) (sobolevNormT s w) * dt) * hsWeightedNorm s h dt v :=
  wInftyNormR_periodicLift s f ▸ hsWeightedNorm_comp_approxChar_le_of_sobolevNormT hs hh hdt0 hdt1
    hratio (memWInftyR_periodicLift hf) hv hw (by simpa using hcfl)

end Papers.arxiv_2508_03455

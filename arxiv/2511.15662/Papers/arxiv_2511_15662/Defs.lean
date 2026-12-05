module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin,
   Zhiqiang Li, Carlangelo Liverani, "Normal distribution of Lyapunov exponents of periodic
   orbits for expanding circle maps", arXiv:2511.15662, https://arxiv.org/abs/2511.15662.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import PaperLib.Dynamics.Circle.VectorField
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Setup and Empirical Distributions for Periodic Lyapunov Exponents

Core observables, periodic-orbit empirical probability measures, centered Lyapunov observables,
standardized empirical cumulative distribution functions, and empirical characteristic functions
for $C^r$ ($r \ge 2$) expanding circle maps $f : \mathbb{T} \to \mathbb{T}$ on `UnitAddCircle`.

## Main declarations

- `Papers.arxiv_2511_15662.lyapunovObservable`,
  `Papers.arxiv_2511_15662.birkhoffLogDerivAvg`,
  `Papers.arxiv_2511_15662.periodicFixPts`,
  `Papers.arxiv_2511_15662.periodicLyapunov`: log-derivative observable $h = \ln f'$, Birkhoff
  averages $g_n$, period-$n$ fixed points $\mathrm{Fix}(f^n)$, and periodic Lyapunov exponents
  $\chi_n(p)$ with the orbit identity $\chi_n(p) = g_n(p)$.
- `Papers.arxiv_2511_15662.periodicMeasure`, `Papers.arxiv_2511_15662.periodicProb`,
  `Papers.arxiv_2511_15662.periodicExpectation`: empirical probability measure on $\mathbb{R}$,
  cardinality ratio `periodicProb_eq_ncard`, and finite-sum expectation
  `periodicExpectation_eq_sum`.
- `Papers.arxiv_2511_15662.chiBar`, `Papers.arxiv_2511_15662.hHat`,
  `Papers.arxiv_2511_15662.centeredPeriodicLyapunov`,
  `Papers.arxiv_2511_15662.scaledPeriodicLyapunov`,
  `Papers.arxiv_2511_15662.standardizedMeasure`,
  `Papers.arxiv_2511_15662.periodicVariance`,
  `Papers.arxiv_2511_15662.empiricalCdf`,
  `Papers.arxiv_2511_15662.empiricalCharFun`,
  `Papers.arxiv_2511_15662.charFunError`: MME Lyapunov exponent $\overline{\chi}$, zero-mean
  observable $\hat{h}$, centered exponent $\hat{\chi}_n$, scaled variable $S_n$, variance
  $\mathrm{Var}(\hat{\chi}_n)$, empirical CDF $F_n$, empirical characteristic function $\Psi_n$,
  and Gaussian characteristic error $\mathcal{E}$.

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - `\label{sec_expanding_maps}`: `periodicFixPts`, `periodicLyapunov`,
    `periodicLyapunov_eq_birkhoffLogDerivAvg`, `birkhoffLogDerivAvg_comp_iterate`.
  - `\label{Eq:Prob}`: `periodicMeasure`, `periodicProb`, `periodicProb_eq_ncard`.
  - `\label{eq:object}`: `lyapunovObservable`, `birkhoffLogDerivAvg`,
    `periodicExpectation`, `periodicExpectation_eq_sum`.
  - `\label{Eq:Center}`: `chiBar`, `hHat`, `integral_hHat_eq_zero`,
    `centeredPeriodicLyapunov`.
  - Section 4 (`\label{Lem:Variance}` setup): `periodicVariance`, `periodicVariance_eq_sub_sq`.
  - Section 5: `scaledPeriodicLyapunov`, `standardizedMeasure`,
    `empiricalCdf`, `empiricalCdf_eq_periodicProb`, `empiricalCharFun`, `empiricalCharFun_zero`,
    `empiricalCharFun_eq_sum`, `charFunError`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal

section ObservablesAndLyapunov

private noncomputable def lyapunovObservableAux (f : UnitAddCircle → UnitAddCircle)
    (hf : IsExpandingCircleMap 2 f) : CircleC1VectorField where
  toFun x := Real.log (deriv (circleMapLift f) x)
  periodic x := by
    dsimp only
    rw [periodic_deriv_circleMapLift f x]
  contDiff := (hf.contDiff_circleMapLift.deriv').log fun x ↦
    (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)).ne'

/-- Log-derivative observable $h(x) = \ln f'(x)$ in $C^1(\mathbb{S}^1)$ for a $C^2$ expanding
circle map $f$, defined as `Real.log (deriv (circleMapLift f) x)` when `IsExpandingCircleMap 2 f`
and `0` otherwise. -/
noncomputable def lyapunovObservable (f : UnitAddCircle → UnitAddCircle) : CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (lyapunovObservableAux f) (fun _ ↦ 0)

/-- Definitional equality for `lyapunovObservable`. -/
lemma lyapunovObservable_def (f : UnitAddCircle → UnitAddCircle) :
    ⇑(lyapunovObservable f) =
      @ite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun x : ℝ ↦ Real.log (deriv (circleMapLift f) x)) 0 := by
  classical
  ext x
  rw [lyapunovObservable]
  split_ifs <;> rfl

/-- When `f` is not a $C^2$ expanding circle map, `lyapunovObservable f` vanishes identically. -/
theorem lyapunovObservable_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : lyapunovObservable f = 0 := by
  rw [lyapunovObservable, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `lyapunovObservable f` for a $C^2$ expanding circle map `f`. -/
theorem lyapunovObservable_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (x : ℝ) :
    lyapunovObservable f x = Real.log (deriv (circleMapLift f) x) := by
  rw [lyapunovObservable, dite_eq_left_of_eq_true (eq_true hf)]
  rfl

/-- Quotient circle evaluation of `lyapunovObservable f` equals `Real.log (circleDeriv f p)` when
`IsExpandingCircleMap 2 f`. -/
theorem toCircle_lyapunovObservable {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (p : UnitAddCircle) :
    (lyapunovObservable f).toCircle p = Real.log (circleDeriv f p) := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1VectorField.toCircle_coe, lyapunovObservable_apply hf x, circleDeriv_coe]

/-- Derivative of `lyapunovObservable f` for a $C^2$ expanding circle map `f`. -/
theorem deriv_lyapunovObservable_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (x : ℝ) :
    deriv (lyapunovObservable f) x =
      deriv (deriv (circleMapLift f)) x / deriv (circleMapLift f) x := by
  have hfun : ⇑(lyapunovObservable f) = fun u : ℝ ↦ Real.log (deriv (circleMapLift f) u) :=
    funext (lyapunovObservable_apply hf)
  have hdiff : DifferentiableAt ℝ (deriv (circleMapLift f)) x :=
    hf.contDiff_circleMapLift.differentiable_deriv_two x
  have hne : deriv (circleMapLift f) x ≠ 0 :=
    (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift x)).ne'
  rw [hfun, deriv.log hdiff hne]

/-- Birkhoff average $g_n(p) = \frac{1}{n} \sum_{k=0}^{n-1} (h \circ f^k)(p)$ of the
log-derivative observable along the forward orbit of $p \in \mathbb{S}^1$. -/
noncomputable def birkhoffLogDerivAvg (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (lyapunovObservable f).toCircle (f^[k] p)

/-- Definitional equality for `birkhoffLogDerivAvg`. -/
lemma birkhoffLogDerivAvg_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    birkhoffLogDerivAvg f n = fun p : UnitAddCircle ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (lyapunovObservable f).toCircle (f^[k] p) := by rfl

/-- Pointwise evaluation of `birkhoffLogDerivAvg`. -/
@[simp, grind =] lemma birkhoffLogDerivAvg_apply (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) :
    birkhoffLogDerivAvg f n p =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (lyapunovObservable f).toCircle (f^[k] p) := by rfl

/-- Set $\mathrm{Fix}(f^n)$ of periodic points of (not necessarily minimal) period $n$. -/
def periodicFixPts (f : UnitAddCircle → UnitAddCircle) (n : ℕ) : Set UnitAddCircle :=
  Function.fixedPoints (f^[n])

/-- Definitional equality for `periodicFixPts`. -/
lemma periodicFixPts_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicFixPts f n = Function.fixedPoints (f^[n]) := by rfl

/-- Membership characterization for `periodicFixPts`. -/
@[simp, grind =] lemma mem_periodicFixPts_iff (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) : p ∈ periodicFixPts f n ↔ f^[n] p = p := by rfl

/-- Forward invariance of `periodicFixPts f n` under $f$. -/
theorem map_mem_periodicFixPts {f : UnitAddCircle → UnitAddCircle} {n : ℕ} {p : UnitAddCircle}
    (hp : p ∈ periodicFixPts f n) : f p ∈ periodicFixPts f n := by
  rw [mem_periodicFixPts_iff] at hp ⊢
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hp]

/-- Forward invariance of `periodicFixPts f n` under all iterates $f^m$. -/
theorem iterate_mem_periodicFixPts {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    {p : UnitAddCircle} (hp : p ∈ periodicFixPts f n) (m : ℕ) :
    f^[m] p ∈ periodicFixPts f n := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact map_mem_periodicFixPts ih

/-- One-step invariance of `birkhoffLogDerivAvg f n` along a period-$n$ orbit. -/
theorem birkhoffLogDerivAvg_comp {f : UnitAddCircle → UnitAddCircle} {n : ℕ} {p : UnitAddCircle}
    (hp : p ∈ periodicFixPts f n) :
    birkhoffLogDerivAvg f n (f p) = birkhoffLogDerivAvg f n p := by
  cases n with
  | zero => simp
  | succ m =>
    rw [birkhoffLogDerivAvg_apply, birkhoffLogDerivAvg_apply]
    congr 1
    have hshift :
        ∑ k ∈ Finset.range (m + 1), (lyapunovObservable f).toCircle (f^[k] (f p)) =
          ∑ k ∈ Finset.range (m + 1), (lyapunovObservable f).toCircle (f^[k + 1] p) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Function.iterate_succ_apply]
    rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ', Function.iterate_zero_apply,
      (mem_periodicFixPts_iff f (m + 1) p).mp hp, add_comm]

/-- Orbit invariance of `birkhoffLogDerivAvg f n` under arbitrary iterates along a period-$n$
point. -/
theorem birkhoffLogDerivAvg_comp_iterate {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    {p : UnitAddCircle} (hp : p ∈ periodicFixPts f n) (m : ℕ) :
    birkhoffLogDerivAvg f n (f^[m] p) = birkhoffLogDerivAvg f n p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', birkhoffLogDerivAvg_comp (iterate_mem_periodicFixPts hp m),
      ih]

/-- Periodic Lyapunov exponent $\chi_n(p) = \frac{1}{n} \ln (f^n)'(p)$. -/
noncomputable def periodicLyapunov (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) : ℝ :=
  Real.log (circleDeriv (f^[n]) p) / (n : ℝ)

/-- Definitional equality for `periodicLyapunov`. -/
lemma periodicLyapunov_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicLyapunov f n = fun p : UnitAddCircle ↦ Real.log (circleDeriv (f^[n]) p) / (n : ℝ) := by
  rfl

/-- Pointwise evaluation of `periodicLyapunov`. -/
@[simp, grind =] lemma periodicLyapunov_apply (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) :
    periodicLyapunov f n p = Real.log (circleDeriv (f^[n]) p) / (n : ℝ) := by rfl

/-- Chain-rule identity $\chi_n(p) = g_n(p)$ valid for every $C^2$ expanding circle map $f$,
every $n \in \mathbb{N}$, and every $p \in \mathbb{S}^1$. -/
theorem periodicLyapunov_eq_birkhoffLogDerivAvg {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (p : UnitAddCircle) :
    periodicLyapunov f n p = birkhoffLogDerivAvg f n p := by
  rw [periodicLyapunov_apply, birkhoffLogDerivAvg_apply, circleDeriv_iterate hf n p,
    Real.log_prod fun k _ ↦ (zero_lt_one.trans (one_lt_circleDeriv hf (f^[k] p))).ne',
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toCircle_lyapunovObservable hf]

/-- Orbit invariance of `periodicLyapunov f n` along a period-$n$ orbit for a $C^2$ expanding
circle map. -/
theorem periodicLyapunov_comp_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} {p : UnitAddCircle} (hp : p ∈ periodicFixPts f n)
    (m : ℕ) : periodicLyapunov f n (f^[m] p) = periodicLyapunov f n p := by
  rw [periodicLyapunov_eq_birkhoffLogDerivAvg hf, periodicLyapunov_eq_birkhoffLogDerivAvg hf,
    birkhoffLogDerivAvg_comp_iterate hp m]

end ObservablesAndLyapunov

section EmpiricalDistribution

/-- Empirical distribution measure on $\mathbb{R}$ of the period-$n$ Lyapunov exponents, defined
as the uniform average of Dirac masses over `periodicFixPts f n` when finite and nonempty, and `0`
otherwise. -/
noncomputable def periodicMeasure (f : UnitAddCircle → UnitAddCircle) (n : ℕ) : Measure ℝ :=
  @dite _ ((periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦
      ((h.1.toFinset.card : ℝ≥0∞))⁻¹ •
        ∑ p ∈ h.1.toFinset, Measure.dirac (periodicLyapunov f n p))
    (fun _ ↦ 0)

/-- Definitional equality for `periodicMeasure`. -/
lemma periodicMeasure_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicMeasure f n =
      @dite _ ((periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty)
        (Classical.propDecidable _)
        (fun h ↦
          ((h.1.toFinset.card : ℝ≥0∞))⁻¹ •
            ∑ p ∈ h.1.toFinset, Measure.dirac (periodicLyapunov f n p))
        (fun _ ↦ 0) := by rfl

/-- Explicit normalized Dirac-sum formula for `periodicMeasure f n` when `periodicFixPts f n` is
finite and nonempty. -/
theorem periodicMeasure_eq_smul_sum {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) :
    periodicMeasure f n =
      ((hfin.toFinset.card : ℝ≥0∞))⁻¹ •
        ∑ p ∈ hfin.toFinset, Measure.dirac (periodicLyapunov f n p) := by
  rw [periodicMeasure_def, dite_eq_left_of_eq_true (eq_true ⟨hfin, hne⟩)]

/-- Vanishing of `periodicMeasure f n` when `periodicFixPts f n` is not finite and nonempty. -/
theorem periodicMeasure_of_not {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    (h : ¬ ((periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty)) :
    periodicMeasure f n = 0 := by
  rw [periodicMeasure_def, dite_eq_right_of_eq_false (eq_false h)]

/-- `periodicMeasure f n` is a probability measure whenever `periodicFixPts f n` is finite and
nonempty. -/
theorem isProbabilityMeasure_periodicMeasure {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) :
    IsProbabilityMeasure (periodicMeasure f n) := by
  constructor
  rw [periodicMeasure_eq_smul_sum hfin hne, smul_apply, FunLike.coe_sum]
  simp only [Finset.sum_apply, Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  have hpos : hfin.toFinset.card ≠ 0 := (Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne)).ne'
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)

/-- `periodicMeasure f n` is always a finite measure on $\mathbb{R}$. -/
theorem isFiniteMeasure_periodicMeasure (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    IsFiniteMeasure (periodicMeasure f n) := by
  by_cases h : (periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty
  · have : IsProbabilityMeasure (periodicMeasure f n) :=
      isProbabilityMeasure_periodicMeasure h.1 h.2
    infer_instance
  · rw [periodicMeasure_of_not h]
    infer_instance

/-- Every function into a normed additive group is integrable with respect to
`periodicMeasure f n`. -/
theorem integrable_periodicMeasure (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → E) :
    Integrable ψ (periodicMeasure f n) := by
  by_cases h : (periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty
  · rw [periodicMeasure_eq_smul_sum h.1 h.2]
    have hpos : h.1.toFinset.card ≠ 0 :=
      (Finset.card_pos.mpr (h.1.toFinset_nonempty.mpr h.2)).ne'
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos))
    exact integrable_finsetSum_measure.mpr fun p _ ↦ integrable_dirac eNorm_lt_top
  · rw [periodicMeasure_of_not h]
    exact integrable_zero_measure

/-- Empirical probability $\mathbb{P}(\chi_n \in A)$ of periodic Lyapunov exponents lying in
$A \subseteq \mathbb{R}$. -/
noncomputable def periodicProb (f : UnitAddCircle → UnitAddCircle) (n : ℕ) (A : Set ℝ) : ℝ :=
  (periodicMeasure f n).real A

/-- Definitional equality for `periodicProb`. -/
lemma periodicProb_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicProb f n = fun A : Set ℝ ↦ (periodicMeasure f n).real A := by rfl

/-- Pointwise evaluation of `periodicProb`. -/
@[simp, grind =] lemma periodicProb_apply (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (A : Set ℝ) : periodicProb f n A = (periodicMeasure f n).real A := by rfl

/-- Cardinality-ratio formula for `periodicProb f n A` when `periodicFixPts f n` is finite and
nonempty. -/
theorem periodicProb_eq_ncard {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) (A : Set ℝ) :
    periodicProb f n A =
      ((periodicFixPts f n ∩ {p | periodicLyapunov f n p ∈ A}).ncard : ℝ) /
        ((periodicFixPts f n).ncard : ℝ) := by
  classical
  rw [periodicProb_apply, periodicMeasure_eq_smul_sum hfin hne, measureReal_ennreal_smul_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Measure.real, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum fun p _ ↦ measure_ne_top (Measure.dirac (periodicLyapunov f n p)) A]
  have hterm : ∀ p : UnitAddCircle,
      (Measure.dirac (periodicLyapunov f n p) A).toReal =
        if periodicLyapunov f n p ∈ A then (1 : ℝ) else 0 := fun p ↦ by
    rw [← Measure.real_def, Measure.dirac_real_apply, Set.indicator_apply, Pi.one_apply]
  simp_rw [hterm, Finset.sum_boole]
  have hfinA : (periodicFixPts f n ∩ {p | periodicLyapunov f n p ∈ A}).Finite :=
    hfin.subset Set.inter_subset_left
  have hfilt : hfin.toFinset.filter (fun p ↦ periodicLyapunov f n p ∈ A) = hfinA.toFinset := by
    ext p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hfilt, ← Set.ncard_eq_toFinset_card _ hfinA, ← Set.ncard_eq_toFinset_card _ hfin,
    div_eq_inv_mul]

/-- Empirical expectation $\mathbb{E}(\psi(\chi_n)) = \int \psi(x)\,\mathrm{d}\mu_n(x)$ with
respect to `periodicMeasure f n`. -/
noncomputable def periodicExpectation (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (ψ : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x ∂(periodicMeasure f n)

/-- Definitional equality for `periodicExpectation`. -/
lemma periodicExpectation_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicExpectation f n = fun ψ : ℝ → ℝ ↦ ∫ x, ψ x ∂(periodicMeasure f n) := by rfl

/-- Pointwise evaluation of `periodicExpectation`. -/
@[simp, grind =] lemma periodicExpectation_apply (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (ψ : ℝ → ℝ) : periodicExpectation f n ψ = ∫ x, ψ x ∂(periodicMeasure f n) := by rfl

/-- Finite-sum evaluation of `periodicExpectation f n ψ` when `periodicFixPts f n` is finite and
nonempty. -/
theorem periodicExpectation_eq_sum {f : UnitAddCircle → UnitAddCircle} {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) (ψ : ℝ → ℝ) :
    periodicExpectation f n ψ =
      ((hfin.toFinset.card : ℝ)⁻¹) * ∑ p ∈ hfin.toFinset, ψ (periodicLyapunov f n p) := by
  rw [periodicExpectation_apply, periodicMeasure_eq_smul_sum hfin hne, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure fun p _ ↦ integrable_dirac eNorm_lt_top]
  simp_rw [integral_dirac]

end EmpiricalDistribution

section CenteredAndCharacteristic

/-- Mean Lyapunov exponent $\overline{\chi} = \int_{\mathbb{T}} h \,\mathrm{d}\mu$ of $f$
with respect to its canonical measure of maximal entropy `expandingCircleMME f`. -/
noncomputable def chiBar (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  ∫ p : UnitAddCircle, (lyapunovObservable f).toCircle p ∂(expandingCircleMME f)

/-- Definitional equality for `chiBar`. -/
lemma chiBar_def (f : UnitAddCircle → UnitAddCircle) :
    chiBar f =
      ∫ p : UnitAddCircle, (lyapunovObservable f).toCircle p ∂(expandingCircleMME f) := by rfl

/-- Centered log-derivative observable $\hat{h} = h - \overline{\chi}$ in $C^1(\mathbb{S}^1)$. -/
noncomputable def hHat (f : UnitAddCircle → UnitAddCircle) : CircleC1VectorField :=
  lyapunovObservable f - CircleC1VectorField.const (chiBar f)

/-- Definitional equality for `hHat`. -/
lemma hHat_def (f : UnitAddCircle → UnitAddCircle) :
    hHat f = lyapunovObservable f - CircleC1VectorField.const (chiBar f) := by rfl

/-- Pointwise evaluation of `hHat f` on $\mathbb{R}$. -/
@[simp, grind =] lemma hHat_apply (f : UnitAddCircle → UnitAddCircle) (x : ℝ) :
    hHat f x = lyapunovObservable f x - chiBar f := by rfl

/-- Quotient circle evaluation of `hHat f` on `UnitAddCircle`. -/
@[simp, grind =] lemma toCircle_hHat (f : UnitAddCircle → UnitAddCircle) (p : UnitAddCircle) :
    (hHat f).toCircle p = (lyapunovObservable f).toCircle p - chiBar f := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1VectorField.toCircle_coe, hHat_apply, CircleC1VectorField.toCircle_coe]

/-- Derivative of `hHat f` coincides with `deriv (lyapunovObservable f)`. -/
@[simp, grind =] lemma deriv_hHat_apply (f : UnitAddCircle → UnitAddCircle) (x : ℝ) :
    deriv (hHat f) x = deriv (lyapunovObservable f) x := by
  rw [hHat_def, CircleC1VectorField.deriv_sub_apply, CircleC1VectorField.deriv_const_apply,
    sub_zero]

/-- The centered observable `hHat f` has zero integral with respect to `expandingCircleMME f`. -/
theorem integral_hHat_eq_zero (f : UnitAddCircle → UnitAddCircle) :
    ∫ p : UnitAddCircle, (hHat f).toCircle p ∂(expandingCircleMME f) = 0 := by
  have hprob : IsProbabilityMeasure (expandingCircleMME f) :=
    isProbabilityMeasure_expandingCircleMME f
  have hint_h : Integrable (fun p : UnitAddCircle ↦ (lyapunovObservable f).toCircle p)
      (expandingCircleMME f) :=
    (integrable_const ‖lyapunovObservable f‖).mono'
      (lyapunovObservable f).continuous_toCircle.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        simpa only [Real.norm_eq_abs] using (lyapunovObservable f).abs_toCircle_le_norm p)
  simp_rw [toCircle_hHat]
  rw [integral_sub hint_h (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← chiBar_def, sub_self]

/-- Centered periodic Lyapunov exponent $\hat{\chi}_n(p) = \chi_n(p) - \overline{\chi}$. -/
noncomputable def centeredPeriodicLyapunov (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) : ℝ :=
  periodicLyapunov f n p - chiBar f

/-- Definitional equality for `centeredPeriodicLyapunov`. -/
lemma centeredPeriodicLyapunov_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    centeredPeriodicLyapunov f n =
      fun p : UnitAddCircle ↦ periodicLyapunov f n p - chiBar f := by rfl

/-- Pointwise evaluation of `centeredPeriodicLyapunov`. -/
@[simp, grind =] lemma centeredPeriodicLyapunov_apply (f : UnitAddCircle → UnitAddCircle)
    (n : ℕ) (p : UnitAddCircle) :
    centeredPeriodicLyapunov f n p = periodicLyapunov f n p - chiBar f := by rfl

/-- Birkhoff-average expression for $\hat{\chi}_n(p)$ in terms of `hHat f` when $1 \le n$. -/
theorem centeredPeriodicLyapunov_eq_birkhoff_hHat {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (p : UnitAddCircle) :
    centeredPeriodicLyapunov f n p =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] p) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [centeredPeriodicLyapunov_apply, periodicLyapunov_eq_birkhoffLogDerivAvg hf n p,
    birkhoffLogDerivAvg_apply]
  simp_rw [toCircle_hHat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Scaled centered periodic Lyapunov exponent $S_n(p) = \sqrt{n} \hat{\chi}_n(p)$. -/
noncomputable def scaledPeriodicLyapunov (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) : ℝ :=
  Real.sqrt n * centeredPeriodicLyapunov f n p

/-- Definitional equality for `scaledPeriodicLyapunov`. -/
lemma scaledPeriodicLyapunov_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    scaledPeriodicLyapunov f n =
      fun p : UnitAddCircle ↦ Real.sqrt n * centeredPeriodicLyapunov f n p := by rfl

/-- Pointwise evaluation of `scaledPeriodicLyapunov`. -/
@[simp, grind =] lemma scaledPeriodicLyapunov_apply (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (p : UnitAddCircle) :
    scaledPeriodicLyapunov f n p = Real.sqrt n * centeredPeriodicLyapunov f n p := by rfl

/-- Birkhoff-sum expression for $S_n(p) = n^{-1/2} \sum_{k=0}^{n-1} \hat{h}(f^k(p))$ when
$1 \le n$. -/
theorem scaledPeriodicLyapunov_eq_sum_hHat {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (p : UnitAddCircle) :
    scaledPeriodicLyapunov f n p =
      (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] p) := by
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [scaledPeriodicLyapunov_apply, centeredPeriodicLyapunov_eq_birkhoff_hHat hf hn p,
    ← mul_assoc]
  congr 1
  calc Real.sqrt n * (n : ℝ)⁻¹
      = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    _ = (Real.sqrt n * (Real.sqrt n)⁻¹) * (Real.sqrt n)⁻¹ := by rw [mul_inv, mul_assoc]
    _ = (Real.sqrt n)⁻¹ := by rw [mul_inv_cancel₀ hpos.ne', one_mul]

/-- Standardized empirical measure of $S_n / \sigma = (\chi_n - \overline{\chi})\sqrt{n} / \sigma$
on $\mathbb{R}$. -/
noncomputable def standardizedMeasure (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    Measure ℝ :=
  (periodicMeasure f n).map (fun x ↦ (x - chiBar f) * Real.sqrt n / σ)

/-- Definitional equality for `standardizedMeasure`. -/
lemma standardizedMeasure_def (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    standardizedMeasure f σ n =
      (periodicMeasure f n).map (fun x ↦ (x - chiBar f) * Real.sqrt n / σ) := by rfl

/-- `standardizedMeasure f σ n` is a probability measure whenever `periodicFixPts f n` is finite
and nonempty. -/
theorem isProbabilityMeasure_standardizedMeasure {f : UnitAddCircle → UnitAddCircle} (σ : ℝ)
    {n : ℕ} (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) :
    IsProbabilityMeasure (standardizedMeasure f σ n) := by
  have hprob : IsProbabilityMeasure (periodicMeasure f n) :=
    isProbabilityMeasure_periodicMeasure hfin hne
  rw [standardizedMeasure_def]
  infer_instance

/-- `standardizedMeasure f σ n` is always a finite measure on $\mathbb{R}$. -/
theorem isFiniteMeasure_standardizedMeasure (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    IsFiniteMeasure (standardizedMeasure f σ n) := by
  by_cases h : (periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty
  · have : IsProbabilityMeasure (standardizedMeasure f σ n) :=
      isProbabilityMeasure_standardizedMeasure σ h.1 h.2
    infer_instance
  · rw [standardizedMeasure_def, periodicMeasure_of_not h, Measure.map_zero]
    infer_instance

/-- Empirical variance $\mathrm{Var}(\hat{\chi}_n) = \mathbb{E}[(\hat{\chi}_n -
\mathbb{E}(\hat{\chi}_n))^2]$. -/
noncomputable def periodicVariance (f : UnitAddCircle → UnitAddCircle) (n : ℕ) : ℝ :=
  periodicExpectation f n
    (fun x ↦ (x - chiBar f - periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2)

/-- Definitional equality for `periodicVariance`. -/
lemma periodicVariance_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicVariance f n =
      periodicExpectation f n
        (fun x ↦ (x - chiBar f - periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2) := by rfl

/-- Uncentered-shift identity $\mathrm{Var}(\hat{\chi}_n) = \mathbb{E}[(\chi_n -
\mathbb{E}(\chi_n))^2]$. -/
theorem periodicVariance_eq_expectation_sq (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicVariance f n =
      periodicExpectation f n (fun x ↦ (x - periodicExpectation f n id) ^ 2) := by
  by_cases h : (periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty
  · have hprob : IsProbabilityMeasure (periodicMeasure f n) :=
      isProbabilityMeasure_periodicMeasure h.1 h.2
    have hm : periodicExpectation f n (fun y ↦ y - chiBar f) =
        periodicExpectation f n id - chiBar f := by
      rw [periodicExpectation_apply, periodicExpectation_apply]
      change ∫ x : ℝ, (id x - chiBar f) ∂periodicMeasure f n =
        (∫ x : ℝ, id x ∂periodicMeasure f n) - chiBar f
      rw [integral_sub (f := id) (g := fun _ ↦ chiBar f)
          (integrable_periodicMeasure f n id) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [periodicVariance_def, hm]
    refine congrArg (periodicExpectation f n) (funext fun x ↦ ?_)
    ring
  · simp [periodicVariance_def, periodicMeasure_of_not h]

/-- Second-moment identity $\mathrm{Var}(\hat{\chi}_n) = \mathbb{E}(\hat{\chi}_n^2) -
(\mathbb{E}(\hat{\chi}_n))^2$. -/
theorem periodicVariance_eq_sub_sq (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicVariance f n =
      periodicExpectation f n (fun x ↦ (x - chiBar f) ^ 2) -
        (periodicExpectation f n (fun x ↦ x - chiBar f)) ^ 2 := by
  by_cases h : (periodicFixPts f n).Finite ∧ (periodicFixPts f n).Nonempty
  · have hprob : IsProbabilityMeasure (periodicMeasure f n) :=
      isProbabilityMeasure_periodicMeasure h.1 h.2
    set m : ℝ := periodicExpectation f n (fun y ↦ y - chiBar f)
    have hfun : (fun x : ℝ ↦ (x - chiBar f - m) ^ 2) =
        (fun x : ℝ ↦ (x - chiBar f) ^ 2 - (2 * m) * (x - chiBar f) + m ^ 2) :=
      funext fun x ↦ by ring
    have hi1 : Integrable (fun x : ℝ ↦ (x - chiBar f) ^ 2) (periodicMeasure f n) :=
      integrable_periodicMeasure f n _
    have hi2 : Integrable (fun x : ℝ ↦ (2 * m) * (x - chiBar f)) (periodicMeasure f n) :=
      integrable_periodicMeasure f n _
    rw [periodicVariance_def, periodicExpectation_apply, hfun,
      integral_add (f := fun x : ℝ ↦ (x - chiBar f) ^ 2 - (2 * m) * (x - chiBar f))
        (g := fun _ : ℝ ↦ m ^ 2) (hi1.sub hi2) (integrable_const _),
      integral_sub (f := fun x : ℝ ↦ (x - chiBar f) ^ 2)
        (g := fun x : ℝ ↦ (2 * m) * (x - chiBar f)) hi1 hi2,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change periodicExpectation f n (fun x ↦ (x - chiBar f) ^ 2) - 2 * m * m + m ^ 2 =
      periodicExpectation f n (fun x ↦ (x - chiBar f) ^ 2) - m ^ 2
    ring
  · simp [periodicVariance_def, periodicMeasure_of_not h]

/-- Nonnegativity of `periodicVariance f n`. -/
theorem periodicVariance_nonneg (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    0 ≤ periodicVariance f n := by
  rw [periodicVariance_def, periodicExpectation_apply]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Empirical cumulative distribution function $F_n(x) = \mathbb{P}(S_n / \sigma \le x)$. -/
noncomputable def empiricalCdf (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (standardizedMeasure f σ n).real (Set.Iic x)

/-- Definitional equality for `empiricalCdf`. -/
lemma empiricalCdf_def (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    empiricalCdf f σ n = fun x : ℝ ↦ (standardizedMeasure f σ n).real (Set.Iic x) := by rfl

/-- Pointwise evaluation of `empiricalCdf`. -/
@[simp, grind =] lemma empiricalCdf_apply (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    (x : ℝ) : empiricalCdf f σ n x = (standardizedMeasure f σ n).real (Set.Iic x) := by rfl

/-- Pullback representation of `empiricalCdf` in terms of `periodicProb`. -/
theorem empiricalCdf_eq_periodicProb (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    (x : ℝ) :
    empiricalCdf f σ n x = periodicProb f n {y : ℝ | (y - chiBar f) * Real.sqrt n / σ ≤ x} := by
  rw [empiricalCdf_apply, standardizedMeasure_def,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, periodicProb_apply]
  rfl

/-- Agreement of `empiricalCdf` with Mathlib's `ProbabilityTheory.cdf` when `periodicFixPts f n`
is finite and nonempty. -/
theorem empiricalCdf_eq_cdf {f : UnitAddCircle → UnitAddCircle} (σ : ℝ) {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) (x : ℝ) :
    empiricalCdf f σ n x = ProbabilityTheory.cdf (standardizedMeasure f σ n) x := by
  have hprob : IsProbabilityMeasure (standardizedMeasure f σ n) :=
    isProbabilityMeasure_standardizedMeasure σ hfin hne
  rw [empiricalCdf_apply, ProbabilityTheory.cdf_eq_real]

/-- Empirical characteristic function $\Psi_n(\lambda) = \mathbb{E}(e^{i\lambda S_n / \sigma})$
of the standardized periodic Lyapunov distribution. -/
noncomputable def empiricalCharFun (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    (lam : ℝ) : ℂ :=
  charFun (standardizedMeasure f σ n) lam

/-- Definitional equality for `empiricalCharFun`. -/
lemma empiricalCharFun_def (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    empiricalCharFun f σ n = fun lam : ℝ ↦ charFun (standardizedMeasure f σ n) lam := by rfl

/-- Pointwise evaluation of `empiricalCharFun`. -/
@[simp, grind =] lemma empiricalCharFun_apply (f : UnitAddCircle → UnitAddCircle) (σ : ℝ)
    (n : ℕ) (lam : ℝ) :
    empiricalCharFun f σ n lam = charFun (standardizedMeasure f σ n) lam := by rfl

/-- Normalization $\Psi_n(0) = 1$ whenever `standardizedMeasure f σ n` is a probability measure. -/
theorem empiricalCharFun_zero_of_isProbabilityMeasure (f : UnitAddCircle → UnitAddCircle)
    (σ : ℝ) (n : ℕ) [IsProbabilityMeasure (standardizedMeasure f σ n)] :
    empiricalCharFun f σ n 0 = 1 := by
  rw [empiricalCharFun_apply, charFun_zero, probReal_univ, Complex.ofReal_one]

/-- Normalization $\Psi_n(0) = 1$ whenever `periodicFixPts f n` is finite and nonempty. -/
theorem empiricalCharFun_zero {f : UnitAddCircle → UnitAddCircle} (σ : ℝ) {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) :
    empiricalCharFun f σ n 0 = 1 := by
  have hprob : IsProbabilityMeasure (standardizedMeasure f σ n) :=
    isProbabilityMeasure_standardizedMeasure σ hfin hne
  exact empiricalCharFun_zero_of_isProbabilityMeasure f σ n

/-- Finite-sum formula for $\Psi_n(\lambda)$ over `periodicFixPts f n`. -/
theorem empiricalCharFun_eq_sum {f : UnitAddCircle → UnitAddCircle} (σ : ℝ) {n : ℕ}
    (hfin : (periodicFixPts f n).Finite) (hne : (periodicFixPts f n).Nonempty) (lam : ℝ) :
    empiricalCharFun f σ n lam =
      ((hfin.toFinset.card : ℂ))⁻¹ *
        ∑ p ∈ hfin.toFinset,
          Complex.exp (Complex.I * lam * (scaledPeriodicLyapunov f n p / σ)) := by
  rw [empiricalCharFun_apply, standardizedMeasure_def, charFun_apply_real,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    periodicMeasure_eq_smul_sum hfin hne, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    integral_finsetSum_measure fun p _ ↦ integrable_dirac eNorm_lt_top]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_dirac]
  congr 1
  rw [scaledPeriodicLyapunov_apply, centeredPeriodicLyapunov_apply]
  push_cast
  ring

/-- Characteristic-function approximation error $\mathcal{E}(\lambda) = |\Psi_n(\lambda) -
e^{-\lambda^2 / 2}|$. -/
noncomputable def charFunError (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    (lam : ℝ) : ℝ :=
  ‖empiricalCharFun f σ n lam - Complex.exp (-(lam ^ 2 / 2))‖

/-- Definitional equality for `charFunError`. -/
lemma charFunError_def (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ) :
    charFunError f σ n =
      fun lam : ℝ ↦ ‖empiricalCharFun f σ n lam - Complex.exp (-(lam ^ 2 / 2))‖ := by rfl

/-- Pointwise evaluation of `charFunError`. -/
@[simp, grind =] lemma charFunError_apply (f : UnitAddCircle → UnitAddCircle) (σ : ℝ) (n : ℕ)
    (lam : ℝ) :
    charFunError f σ n lam =
      ‖empiricalCharFun f σ n lam - Complex.exp (-(lam ^ 2 / 2))‖ := by rfl

end CenteredAndCharacteristic

end Papers.arxiv_2511_15662

end

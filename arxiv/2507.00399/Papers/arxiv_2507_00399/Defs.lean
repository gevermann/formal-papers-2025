module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.NumberTheory.FrobeniusNumber
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.RepresentationTheory.Compact.Finite
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Foundational Random Walk & Fourier Definitions on Abelian Groups

Foundational probability-mass-function, word-metric, subgroup, and harmonic-analytic definitions
and theorems for random walks on finitely-generated abelian groups (`arXiv:2507.00399v1`).

## Main declarations
* `summable_pmf_toReal`, `tsum_pmf_toReal`, `conv`, `convPow`, `transitionProb`, `IsIrreducible`,
  `returnTimes`, `walkPeriod`, `IsAperiodic`, `IsSymmetricWalk`, `pmfTvNorm`, `translatePMF`,
  `uniformOnAddSubgroup`, `IsFinSymmGenSet`, `wordNorm`, `HasFiniteSecondMoment`, `walkSubgroup`.
* `charEval`, `dualMap`, `dualEquiv`, `fourierTransform`, `card_pontryaginDual_eq`,
  `exists_pontryaginDual_ne_one_of_ne_zero`, `convPow_toReal_eq_integral_haarProb`,
  `convPow_toReal_eq_sum_pontryaginDual`.

## Source correspondence
* `arXiv:2507.00399v1`, Section 1 (`\label{eq:Markov}`, Lemma 1.2 `\label{lem:equiv_gen}`);
  Section 2, Proposition 2.1; Section 3 (lines 723–737).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators DirectSum ENNReal MeasureTheory NNReal Pointwise

/-! ### Scoped Instances & Summability Helpers -/
/-- Borel measurable space on the Pontryagin dual of a topological monoid. -/
scoped instance instMeasurableSpacePontryaginDual (A : Type*) [Monoid A] [TopologicalSpace A] :
    MeasurableSpace (PontryaginDual A) := borel (PontryaginDual A)
/-- Borel-space compatibility witness on the Pontryagin dual of a topological monoid. -/
scoped instance instBorelSpacePontryaginDual (A : Type*) [Monoid A] [TopologicalSpace A] :
    BorelSpace (PontryaginDual A) := ⟨rfl⟩
/-- Finite products of finitely-generated additive commutative groups are finitely generated. -/
scoped instance instAddGroupFGPi (ι : Type*) [Finite ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, AddGroup.FG (G i)] : AddGroup.FG (∀ i, G i) := by
  have : ∀ i, Module.Finite ℤ (G i) := fun _ ↦ Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.Finite.iff_addGroup_fg.mp inferInstance
/-- Real probability masses `(p x).toReal` of a probability mass function are summable. -/
theorem summable_pmf_toReal {α : Type*} (p : PMF α) : Summable fun x ↦ (p x).toReal :=
  (ENNReal.toReal_one ▸ p.hasSum_coe_one.toReal ENNReal.one_ne_top).summable
/-- Real probability masses `(p x).toReal` of a probability mass function sum to `1`. -/
theorem tsum_pmf_toReal {α : Type*} (p : PMF α) : ∑' x, (p x).toReal = 1 :=
  (ENNReal.toReal_one ▸ p.hasSum_coe_one.toReal ENNReal.one_ne_top).tsum_eq
private lemma countable_of_fg (G : Type*) [AddCommGroup G] [AddGroup.FG G] : Countable G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨_, _, hf⟩ := Module.Finite.exists_fin' ℤ G; exact hf.countable
private lemma summable_nonneg_iff_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : Summable f ↔ (∑' x, ENNReal.ofReal (f x)) ≠ ⊤ := by
  rw [show (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  exact summable_congr fun x ↦ (Real.coe_toNNReal (f x) (hf x)).symm
private lemma summable_mul_pmf_iff {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (p : PMF α) :
    Summable (fun x ↦ w x * (p x).toReal) ↔ (∑' x, ENNReal.ofReal (w x) * p x) ≠ ⊤ := by
  rw [summable_nonneg_iff_tsum_ofReal_ne_top fun x ↦ mul_nonneg (hw x) ENNReal.toReal_nonneg,
    show (fun x ↦ ENNReal.ofReal (w x * (p x).toReal)) = fun x ↦ ENNReal.ofReal (w x) * p x from
      funext fun x ↦ by rw [ENNReal.ofReal_mul (hw x), ENNReal.ofReal_toReal (p.apply_ne_top x)]]

section GroupWalk
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
/-! ### PMF Convolution & Markov Walk -/
/-- Additive convolution of two probability mass functions on an additive commutative group. -/
def conv (p q : PMF G) : PMF G := p.bind fun x ↦ q.map (x + ·)
theorem conv_def (p q : PMF G) : conv p q = p.bind fun x ↦ q.map (x + ·) := by rfl
@[simp] theorem conv_apply (p q : PMF G) (x : G) : conv p q x = ∑' y : G, p (x - y) * q y := by
  classical
  have h (z : G) : (q.map (z + ·)) x = q (x - z) := by
    simp [PMF.map_apply, show ∀ y, x = z + y ↔ y = x - z from
      fun _ ↦ ⟨fun h ↦ eq_sub_of_add_eq' h.symm, fun h ↦ by subst h; abel⟩]
  simp_rw [conv, PMF.bind_apply, h]; rw [← (Equiv.subLeft x).tsum_eq]; simp
/-- Additive convolution of probability mass functions is commutative. -/
theorem conv_comm (p q : PMF G) : conv p q = conv q p := by
  ext x; rw [conv_apply, conv_apply, ← (Equiv.subLeft x).tsum_eq]; simp [mul_comm]
/-- Additive convolution of probability mass functions is associative. -/
theorem conv_assoc (p q r : PMF G) : conv (conv p q) r = conv p (conv q r) := by
  rw [conv, conv, conv, conv, PMF.bind_bind]; refine congrArg p.bind (funext fun x ↦ ?_)
  rw [PMF.bind_map, PMF.map_bind]; refine congrArg q.bind (funext fun y ↦ ?_)
  rw [PMF.map_comp]; exact congrArg (PMF.map · r) (funext fun z ↦ add_assoc x y z)
@[simp] theorem pure_zero_conv (p : PMF G) : conv (PMF.pure 0) p = p := by
  simp only [conv, PMF.pure_bind, zero_add]; exact p.map_id
@[simp] theorem conv_pure_zero (p : PMF G) : conv p (PMF.pure 0) = p := by rw [conv_comm]; simp
/-- The support of a convolution of probability mass functions is the sum of their supports. -/
theorem support_conv (p q : PMF G) : (conv p q).support = p.support + q.support := by
  rw [conv]; ext z; simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Set.mem_add]
private lemma map_addMonoidHom_conv (f : G →+ H) (p q : PMF G) :
    (conv p q).map f = conv (p.map f) (q.map f) := by
  rw [conv, conv, PMF.map_bind, PMF.bind_map]; refine congrArg p.bind (funext fun x ↦ ?_)
  dsimp only [Function.comp_apply]; rw [PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · q) (funext fun y ↦ f.map_add x y)
/-- Iterated `n`-fold convolution power `p^{(n)}` of `p : PMF G`, with `p^{(0)} = δ_0`. -/
def convPow (p : PMF G) : ℕ → PMF G | 0 => PMF.pure 0 | n + 1 => conv (convPow p n) p
@[simp] theorem convPow_zero (p : PMF G) : convPow p 0 = PMF.pure 0 := by rfl
/-- Successor recursion `p^{(n+1)} = p^{(n)} * p` for iterated convolution powers. -/
theorem convPow_succ (p : PMF G) (n : ℕ) : convPow p (n + 1) = conv (convPow p n) p := by rfl
@[simp] theorem convPow_one (p : PMF G) : convPow p 1 = p := by rw [convPow_succ]; simp
/-- Convolution powers convert addition of exponents into convolution. -/
theorem convPow_add (p : PMF G) (m n : ℕ) :
    convPow p (m + n) = conv (convPow p m) (convPow p n) := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.add_succ, convPow_succ, convPow_succ, ih, conv_assoc]
/-- Pointwise recursion formula `p^{(n+1)}(x) = \sum_{y \in G} p^{(n)}(x - y) p(y)`. -/
theorem convPow_succ_apply (p : PMF G) (n : ℕ) (x : G) :
    convPow p (n + 1) x = ∑' y : G, convPow p n (x - y) * p y := by rw [convPow_succ, conv_apply]
/-- Pushforward along an additive homomorphism commutes with convolution powers. -/
theorem map_addMonoidHom_convPow (f : G →+ H) (p : PMF G) (n : ℕ) :
    (convPow p n).map f = convPow (p.map f) n := by
  induction n with | zero => simp [PMF.pure_map] | succ n ih =>
    rw [convPow_succ, convPow_succ, map_addMonoidHom_conv, ih]
/-- Submultiplicative lower bound `p^{(m)}(x) p^{(n)}(y) \le p^{(m+n)}(x + y)`. -/
theorem mul_le_convPow_add (p : PMF G) (m n : ℕ) (x y : G) :
    convPow p m x * convPow p n y ≤ convPow p (m + n) (x + y) := by
  rw [convPow_add, conv_apply, show convPow p m x = convPow p m (x + y - y) by simp]
  exact le_tsum (fun z ↦ convPow p m (x + y - z) * convPow p n z) y
private lemma toMeasure_conv [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    [MeasurableAdd₂ G] (p q : PMF G) : (conv p q).toMeasure = p.toMeasure ∗ q.toMeasure := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [(conv p q).toMeasure_apply_singleton x (measurableSet_singleton x), conv_apply,
    show (p.toMeasure ∗ q.toMeasure) {x} =
      ∫⁻ z, ({x} : Set G).indicator (fun _ ↦ 1) z ∂(p.toMeasure ∗ q.toMeasure) by
      rw [lintegral_indicator (measurableSet_singleton x)]; simp,
    Measure.lintegral_conv (measurable_const.indicator (measurableSet_singleton x))]
  have hinner (a : G) :
      (∫⁻ b, ({x} : Set G).indicator (fun _ ↦ 1) (a + b) ∂q.toMeasure) = q (x - a) := by
    rw [show (fun b : G ↦ ({x} : Set G).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + b)) =
        ({x - a} : Set G).indicator (fun _ ↦ 1) from funext fun b ↦ by
      by_cases hb : a + b = x
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (eq_sub_of_add_eq' hb)]
      · rw [Set.indicator_of_notMem hb,
          Set.indicator_of_notMem fun h : b = x - a ↦ hb (by subst h; abel)],
      lintegral_indicator (measurableSet_singleton _)]
    simp [q.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  simp_rw [hinner]; rw [← p.toMeasure.sum_smul_dirac, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
    p.toMeasure_apply_singleton _ (measurableSet_singleton _), smul_eq_mul]
  rw [← (Equiv.subLeft x).tsum_eq]; simp
/-- `PMF.toMeasure` carries `convPow` to `MeasureTheory.Measure.convolutionPower`. -/
theorem toMeasure_convPow [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    [MeasurableAdd₂ G] (p : PMF G) (n : ℕ) :
    (convPow p n).toMeasure = p.toMeasure.convolutionPower n := by
  induction n with | zero => simp [PMF.toMeasure_pure] | succ n ih =>
    rw [convPow_succ, Measure.convolutionPower_succ, toMeasure_conv, ih]
/-- The `n`-step Markov transition probability `k_n(x, y) = p^{(n)}(y - x)`. -/
def transitionProb (p : PMF G) (n : ℕ) (x y : G) : ℝ≥0∞ := convPow p n (y - x)
theorem transitionProb_def (p : PMF G) (n : ℕ) :
    transitionProb p n = fun x y ↦ convPow p n (y - x) := by rfl
@[simp] theorem transitionProb_apply (p : PMF G) (n : ℕ) (x y : G) :
    transitionProb p n x y = convPow p n (y - x) := by rfl
/-- Singleton evaluation of `Measure.additiveWalk p.toMeasure ^ n` equals `transitionProb`. -/
theorem additiveWalk_pow_singleton_eq_transitionProb [MeasurableSpace G]
    [MeasurableSingletonClass G] [Countable G] [MeasurableAdd₂ G] (p : PMF G) (n : ℕ) (x y : G) :
    (Measure.additiveWalk p.toMeasure ^ n) x {y} = transitionProb p n x y := by
  rw [Measure.additiveWalk_pow, ← toMeasure_convPow,
    Measure.additiveWalk_apply' _ _ (measurableSet_singleton y), transitionProb_apply,
    show (fun b : G ↦ x + b) ⁻¹' ({y} : Set G) = {y - x} from Set.ext fun b ↦
      ⟨eq_sub_of_add_eq', fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact add_sub_cancel x y⟩,
    (convPow p n).toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-! ### Irreducibility, Return Times, Period, Aperiodicity, Symmetry & Total Variation -/
/-- A walk driven by `p` is irreducible if every state is reached at some positive step count. -/
def IsIrreducible (p : PMF G) : Prop := ∀ x : G, ∃ n : ℕ, 0 < n ∧ 0 < convPow p n x
theorem isIrreducible_def (p : PMF G) :
    IsIrreducible p = ∀ x : G, ∃ n : ℕ, 0 < n ∧ 0 < convPow p n x := by rfl
@[simp] theorem isIrreducible_iff (p : PMF G) :
    IsIrreducible p ↔ ∀ x : G, ∃ n : ℕ, 0 < n ∧ 0 < convPow p n x := by rfl
/-- Irreducibility is equivalent to `∀ x : G, ∃ n : ℕ, 0 < convPow p n x`. -/
theorem isIrreducible_iff_exists_nat (p : PMF G) :
    IsIrreducible p ↔ ∀ x : G, ∃ n : ℕ, 0 < convPow p n x := by
  refine ⟨fun h x ↦ let ⟨n, _, hn⟩ := h x; ⟨n, hn⟩, fun h x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨y, hy⟩ := p.support_nonempty; obtain ⟨m, hm⟩ := h (-y)
    have hy1 : 0 < convPow p 1 y := by simpa [pos_iff_ne_zero] using (p.mem_support_iff y).mp hy
    exact ⟨1 + m, by omega, by
      simpa using (ENNReal.mul_pos hy1.ne' hm.ne').trans_le (mul_le_convPow_add p 1 m y (-y))⟩
  · obtain ⟨n, hn⟩ := h x; exact ⟨n, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hx] at hn, hn⟩
/-- Equivalence between `IsIrreducible p` and kernel irreducibility of `Measure.additiveWalk`. -/
theorem isIrreducible_iff_kernel [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableAdd₂ G] (p : PMF G) :
    IsIrreducible p ↔ Kernel.IsIrreducible Measure.count (Measure.additiveWalk p.toMeasure) := by
  rw [isIrreducible_iff_exists_nat, Kernel.isIrreducible_count_iff_forall_reaches]
  simp_rw [Kernel.reaches_def, additiveWalk_pow_singleton_eq_transitionProb, transitionProb_apply]
  exact ⟨fun h x y ↦ h (y - x), fun h z ↦ by simpa using h 0 z⟩
/-- Positive return times `{n \in \mathbb{N}_+ : p^{(n)}(0) > 0}` of the random walk at `0`. -/
def returnTimes (p : PMF G) : Set ℕ := {n : ℕ | 0 < n ∧ 0 < convPow p n 0}
theorem returnTimes_def (p : PMF G) : returnTimes p = {n | 0 < n ∧ 0 < convPow p n 0} := by rfl
@[simp] theorem mem_returnTimes (p : PMF G) (n : ℕ) :
    n ∈ returnTimes p ↔ 0 < n ∧ 0 < convPow p n 0 := by rfl
/-- Positive return times form an additive subsemigroup of `ℕ`. -/
theorem add_mem_returnTimes {p : PMF G} {m n : ℕ} (hm : m ∈ returnTimes p)
    (hn : n ∈ returnTimes p) : m + n ∈ returnTimes p :=
  ⟨by have := hm.1; omega, by
    simpa using (ENNReal.mul_pos hm.2.ne' hn.2.ne').trans_le (mul_le_convPow_add p m n 0 0)⟩
/-- An irreducible random walk has at least one positive return time to `0`. -/
theorem returnTimes_nonempty_of_isIrreducible {p : PMF G} (hp : IsIrreducible p) :
    (returnTimes p).Nonempty := let ⟨n, hn0, hn⟩ := hp 0; ⟨n, hn0, hn⟩
/-- Period `\gcd\{n \in \mathbb{N}_+ : p^{(n)}(0) > 0\}` of the random walk driven by `p`. -/
def walkPeriod (p : PMF G) : ℕ := Nat.setGcd (returnTimes p)
theorem walkPeriod_def (p : PMF G) : walkPeriod p = Nat.setGcd (returnTimes p) := by rfl
/-- The walk period divides every positive return time. -/
theorem walkPeriod_dvd_of_mem_returnTimes {p : PMF G} {n : ℕ} (hn : n ∈ returnTimes p) :
    walkPeriod p ∣ n := Nat.setGcd_dvd_of_mem hn
theorem dvd_walkPeriod_iff (p : PMF G) (d : ℕ) :
    d ∣ walkPeriod p ↔ ∀ n ∈ returnTimes p, d ∣ n := Nat.dvd_setGcd_iff
/-- Every irreducible random walk has strictly positive period. -/
theorem walkPeriod_pos_of_isIrreducible {p : PMF G} (hp : IsIrreducible p) :
    0 < walkPeriod p := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨n, hn⟩ := returnTimes_nonempty_of_isIrreducible hp
  exact hn.1.ne' (Set.mem_singleton_iff.mp (Nat.setGcd_eq_zero_iff.mp h0 hn))
/-- `walkPeriod p` agrees with `ProbabilityTheory.Kernel.period` of `Measure.additiveWalk`. -/
theorem walkPeriod_eq_kernel_period [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableAdd₂ G] (p : PMF G) :
    walkPeriod p = (Measure.additiveWalk p.toMeasure).period 0 := by
  rw [walkPeriod_def, Kernel.period_def]; congr 1; ext n
  simp [Kernel.mem_returnLengths, additiveWalk_pow_singleton_eq_transitionProb]
/-- A random walk driven by `p` is aperiodic if its period equals `1`. -/
def IsAperiodic (p : PMF G) : Prop := walkPeriod p = 1
theorem isAperiodic_def (p : PMF G) : IsAperiodic p = (walkPeriod p = 1) := by rfl
@[simp] theorem isAperiodic_iff (p : PMF G) : IsAperiodic p ↔ walkPeriod p = 1 := by rfl
/-- For an irreducible aperiodic walk, `0 < convPow p n x` holds eventually. -/
theorem eventually_convPow_pos_of_isIrreducible_of_isAperiodic {p : PMF G}
    (hirr : IsIrreducible p) (hap : IsAperiodic p) (x : G) :
    ∀ᶠ n in atTop, 0 < convPow p n x := by
  have hret := Nat.eventually_mem_of_setGcd_eq_one (fun _ ha _ hb ↦ add_mem_returnTimes ha hb) hap
  rw [eventually_atTop] at hret ⊢; obtain ⟨N, hN⟩ := hret; obtain ⟨k, _, hk⟩ := hirr x
  refine ⟨N + k, fun n hn ↦ ?_⟩; have hle := mul_le_convPow_add p (n - k) k 0 x
  rw [show n - k + k = n by omega, zero_add] at hle
  exact (ENNReal.mul_pos (hN (n - k) (by omega)).2.ne' hk.ne').trans_le hle
/-- For an irreducible aperiodic walk, `0` and `x` share a positive step of positive mass. -/
theorem exists_pos_convPow_zero_and_apply {p : PMF G} (hirr : IsIrreducible p)
    (hap : IsAperiodic p) (x : G) : ∃ n : ℕ, 0 < n ∧ 0 < convPow p n 0 ∧ 0 < convPow p n x :=
  ((eventually_gt_atTop 0).and
    ((eventually_convPow_pos_of_isIrreducible_of_isAperiodic hirr hap 0).and
      (eventually_convPow_pos_of_isIrreducible_of_isAperiodic hirr hap x))).exists
/-- A probability distribution `p` on `G` is symmetric if `p(-x) = p(x)` for all `x : G`. -/
def IsSymmetricWalk (p : PMF G) : Prop := ∀ x : G, p (-x) = p x
theorem isSymmetricWalk_def (p : PMF G) : IsSymmetricWalk p = ∀ x : G, p (-x) = p x := by rfl
@[simp] theorem isSymmetricWalk_iff (p : PMF G) : IsSymmetricWalk p ↔ ∀ x, p (-x) = p x := by rfl
/-- Symmetry of a probability mass function is preserved under additive pushforward. -/
theorem IsSymmetricWalk.map {p : PMF G} (hp : IsSymmetricWalk p) (f : G →+ H) :
    IsSymmetricWalk (p.map f) := fun y ↦ by
  rw [PMF.map_apply, PMF.map_apply, ← (Equiv.neg G).tsum_eq]
  exact tsum_congr fun x ↦ by rw [Equiv.neg_apply, map_neg, neg_inj, hp x]
/-- Pointwise absolute differences of real probability masses of any two `PMF`s are summable. -/
theorem summable_abs_toReal_sub {α : Type*} (p q : PMF α) :
    Summable fun x : α ↦ |(p x).toReal - (q x).toReal| :=
  ((summable_pmf_toReal p).sub (summable_pmf_toReal q)).abs
/-- Total variation norm `\|p - q\| = \frac{1}{2} \sum_{x \in G} |p(x) - q(x)|`. -/
def pmfTvNorm {α : Type*} (p q : PMF α) : ℝ := (1 / 2 : ℝ) * ∑' x, |(p x).toReal - (q x).toReal|
theorem pmfTvNorm_def {α : Type*} (p q : PMF α) :
    pmfTvNorm p q = (1 / 2 : ℝ) * ∑' x : α, |(p x).toReal - (q x).toReal| := by rfl
/-- `pmfTvNorm p q` equals half of `MeasureTheory.tvDist p.toMeasure q.toMeasure`. -/
theorem pmfTvNorm_eq_half_tvDist {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    pmfTvNorm p q = (1 / 2 : ℝ) * MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  rw [pmfTvNorm, MeasureTheory.tvDist_eq_tsum_abs_singleton]; congr 1; exact tsum_congr fun x ↦ by
    simp [Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x),
      q.toMeasure_apply_singleton x (measurableSet_singleton x)]
private lemma toMeasure_real_eq_tsum_indicator {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = ∑' x : α, A.indicator (fun x ↦ (p x).toReal) x := by
  rw [Measure.real, PMF.toMeasure_apply_eq_tsum,
    ENNReal.tsum_toReal_eq fun x ↦ (A.indicator_le_self p x).trans_lt (p.apply_lt_top x) |>.ne]
  exact tsum_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
/-- `pmfTvNorm p q` equals the event supremum `\sup_{A \subseteq \alpha} |p(A) - q(A)|`. -/
theorem pmfTvNorm_eq_sSup_abs_sub {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) : pmfTvNorm p q =
      sSup ((fun A : Set α ↦ |p.toMeasure.real A - q.toMeasure.real A|) '' Set.univ) := by
  let d : α → ℝ := fun x ↦ (p x).toReal - (q x).toReal
  have hd : Summable d := (summable_pmf_toReal p).sub (summable_pmf_toReal q)
  have hd_abs : Summable fun x ↦ |d x| := summable_abs_toReal_sub p q
  have h2 (A : Set α) : 2 * (p.toMeasure.real A - q.toMeasure.real A) =
      ∑' x, (A.indicator d x - Aᶜ.indicator d x) := by
    have h1 : p.toMeasure.real A - q.toMeasure.real A = ∑' x, A.indicator d x := by
      rw [toMeasure_real_eq_tsum_indicator, toMeasure_real_eq_tsum_indicator,
        ← ((summable_pmf_toReal p).indicator A).tsum_sub ((summable_pmf_toReal q).indicator A)]
      exact tsum_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [d, hx]
    have h0 : ∑' x, A.indicator d x + ∑' x, Aᶜ.indicator d x = 0 := by
      rw [← (hd.indicator A).tsum_add (hd.indicator Aᶜ)]
      simp [d, Summable.tsum_sub (summable_pmf_toReal p) (summable_pmf_toReal q), tsum_pmf_toReal]
    have := (hd.indicator A).tsum_sub (hd.indicator Aᶜ); linarith
  have hub (A : Set α) : |p.toMeasure.real A - q.toMeasure.real A| ≤ pmfTvNorm p q := by
    have habs : (fun x ↦ |A.indicator d x - Aᶜ.indicator d x|) = fun x ↦ |d x| :=
      funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
    have hle : |∑' x, (A.indicator d x - Aᶜ.indicator d x)| ≤ ∑' x, |d x| := by
      simpa [Real.norm_eq_abs, habs] using norm_tsum_le_tsum_norm (f := fun x ↦
        A.indicator d x - Aᶜ.indicator d x) (by simpa [Real.norm_eq_abs, habs] using hd_abs)
    rw [← h2 A, abs_mul, abs_of_pos (zero_lt_two' ℝ)] at hle; rw [pmfTvNorm]
    change |p.toMeasure.real A - q.toMeasure.real A| ≤ (1 / 2 : ℝ) * ∑' x, |d x|; linarith
  let B : Set α := {x : α | 0 ≤ d x}
  have hB : |p.toMeasure.real B - q.toMeasure.real B| = pmfTvNorm p q := by
    have hpt : (fun x ↦ B.indicator d x - Bᶜ.indicator d x) = fun x ↦ |d x| := funext fun x ↦ by
      by_cases hx : 0 ≤ d x
      · simp [B, hx, abs_of_nonneg hx]
      · simp [B, hx, abs_of_neg (lt_of_not_ge hx)]
    have h := hpt ▸ h2 B; have : 0 ≤ ∑' x, |d x| := tsum_nonneg fun x ↦ abs_nonneg (d x)
    rw [abs_of_nonneg (by linarith), pmfTvNorm]
    change p.toMeasure.real B - q.toMeasure.real B = (1 / 2 : ℝ) * ∑' x, |d x|; linarith
  exact le_antisymm (hB ▸ le_csSup ⟨_, by rintro _ ⟨A, -, rfl⟩; exact hub A⟩ ⟨B, trivial, rfl⟩)
    (csSup_le ⟨_, ⟨∅, trivial, rfl⟩⟩ (by rintro _ ⟨A, -, rfl⟩; exact hub A))
/-- Translation operator `\tau_y(p)` pushing `p` forward by `(· + y)`. -/
def translatePMF (y : G) (p : PMF G) : PMF G := p.map (· + y)
theorem translatePMF_def (y : G) (p : PMF G) : translatePMF y p = p.map (· + y) := by rfl
@[simp] theorem translatePMF_apply (y : G) (p : PMF G) (x : G) :
    translatePMF y p x = p (x - y) := by
  classical simp [translatePMF, PMF.map_apply, show ∀ z, x = z + y ↔ z = x - y from
    fun _ ↦ ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by subst h; abel⟩]
/-- Uniform distribution on a finite additive subgroup `H ≤ G`, assigning `|H|⁻¹` on `H`. -/
def uniformOnAddSubgroup (H : AddSubgroup G) [Finite H] : PMF G :=
  ⟨(H : Set G).indicator fun _ ↦ (Nat.card H : ℝ≥0∞)⁻¹, by
    let hfin := (H : Set G).toFinite; let s := hfin.toFinset
    have hcard : s.card = Nat.card H :=
      (Set.ncard_eq_toFinset_card _ hfin).symm.trans (Nat.card_coe_set_eq (H : Set G)).symm
    have hsum : ∑ x ∈ s, (H : Set G).indicator (fun _ ↦ (Nat.card H : ℝ≥0∞)⁻¹) x = 1 := by
      rw [Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hx) _,
        Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne') (ENNReal.natCast_ne_top _)]
    exact hsum ▸ hasSum_sum_of_ne_finset_zero fun x hx ↦
      Set.indicator_of_notMem (hx ∘ hfin.mem_toFinset.mpr) _⟩
/-- Pointwise probability mass of `uniformOnAddSubgroup H`. -/
theorem uniformOnAddSubgroup_apply (H : AddSubgroup G) [Finite H] (x : G) [Decidable (x ∈ H)] :
    uniformOnAddSubgroup H x = if x ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  change (H : Set G).indicator (fun _ ↦ (Nat.card H : ℝ≥0∞)⁻¹) x = _
  by_cases hx : x ∈ H <;> simp [hx]
@[simp] theorem toReal_uniformOnAddSubgroup_apply (H : AddSubgroup G) [Finite H] (x : G)
    [Decidable (x ∈ H)] :
    (uniformOnAddSubgroup H x).toReal = if x ∈ H then (Nat.card H : ℝ)⁻¹ else 0 := by
  rw [uniformOnAddSubgroup_apply]; split_ifs <;> simp
@[simp] theorem support_uniformOnAddSubgroup (H : AddSubgroup G) [Finite H] :
    (uniformOnAddSubgroup H).support = (H : Set G) := by
  classical ext x; by_cases hx : x ∈ H <;>
    simp [PMF.mem_support_iff, uniformOnAddSubgroup_apply, hx, ENNReal.natCast_ne_top]

/-! ### Word Norm & Finite Second Moments `\mathcal{M}_2(G)` (Section 1, lines 132–140) -/
/-- A finite subset `S` of `G` is a finite symmetric generating set of `G`. -/
def IsFinSymmGenSet (S : Finset G) : Prop :=
  (∀ x ∈ S, -x ∈ S) ∧ AddSubgroup.closure (S : Set G) = ⊤
theorem isFinSymmGenSet_def (S : Finset G) :
    IsFinSymmGenSet S = ((∀ x ∈ S, -x ∈ S) ∧ AddSubgroup.closure (S : Set G) = ⊤) := by rfl
@[simp] theorem isFinSymmGenSet_iff (S : Finset G) :
    IsFinSymmGenSet S ↔ (∀ x ∈ S, -x ∈ S) ∧ AddSubgroup.closure (S : Set G) = ⊤ := by rfl
variable (G) in
/-- Every finitely-generated additive abelian group admits a finite symmetric generating set. -/
theorem exists_isFinSymmGenSet [AddGroup.FG G] : ∃ S : Finset G, IsFinSymmGenSet S := by
  classical
  obtain ⟨_, hTc, hTf⟩ := AddGroup.fg_iff.mp ‹AddGroup.FG G›; let T := hTf.toFinset
  refine ⟨T ∪ T.image (- ·), fun x hx ↦ ?_,
    top_unique (hTc ▸ AddSubgroup.closure_mono (by simp [T]))⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rw [neg_neg]; exact Finset.mem_union_left _ hy
private lemma sum_neg_reindex {S : Finset G} (hS : ∀ g ∈ S, -g ∈ S) (c : G → ℕ) :
    ∑ g ∈ S, c (-g) • g = -∑ g ∈ S, c g • g := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_bij (fun g _ ↦ -g) (fun g hg ↦ hS g hg)
    (fun _ _ _ _ ↦ neg_inj.mp) (fun g hg ↦ ⟨-g, hS g hg, neg_neg g⟩) (fun _ _ ↦ by simp)
/-- Word norm `|x|_S` with respect to `S : Finset G`. -/
def wordNorm (S : Finset G) (x : G) : ℕ :=
  sInf {m : ℕ | ∃ c : G → ℕ, (∀ g ∉ S, c g = 0) ∧ (∑ g ∈ S, c g = m) ∧ ∑ g ∈ S, c g • g = x}
theorem wordNorm_def (S : Finset G) (x : G) : wordNorm S x =
    sInf {m | ∃ c : G → ℕ, (∀ g ∉ S, c g = 0) ∧ (∑ g ∈ S, c g = m) ∧ ∑ g ∈ S, c g • g = x} := by rfl
/-- Every `x : G` admits a non-negative integer word representation over `S`. -/
theorem wordNorm_set_nonempty {S : Finset G} (hS : IsFinSymmGenSet S) (x : G) :
    {m : ℕ | ∃ c : G → ℕ,
      (∀ g ∉ S, c g = 0) ∧ (∑ g ∈ S, c g = m) ∧ ∑ g ∈ S, c g • g = x}.Nonempty := by
  classical
  let K : AddSubgroup G :=
    { carrier := {y : G | ∃ c : G → ℕ, (∀ g ∉ S, c g = 0) ∧ ∑ g ∈ S, c g • g = y}
      zero_mem' := ⟨0, fun _ _ ↦ rfl, by simp⟩
      add_mem' := fun ⟨c₁, h₁0, h₁⟩ ⟨c₂, h₂0, h₂⟩ ↦
        ⟨fun g ↦ c₁ g + c₂ g, fun g hg ↦ by simp [h₁0 g hg, h₂0 g hg],
          by simp_rw [add_smul, Finset.sum_add_distrib, h₁, h₂]⟩
      neg_mem' := fun ⟨c, hc0, h⟩ ↦
        ⟨fun g ↦ c (-g), fun g hg ↦ hc0 (-g) fun hn ↦ hg (by simpa using hS.1 _ hn),
          by dsimp only; rw [sum_neg_reindex hS.1 c, h]⟩ }
  have hle : AddSubgroup.closure (S : Set G) ≤ K := (AddSubgroup.closure_le K).mpr fun s hs ↦
    ⟨fun g ↦ if g = s then 1 else 0,
      fun g hg ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_coe.mp hs) hg,
      by simp [Finset.mem_coe.mp hs]⟩
  obtain ⟨c, hc0, hcsum⟩ := hle (hS.2.symm ▸ AddSubgroup.mem_top x); exact ⟨_, c, hc0, rfl, hcsum⟩
private lemma exists_wordNorm_rep {S : Finset G} (hS : IsFinSymmGenSet S) (x : G) :
    ∃ c : G → ℕ, (∀ g ∉ S, c g = 0) ∧ (∑ g ∈ S, c g = wordNorm S x) ∧ ∑ g ∈ S, c g • g = x :=
  Nat.sInf_mem (wordNorm_set_nonempty hS x)
@[simp] theorem wordNorm_zero (S : Finset G) : wordNorm S 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨0, fun _ _ ↦ rfl, by simp, by simp⟩)
private lemma wordNorm_le_one_of_mem {S : Finset G} {x : G} (hx : x ∈ S) : wordNorm S x ≤ 1 := by
  classical exact Nat.sInf_le ⟨fun g ↦ if g = x then 1 else 0,
    fun g hg ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx) hg, by simp [hx], by simp [hx]⟩
/-- Subadditivity `|x + y|_S \le |x|_S + |y|_S` of the word norm. -/
theorem wordNorm_add_le {S : Finset G} (hS : IsFinSymmGenSet S) (x y : G) :
    wordNorm S (x + y) ≤ wordNorm S x + wordNorm S y := by
  obtain ⟨c₁, hc₁0, hc₁m, rfl⟩ := exists_wordNorm_rep hS x
  obtain ⟨c₂, hc₂0, hc₂m, rfl⟩ := exists_wordNorm_rep hS y
  exact Nat.sInf_le ⟨fun g ↦ c₁ g + c₂ g, fun g hg ↦ by simp [hc₁0 g hg, hc₂0 g hg],
    by rw [Finset.sum_add_distrib, hc₁m, hc₂m], by simp_rw [add_smul, Finset.sum_add_distrib]⟩
/-- Symmetry `|-x|_S = |x|_S` of the word norm for a finite symmetric generating set. -/
theorem wordNorm_neg {S : Finset G} (hS : IsFinSymmGenSet S) (x : G) :
    wordNorm S (-x) = wordNorm S x := by
  have hle (y : G) : wordNorm S (-y) ≤ wordNorm S y := by
    obtain ⟨c, hc0, hcm, hy⟩ := exists_wordNorm_rep hS y
    exact Nat.sInf_le ⟨fun g ↦ c (-g), fun g hg ↦ hc0 (-g) fun hn ↦ hg (by simpa using hS.1 _ hn),
      hcm ▸ Finset.sum_bij (fun g _ ↦ -g) (fun g hg ↦ hS.1 g hg) (fun _ _ _ _ ↦ neg_inj.mp)
        (fun g hg ↦ ⟨-g, hS.1 g hg, neg_neg g⟩) (fun _ _ ↦ rfl),
      by dsimp only; rw [sum_neg_reindex hS.1, hy]⟩
  exact le_antisymm (hle x) (by simpa using hle (-x))
private lemma wordNorm_nsmul_le {S : Finset G} (hS : IsFinSymmGenSet S) (n : ℕ) (x : G) :
    wordNorm S (n • x) ≤ n * wordNorm S x := by
  induction n with | zero => simp | succ n ih =>
    rw [succ_nsmul, Nat.succ_mul]; exact (wordNorm_add_le hS _ _).trans (by omega)
private lemma wordNorm_zsmul_le {S : Finset G} (hS : IsFinSymmGenSet S) (n : ℤ) (x : G) :
    wordNorm S (n • x) ≤ n.natAbs * wordNorm S x := by
  cases n <;> simpa [negSucc_zsmul, wordNorm_neg hS] using wordNorm_nsmul_le hS _ x
private lemma wordNorm_sum_le {ι : Type*} {S : Finset G} (hS : IsFinSymmGenSet S)
    (T : Finset ι) (f : ι → G) : wordNorm S (∑ i ∈ T, f i) ≤ ∑ i ∈ T, wordNorm S (f i) := by
  classical induction T using Finset.induction with | empty => simp | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wordNorm_add_le hS _ _).trans (Nat.add_le_add_left ih _)
private lemma wordNorm_map_le {S₁ : Finset H} {S₂ : Finset G} (hS₁ : IsFinSymmGenSet S₁)
    (hS₂ : IsFinSymmGenSet S₂) (f : G →+ H) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : G, wordNorm S₁ (f x) ≤ C * wordNorm S₂ x := by
  refine ⟨1 + S₂.sup (fun g ↦ wordNorm S₁ (f g)), by omega, fun x ↦ ?_⟩
  obtain ⟨c, -, hcm, hx⟩ := exists_wordNorm_rep hS₂ x; conv_lhs => rw [← hx, map_sum]
  calc wordNorm S₁ (∑ g ∈ S₂, f (c g • g))
      ≤ ∑ g ∈ S₂, c g * wordNorm S₁ (f g) := by
        simp_rw [map_nsmul]; exact (wordNorm_sum_le hS₁ S₂ _).trans
          (Finset.sum_le_sum fun g _ ↦ wordNorm_nsmul_le hS₁ (c g) (f g))
    _ ≤ ∑ g ∈ S₂, c g * (1 + S₂.sup fun h ↦ wordNorm S₁ (f h)) :=
        Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_left _ <|
          (Finset.le_sup (f := fun h ↦ wordNorm S₁ (f h)) hg).trans (Nat.le_add_left _ 1)
    _ = (1 + S₂.sup fun h ↦ wordNorm S₁ (f h)) * wordNorm S₂ x := by
        rw [← Finset.sum_mul, hcm, mul_comm]
/-- Bi-Lipschitz equivalence of word norms for any two finite symmetric generating sets. -/
theorem exists_wordNorm_le_mul {S₁ S₂ : Finset G} (hS₁ : IsFinSymmGenSet S₁)
    (hS₂ : IsFinSymmGenSet S₂) : ∃ C : ℕ, 0 < C ∧ ∀ x : G, wordNorm S₁ x ≤ C * wordNorm S₂ x :=
  wordNorm_map_le hS₁ hS₂ (AddMonoidHom.id G)
/-- Membership in `\mathcal{M}_2(G)`: `\sum_{x \in G} |x|_S^2 p(x) < \infty`. -/
def HasFiniteSecondMoment (p : PMF G) : Prop :=
  ∀ S : Finset G, IsFinSymmGenSet S → Summable fun x : G ↦ ((wordNorm S x : ℝ) ^ 2) * (p x).toReal
theorem hasFiniteSecondMoment_def (p : PMF G) : HasFiniteSecondMoment p =
    ∀ S, IsFinSymmGenSet S → Summable fun x ↦ ((wordNorm S x : ℝ) ^ 2) * (p x).toReal := by rfl
theorem hasFiniteSecondMoment_iff (p : PMF G) : HasFiniteSecondMoment p ↔
    ∀ S, IsFinSymmGenSet S → Summable fun x ↦ ((wordNorm S x : ℝ) ^ 2) * (p x).toReal := by rfl
/-- Finite second moments hold for all finite symmetric generating sets iff they hold for one. -/
theorem hasFiniteSecondMoment_iff_exists [AddGroup.FG G] (p : PMF G) :
    HasFiniteSecondMoment p ↔ ∃ S : Finset G, IsFinSymmGenSet S ∧
      Summable fun x : G ↦ ((wordNorm S x : ℝ) ^ 2) * (p x).toReal := by
  refine ⟨fun hp ↦ let ⟨S, hS⟩ := exists_isFinSymmGenSet G; ⟨S, hS, hp S hS⟩, ?_⟩
  rintro ⟨S₀, hS₀, hsum⟩ S hS; obtain ⟨C, _, hC⟩ := exists_wordNorm_le_mul hS hS₀
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (hsum.mul_left ((C : ℝ) ^ 2))
  have hle : (wordNorm S x : ℝ) ≤ (C : ℝ) * (wordNorm S₀ x : ℝ) := by exact_mod_cast hC x
  have hsq := (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (mul_pow _ _ 2)
  exact (mul_le_mul_of_nonneg_right hsq ENNReal.toReal_nonneg).trans_eq (by ring)
/-- Every finitely-supported probability mass function has finite second moments. -/
theorem HasFiniteSecondMoment.of_support_finite {p : PMF G}
    (hp : p.support.Finite) : HasFiniteSecondMoment p := fun _ _ ↦
  summable_of_ne_finset_zero (s := hp.toFinset) fun x hx ↦ by
    have hp0 : p x = 0 := by_contra fun h ↦ hx (hp.mem_toFinset.mpr ((p.mem_support_iff x).mpr h))
    simp [hp0]
/-- On a finite additive commutative group, every `PMF` has finite second moments. -/
theorem hasFiniteSecondMoment_of_finite [Finite G] (p : PMF G) : HasFiniteSecondMoment p :=
  HasFiniteSecondMoment.of_support_finite p.support.toFinite
/-- Finite second moments are preserved under pushforward along additive homomorphisms. -/
theorem HasFiniteSecondMoment.map_addMonoidHom [AddGroup.FG G] [AddGroup.FG H] {p : PMF G}
    (hp : HasFiniteSecondMoment p) (f : G →+ H) : HasFiniteSecondMoment (p.map f) := by
  classical
  obtain ⟨S₂, hS₂⟩ := exists_isFinSymmGenSet G; obtain ⟨S₁, hS₁⟩ := exists_isFinSymmGenSet H
  obtain ⟨C, _, hC⟩ := wordNorm_map_le hS₁ hS₂ f
  refine (hasFiniteSecondMoment_iff_exists _).mpr
    ⟨S₁, hS₁, (summable_mul_pmf_iff (fun _ ↦ sq_nonneg _) (p.map f)).mpr ?_⟩
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]; rw [tsum_comm]
  simp_rw [tsum_ite_eq]
  have hdom : Summable fun x : G ↦ ((C : ℝ) ^ 2 * (wordNorm S₂ x : ℝ) ^ 2) * (p x).toReal :=
    ((hp S₂ hS₂).mul_left ((C : ℝ) ^ 2)).congr fun _ ↦ by ring
  refine ne_top_of_le_ne_top ((summable_mul_pmf_iff (fun _ ↦ by positivity) p).mp hdom)
    (tsum_le_tsum fun x ↦ ?_)
  have hCx : (wordNorm S₁ (f x) : ℝ) ≤ (C : ℝ) * (wordNorm S₂ x : ℝ) := by exact_mod_cast hC x
  have hsq := (pow_le_pow_left₀ (by positivity) hCx 2).trans_eq (mul_pow _ _ 2)
  gcongr
/-- Pushforward along an additive isomorphism preserves and reflects finite second moments. -/
theorem hasFiniteSecondMoment_map_addEquiv_iff [AddGroup.FG G] [AddGroup.FG H] (e : G ≃+ H)
    (p : PMF G) : HasFiniteSecondMoment (p.map e.toAddMonoidHom) ↔ HasFiniteSecondMoment p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addMonoidHom e.toAddMonoidHom⟩
  have hid : (p.map e.toAddMonoidHom).map e.symm.toAddMonoidHom = p := by
    rw [PMF.map_comp]
    exact (congrArg (PMF.map · p) (funext fun x ↦ e.symm_apply_apply x)).trans (PMF.map_id p)
  exact hid ▸ h.map_addMonoidHom e.symm.toAddMonoidHom
/-- On `Fin k → ℤ`, `HasFiniteSecondMoment p` is equivalent to summability of
`(\sum_i b_i^2) p(b)`. -/
theorem hasFiniteSecondMoment_intVec_iff {k : ℕ} (p : PMF (Fin k → ℤ)) :
    HasFiniteSecondMoment p ↔
      Summable fun b : Fin k → ℤ ↦ (∑ i : Fin k, (b i : ℝ) ^ 2) * (p b).toReal := by
  classical
  have hb (b : Fin k → ℤ) : b = ∑ i : Fin k, b i • Pi.single i (1 : ℤ) := by
    ext j; simp [Pi.single_apply]
  let S : Finset (Fin k → ℤ) :=
    Finset.univ.biUnion fun i : Fin k ↦ {Pi.single i (1 : ℤ), -Pi.single i (1 : ℤ)}
  have hmem (i : Fin k) : Pi.single i (1 : ℤ) ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩
  have hS : IsFinSymmGenSet S := ⟨fun x hx ↦ by
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases Finset.mem_insert.mp hxi with rfl | hxi
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hxi, neg_neg]; exact Finset.mem_insert_self _ _,
    top_unique fun b _ ↦ hb b ▸ sum_mem fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (hmem i)) (b i)⟩
  refine ⟨fun hp ↦ ?_, fun hsum ↦ (hasFiniteSecondMoment_iff_exists p).mpr ⟨S, hS, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun b ↦ ?_)
      ((hp S hS).mul_left (k : ℝ))
    obtain ⟨c, -, hcm, hcb⟩ := exists_wordNorm_rep hS b
    have hcoord (j : Fin k) : (b j : ℝ) ^ 2 ≤ (wordNorm S b : ℝ) ^ 2 := by
      have hgen (g : Fin k → ℤ) (hg : g ∈ S) : |(g j : ℝ)| ≤ 1 := by
        obtain ⟨i₀, -, hgi⟩ := Finset.mem_biUnion.mp hg
        rcases Finset.mem_insert.mp hgi with rfl | hgi
        · by_cases h : j = i₀ <;> simp [h]
        · rw [Finset.mem_singleton.mp hgi]; by_cases h : j = i₀ <;> simp [h]
      have habs : |(b j : ℝ)| ≤ wordNorm S b := by
        rw [show (b j : ℝ) = ∑ g ∈ S, (c g : ℝ) * (g j : ℝ) by
          simpa using congrArg (fun v : Fin k → ℤ ↦ (v j : ℝ)) hcb.symm, ← hcm, Nat.cast_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hgen g hg))
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_sq : ∑ j : Fin k, (b j : ℝ) ^ 2 ≤ (k : ℝ) * (wordNorm S b : ℝ) ^ 2 := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
    exact (mul_le_mul_of_nonneg_right hsum_sq ENNReal.toReal_nonneg).trans_eq (by ring)
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun b ↦ ?_) (hsum.mul_left (k : ℝ))
    have hup : wordNorm S b ≤ ∑ i : Fin k, (b i).natAbs := by
      conv_lhs => rw [hb b]
      exact (wordNorm_sum_le hS Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦
        (wordNorm_zsmul_le hS (b i) _).trans
          (by simpa using Nat.mul_le_mul_left (b i).natAbs (wordNorm_le_one_of_mem (hmem i))))
    have hupR : (wordNorm S b : ℝ) ≤ ∑ i : Fin k, |(b i : ℝ)| :=
      (Nat.cast_le.mpr hup).trans_eq ((Nat.cast_sum _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ (Nat.cast_natAbs (b i)).trans Int.cast_abs))
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k ↦ |(b i : ℝ)|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hupR 2).trans hcs)
      ENNReal.toReal_nonneg).trans_eq (by ring)

/-! ### Basepoint-Invariant Walk Subgroup `G_p` -/
/-- For any `x, x' ∈ S`, the additive subgroups generated by `S - x` and `S - x'` coincide. -/
theorem addSubgroup_closure_sub_eq {S : Set G} {x x' : G} (hx : x ∈ S) (hx' : x' ∈ S) :
    AddSubgroup.closure ((· - x) '' S) = AddSubgroup.closure ((· - x') '' S) := by
  have hle {a b : G} (_ : a ∈ S) (hb : b ∈ S) :
      AddSubgroup.closure ((· - b) '' S) ≤ AddSubgroup.closure ((· - a) '' S) :=
    (AddSubgroup.closure_le _).mpr <| by
      rintro _ ⟨s, hs, rfl⟩
      simpa [sub_sub_sub_cancel_right] using sub_mem
        (AddSubgroup.subset_closure (Set.mem_image_of_mem (· - a) hs))
        (AddSubgroup.subset_closure (Set.mem_image_of_mem (· - a) hb))
  exact le_antisymm (hle hx' hx) (hle hx hx')
/-- Canonical choice-free support-difference subgroup `G_p` generated by support differences. -/
def walkSubgroup (p : PMF G) : AddSubgroup G :=
  AddSubgroup.closure {z : G | ∃ x ∈ p.support, ∃ y ∈ p.support, z = x - y}
theorem walkSubgroup_def (p : PMF G) : walkSubgroup p =
    AddSubgroup.closure {z : G | ∃ x ∈ p.support, ∃ y ∈ p.support, z = x - y} := by rfl
/-- Every pairwise difference of elements in `p.support` belongs to `walkSubgroup p`. -/
theorem sub_mem_walkSubgroup {p : PMF G} {x y : G} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    x - y ∈ walkSubgroup p := AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩
/-- For any `x₀ ∈ p.support`, `walkSubgroup p` equals `\langle\mathrm{supp}(p) - x₀\rangle`. -/
theorem walkSubgroup_eq_closure_sub {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support) :
    walkSubgroup p = AddSubgroup.closure ((· - x₀) '' p.support) :=
  le_antisymm ((AddSubgroup.closure_le _).mpr <| by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simpa [sub_sub_sub_cancel_right] using
        sub_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem (· - x₀) hx))
          (AddSubgroup.subset_closure (Set.mem_image_of_mem (· - x₀) hy)))
    (AddSubgroup.closure_mono fun _ ⟨x, hx, h⟩ ↦ ⟨x, hx, x₀, hx₀, h.symm⟩)
/-- Pushforward along an additive homomorphism maps `walkSubgroup` to its image. -/
theorem walkSubgroup_map (f : G →+ H) (p : PMF G) :
    walkSubgroup (p.map f) = (walkSubgroup p).map f := by
  have himg : {z : H | ∃ x ∈ (p.map f).support, ∃ y ∈ (p.map f).support, z = x - y} =
      f '' {z : G | ∃ x ∈ p.support, ∃ y ∈ p.support, z = x - y} := Set.ext fun z ↦ by
    simp only [Set.mem_ofPred_eq, PMF.support_map, Set.mem_image]; exact
      ⟨fun ⟨_, ⟨x, hx, ha⟩, _, ⟨y, hy, hb⟩, hz⟩ ↦
        ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by rw [map_sub, ha, hb, hz]⟩,
        fun ⟨_, ⟨x, hx, y, hy, hw⟩, hfw⟩ ↦
          ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, by rw [← hfw, hw, map_sub]⟩⟩
  rw [walkSubgroup, walkSubgroup, himg, AddMonoidHom.map_closure]
end GroupWalk

/-! ### Pontryagin Dual, Fourier Transform `\widehat{p}` & Inversion -/
section Fourier
variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
local notation "Ĝ" => PontryaginDual (Multiplicative G)
private lemma circle_coe_inv (z : Circle) : ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := by
  rw [Circle.coe_inv]; refine inv_eq_of_mul_eq_one_right ?_
  rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
/-- Complex-valued evaluation `\chi_\xi(x)` of a character `\xi \in \widehat{G}` at `x \in G`. -/
def charEval (ξ : Ĝ) (x : G) : ℂ := (ξ (ofAdd x) : ℂ)
theorem charEval_def (ξ : Ĝ) (x : G) : charEval ξ x = (ξ (ofAdd x) : ℂ) := by rfl
@[simp] theorem charEval_zero (ξ : Ĝ) : charEval ξ 0 = 1 := by simp [charEval]
theorem charEval_add (ξ : Ĝ) (x y : G) : charEval ξ (x + y) = charEval ξ x * charEval ξ y := by
  simp [charEval, ofAdd_add, map_mul]
theorem charEval_neg (ξ : Ĝ) (x : G) : charEval ξ (-x) = star (charEval ξ x) := by
  rw [charEval, ofAdd_neg, map_inv, circle_coe_inv, charEval]
theorem charEval_sub (ξ : Ĝ) (x y : G) :
    charEval ξ (x - y) = charEval ξ x * star (charEval ξ y) := by
  rw [sub_eq_add_neg, charEval_add, charEval_neg]
theorem charEval_nsmul (ξ : Ĝ) (n : ℕ) (x : G) : charEval ξ (n • x) = charEval ξ x ^ n := by
  simp [charEval, ofAdd_nsmul, map_pow]
theorem charEval_zsmul (ξ : Ĝ) (n : ℤ) (x : G) : charEval ξ (n • x) = charEval ξ x ^ n := by
  simp [charEval, ofAdd_zsmul, map_zpow]
@[simp] theorem norm_charEval (ξ : Ĝ) (x : G) : ‖charEval ξ x‖ = 1 := by exact Circle.norm_coe _
@[simp] theorem charEval_one (x : G) : charEval (1 : Ĝ) x = 1 := by simp [charEval]
theorem charEval_mul (ξ₁ ξ₂ : Ĝ) (x : G) :
    charEval (ξ₁ * ξ₂) x = charEval ξ₁ x * charEval ξ₂ x := by exact Circle.coe_mul _ _
theorem charEval_inv (ξ : Ĝ) (x : G) : charEval ξ⁻¹ x = star (charEval ξ x) := by
  exact circle_coe_inv _
/-- Evaluation at a fixed `x : G` is continuous on `PontryaginDual (Multiplicative G)`. -/
theorem continuous_charEval (x : G) : Continuous fun ξ : Ĝ ↦ charEval ξ x :=
  (funext fun ξ ↦ (PontryaginDual.evalBoundedContinuous_apply x ξ).symm) ▸
    (PontryaginDual.evalBoundedContinuous x).continuous
section DualMap
variable [DiscreteTopology G] [AddCommGroup H] [TopologicalSpace H]
/-- Contravariant Pontryagin dual homomorphism `\widehat{H} \to \widehat{G}` induced by `f`. -/
def dualMap (f : G →+ H) : PontryaginDual (Multiplicative H) →ₜ* Ĝ :=
  PontryaginDual.map ⟨f.toMultiplicative, continuous_of_discreteTopology⟩
theorem dualMap_def (f : G →+ H) :
    dualMap f = PontryaginDual.map ⟨f.toMultiplicative, continuous_of_discreteTopology⟩ := by rfl
@[simp] theorem dualMap_apply (f : G →+ H) (ξ : PontryaginDual (Multiplicative H)) (x : G) :
    dualMap f ξ (ofAdd x) = ξ (ofAdd (f x)) := by rfl
@[simp] theorem charEval_dualMap (f : G →+ H) (ξ : PontryaginDual (Multiplicative H)) (x : G) :
    charEval (dualMap f ξ) x = charEval ξ (f x) := by rfl
@[simp] theorem dualMap_symm_dualMap [DiscreteTopology H] (e : G ≃+ H) (ξ : Ĝ) :
    dualMap (e : G →+ H) (dualMap (e.symm : H →+ G) ξ) = ξ :=
  PontryaginDual.ext fun g ↦ by rw [← ofAdd_toAdd g, dualMap_apply, dualMap_apply]; simp
@[simp] theorem dualMap_dualMap_symm [DiscreteTopology H] (e : G ≃+ H)
    (ξ : PontryaginDual (Multiplicative H)) :
    dualMap (e.symm : H →+ G) (dualMap (e : G →+ H) ξ) = ξ :=
  PontryaginDual.ext fun g ↦ by rw [← ofAdd_toAdd g, dualMap_apply, dualMap_apply]; simp
/-- Contravariant topological group isomorphism `\widehat{H} \simeq_{t*} \widehat{G}` induced by
`e : G ≃+ H`. -/
def dualEquiv [DiscreteTopology H] (e : G ≃+ H) : PontryaginDual (Multiplicative H) ≃ₜ* Ĝ :=
  ⟨⟨⟨dualMap (e : G →+ H), dualMap (e.symm : H →+ G),
    dualMap_dualMap_symm e, dualMap_symm_dualMap e⟩, map_mul (dualMap (e : G →+ H))⟩,
    (dualMap (e : G →+ H)).continuous, (dualMap (e.symm : H →+ G)).continuous⟩
@[simp] theorem dualEquiv_apply [DiscreteTopology H] (e : G ≃+ H)
    (ξ : PontryaginDual (Multiplicative H)) : dualEquiv e ξ = dualMap (e : G →+ H) ξ := by rfl
@[simp] theorem dualEquiv_symm_apply [DiscreteTopology H] (e : G ≃+ H) (ξ : Ĝ) :
    (dualEquiv e).symm ξ = dualMap (e.symm : H →+ G) ξ := by rfl
theorem dualEquiv_symm [DiscreteTopology H] (e : G ≃+ H) :
    (dualEquiv e).symm = dualEquiv e.symm := by ext; rfl
end DualMap
/-- Fourier transform `\widehat{p}(\xi) = \sum_{x \in G} p(x)\chi_\xi(x)` of `p : PMF G`. -/
def fourierTransform (p : PMF G) (ξ : Ĝ) : ℂ := ∑' x : G, ((p x).toReal : ℂ) * charEval ξ x
theorem fourierTransform_def (p : PMF G) (ξ : Ĝ) :
    fourierTransform p ξ = ∑' x : G, ((p x).toReal : ℂ) * charEval ξ x := by rfl
/-- The defining series of `fourierTransform p ξ` is unconditionally summable. -/
theorem summable_pmf_mul_charEval (p : PMF G) (ξ : Ĝ) :
    Summable fun x : G ↦ ((p x).toReal : ℂ) * charEval ξ x :=
  Summable.of_norm ((summable_pmf_toReal p).congr fun _ ↦
    by simp [abs_of_nonneg ENNReal.toReal_nonneg])
/-- Uniform bound `|\widehat{p}(\xi)| \le 1` for every probability mass function `p`. -/
theorem norm_fourierTransform_le_one (p : PMF G) (ξ : Ĝ) : ‖fourierTransform p ξ‖ ≤ 1 :=
  (norm_tsum_le_tsum_norm (summable_pmf_mul_charEval p ξ).norm).trans_eq <|
    (tsum_congr fun _ ↦ by simp [abs_of_nonneg ENNReal.toReal_nonneg]).trans (tsum_pmf_toReal p)
@[simp] theorem fourierTransform_one (p : PMF G) : fourierTransform p 1 = 1 := by
  simp [fourierTransform, ← Complex.ofReal_tsum, tsum_pmf_toReal p]
/-- The Fourier transform `\widehat{p}` is continuous on `PontryaginDual (Multiplicative G)`. -/
theorem continuous_fourierTransform (p : PMF G) : Continuous (fourierTransform p) :=
  continuous_tsum (fun x ↦ continuous_const.mul (continuous_charEval x))
    (summable_pmf_toReal p) fun _ _ ↦ by simp [abs_of_nonneg ENNReal.toReal_nonneg]
/-- The Fourier transform converts PMF convolution into pointwise multiplication. -/
theorem fourierTransform_conv (p q : PMF G) (ξ : Ĝ) :
    fourierTransform (conv p q) ξ = fourierTransform p ξ * fourierTransform q ξ := by
  rw [fourierTransform, fourierTransform, fourierTransform, tsum_mul_tsum_of_summable_norm
    (summable_pmf_mul_charEval p ξ).norm (summable_pmf_mul_charEval q ξ).norm]
  let e : G × G ≃ G × G := ⟨fun xz ↦ (xz.1 - xz.2, xz.2), fun yz ↦ (yz.1 + yz.2, yz.2),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  rw [← e.tsum_eq]; simp only [e, Equiv.coe_fn_mk]
  have hpq := (summable_pmf_toReal p).mul_of_nonneg (summable_pmf_toReal q)
    (fun _ ↦ ENNReal.toReal_nonneg) fun _ ↦ ENNReal.toReal_nonneg
  rw [(Summable.of_norm ((e.summable_iff.mpr hpq).congr fun ⟨_, _⟩ ↦ by
    simp [e, abs_of_nonneg ENNReal.toReal_nonneg])).tsum_prod]
  refine tsum_congr fun x ↦ ?_
  have hterm (z : G) :
      (((p (x - z)).toReal : ℂ) * charEval ξ (x - z)) * (((q z).toReal : ℂ) * charEval ξ z) =
        ((p (x - z) * q z).toReal : ℂ) * charEval ξ x := by
    have hc : charEval ξ (x - z) * charEval ξ z = charEval ξ x := by
      rw [← charEval_add, sub_add_cancel]
    rw [ENNReal.toReal_mul, Complex.ofReal_mul]
    linear_combination (((p (x - z)).toReal : ℂ) * ((q z).toReal : ℂ)) * hc
  simp_rw [hterm, tsum_mul_right]; congr 1
  rw [conv_apply, ENNReal.tsum_toReal_eq fun _ ↦
    ENNReal.mul_ne_top (p.apply_ne_top _) (q.apply_ne_top _), Complex.ofReal_tsum]
/-- The Fourier transform of an `n`-fold convolution power equals `\widehat{p}(\xi)^n`. -/
theorem fourierTransform_convPow (p : PMF G) (n : ℕ) (ξ : Ĝ) :
    fourierTransform (convPow p n) ξ = fourierTransform p ξ ^ n := by
  induction n with
  | zero => rw [convPow_zero, fourierTransform, tsum_eq_single 0 fun _ h ↦ by simp [h]]; simp
  | succ n ih => rw [convPow_succ, fourierTransform_conv, ih, pow_succ]
/-- The Fourier transform of `p.map f` pulls back via `dualMap f`. -/
theorem fourierTransform_map_addMonoidHom [DiscreteTopology G] [AddCommGroup H]
    [TopologicalSpace H] (f : G →+ H) (p : PMF G) (ξ : PontryaginDual (Multiplicative H)) :
    fourierTransform (p.map f) ξ = fourierTransform p (dualMap f ξ) := by
  classical
  let F : H × G → ℂ := fun yx ↦
    if yx.1 = f yx.2 then ((p yx.2).toReal : ℂ) * charEval ξ yx.1 else 0
  have hF : Summable F := Summable.of_norm <|
    (summable_nonneg_iff_tsum_ofReal_ne_top fun _ ↦ norm_nonneg _).mpr <| by
      have h2 (y : H) : (∑' x : G, ENNReal.ofReal ‖F (y, x)‖) = (p.map f) y :=
        (PMF.map_apply f p y).symm ▸ tsum_congr fun x ↦ by
          by_cases hy : y = f x <;> simp [F, hy, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (p.apply_ne_top x)]
      rw [tsum_prod']; simp_rw [h2, PMF.tsum_coe]; exact ENNReal.one_ne_top
  have hL : ∑' y : H, ∑' x : G, F (y, x) = fourierTransform (p.map f) ξ := by
    rw [fourierTransform]; refine tsum_congr fun y ↦ ?_
    simp_rw [show ∀ x : G, F (y, x) = ((if y = f x then p x else 0).toReal : ℂ) * charEval ξ y
      from fun x ↦ by by_cases hy : y = f x <;> simp [F, hy], tsum_mul_right]
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun x ↦ by split_ifs <;> simp [p.apply_ne_top x],
      Complex.ofReal_tsum]
  have hR : ∑' x : G, ∑' y : H, F (y, x) = fourierTransform p (dualMap f ξ) := by
    rw [fourierTransform]; exact tsum_congr fun x ↦ by simp [F, tsum_ite_eq]
  rw [← hL, ← hF.tsum_prod, ← (Equiv.prodComm G H).tsum_eq]
  exact ((Equiv.prodComm G H).summable_iff.mpr hF).tsum_prod.trans hR
omit [TopologicalSpace G] in
private lemma exists_zmod_hom_ne_zero_of_ne_zero [AddGroup.FG G] {x : G} (hx : x ≠ 0) :
    ∃ (M : ℕ) (_ : NeZero M) (f : G →+ ZMod M), f x ≠ 0 := by
  classical
  obtain ⟨r, ι, _, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  have h0 : (φ x).1 ≠ 0 ∨ (φ x).2 ≠ 0 := by
    by_contra! h; exact hx ((map_eq_zero_iff φ φ.injective).mp (Prod.ext h.1 h.2))
  rcases h0 with h1 | h2
  · obtain ⟨j, hj⟩ : ∃ j : Fin r, (φ x).1 j ≠ 0 := by by_contra! h; exact h1 (Finsupp.ext h)
    let ψ : G →+ ℤ := ⟨⟨fun g ↦ (φ g).1 j, by simp⟩, fun a b ↦ by simp⟩
    have hψx : ψ x = (φ x).1 j := rfl; let M : ℕ := (ψ x).natAbs + 2
    refine ⟨M, ⟨by omega⟩, (Int.castAddHom (ZMod M)).comp ψ, fun hzero ↦ ?_⟩
    have hdvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (ψ x) M).mp hzero)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (hψx ▸ hj)) hdvd; omega
  · obtain ⟨i, hi⟩ : ∃ i : ι, (φ x).2 i ≠ 0 := by
      by_contra! h; exact h2 (DirectSum.ext fun k ↦ by simpa [DirectSum.zero_apply] using h k)
    exact ⟨q i ^ e i, ⟨(pow_pos (hq i).pos _).ne'⟩, ⟨⟨fun g ↦ (φ g).2 i,
      by simp [DirectSum.zero_apply]⟩, fun a b ↦ by simp [DirectSum.add_apply]⟩, hi⟩
/-- Characters in `PontryaginDual (Multiplicative G)` separate every nonzero element from `0`. -/
theorem exists_pontryaginDual_ne_one_of_ne_zero [AddGroup.FG G] [DiscreteTopology G] {x : G}
    (hx : x ≠ 0) : ∃ ξ : Ĝ, ξ (ofAdd x) ≠ 1 := by
  obtain ⟨M, _, f, hfx⟩ := exists_zmod_hom_ne_zero_of_ne_zero hx
  exact ⟨⟨⟨⟨fun g ↦ ZMod.toCircle (f g.toAdd), by simp⟩,
    fun _ _ ↦ by simp [ZMod.toCircle.map_add_eq_mul]⟩, continuous_of_discreteTopology⟩,
    fun h1 ↦ hfx (ZMod.injective_toCircle (h1.trans ZMod.toCircle.map_zero_eq_one.symm))⟩
/-- Orthogonality of characters on `PontryaginDual (Multiplicative G)`. -/
theorem integral_charEval_haarProb [AddGroup.FG G] [DiscreteTopology G] [DecidableEq G] (x : G) :
    ∫ ξ : Ĝ, charEval ξ x ∂(TauCeti.haarProb Ĝ) = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨ξ₀, hξ₀⟩ := exists_pontryaginDual_ne_one_of_ne_zero hx
    let I : ℂ := ∫ ξ : Ĝ, charEval ξ x ∂(TauCeti.haarProb Ĝ)
    have hshift : I = charEval ξ₀ x * I :=
      ((MeasureTheory.integral_mul_left_eq_self (fun ξ ↦ charEval ξ x) ξ₀).symm.trans
        (by simp_rw [charEval_mul])).trans (integral_const_mul _ _)
    exact (mul_eq_zero.mp (by linear_combination hshift.symm : (charEval ξ₀ x - 1) * I = 0))
      |>.resolve_left (sub_ne_zero.mpr fun h ↦ hξ₀ (Circle.ext h))
private lemma pmf_toReal_eq_integral_haarProb [AddGroup.FG G] [DiscreteTopology G] (p : PMF G)
    (x : G) : ((p x).toReal : ℂ) =
      ∫ ξ : Ĝ, fourierTransform p ξ * charEval ξ (-x) ∂(TauCeti.haarProb Ĝ) := by
  classical
  have : Countable G := countable_of_fg G
  simp_rw [show ∀ ξ : Ĝ, fourierTransform p ξ * charEval ξ (-x) =
    ∑' y : G, ((p y).toReal : ℂ) * charEval ξ (y - x) from fun ξ ↦ by
      rw [fourierTransform, ← tsum_mul_right]
      exact tsum_congr fun y ↦ by rw [mul_assoc, ← charEval_add, sub_eq_add_neg]]
  have hmeas (y : G) : AEStronglyMeasurable
      (fun ξ : Ĝ ↦ ((p y).toReal : ℂ) * charEval ξ (y - x)) (TauCeti.haarProb Ĝ) :=
    (continuous_const.mul (continuous_charEval (y - x))).aestronglyMeasurable
  have hbound : (∑' y : G, ∫⁻ ξ, ‖((p y).toReal : ℂ) * charEval ξ (y - x)‖ₑ
      ∂(TauCeti.haarProb Ĝ)) ≠ ⊤ := by
    have hterm (y : G) : (∫⁻ ξ, ‖((p y).toReal : ℂ) * charEval ξ (y - x)‖ₑ
        ∂(TauCeti.haarProb Ĝ)) = p y := by
      simp_rw [← ofReal_norm, norm_mul, norm_charEval, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top y)]; simp
    simp_rw [hterm, PMF.tsum_coe]; exact ENNReal.one_ne_top
  symm; rw [MeasureTheory.integral_tsum hmeas hbound]
  simp_rw [integral_const_mul, integral_charEval_haarProb]
  rw [tsum_eq_single x fun _ hy ↦ by simp [sub_eq_zero, hy]]; simp
/-- Fourier-convolution identity on a finitely-generated discrete abelian group:
`p^{(n)}(x) = \int_{\widehat{G}} \widehat{p}(\xi)^n \chi_\xi(-x) \, d\mu(\xi)`. -/
theorem convPow_toReal_eq_integral_haarProb [AddGroup.FG G] [DiscreteTopology G] (p : PMF G)
    (n : ℕ) (x : G) : ((convPow p n x).toReal : ℂ) =
      ∫ ξ : Ĝ, fourierTransform p ξ ^ n * charEval ξ (-x) ∂(TauCeti.haarProb Ĝ) := by
  rw [pmf_toReal_eq_integral_haarProb (convPow p n) x]; simp_rw [fourierTransform_convPow]
variable (G) in
/-- The Pontryagin dual of a finite discrete abelian group has cardinality `Nat.card G`. -/
theorem card_pontryaginDual_eq [Finite G] [DiscreteTopology G] : Nat.card Ĝ = Nat.card G := by
  cases nonempty_fintype G
  let e : Ĝ ≃ AddChar G ℂ :=
    (Equiv.mk (fun ξ : Ĝ ↦ ξ.toMonoidHom) (fun φ ↦ ⟨φ, continuous_of_discreteTopology⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
      (AddChar.toMonoidHomEquiv.symm.trans AddChar.circleEquivComplex.toEquiv)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
/-- Discrete Fourier-convolution identity on a finite abelian group:
`p^{(n)}(x) = \frac{1}{|G|} \sum_{\xi \in \widehat{G}} \widehat{p}(\xi)^n \chi_\xi(-x)`. -/
theorem convPow_toReal_eq_sum_pontryaginDual [Finite G] [DiscreteTopology G] (p : PMF G)
    (n : ℕ) (x : G) : ((convPow p n x).toReal : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ ξ : Ĝ, fourierTransform p ξ ^ n * charEval ξ (-x) := by
  rw [convPow_toReal_eq_integral_haarProb p n x, TauCeti.integral_haarProb_eq_inv_mul_sum Ĝ,
    card_pontryaginDual_eq G]
end Fourier
end Papers.arxiv_2507_00399
end
end

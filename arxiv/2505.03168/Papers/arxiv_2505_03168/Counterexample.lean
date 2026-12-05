module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_03168.LipschitzWeak
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Papers.arxiv_2505_03168.CountableInterchange
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Continuous-State Weak-Interchange Counterexample, Feller Variant, and Periodicity Remark

Formalization of Section 4 ("A Counter-example", lines 571–642) of Peter W. Glynn and Zeyu Zheng,
*Approximation of Markov Chain Expectations and the Key Role of Stationary Distribution Convergence*
(`arXiv:2505.03168`, `main_in_template.tex`), under standard Lean
axioms: unit-interval kernels `ceKernel`/`ceLimitKernel` and `ceUnifOrbit`/`ceLimitStationary`,
Cesàro TV convergence and unique stationarity, Proposition 2 hypotheses (i)–(iii), Eq. `(4.1)`
discrepancy disproof and sharp repaired hitting time `repairedStepCount`, failures of `Lip_b(1)`
inclusion and diagonal/uniform interchange, the weakly continuous Feller modification
`ceFellerKernel`, and the irreducible period-`2` vs. aperiodic countable-state counterexample
on `ℕ`.

## Formalization notes

* `main_in_template.tex`, lines 591–596 (Eq. `(4.1)`): `m_n(x) = n - ⌊log_2 x⌋` has the wrong sign
  on `⌊log_2 x⌋`; for `n = 1` and `x = 3 / 4`, `m_1(3 / 4) = 2` gives
  `P_{1, 3/4}(X_3 ∈ ·) = δ_{1/2} ≠ δ_1`, repaired by `⌈n + log_2 x⌉` (`repairedStepCount`).
* Line 602 prints `as n → ∞` for the Cesàro limit as `m → ∞`.
* Line 627 prints `(2^{-n+1}, 2^{-n})` with reversed endpoints for `(2^{-n}, 2^{-n+1})`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 1. Unit-Interval Counterexample Kernel Sequence -/

section UnitIntervalDefinitions

/-- Left endpoint `0` in `Set.Icc (0 : ℝ) 1`. -/
def ceZero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
theorem ceZero_def : ceZero = ⟨0, le_rfl, zero_le_one⟩ := by rfl
@[simp, grind =] theorem ceZero_val : ceZero.1 = 0 := by rfl

/-- Right endpoint `1` in `Set.Icc (0 : ℝ) 1`. -/
def ceOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
theorem ceOne_def : ceOne = ⟨1, zero_le_one, le_rfl⟩ := by rfl
@[simp, grind =] theorem ceOne_val : ceOne.1 = 1 := by rfl

/-- Halving map `x ↦ x / 2` on `Set.Icc (0 : ℝ) 1`. -/
def ceHalf (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
theorem ceHalf_def : ceHalf = fun x : Set.Icc (0 : ℝ) 1 ↦
    (⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩ : Set.Icc (0 : ℝ) 1) := by rfl
@[simp, grind =] theorem ceHalf_val (x : Set.Icc (0 : ℝ) 1) : (ceHalf x).1 = x.1 / 2 := by rfl
@[simp, grind =] theorem ceHalf_zero : ceHalf ceZero = ceZero := by ext; simp
theorem continuous_ceHalf : Continuous ceHalf :=
  Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
theorem measurable_ceHalf : Measurable ceHalf := continuous_ceHalf.measurable
@[simp, grind =] theorem ceHalf_iterate_val (k : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (ceHalf^[k] x).1 = x.1 * (2 : ℝ)⁻¹ ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, ceHalf_val, pow_succ']; ring

/-- Dyadic point `2 ^ (-j)` in `Set.Icc (0 : ℝ) 1`. -/
def ceDyadic (j : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(2 : ℝ)⁻¹ ^ j, pow_nonneg (by positivity) _, pow_le_one₀ (by positivity) (by norm_num)⟩
theorem ceDyadic_def : ceDyadic = fun j : ℕ ↦ (⟨(2 : ℝ)⁻¹ ^ j, pow_nonneg (by positivity) _,
    pow_le_one₀ (by positivity) (by norm_num)⟩ : Set.Icc (0 : ℝ) 1) := by rfl
@[simp, grind =] theorem ceDyadic_val (j : ℕ) : (ceDyadic j).1 = (2 : ℝ)⁻¹ ^ j := by rfl
@[simp, grind =] theorem ceDyadic_zero : ceDyadic 0 = ceOne := by ext; simp
@[simp, grind =] theorem ceHalf_ceDyadic (j : ℕ) : ceHalf (ceDyadic j) = ceDyadic (j + 1) := by
  ext; simp [pow_succ]; ring

private lemma inv_two_pow_succ_lt (n : ℕ) : (2 : ℝ)⁻¹ ^ (n + 1) < (2 : ℝ)⁻¹ ^ n := by
  rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) n]
private lemma tendsto_inv_two_pow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
private lemma inv_two_pow_eventually_lt {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ)⁻¹ ^ n < x :=
  (tendsto_inv_two_pow.eventually (eventually_lt_nhds hx)).exists_forall_of_atTop
private lemma ceHalf_iterate_dist_zero (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m ↦ dist (ceHalf^[m] x) ceZero) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) tendsto_inv_two_pow
  rw [Subtype.dist_eq, Real.dist_eq, ceHalf_iterate_val, ceZero_val, sub_zero,
    abs_of_nonneg (mul_nonneg x.2.1 (pow_nonneg (by positivity) _))]
  exact mul_le_of_le_one_left (pow_nonneg (by positivity) _) x.2.2

/-- Uniform distribution over the periodic dyadic orbit `{1, 2⁻¹, …, 2⁻ⁿ}`. -/
def ceUnifOrbit (n : ℕ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ((1 : ℝ≥0∞) / (n + 1 : ℕ)) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (ceDyadic j)
theorem ceUnifOrbit_def (n : ℕ) : ceUnifOrbit n =
    ((1 : ℝ≥0∞) / (n + 1 : ℕ)) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (ceDyadic j) := by rfl
instance isProbabilityMeasure_ceUnifOrbit (n : ℕ) : IsProbabilityMeasure (ceUnifOrbit n) := ⟨by
  simp [ceUnifOrbit_def, smul_apply, sum_apply, ENNReal.inv_mul_cancel]⟩
theorem ceUnifOrbit_apply (n : ℕ) (s : Set (Set.Icc (0 : ℝ) 1)) :
    ceUnifOrbit n s = ((1 : ℝ≥0∞) / (n + 1 : ℕ)) *
      ∑ j ∈ Finset.range (n + 1), Measure.dirac (ceDyadic j) s := by
  rw [ceUnifOrbit_def, smul_apply, sum_apply, smul_eq_mul]

/-- Unit-interval counterexample kernel `P_n` from Section 4 (`lines 574–585`). -/
def ceKernel (n : ℕ) : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  @Kernel.piecewise _ _ _ _ {x : Set.Icc (0 : ℝ) 1 | (2 : ℝ)⁻¹ ^ n < x.1}
    (Classical.decPred _) (measurableSet_lt measurable_const continuous_subtype_val.measurable)
    (Kernel.deterministic ceHalf measurable_ceHalf)
    (@Kernel.piecewise _ _ _ _ {x : Set.Icc (0 : ℝ) 1 | (2 : ℝ)⁻¹ ^ (n + 1) < x.1}
      (Classical.decPred _) (measurableSet_lt measurable_const continuous_subtype_val.measurable)
      (Kernel.const _ (Measure.dirac ceOne)) (Kernel.const _ (ceUnifOrbit n)))
theorem ceKernel_def (n : ℕ) : ceKernel n =
    @Kernel.piecewise _ _ _ _ {x : Set.Icc (0 : ℝ) 1 | (2 : ℝ)⁻¹ ^ n < x.1}
      (Classical.decPred _) (measurableSet_lt measurable_const continuous_subtype_val.measurable)
      (Kernel.deterministic ceHalf measurable_ceHalf)
      (@Kernel.piecewise _ _ _ _ {x : Set.Icc (0 : ℝ) 1 | (2 : ℝ)⁻¹ ^ (n + 1) < x.1}
        (Classical.decPred _) (measurableSet_lt measurable_const continuous_subtype_val.measurable)
        (Kernel.const _ (Measure.dirac ceOne)) (Kernel.const _ (ceUnifOrbit n))) := by rfl
instance isMarkovKernel_ceKernel (n : ℕ) : IsMarkovKernel (ceKernel n) := by
  rw [ceKernel_def]; infer_instance
theorem ceKernel_apply (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ceKernel n x = if (2 : ℝ)⁻¹ ^ n < x.1 then Measure.dirac (ceHalf x)
      else if (2 : ℝ)⁻¹ ^ (n + 1) < x.1 then Measure.dirac ceOne else ceUnifOrbit n := by
  simp only [ceKernel_def, Kernel.piecewise_apply, Set.mem_ofPred_eq,
    Kernel.deterministic_apply, Kernel.const_apply]
theorem ceKernel_apply_of_gt {n : ℕ} {x : Set.Icc (0 : ℝ) 1} (hx : (2 : ℝ)⁻¹ ^ n < x.1) :
    ceKernel n x = Measure.dirac (ceHalf x) := by
  rw [ceKernel_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
theorem ceKernel_apply_of_mem_Ioc {n : ℕ} {x : Set.Icc (0 : ℝ) 1}
    (hlo : (2 : ℝ)⁻¹ ^ (n + 1) < x.1) (hhi : x.1 ≤ (2 : ℝ)⁻¹ ^ n) :
    ceKernel n x = Measure.dirac ceOne := by
  rw [ceKernel_apply]; split_ifs <;> first | rfl | linarith
theorem ceKernel_apply_of_le {n : ℕ} {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≤ (2 : ℝ)⁻¹ ^ (n + 1)) :
    ceKernel n x = ceUnifOrbit n := by
  rw [ceKernel_apply]; split_ifs <;> first | rfl | linarith [inv_two_pow_succ_lt n]

/-- Limiting deterministic kernel `P_∞(x, ·) = δ_{x / 2}` on `Set.Icc (0 : ℝ) 1`. -/
def ceLimitKernel : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  Kernel.deterministic ceHalf measurable_ceHalf
theorem ceLimitKernel_def :
    ceLimitKernel = Kernel.deterministic ceHalf measurable_ceHalf := by rfl
instance isMarkovKernel_ceLimitKernel : IsMarkovKernel ceLimitKernel := by
  rw [ceLimitKernel_def]; infer_instance
@[simp, grind =] theorem ceLimitKernel_apply (x : Set.Icc (0 : ℝ) 1) :
    ceLimitKernel x = Measure.dirac (ceHalf x) := by
  rw [ceLimitKernel_def, Kernel.deterministic_apply]
@[simp, grind =] theorem ceLimitKernel_pow_apply (m : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (ceLimitKernel ^ m) x = Measure.dirac (ceHalf^[m] x) := by
  rw [ceLimitKernel_def, Kernel.deterministic_pow, Kernel.deterministic_apply]

/-- Limiting stationary distribution `π_∞ = δ_0` on `Set.Icc (0 : ℝ) 1`. -/
def ceLimitStationary : Measure (Set.Icc (0 : ℝ) 1) := Measure.dirac ceZero
theorem ceLimitStationary_def : ceLimitStationary = Measure.dirac ceZero := by rfl
instance isProbabilityMeasure_ceLimitStationary : IsProbabilityMeasure ceLimitStationary := by
  rw [ceLimitStationary_def]; infer_instance

end UnitIntervalDefinitions

/-! ### 2. Stationarity, Uniqueness, and Cesàro Total-Variation Convergence -/

section StationarityAndCesaro

private lemma ceKernel_apply_ceDyadic {n j : ℕ} (hj : j ≤ n) :
    ceKernel n (ceDyadic j) = Measure.dirac (ceDyadic ((j + 1) % (n + 1))) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [ceKernel_apply_of_mem_Ioc (by rw [ceDyadic_val]; exact inv_two_pow_succ_lt j)
      (by rw [ceDyadic_val]), Nat.mod_self, ceDyadic_zero]
  · have hgt : (2 : ℝ)⁻¹ ^ n < (ceDyadic j).1 :=
      ceDyadic_val j ▸ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    rw [ceKernel_apply_of_gt hgt, ceHalf_ceDyadic, Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]

private lemma ceKernel_pow_ceDyadic {n j k : ℕ} (hj : j ≤ n) :
    (ceKernel n ^ k) (ceDyadic j) = Measure.dirac (ceDyadic ((j + k) % (n + 1))) := by
  induction k generalizing j with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply, add_zero,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]
  | succ k ih => rw [Kernel.pow_add, pow_one, Kernel.comp_apply, ceKernel_apply_ceDyadic hj,
      Measure.dirac_bind (Kernel.measurable _), ih (Nat.le_of_lt_succ
        (Nat.mod_lt _ (Nat.succ_pos n))), Nat.mod_add_mod, add_assoc, add_comm 1 k]

private lemma ceKernel_pow_ceOne (n k : ℕ) :
    (ceKernel n ^ k) ceOne = Measure.dirac (ceDyadic (k % (n + 1))) := by
  simpa only [ceDyadic_zero, zero_add] using ceKernel_pow_ceDyadic (n := n) (Nat.zero_le n)

private lemma comp_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (s : Finset ι) (μ : ι → Measure α) :
    κ ∘ₘ (∑ i ∈ s, μ i) = ∑ i ∈ s, κ ∘ₘ (μ i) := by
  classical
  exact s.induction_on (by simp) fun _ _ h ih ↦ by
    rw [Finset.sum_insert h, Measure.comp_add, ih, Finset.sum_insert h]

private lemma comp_ceUnifOrbit_eq_of_orbit_map
    (κ : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) (n : ℕ)
    (hstep : ∀ j ≤ n, κ (ceDyadic j) = Measure.dirac (ceDyadic ((j + 1) % (n + 1)))) :
    κ ∘ₘ (ceUnifOrbit n) = ceUnifOrbit n := by
  rw [ceUnifOrbit_def, Measure.comp_smul, comp_finset_sum]; congr 1
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [Measure.dirac_bind (Kernel.measurable _),
        hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))],
    Finset.sum_range_succ, Nat.mod_self, ceDyadic_zero, Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))], ← ceDyadic_zero]
  exact (Finset.sum_range_succ' (fun j ↦ Measure.dirac (ceDyadic j)) n).symm

/-- For every `n : ℕ`, `ceUnifOrbit n` is invariant under `ceKernel n`. -/
theorem invariant_ceKernel_ceUnifOrbit (n : ℕ) : (ceKernel n).Invariant (ceUnifOrbit n) :=
  comp_ceUnifOrbit_eq_of_orbit_map (ceKernel n) n fun _ hj ↦ ceKernel_apply_ceDyadic hj

private lemma tvDist_smul_add_le {α : Type*} [MeasurableSpace α] {c : ℝ≥0∞} (hc : c ≤ 1)
    (ν rem : Measure α) [IsProbabilityMeasure ν] (hrem : rem Set.univ = 1 - c) :
    tvDist (c • ν + rem) ν ≤ 2 * (1 - c).toReal := by
  have : IsFiniteMeasure (c • ν + rem) :=
    ⟨by simp [add_apply, smul_apply, hrem, add_tsub_cancel_of_le hc]⟩
  have hetv : etvDist (c • ν + rem) ν ≤ (1 - c) + (1 - c) := etvDist_le_of_forall_le_add
    (fun A _ ↦ by
      rw [add_apply, smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_of_le_one_left zero_le hc) (hrem ▸ measure_mono (Set.subset_univ A)))
    (fun A _ ↦ by
      rw [show ν A = c * ν A + (1 - c) * ν A by rw [← add_mul, add_tsub_cancel_of_le hc,
        one_mul], add_apply, smul_apply, smul_eq_mul]
      exact add_le_add le_self_add (mul_le_of_le_one_right zero_le prob_le_one))
  have hd : (1 - c) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd, hd⟩) hetv).trans_eq
    (by rw [ENNReal.toReal_add hd hd, two_mul])

private lemma kernel_pow_dirac_iterate {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    {f : α → α} {x : α} : ∀ r : ℕ, (∀ j < r, κ (f^[j] x) = Measure.dirac (f^[j + 1] x)) →
    (κ ^ r) x = Measure.dirac (f^[r] x)
  | 0, _ => by rw [pow_zero, Kernel.one_def, Kernel.id_apply]; rfl
  | r + 1, h => by
    conv_lhs => rw [Nat.add_comm r 1]
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
      kernel_pow_dirac_iterate κ r fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      Measure.dirac_bind (Kernel.measurable _), h r (Nat.lt_succ_self r)]

private lemma ceKernel_eventually_orbit_or_unif (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    (∀ k ≥ 1, (ceKernel n ^ k) x = ceUnifOrbit n) ∨
      ∃ T : ℕ, ∀ k ≥ T, (ceKernel n ^ k) x = Measure.dirac (ceDyadic ((k - T) % (n + 1))) := by
  by_cases hle1 : x.1 ≤ (2 : ℝ)⁻¹ ^ (n + 1)
  · refine Or.inl fun k hk ↦ ?_; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, ceKernel_apply_of_le hle1]
    exact (invariant_ceKernel_ceUnifOrbit n).pow_comp m
  · refine Or.inr ?_
    suffices h : ∃ T : ℕ, (ceKernel n ^ T) x = Measure.dirac ceOne by
      obtain ⟨T, hT⟩ := h; refine ⟨T, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Kernel.pow_add, Kernel.comp_apply, hT, Measure.dirac_bind (Kernel.measurable _),
        ceKernel_pow_ceOne, Nat.add_sub_cancel]
    by_cases hle0 : x.1 ≤ (2 : ℝ)⁻¹ ^ n
    · exact ⟨1, by rw [pow_one]; exact ceKernel_apply_of_mem_Ioc (lt_of_not_ge hle1) hle0⟩
    · have hex : ∃ k : ℕ, (ceHalf^[k] x).1 ≤ (2 : ℝ)⁻¹ ^ n := by
        obtain ⟨k, hk⟩ := inv_two_pow_eventually_lt (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)
        exact ⟨k, by rw [ceHalf_iterate_val]; exact (mul_le_of_le_one_left
          (pow_nonneg (by positivity) _) x.2.2).trans (hk k le_rfl).le⟩
      classical
      let r := Nat.find hex; have hr_le : (ceHalf^[r] x).1 ≤ (2 : ℝ)⁻¹ ^ n := Nat.find_spec hex
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Function.iterate_zero_apply] at hr_le; linarith [lt_of_not_ge hle0]
      have hmin : ∀ j < r, (2 : ℝ)⁻¹ ^ n < (ceHalf^[j] x).1 :=
        fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)
      have hr_lo : (2 : ℝ)⁻¹ ^ (n + 1) < (ceHalf^[r] x).1 := by
        have := hmin (r - 1) (Nat.sub_lt hr_pos Nat.one_pos)
        rw [← Nat.sub_add_cancel hr_pos, Function.iterate_succ_apply', ceHalf_val, pow_succ]
        linarith
      exact ⟨r + 1, by
        rw [Nat.add_comm r 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
          kernel_pow_dirac_iterate (ceKernel n) r fun j hj ↦ by
            rw [ceKernel_apply_of_gt (hmin j hj), Function.iterate_succ_apply'],
          Measure.dirac_bind (Kernel.measurable _), ceKernel_apply_of_mem_Ioc hr_lo hr_le]⟩

private lemma tvDist_cesaro_ceKernel_le {n m : ℕ} (hm : 1 ≤ m) (x : Set.Icc (0 : ℝ) 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.range m)
    (hsum : ∑ j ∈ S, (ceKernel n ^ j) x = S.card • ceUnifOrbit n) :
    tvDist (((1 : ℝ≥0∞) / (m : ℝ≥0∞)) • ∑ j ∈ Finset.range m, (ceKernel n ^ j) x)
      (ceUnifOrbit n) ≤ 2 * ((m - S.card : ℕ) : ℝ) / (m : ℝ) := by
  have hcard_le : S.card ≤ m := (Finset.card_le_card hS).trans_eq (Finset.card_range m)
  let c : ℝ≥0∞ := (S.card : ℝ≥0∞) / (m : ℝ≥0∞)
  let rem : Measure (Set.Icc (0 : ℝ) 1) :=
    ((1 : ℝ≥0∞) / (m : ℝ≥0∞)) • ∑ j ∈ Finset.range m \ S, (ceKernel n ^ j) x
  have hdecomp : ((1 : ℝ≥0∞) / (m : ℝ≥0∞)) • ∑ j ∈ Finset.range m, (ceKernel n ^ j) x =
      c • ceUnifOrbit n + rem := by
    rw [← Finset.sum_sdiff hS, add_comm, hsum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
    congr 2; simp only [c, div_eq_mul_inv, mul_one, mul_comm]
  have hc_le : c ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact Nat.cast_le.mpr hcard_le)
  have hrem : rem Set.univ = 1 - c := by
    have huniv : (c • ceUnifOrbit n + rem) Set.univ = 1 := by
      rw [← hdecomp, smul_apply, sum_apply, smul_eq_mul]; simp_rw [measure_univ]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (by finiteness)]
    rw [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] at huniv
    exact (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top hc_le)
      (by rw [add_comm]; exact huniv.symm)).symm
  have hreal : (1 - c).toReal = ((m - S.card : ℕ) : ℝ) / (m : ℝ) := by
    rw [ENNReal.toReal_sub_of_le hc_le ENNReal.one_ne_top, ENNReal.toReal_one]
    simp only [c, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [Nat.cast_sub hcard_le, one_sub_div (Nat.cast_ne_zero.mpr (by omega))]
  rw [hdecomp]; exact (tvDist_smul_add_le hc_le (ceUnifOrbit n) rem hrem).trans_eq
    (by rw [hreal, ← mul_div_assoc])

private lemma tendsto_const_div_nat (c : ℝ) : Tendsto (fun m : ℕ ↦ c / m) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

/-- Cesàro total-variation convergence of `((ceKernel n ^ j) x)` to `ceUnifOrbit n` as
`m → ∞` (`lines 600–603`). -/
theorem tendsto_tvDist_cesaro_ceKernel (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦
      tvDist (((1 : ℝ≥0∞) / (m : ℝ≥0∞)) • ∑ j ∈ Finset.range m, (ceKernel n ^ j) x)
        (ceUnifOrbit n)) atTop (𝓝 0) := by
  rcases ceKernel_eventually_orbit_or_unif n x with hunif | ⟨T, horb⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_nat 2)
      (Eventually.of_forall fun _ ↦ tvDist_nonneg) <| (eventually_ge_atTop 1).mono fun m hm ↦ ?_
    have hle := tvDist_cesaro_ceKernel_le hm x
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (by rw [Finset.sum_congr rfl fun j hj ↦ hunif j (Finset.mem_Ico.mp hj).1, Finset.sum_const])
    rwa [show m - (Finset.Ico 1 m).card = 1 by rw [Nat.card_Ico]; omega,
      Nat.cast_one, mul_one] at hle
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_nat (2 * ((T + n : ℕ) : ℝ)))
      (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop (max T 1)] with m hm
    have hmT : T ≤ m := (le_max_left T 1).trans hm
    let q := (m - T) / (n + 1); let S := Finset.Ico T (T + q * (n + 1))
    have hq_le : q * (n + 1) ≤ m - T := Nat.div_mul_le_self (m - T) (n + 1)
    have hS : S ⊆ Finset.range m := fun _ hj ↦ Finset.mem_range.mpr
      (by rw [Finset.mem_Ico] at hj; omega)
    have hcardS : S.card = q * (n + 1) := by rw [Nat.card_Ico]; omega
    have hsum : ∑ j ∈ S, (ceKernel n ^ j) x = S.card • ceUnifOrbit n := by
      have hcongr : ∑ j ∈ S, (ceKernel n ^ j) x =
          ∑ j ∈ Finset.range (q * (n + 1)), Measure.dirac (ceDyadic (j % (n + 1))) := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact Finset.sum_congr rfl fun j _ ↦
          (horb (T + j) (Nat.le_add_right T j)).trans (by rw [Nat.add_sub_cancel_left])
      have hblocks : ∀ r : ℕ, ∑ j ∈ Finset.range (r * (n + 1)),
          Measure.dirac (ceDyadic (j % (n + 1))) =
            r • ∑ i ∈ Finset.range (n + 1), Measure.dirac (ceDyadic i) :=
        Nat.rec (by simp) fun r ih ↦ by
          rw [Nat.succ_mul, Finset.sum_range_add, ih, succ_nsmul]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      rw [hcongr, hblocks q, hcardS, ceUnifOrbit_def, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]; congr 1
      rw [Nat.cast_mul, mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top (n + 1)), mul_one]
    have := Nat.div_add_mod (m - T) (n + 1); have := Nat.mod_lt (m - T) (Nat.succ_pos n)
    exact (tvDist_cesaro_ceKernel_le ((le_max_right T 1).trans hm) x hS hsum).trans
      (by gcongr; rw [hcardS, mul_comm q (n + 1)]; dsimp [q] at *; omega)

/-- Unique stationarity of `ceUnifOrbit n` for `ceKernel n`. -/
theorem eq_ceUnifOrbit_of_invariant (n : ℕ) {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : (ceKernel n).Invariant μ) : μ = ceUnifOrbit n := by
  let avg : ℕ → Set.Icc (0 : ℝ) 1 → Measure (Set.Icc (0 : ℝ) 1) := fun m x ↦
    ((1 : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞)) • ∑ j ∈ Finset.range (m + 1), (ceKernel n ^ j) x
  have hprob_avg : ∀ m x, IsProbabilityMeasure (avg m x) :=
    fun m x ↦ ⟨by simp [avg, smul_apply, ENNReal.inv_mul_cancel]⟩
  refine Measure.ext fun A hA ↦ ?_
  have hmeas_avg : ∀ m : ℕ, Measurable (fun x ↦ (avg m x) A) := fun m ↦ by
    simp only [avg, smul_apply, sum_apply, smul_eq_mul]
    exact Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ Kernel.measurable_coe _ hA) _
  have havg_int : ∀ m : ℕ, ∫⁻ x, (avg m x) A ∂μ = μ A := fun m ↦ by
    simp only [avg, smul_apply, sum_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ Kernel.measurable_coe _ hA),
      lintegral_finsetSum _ fun j _ ↦ Kernel.measurable_coe _ hA]
    have hinv_j (j : ℕ) : ∫⁻ x, (ceKernel n ^ j) x A ∂μ = μ A := by
      rw [← Measure.bind_apply hA (Kernel.aemeasurable _)]; exact congrArg (· A) (hμ.pow j)
    simp_rw [hinv_j, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, one_div]
    rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top (m + 1)), one_mul]
  have hreal_int : ∀ m : ℕ, ∫ x, (avg m x).real A ∂μ = μ.real A := fun m ↦ by
    simp_rw [Measure.real_def]
    rw [integral_toReal (hmeas_avg m).aemeasurable (ae_of_all μ fun _ ↦ measure_lt_top _ _),
      havg_int]
  have hlim_pt : ∀ x, Tendsto (fun m ↦ (avg m x).real A) atTop (𝓝 ((ceUnifOrbit n).real A)) :=
    fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using
          abs_measureReal_sub_le_tvDist (μ := avg m x) (ν := ceUnifOrbit n) hA)
        ((tendsto_tvDist_cesaro_ceKernel n x).comp (tendsto_add_atTop_nat 1))
  have hreal_eq : μ.real A = (ceUnifOrbit n).real A := by
    simpa [integral_const] using tendsto_nhds_unique
      (tendsto_const_nhds.congr fun m ↦ (hreal_int m).symm)
      (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (hmeas_avg m).ennreal_toReal.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact
          (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
        (ae_of_all μ hlim_pt))
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ A)] using
    congrArg ENNReal.ofReal hreal_eq

/-- `ceLimitStationary = δ_0` is invariant under `ceLimitKernel`. -/
theorem invariant_ceLimitKernel : ceLimitKernel.Invariant ceLimitStationary := by
  rw [Kernel.Invariant, ceLimitStationary_def, Measure.dirac_bind (Kernel.measurable _),
    ceLimitKernel_apply, ceHalf_zero]

/-- `ceLimitStationary = δ_0` is the unique invariant probability measure of `ceLimitKernel`. -/
theorem eq_ceLimitStationary_of_invariant {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : ceLimitKernel.Invariant μ) : μ = ceLimitStationary := by
  have hweak : TendstoWeakly (fun _ : ℕ ↦ μ) ceLimitStationary atTop :=
    tendstoWeakly_of_ae_tendsto_map (P := μ)
      (fun m ↦ (continuous_ceHalf.iterate m).measurable.aemeasurable)
      measurable_const.aemeasurable
      (fun m ↦ by
        rw [show μ.map (ceHalf^[m]) = (ceLimitKernel ^ m) ∘ₘ μ by
          rw [ceLimitKernel_def, Kernel.deterministic_pow, Measure.deterministic_comp_eq_map]]
        exact (hμ.pow m).symm)
      (by rw [ceLimitStationary_def, Measure.map_const, measure_univ, one_smul])
      (ae_of_all μ fun x ↦ tendsto_iff_dist_tendsto_zero.mpr (ceHalf_iterate_dist_zero x))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    (tendsto_const_nhds (x := μ.toProbabilityMeasure)) (tendstoWeakly_iff.mp hweak))

end StationarityAndCesaro

/-! ### 3. Verification of Hypotheses (i)–(iii) of Proposition 2 (`Eqs. (4.2)–(4.5)`) -/

section WeakConvergenceHypotheses

private lemma tendstoWeakly_of_tendstoInTV {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] {η : ℕ → Measure S} [∀ n, IsProbabilityMeasure (η n)]
    {η_inf : Measure S} [IsProbabilityMeasure η_inf] (htv : TendstoInTV η η_inf) :
    TendstoWeakly η η_inf atTop := by
  rw [tendstoWeakly_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp only [Measure.coe_toProbabilityMeasure]; rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hf0 : ‖f‖ = 0
  · simp [fun x ↦ norm_eq_zero.mp (le_antisymm ((f.norm_coe_le_norm x).trans hf0.le)
      (norm_nonneg _))]
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (tendstoInTV_iff.mp htv).const_mul ‖f‖)
  rw [Real.norm_eq_abs, ← ipmDist_unitBoundedSet_eq_tvDist]
  have hg : (fun x ↦ f x / ‖f‖) ∈ unitBoundedSet := mem_unitBoundedSet_iff.mpr
    ⟨f.continuous.measurable.div_const _, fun x ↦ by
      rw [abs_div, abs_of_pos hf_pos, div_le_one hf_pos]
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩
  rw [show ∫ x, f x ∂η n - ∫ x, f x ∂η_inf = ‖f‖ * (∫ x, f x / ‖f‖ ∂η n -
      ∫ x, f x / ‖f‖ ∂η_inf) by simp only [integral_div]; field_simp [hf_pos.ne'],
    abs_mul, abs_of_pos hf_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_sub_le_ipmDist isUniversallyBounded_unitBoundedSet hg) hf_pos.le

/-- `Eq. (4.2)`: for `0 < x`, `P_n(x, ·) → P_∞(x, ·)` in total variation as `n → ∞`. -/
theorem tendstoInTV_ceKernel_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    TendstoInTV (fun n ↦ ceKernel n x) (ceLimitKernel x) := by
  rw [tendstoInTV_iff]; obtain ⟨N, hN⟩ := inv_two_pow_eventually_lt hx
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ by
    dsimp only; rw [ceKernel_apply_of_gt (hN n hn), ceLimitKernel_apply, tvDist_self])

/-- `Eq. (4.5)`: stationary distributions `π_n = ceUnifOrbit n` converge weakly to
`π_∞ = ceLimitStationary` as `n → ∞`. -/
theorem tendstoWeakly_ceUnifOrbit : TendstoWeakly ceUnifOrbit ceLimitStationary atTop := by
  rw [tendstoWeakly_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp only [Measure.coe_toProbabilityMeasure]
  have hint_eq : ∀ n : ℕ, ∫ x, f x ∂(ceUnifOrbit n) =
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), f (ceDyadic j)) := fun n ↦ by
    have hsum : ∫ x, f x ∂(∑ j ∈ Finset.range (n + 1), Measure.dirac (ceDyadic j)) =
        ∑ j ∈ Finset.range (n + 1), f (ceDyadic j) := by
      refine (Finset.range (n + 1)).induction_on (by simp) fun a s has ih ↦ ?_
      have : IsFiniteMeasure (∑ j ∈ s, Measure.dirac (ceDyadic j)) := ⟨by simp [sum_apply]⟩
      rw [Finset.sum_insert has, integral_add_measure (integrable_dirac (by simp))
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_dirac,
        ih, Finset.sum_insert has]
    rw [ceUnifOrbit_def, integral_smul_measure, hsum, smul_eq_mul, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  simp_rw [hint_eq, ceLimitStationary_def, integral_dirac]
  have hdyad : Tendsto (fun j : ℕ ↦ f (ceDyadic j)) atTop (𝓝 (f ceZero)) :=
    (f.continuous.tendsto ceZero).comp (tendsto_iff_dist_tendsto_zero.mpr (by
      simpa only [Subtype.dist_eq, Real.dist_eq, ceDyadic_val, ceZero_val, sub_zero, abs_pow,
        abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2)] using tendsto_inv_two_pow))
  exact hdyad.cesaro.comp (tendsto_add_atTop_nat 1)

private lemma tendstoWeakly_ceZero_of_eq
    {κ : ℕ → Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)}
    [∀ n, IsProbabilityMeasure (κ n ceZero)] (hκ : ∀ n, κ n ceZero = ceUnifOrbit n) :
    TendstoWeakly (fun n ↦ κ n ceZero) (ceLimitKernel ceZero) atTop := by
  rw [tendstoWeakly_iff]; simp_rw [hκ]
  rw [show (ceLimitKernel ceZero).toProbabilityMeasure = ceLimitStationary.toProbabilityMeasure
    from Subtype.ext (by simp only [ceLimitKernel_apply, ceHalf_zero, ceLimitStationary_def])]
  exact tendstoWeakly_iff.mp tendstoWeakly_ceUnifOrbit

/-- `Eq. (4.3)`: at `x = 0`, `P_n(0, ·) ⇒ P_∞(0, ·)` weakly as `n → ∞`. -/
theorem tendstoWeakly_ceKernel_zero :
    TendstoWeakly (fun n ↦ ceKernel n ceZero) (ceLimitKernel ceZero) atTop :=
  tendstoWeakly_ceZero_of_eq fun n ↦ ceKernel_apply_of_le (by rw [ceZero_val]; positivity)

/-- Proposition 2 hypothesis (i): for all `x ∈ [0, 1]`, `P_n(x, ·) ⇒ P_∞(x, ·)` weakly as
`n → ∞`. -/
theorem tendstoWeakly_ceKernel_all (x : Set.Icc (0 : ℝ) 1) :
    TendstoWeakly (fun n ↦ ceKernel n x) (ceLimitKernel x) atTop := by
  rcases eq_or_lt_of_le x.2.1 with h0 | hpos
  · rw [show x = ceZero from Subtype.ext h0.symm]; exact tendstoWeakly_ceKernel_zero
  · exact tendstoWeakly_of_tendstoInTV (tendstoInTV_ceKernel_of_pos hpos)

/-- `Eq. (4.4)` (Proposition 2 hypothesis (ii)): for every `x ∈ [0, 1]`,
`P_{∞, x}(X_m ∈ ·) ⇒ δ_0` weakly as `m → ∞`. -/
theorem tendstoWeakly_ceLimitKernel_pow (x : Set.Icc (0 : ℝ) 1) :
    TendstoWeakly (fun m ↦ (ceLimitKernel ^ m) x) ceLimitStationary atTop :=
  tendstoWeakly_of_ae_tendsto_map (P := Measure.dirac ())
    (fun _ ↦ measurable_const.aemeasurable) measurable_const.aemeasurable
    (fun m ↦ by rw [ceLimitKernel_pow_apply, Measure.map_const, measure_univ, one_smul])
    (by rw [ceLimitStationary_def, Measure.map_const, measure_univ, one_smul])
    (ae_of_all _ fun _ ↦ tendsto_iff_dist_tendsto_zero.mpr (ceHalf_iterate_dist_zero x))

end WeakConvergenceHypotheses

/-! ### 4. Eq. (4.1) Discrepancy Disproof and Sharp Repaired Hitting Time -/

section StepCountErratumAndRepair

/-- The paper's Eq. `(4.1)` step count `m_n(x) = n - ⌊log_2 x⌋` (`line 591`). -/
def paperStepCount (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℤ := (n : ℤ) - Int.floor (Real.logb 2 x.1)
theorem paperStepCount_def (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    paperStepCount n x = (n : ℤ) - Int.floor (Real.logb 2 x.1) := by rfl

/-- The sharp repaired step count `⌈n + log_2 x⌉` to reach `(2^{-n-1}, 2^{-n}]` from `x`. -/
def repairedStepCount (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℕ :=
  Int.toNat (Int.ceil ((n : ℝ) + Real.logb 2 x.1))
theorem repairedStepCount_def (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    repairedStepCount n x = Int.toNat (Int.ceil ((n : ℝ) + Real.logb 2 x.1)) := by rfl

/-- Disproof of Eq. `(4.1)` (`lines 589–596`): for `n = 1` and `x = 3 / 4`, we have
`2^{-1} < 3 / 4` and `paperStepCount 1 (3 / 4) = 2`, yet
`(ceKernel 1 ^ 3) (3 / 4) = δ_{1/2} ≠ δ_1`. -/
theorem exists_ceKernel_paperStepCount_ne_dirac_one :
    ∃ (n : ℕ) (x : Set.Icc (0 : ℝ) 1),
      1 ≤ n ∧ (2 : ℝ)⁻¹ ^ n < x.1 ∧ 0 ≤ paperStepCount n x ∧
        (ceKernel n ^ (Int.toNat (paperStepCount n x) + 1)) x ≠ Measure.dirac ceOne := by
  let x : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  have hfloor : Int.floor (Real.logb 2 x.1) = -1 := Int.floor_eq_iff.mpr ⟨by
    simpa [x] using (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr
      (by norm_num : (2 : ℝ) ^ (-1 : ℝ) ≤ 3 / 4), by
    simpa [x] using (Real.logb_neg_iff (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have hpaper : paperStepCount 1 x = 2 := by rw [paperStepCount_def, hfloor]; norm_num
  have hx1 := ceKernel_apply_of_gt (n := 1) (x := x) (by simp [x]; norm_num)
  have hx2 : (ceKernel 1 ^ 2) x = Measure.dirac ceOne := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply, hx1,
      Measure.dirac_bind (Kernel.measurable _),
      ceKernel_apply_of_mem_Ioc (by simp [x]; norm_num) (by simp [x]; norm_num)]
  have hx3 : (ceKernel 1 ^ 3) x = Measure.dirac (ceHalf ceOne) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply, hx2,
      Measure.dirac_bind (Kernel.measurable _), ceKernel_apply_of_gt (by simp; norm_num)]
  refine ⟨1, x, le_rfl, by simp [x]; norm_num, by rw [hpaper]; norm_num, fun hEq ↦ ?_⟩
  rw [hpaper, show Int.toNat 2 + 1 = 3 by rfl, hx3] at hEq
  have hpt := congrArg (fun ν : Measure (Set.Icc (0 : ℝ) 1) ↦ ν {ceOne}) hEq
  simp [Measure.dirac_apply' _ (measurableSet_singleton ceOne),
    show ceHalf ceOne ≠ ceOne by simp [Subtype.ext_iff]] at hpt

private lemma inv_two_pow_lt_mul {x : ℝ} (hx : 0 < x) {a b : ℕ}
    (h : (b : ℝ) - a < Real.logb 2 x) : (2 : ℝ)⁻¹ ^ a < x * (2 : ℝ)⁻¹ ^ b := by
  have hp := (Real.lt_logb_iff_rpow_lt (by norm_num) hx).mp h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast,
    div_lt_iff₀ (by positivity)] at hp
  simp only [inv_pow]; rw [lt_mul_inv_iff₀ (by positivity), inv_mul_lt_iff₀ (by positivity)]
  linarith

private lemma mul_inv_two_pow_le {x : ℝ} (hx : 0 < x) {a b : ℕ}
    (h : Real.logb 2 x ≤ (b : ℝ) - a) : x * (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ a := by
  have hx_le := (Real.logb_le_iff_le_rpow (by norm_num) hx).mp h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast,
    le_div_iff₀ (by positivity)] at hx_le
  simp only [inv_pow]; rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
  linarith

/-- Sharp repair of Eq. `(4.1)`: for all `n : ℕ` and `x ∈ (2^{-n}, 1]`, the chain hits
`(2^{-n-1}, 2^{-n}]` at time `repairedStepCount n x` and therefore reaches `1` at time
`repairedStepCount n x + 1`. -/
theorem ceKernel_pow_repairedStepCount_add_one {n : ℕ} {x : Set.Icc (0 : ℝ) 1}
    (hx : (2 : ℝ)⁻¹ ^ n < x.1) :
    (ceKernel n ^ (repairedStepCount n x + 1)) x = Measure.dirac ceOne := by
  have hx_pos : 0 < x.1 := lt_of_le_of_lt (pow_nonneg (by positivity) _) hx
  have hlt_log : -(n : ℝ) < Real.logb 2 x.1 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx_pos]
    simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using hx
  let r := repairedStepCount n x
  have hr_real : ((Int.ceil ((n : ℝ) + Real.logb 2 x.1) : ℤ) : ℝ) = (r : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Int.ceil_pos.mpr (by linarith)).le).symm
  have hceil_lt := Int.ceil_lt_add_one ((n : ℝ) + Real.logb 2 x.1)
  have hle_ceil := Int.le_ceil ((n : ℝ) + Real.logb 2 x.1)
  have hstep_gt : ∀ j < r, (2 : ℝ)⁻¹ ^ n < (ceHalf^[j] x).1 := fun j hj ↦ by
    have : (j : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast (by omega : (j : ℤ) ≤ (r : ℤ) - 1)
    rw [ceHalf_iterate_val]; exact inv_two_pow_lt_mul hx_pos (by linarith)
  have hpow_r : (ceKernel n ^ r) x = Measure.dirac (ceHalf^[r] x) :=
    kernel_pow_dirac_iterate (ceKernel n) r fun j hj ↦ by
      rw [ceKernel_apply_of_gt (hstep_gt j hj), Function.iterate_succ_apply']
  change (ceKernel n ^ (r + 1)) x = Measure.dirac ceOne
  rw [Nat.add_comm r 1, Kernel.pow_add, pow_one, Kernel.comp_apply, hpow_r,
    Measure.dirac_bind (Kernel.measurable _), ceKernel_apply_of_mem_Ioc
      (by rw [ceHalf_iterate_val]; exact inv_two_pow_lt_mul hx_pos (by push_cast; linarith))
      (by rw [ceHalf_iterate_val]; exact mul_inv_two_pow_le hx_pos (by linarith))]

end StepCountErratumAndRepair

/-! ### 5. Failure of `Lip_b(1)` Inclusion, Diagonal Convergence, and Strong Interchange -/

section FailureOfInterchange

private def idIcc : Set.Icc (0 : ℝ) 1 → ℝ := Subtype.val
private lemma idIcc_mem_lipBoundedSet_one : idIcc ∈ lipBoundedSet 1 :=
  mem_lipBoundedSet_iff.mpr ⟨fun z ↦ by change |z.1| ≤ 1; rw [abs_of_nonneg z.2.1]; exact z.2.2,
    fun x y ↦ by simpa only [idIcc, one_mul, Subtype.dist_eq, Real.dist_eq] using le_rfl⟩

/-- For every `n ≥ 1`, `ceKernel n` fails the `Lip_b(1)` function inclusion property
(`line 621`). -/
theorem not_hasFunctionInclusion_ceKernel {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasFunctionInclusion (ceKernel n) (lipBoundedSet 1) := by
  intro hinc
  have hobs := (mem_lipBoundedSet_iff.mp
    (hasFunctionInclusion_iff.mp hinc idIcc_mem_lipBoundedSet_one)).2
  let x := ceDyadic n
  have hhalf_le : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_eq (by norm_num)
  let y : Set.Icc (0 : ℝ) 1 := ⟨(2 : ℝ)⁻¹ ^ n + 1 / 4, by positivity, by linarith⟩
  have hx_val : kernelObsOp (ceKernel n) idIcc x = 1 := by
    rw [kernelObsOp_apply, ceKernel_apply_of_mem_Ioc
      (by rw [ceDyadic_val]; exact inv_two_pow_succ_lt n) (by simp [x]), integral_dirac]; rfl
  have hy_val : kernelObsOp (ceKernel n) idIcc y = ((2 : ℝ)⁻¹ ^ n + 1 / 4) / 2 := by
    rw [kernelObsOp_apply, ceKernel_apply_of_gt (by simp [y]), integral_dirac]; simp [idIcc, y]
  have hdist : dist x y = 1 / 4 := by
    rw [Subtype.dist_eq, Real.dist_eq, ceDyadic_val]; simp [y]
  have hlip := hobs x y; rw [hx_val, hy_val, hdist, one_mul, abs_of_nonneg (by linarith)] at hlip
  linarith

/-- The repaired step sequence `n ↦ repairedStepCount n x + 1` diverges to `∞` for every
`x ∈ (0, 1]`. -/
theorem tendsto_repairedStepCount_add_one {x : Set.Icc (0 : ℝ) 1} (_hx : 0 < x.1) :
    Tendsto (fun n ↦ repairedStepCount n x + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 ((K : ℝ) - Real.logb 2 x.1))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hK_le : (K : ℤ) ≤ Int.ceil ((n : ℝ) + Real.logb 2 x.1) := Int.le_ceil_iff.mpr (by
    have := (le_max_right _ _).trans hN; have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    push_cast; linarith)
  rw [repairedStepCount_def]
  exact Nat.le_succ_of_le ((Int.le_toNat ((Int.natCast_nonneg K).trans hK_le)).mpr hK_le)

/-- Failure of diagonal convergence (`lines 621–625`): for every `x ∈ (0, 1]`, along
`m_seq n = repairedStepCount n x + 1 → ∞`, `(ceKernel n ^ (m_seq n)) x` equals `δ_1` eventually,
so it fails to converge weakly (and in `ipmDist (lipBoundedSet 1)`) to `π_∞ = δ_0`. -/
theorem not_tendstoWeakly_ceKernel_diagonal {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    Tendsto (fun n ↦ repairedStepCount n x + 1) atTop atTop ∧
      ¬ TendstoWeakly (fun n ↦ (ceKernel n ^ (repairedStepCount n x + 1)) x)
        ceLimitStationary atTop ∧
      ¬ Tendsto (fun n ↦ ipmDist (lipBoundedSet 1)
        ((ceKernel n ^ (repairedStepCount n x + 1)) x) ceLimitStationary) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop,
      (ceKernel n ^ (repairedStepCount n x + 1)) x = Measure.dirac ceOne := by
    obtain ⟨N, hN⟩ := inv_two_pow_eventually_lt hx
    exact (eventually_ge_atTop N).mono fun n hn ↦ ceKernel_pow_repairedStepCount_add_one (hN n hn)
  have hnot_ipm : ¬ Tendsto (fun n ↦ ipmDist (lipBoundedSet 1)
      ((ceKernel n ^ (repairedStepCount n x + 1)) x) ceLimitStationary) atTop (𝓝 0) := by
    intro htend
    have hev_ge : ∀ᶠ n in atTop, (1 : ℝ) ≤ ipmDist (lipBoundedSet 1)
        ((ceKernel n ^ (repairedStepCount n x + 1)) x) ceLimitStationary := by
      filter_upwards [hev] with n hn; rw [hn]
      have hdiff : |∫ z, idIcc z ∂Measure.dirac ceOne - ∫ z, idIcc z ∂ceLimitStationary| = 1 :=
        by rw [ceLimitStationary_def, integral_dirac, integral_dirac]; simp [idIcc]
      conv_lhs => rw [← hdiff]
      exact abs_integral_sub_le_ipmDist (isUniversallyBounded_lipBoundedSet 1)
        idIcc_mem_lipBoundedSet_one
    linarith [ge_of_tendsto htend hev_ge]
  exact ⟨tendsto_repairedStepCount_add_one hx,
    fun hw ↦ hnot_ipm (tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly hw), hnot_ipm⟩

/-- Failure of `lipBoundedSet 1` uniform-in-`m` strong interchange for `ceKernel` at every
`x ∈ (0, 1]`. -/
theorem not_tendsto_iSup_ipmDist_ceKernel {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    ¬ Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist (lipBoundedSet 1)
      ((ceKernel n ^ m) x) ((ceLimitKernel ^ m) x)) atTop (𝓝 0) := by
  intro hunif; obtain ⟨hm, _, hnot_ipm⟩ := not_tendstoWeakly_ceKernel_diagonal hx
  let m_seq := fun n ↦ repairedStepCount n x + 1
  have h2 := tendsto_ipmDist_lipBoundedSet_one_of_tendstoWeakly (tendstoWeakly_ceLimitKernel_pow x)
  have hb : ∀ n, BddAbove (range fun m : ℕ ↦
      ipmDist (lipBoundedSet 1) ((ceKernel n ^ m) x) ((ceLimitKernel ^ m) x)) := fun n ↦
    ⟨2 * supBound (lipBoundedSet (S := Set.Icc (0 : ℝ) 1) 1), Set.forall_mem_range.mpr fun m ↦
      ipmDist_le_two_mul_supBound (isUniversallyBounded_lipBoundedSet 1) _ _⟩
  have hbound : ∀ n, ipmDist (lipBoundedSet 1) ((ceKernel n ^ (m_seq n)) x) ceLimitStationary ≤
      (⨆ m : ℕ, ipmDist (lipBoundedSet 1) ((ceKernel n ^ m) x) ((ceLimitKernel ^ m) x)) +
        ipmDist (lipBoundedSet 1) ((ceLimitKernel ^ (m_seq n)) x) ceLimitStationary := fun n ↦
    (ipmDist_triangle (isUniversallyBounded_lipBoundedSet 1)
      ((ceKernel n ^ (m_seq n)) x) ((ceLimitKernel ^ (m_seq n)) x) ceLimitStationary).trans
      (add_le_add (le_ciSup (hb n) (m_seq n)) le_rfl)
  exact hnot_ipm (squeeze_zero (fun _ ↦ ipmDist_nonneg _ _ _) hbound
    (by simpa only [Function.comp_apply, add_zero] using hunif.add (h2.comp hm)))

end FailureOfInterchange

/-! ### 6. Feller Modification Remark (`line 627`) -/

section FellerModification

private def fellerOrbitWeight (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 0 (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1)))
private def fellerHalfWeight (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  min 1 (max 0 ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)))
private def fellerOneWeight (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - fellerOrbitWeight n x - fellerHalfWeight n x
private lemma continuous_fellerWeights (n : ℕ) :
    Continuous (fellerOrbitWeight n) ∧ Continuous (fellerHalfWeight n) ∧
      Continuous (fellerOneWeight n) :=
  let ho := continuous_const.max (continuous_const.sub (continuous_subtype_val.div_const _))
  let hh := continuous_const.min
    (continuous_const.max ((continuous_subtype_val.sub continuous_const).div_const _))
  ⟨ho, hh, (continuous_const.sub ho).sub hh⟩
private lemma feller_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ)⁻¹ ^ (n - 1) = 2 * (2 : ℝ)⁻¹ ^ n := by
  rw [← Nat.sub_add_cancel hn, pow_succ', ← mul_assoc]; norm_num
private lemma fellerOrbitWeight_eq_zero {n : ℕ} {x : Set.Icc (0 : ℝ) 1}
    (hx : (2 : ℝ)⁻¹ ^ (n + 1) ≤ x.1) : fellerOrbitWeight n x = 0 :=
  max_eq_left (by linarith [(one_le_div (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1))).mpr hx])
private lemma fellerHalfWeight_eq_zero {n : ℕ} {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ (2 : ℝ)⁻¹ ^ n) : fellerHalfWeight n x = 0 := by
  rw [fellerHalfWeight, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (by positivity)), min_eq_right zero_le_one]
private lemma fellerOneWeight_nonneg (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ fellerOneWeight n x := by
  rw [fellerOneWeight]; rcases le_total x.1 ((2 : ℝ)⁻¹ ^ n) with hle | hge
  · have ho1 : fellerOrbitWeight n x ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (div_nonneg x.2.1 (by positivity)))
    linarith [fellerHalfWeight_eq_zero hle]
  · have ho0 := fellerOrbitWeight_eq_zero ((inv_two_pow_succ_lt n).le.trans hge)
    linarith [show fellerHalfWeight n x ≤ 1 from min_le_left _ _]

/-- Weakly continuous (Feller) piecewise mixture modification `P_n` from Remark (`line 627`). -/
def ceFellerKernel (n : ℕ) : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  Kernel.mk (fun x ↦
      ENNReal.ofReal (max 0 (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1)))) • ceUnifOrbit n +
      ENNReal.ofReal (1 - max 0 (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1))) -
        min 1 (max 0 ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)))) • Measure.dirac ceOne +
      ENNReal.ofReal (min 1 (max 0 ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)))) •
        Measure.dirac (ceHalf x))
    (Measure.measurable_of_measurable_coe _ fun _ hs ↦ by
      obtain ⟨ho, hh, h1⟩ := continuous_fellerWeights n
      simp only [add_apply, smul_apply, smul_eq_mul]
      exact ((ho.measurable.ennreal_ofReal.mul measurable_const).add
        (h1.measurable.ennreal_ofReal.mul measurable_const)).add
        (hh.measurable.ennreal_ofReal.mul (by simpa only [Kernel.deterministic_apply] using
          (Kernel.deterministic ceHalf measurable_ceHalf).measurable_coe hs)))
theorem ceFellerKernel_apply (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ceFellerKernel n x =
      ENNReal.ofReal (max 0 (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1)))) • ceUnifOrbit n +
      ENNReal.ofReal (1 - max 0 (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1))) -
        min 1 (max 0 ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)))) • Measure.dirac ceOne +
      ENNReal.ofReal (min 1 (max 0 ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)))) •
        Measure.dirac (ceHalf x) := by rfl
private lemma ceFellerKernel_apply_weights (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ceFellerKernel n x = ENNReal.ofReal (fellerOrbitWeight n x) • ceUnifOrbit n +
      ENNReal.ofReal (fellerOneWeight n x) • Measure.dirac ceOne +
      ENNReal.ofReal (fellerHalfWeight n x) • Measure.dirac (ceHalf x) := rfl
instance isMarkovKernel_ceFellerKernel (n : ℕ) : IsMarkovKernel (ceFellerKernel n) := ⟨fun x ↦ ⟨by
  have ho : 0 ≤ fellerOrbitWeight n x := le_max_left _ _
  have hh : 0 ≤ fellerHalfWeight n x := le_min zero_le_one (le_max_left _ _)
  simp only [ceFellerKernel_apply_weights, add_apply, smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add ho (fellerOneWeight_nonneg n x),
    ← ENNReal.ofReal_add (add_nonneg ho (fellerOneWeight_nonneg n x)) hh,
    show fellerOrbitWeight n x + fellerOneWeight n x + fellerHalfWeight n x = 1 from by
      rw [fellerOneWeight]; ring, ENNReal.ofReal_one]⟩⟩
theorem ceFellerKernel_apply_of_le (n : ℕ) {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ (2 : ℝ)⁻¹ ^ (n + 1)) :
    ceFellerKernel n x =
      ENNReal.ofReal (1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1))) • ceUnifOrbit n +
        ENNReal.ofReal (x.1 / ((2 : ℝ)⁻¹ ^ (n + 1))) • Measure.dirac ceOne := by
  have hh0 := fellerHalfWeight_eq_zero (hx.trans (inv_two_pow_succ_lt n).le)
  have ho_eq : fellerOrbitWeight n x = 1 - x.1 / ((2 : ℝ)⁻¹ ^ (n + 1)) :=
    max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hx))
  rw [ceFellerKernel_apply_weights, ho_eq, hh0, show fellerOneWeight n x =
    x.1 / ((2 : ℝ)⁻¹ ^ (n + 1)) from by rw [fellerOneWeight, ho_eq, hh0]; ring]; simp
theorem ceFellerKernel_apply_of_mem_Icc_mid (n : ℕ) {x : Set.Icc (0 : ℝ) 1}
    (hlo : (2 : ℝ)⁻¹ ^ (n + 1) ≤ x.1) (hhi : x.1 ≤ (2 : ℝ)⁻¹ ^ n) :
    ceFellerKernel n x = Measure.dirac ceOne := by
  have ho0 := fellerOrbitWeight_eq_zero hlo; have hh0 := fellerHalfWeight_eq_zero hhi
  rw [ceFellerKernel_apply_weights, ho0, hh0,
    show fellerOneWeight n x = 1 from by rw [fellerOneWeight, ho0, hh0]; ring]; simp
theorem ceFellerKernel_apply_of_mem_Icc_ramp {n : ℕ} (hn : 1 ≤ n) {x : Set.Icc (0 : ℝ) 1}
    (hlo : (2 : ℝ)⁻¹ ^ n ≤ x.1) (hhi : x.1 ≤ (2 : ℝ)⁻¹ ^ (n - 1)) :
    ceFellerKernel n x =
      ENNReal.ofReal (1 - (x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)) • Measure.dirac ceOne +
        ENNReal.ofReal ((x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n)) • Measure.dirac (ceHalf x) := by
  have ho0 := fellerOrbitWeight_eq_zero ((inv_two_pow_succ_lt n).le.trans hlo)
  have hh_eq : fellerHalfWeight n x = (x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n) := by
    rw [fellerHalfWeight, max_eq_right (div_nonneg (sub_nonneg.mpr hlo) (by positivity)),
      min_eq_right ((div_le_one (by positivity)).mpr (by linarith [feller_two_pow_sub_one hn]))]
  rw [ceFellerKernel_apply_weights, ho0, hh_eq, show fellerOneWeight n x =
    1 - (x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n) from by rw [fellerOneWeight, ho0, hh_eq]; ring]
  simp
theorem ceFellerKernel_apply_of_ge_ramp {n : ℕ} (hn : 1 ≤ n) {x : Set.Icc (0 : ℝ) 1}
    (hx : (2 : ℝ)⁻¹ ^ (n - 1) ≤ x.1) : ceFellerKernel n x = Measure.dirac (ceHalf x) := by
  have htwo := feller_two_pow_sub_one hn
  have ho0 := fellerOrbitWeight_eq_zero ((inv_two_pow_succ_lt n).le.trans
    (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n] : (2 : ℝ)⁻¹ ^ n ≤ x.1))
  have hdiv : 1 ≤ (x.1 - (2 : ℝ)⁻¹ ^ n) / ((2 : ℝ)⁻¹ ^ n) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hh1 : fellerHalfWeight n x = 1 := by
    rw [fellerHalfWeight, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
  rw [ceFellerKernel_apply_weights, ho0, hh1,
    show fellerOneWeight n x = 0 from by rw [fellerOneWeight, ho0, hh1]; ring]; simp

/-- The modified kernel `ceFellerKernel n` is weakly continuous (Feller) on `Set.Icc (0 : ℝ) 1`
for every `n ≥ 1` (`line 627`). -/
theorem continuous_ceFellerKernel {n : ℕ} (_hn : 1 ≤ n) :
    Continuous (fun x ↦ (ceFellerKernel n x).toProbabilityMeasure) := by
  rw [continuous_iff_seqContinuous]; intro u a hu
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  obtain ⟨ho, hh, h1⟩ := continuous_fellerWeights n
  have hint_eq : ∀ x : Set.Icc (0 : ℝ) 1,
      ∫ y, f y ∂(ceFellerKernel n x) = fellerOrbitWeight n x * ∫ y, f y ∂(ceUnifOrbit n) +
        fellerOneWeight n x * f ceOne + fellerHalfWeight n x * f (ceHalf x) := fun x ↦ by
    have hint : ∀ (c : ℝ) (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ],
        Integrable f (ENNReal.ofReal c • μ) := fun c μ _ ↦
      have : IsFiniteMeasure (ENNReal.ofReal c • μ) := ⟨by rw [smul_apply, smul_eq_mul]; finiteness⟩
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [ceFellerKernel_apply_weights,
      integral_add_measure ((hint _ _).add_measure (hint _ _)) (hint _ _),
      integral_add_measure (hint _ _) (hint _ _), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ fellerOrbitWeight n x from
        le_max_left _ _), ENNReal.toReal_ofReal (fellerOneWeight_nonneg n x),
      ENNReal.toReal_ofReal (show 0 ≤ fellerHalfWeight n x from
        le_min zero_le_one (le_max_left _ _)),
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp_rw [Function.comp_apply, Measure.coe_toProbabilityMeasure, hint_eq]
  exact (((ho.mul continuous_const).add (h1.mul continuous_const)).add
    (hh.mul (f.continuous.comp continuous_ceHalf))).tendsto a |>.comp hu

private lemma ceFellerKernel_apply_ceDyadic {n j : ℕ} (hj : j ≤ n) :
    ceFellerKernel n (ceDyadic j) = Measure.dirac (ceDyadic ((j + 1) % (n + 1))) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [ceFellerKernel_apply_of_mem_Icc_mid j
      (by rw [ceDyadic_val]; exact (inv_two_pow_succ_lt j).le) (by rw [ceDyadic_val]),
      Nat.mod_self, ceDyadic_zero]
  · have hge : (2 : ℝ)⁻¹ ^ (n - 1) ≤ (ceDyadic j).1 :=
      ceDyadic_val j ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [ceFellerKernel_apply_of_ge_ramp (by omega) hge, ceHalf_ceDyadic,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)]

/-- `ceUnifOrbit n` remains invariant under `ceFellerKernel n` for every `n ≥ 1`. -/
theorem invariant_ceFellerKernel_ceUnifOrbit {n : ℕ} (_hn : 1 ≤ n) :
    (ceFellerKernel n).Invariant (ceUnifOrbit n) :=
  comp_ceUnifOrbit_eq_of_orbit_map (ceFellerKernel n) n
    fun _ hj ↦ ceFellerKernel_apply_ceDyadic hj

/-- `ceFellerKernel n x` converges in total variation to `ceLimitKernel x` for `0 < x`. -/
theorem tendstoInTV_ceFellerKernel_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : 0 < x.1) :
    TendstoInTV (fun n ↦ ceFellerKernel n x) (ceLimitKernel x) := by
  rw [tendstoInTV_iff]; obtain ⟨N, hN⟩ := inv_two_pow_eventually_lt hx
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ by
    dsimp only; rw [ceFellerKernel_apply_of_ge_ramp (by omega)
      (hN (n - 1) (by omega)).le, ceLimitKernel_apply, tvDist_self])

/-- `ceFellerKernel n ceZero` converges weakly to `ceLimitKernel ceZero` as `n → ∞`. -/
theorem tendstoWeakly_ceFellerKernel_zero :
    TendstoWeakly (fun n ↦ ceFellerKernel n ceZero) (ceLimitKernel ceZero) atTop :=
  tendstoWeakly_ceZero_of_eq fun n ↦ by
    rw [ceFellerKernel_apply_of_le n (by rw [ceZero_val]; positivity)]; simp [ceZero_val]

/-- `ceFellerKernel n x` converges weakly to `ceLimitKernel x` for all `x ∈ [0, 1]`. -/
theorem tendstoWeakly_ceFellerKernel_all (x : Set.Icc (0 : ℝ) 1) :
    TendstoWeakly (fun n ↦ ceFellerKernel n x) (ceLimitKernel x) atTop := by
  rcases eq_or_lt_of_le x.2.1 with h0 | hpos
  · rw [show x = ceZero from Subtype.ext h0.symm]; exact tendstoWeakly_ceFellerKernel_zero
  · exact tendstoWeakly_of_tendstoInTV (tendstoInTV_ceFellerKernel_of_pos hpos)

/-- Along `m_seq n = n + 1` starting from `ceOne`, `(ceFellerKernel n ^ (n + 1)) ceOne = δ_1`
for all `n ≥ 1`, so diagonal convergence still fails for the Feller modification. -/
theorem ceFellerKernel_pow_add_one_ceOne {n : ℕ} (_hn : 1 ≤ n) :
    (ceFellerKernel n ^ (n + 1)) ceOne = Measure.dirac ceOne := by
  have hhalf : ∀ k, ceHalf^[k] ceOne = ceDyadic k := fun k ↦ by
    ext; simp [ceHalf_iterate_val, ceOne_val, ceDyadic_val]
  have hpow : (ceFellerKernel n ^ n) ceOne = Measure.dirac (ceDyadic n) := by
    rw [← hhalf n]; exact kernel_pow_dirac_iterate (ceFellerKernel n) n fun j hj ↦ by
      rw [hhalf j, ceFellerKernel_apply_ceDyadic hj.le,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ hj), ← hhalf (j + 1)]
  rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, hpow, Measure.dirac_bind
    (Kernel.measurable _), ceFellerKernel_apply_ceDyadic le_rfl, Nat.mod_self, ceDyadic_zero]

/-- Diagonal convergence fails for `ceFellerKernel n` starting from `ceOne` along
`m_seq n = n + 1`. -/
theorem not_tendstoWeakly_ceFellerKernel_diagonal :
    ¬ TendstoWeakly (fun n ↦ (ceFellerKernel n ^ (n + 1)) ceOne) ceLimitStationary atTop := by
  intro hweak
  have hev : ∀ᶠ n in atTop, ((ceFellerKernel n ^ (n + 1)) ceOne).toProbabilityMeasure =
      (Measure.dirac ceOne).toProbabilityMeasure := (eventually_ge_atTop 1).mono fun n hn ↦
    Subtype.ext (by simp [ceFellerKernel_pow_add_one_ceOne hn])
  have hprob := tendsto_nhds_unique ((tendsto_const_nhds (x :=
    (Measure.dirac ceOne).toProbabilityMeasure)).congr' (hev.mono fun _ h ↦ h.symm))
    (tendstoWeakly_iff.mp hweak)
  have hpt := congrArg (fun ν : Measure (Set.Icc (0 : ℝ) 1) ↦ ν {ceOne})
    (congrArg ProbabilityMeasure.toMeasure hprob)
  simp [ceLimitStationary_def, Measure.dirac_apply' _ (measurableSet_singleton ceOne),
    show ceZero ≠ ceOne by simp [Subtype.ext_iff]] at hpt

end FellerModification

/-! ### 7. Periodicity Closing Remark (`lines 629–642`) -/

section PeriodicityRemark

private lemma ennreal_ofReal_div_nat (a b : ℕ) (hb : 0 < b) :
    ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  simp [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb)]
private lemma ennreal_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b := (ENNReal.toReal_eq_toReal_iff' ha hb).mp h
private lemma tsum_half_pow_ennreal : (∑' y : ℕ, (1 / 2 : ℝ≥0∞) ^ y) = 2 := by
  rw [ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by finiteness)
    (ENNReal.add_halves 1).symm]; simp
private lemma tsum_quarter_pow_ennreal : (∑' k : ℕ, (1 / 4 : ℝ≥0∞) ^ k) = 4 / 3 := by
  have h14 : (1 : ℝ≥0∞) - 1 / 4 = (3 : ℝ≥0∞) / 4 := ennreal_toReal_eq (by finiteness)
    (by finiteness) (by rw [ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]; norm_num)
  rw [ENNReal.tsum_geometric, h14, ENNReal.inv_div (by norm_num) (by norm_num)]
private lemma ennreal_half_sq : (1 / 2 : ℝ≥0∞) ^ 2 = 1 / 4 := by
  rw [one_div, one_div, ← ENNReal.inv_pow]; norm_num
private lemma tsum_split_zero_even_odd (f : ℕ → ℝ≥0∞) :
    (∑' x : ℕ, f x) = f 0 + (∑' k : ℕ, f (2 * (k + 1))) + ∑' k : ℕ, f (2 * k + 1) := by
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k ↦ f (2 * k)) CompleteLattice.summable]
private lemma perApproxParam_lt_one (n : ℕ) : 1 / ((n : ℝ) + 2) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

private def perParamStepPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℕ → PMF ℕ
  | 0 => ⟨fun y ↦ if y = 0 then ENNReal.ofReal p else if y = 1 then ENNReal.ofReal (1 - p) else 0,
      CompleteLattice.summable.hasSum_iff.mpr <| by
        rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2],
          Finset.sum_pair (by decide)]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩
  | k + 1 => ⟨fun y ↦ (if y = (if Even (k + 1) then 1 else 0) then (1 / 2 : ℝ≥0∞) else 0) +
        (if y = k + 2 then (1 / 2 : ℝ≥0∞) else 0),
      CompleteLattice.summable.hasSum_iff.mpr <| by
        rw [tsum_add, tsum_ite_eq, tsum_ite_eq]; exact ENNReal.add_halves 1⟩
private lemma perParamStepPMF_zero_apply {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (y : ℕ) :
    perParamStepPMF p hp0 hp1 0 y =
      if y = 0 then ENNReal.ofReal p else if y = 1 then ENNReal.ofReal (1 - p) else 0 := rfl
private lemma perParamStepPMF_succ_apply {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (k y : ℕ) :
    perParamStepPMF p hp0 hp1 (k + 1) y =
      (if y = (if Even (k + 1) then 1 else 0) then (1 / 2 : ℝ≥0∞) else 0) +
        (if y = k + 2 then (1 / 2 : ℝ≥0∞) else 0) := rfl
private lemma perParamStepPMF_succ_zero {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (k : ℕ) :
    perParamStepPMF p hp0 hp1 (k + 1) 0 = if Even k then 1 / 2 else 0 := by
  rw [perParamStepPMF_succ_apply, ite_eq_right (by omega : (0 : ℕ) ≠ k + 2), add_zero]
  by_cases hk : Even k <;> simp [hk, Nat.even_add_one]
private lemma perParamStepPMF_succ_one {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (k : ℕ) :
    perParamStepPMF p hp0 hp1 (k + 1) 1 = if Even k then 0 else 1 / 2 := by
  rw [perParamStepPMF_succ_apply, ite_eq_right (by omega : (1 : ℕ) ≠ k + 2), add_zero]
  by_cases hk : Even k <;> simp [hk, Nat.even_add_one]
private lemma perParamStepPMF_succ_add_two {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (k m : ℕ) :
    perParamStepPMF p hp0 hp1 (k + 1) (m + 2) = if k = m then 1 / 2 else 0 := by
  rw [perParamStepPMF_succ_apply, ite_eq_right (by split_ifs <;> omega :
    (m + 2 : ℕ) ≠ if Even (k + 1) then 1 else 0), zero_add]
  by_cases h : k = m <;> simp [h, eq_comm]

/-- One-step PMF of the irreducible period-`2` parity-alternating chain `P_∞` on `ℕ`. -/
def perLimitStepPMF (x : ℕ) : PMF ℕ := perParamStepPMF 0 le_rfl zero_le_one x
theorem perLimitStepPMF_apply (x y : ℕ) :
    perLimitStepPMF x y = (if y = (if Even x then 1 else 0) then (1 / 2 : ℝ≥0∞) else 0) +
        (if y = x + 1 then (1 / 2 : ℝ≥0∞) else 0) := by
  rcases x with _ | k <;> [rcases y with _ | _ | y <;>
    simp [perLimitStepPMF, perParamStepPMF_zero_apply, ENNReal.inv_two_add_inv_two]; rfl]
@[simp, grind =] theorem perLimitStepPMF_zero (y : ℕ) :
    perLimitStepPMF 0 y = if y = 1 then 1 else 0 := by
  rcases y with _ | _ | y <;> simp [perLimitStepPMF_apply, ENNReal.inv_two_add_inv_two]

/-- One-step PMF of the aperiodic approximation `P_n` on `ℕ`: coincides with `perLimitStepPMF`
for `x ≥ 1`, and sets `P_n(0, 0) = 1 / (n + 2)` and `P_n(0, 1) = (n + 1) / (n + 2)`. -/
def perApproxStepPMF (n x : ℕ) : PMF ℕ :=
  perParamStepPMF (1 / ((n : ℝ) + 2)) (by positivity) (perApproxParam_lt_one n).le x
theorem perApproxStepPMF_apply (n x y : ℕ) :
    perApproxStepPMF n x y = if x = 0 then if y = 0 then (1 : ℝ≥0∞) / (n + 2)
      else if y = 1 then ((n : ℝ≥0∞) + 1) / (n + 2) else 0 else perLimitStepPMF x y := by
  rcases x with _ | k
  · have h0 : ENNReal.ofReal (1 / ((n : ℝ) + 2)) = (1 : ℝ≥0∞) / (n + 2) := by
      simpa using ennreal_ofReal_div_nat 1 (n + 2) (by omega)
    have h1 : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) = ((n : ℝ≥0∞) + 1) / (n + 2) := by
      rw [show (1 : ℝ) - 1 / ((n : ℝ) + 2) = (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) by
        push_cast; rw [eq_div_iff (by positivity)]; field_simp; ring]
      simpa [Nat.cast_add] using ennreal_ofReal_div_nat (n + 1) (n + 2) (by omega)
    simp only [perApproxStepPMF, perParamStepPMF_zero_apply, ↓reduceIte, h0, h1]
  · rfl
@[simp, grind =] theorem perApproxStepPMF_zero_zero (n : ℕ) :
    perApproxStepPMF n 0 0 = (1 : ℝ≥0∞) / (n + 2) := by rw [perApproxStepPMF_apply]; simp
@[simp, grind =] theorem perApproxStepPMF_zero_one (n : ℕ) :
    perApproxStepPMF n 0 1 = ((n : ℝ≥0∞) + 1) / (n + 2) := by rw [perApproxStepPMF_apply]; simp
@[simp, grind =] theorem perApproxStepPMF_succ (n x : ℕ) :
    perApproxStepPMF n (x + 1) = perLimitStepPMF (x + 1) := by rfl

/-- Period-`2` limiting Markov kernel `P_∞` on `ℕ`. -/
def perLimitKernel : Kernel ℕ ℕ := Kernel.ofPMF perLimitStepPMF
theorem perLimitKernel_def : perLimitKernel = Kernel.ofPMF perLimitStepPMF := by rfl
instance isMarkovKernel_perLimitKernel : IsMarkovKernel perLimitKernel := by
  rw [perLimitKernel_def]; infer_instance
@[simp, grind =] theorem perLimitKernel_apply_singleton (x y : ℕ) :
    perLimitKernel x {y} = perLimitStepPMF x y := by
  rw [perLimitKernel_def, Kernel.ofPMF_apply_singleton]

/-- Aperiodic approximating Markov kernel `P_n` on `ℕ`. -/
def perApproxKernel (n : ℕ) : Kernel ℕ ℕ := Kernel.ofPMF (perApproxStepPMF n)
theorem perApproxKernel_def (n : ℕ) :
    perApproxKernel n = Kernel.ofPMF (perApproxStepPMF n) := by rfl
instance isMarkovKernel_perApproxKernel (n : ℕ) : IsMarkovKernel (perApproxKernel n) := by
  rw [perApproxKernel_def]; infer_instance
@[simp, grind =] theorem perApproxKernel_apply_singleton (n x y : ℕ) :
    perApproxKernel n x {y} = perApproxStepPMF n x y := by
  rw [perApproxKernel_def, Kernel.ofPMF_apply_singleton]

private def perParamPMF (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p < 1) : PMF ℕ :=
  ⟨fun | 0 => ENNReal.ofReal (1 / (4 - 3 * p))
       | k + 1 => ENNReal.ofReal (3 * (1 - p) / (8 - 6 * p)) * (1 / 2 : ℝ≥0∞) ^ k,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have hd1 : 4 - 3 * p ≠ 0 := by linarith
      have ha0 : 0 ≤ 1 / (4 - 3 * p) := div_nonneg zero_le_one (by linarith)
      have hb0 : 0 ≤ 3 * (1 - p) / (8 - 6 * p) := div_nonneg (by linarith) (by linarith)
      have h1 : 1 / (4 - 3 * p) + 3 * (1 - p) / (8 - 6 * p) * 2 = 1 := by
        rw [show 8 - 6 * p = 2 * (4 - 3 * p) by ring]; field_simp [hd1]; ring
      rw [tsum_eq_zero_add' CompleteLattice.summable]; dsimp only
      rw [ENNReal.tsum_mul_left, tsum_half_pow_ennreal,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hb0,
        ← ENNReal.ofReal_add ha0 (by positivity), h1, ENNReal.ofReal_one]⟩
private lemma perParamPMF_zero {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p < 1} :
    perParamPMF p hp0 hp1 0 = ENNReal.ofReal (1 / (4 - 3 * p)) := rfl
private lemma perParamPMF_succ {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p < 1} (k : ℕ) :
    perParamPMF p hp0 hp1 (k + 1) =
      ENNReal.ofReal (3 * (1 - p) / (8 - 6 * p)) * (1 / 2 : ℝ≥0∞) ^ k := rfl
private lemma perParamPMF_toMeasure_real_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (perParamPMF p hp0 hp1).toMeasure.real {0} = 1 / (4 - 3 * p) := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
    perParamPMF_zero, ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith))]
private lemma perParamPMF_toMeasure_real_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    (perParamPMF p hp0 hp1).toMeasure.real {k + 1} =
      (3 * (1 - p) / (8 - 6 * p)) * (1 / 2 : ℝ) ^ k := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (k + 1)),
    perParamPMF_succ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]; simp [one_div]

/-- Stationary PMF `π_∞` of `perLimitKernel`. -/
def perLimitPMF : PMF ℕ := perParamPMF 0 le_rfl zero_lt_one
@[simp, grind =] theorem perLimitPMF_zero : perLimitPMF 0 = 1 / 4 := by
  rw [perLimitPMF, perParamPMF_zero]; simp
@[simp, grind =] theorem perLimitPMF_succ (k : ℕ) :
    perLimitPMF (k + 1) = (3 / 8 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
  rw [perLimitPMF, perParamPMF_succ, sub_zero, mul_one, mul_zero, sub_zero,
    ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- Stationary PMF `π_n` of `perApproxKernel n`. -/
def perApproxPMF (n : ℕ) : PMF ℕ :=
  perParamPMF (1 / ((n : ℝ) + 2)) (by positivity) (perApproxParam_lt_one n)
@[simp, grind =] theorem perApproxPMF_zero (n : ℕ) :
    perApproxPMF n 0 = ((n : ℝ≥0∞) + 2) / (4 * (n : ℝ≥0∞) + 5) := by
  have h2 : 4 - 3 * (1 / ((n : ℝ) + 2)) ≠ 0 := by have := perApproxParam_lt_one n; linarith
  rw [perApproxPMF, perParamPMF_zero, show 1 / (4 - 3 * (1 / ((n : ℝ) + 2))) =
    (((n + 2 : ℕ) : ℝ) / ((4 * n + 5 : ℕ) : ℝ)) by
      push_cast; rw [div_eq_div_iff h2 (by positivity)]; field_simp; ring]
  simpa [Nat.cast_mul, Nat.cast_add] using ennreal_ofReal_div_nat (n + 2) (4 * n + 5) (by omega)
@[simp, grind =] theorem perApproxPMF_succ (n k : ℕ) :
    perApproxPMF n (k + 1) =
      (3 * ((n : ℝ≥0∞) + 1) / (8 * (n : ℝ≥0∞) + 10)) * (1 / 2 : ℝ≥0∞) ^ k := by
  have h2 : 8 - 6 * (1 / ((n : ℝ) + 2)) ≠ 0 := by have := perApproxParam_lt_one n; linarith
  rw [perApproxPMF, perParamPMF_succ,
    show 3 * (1 - 1 / ((n : ℝ) + 2)) / (8 - 6 * (1 / ((n : ℝ) + 2))) =
      (((3 * (n + 1) : ℕ) : ℝ) / ((8 * n + 10 : ℕ) : ℝ)) by
      push_cast; rw [div_eq_div_iff h2 (by positivity)]; field_simp; ring]
  congr 1; simpa [Nat.cast_mul, Nat.cast_add] using
    ennreal_ofReal_div_nat (3 * (n + 1)) (8 * n + 10) (by omega)

/-- Unique stationary probability distribution `π_∞` of `perLimitKernel`. -/
def perLimitStationary : Measure ℕ := perLimitPMF.toMeasure
theorem perLimitStationary_def : perLimitStationary = perLimitPMF.toMeasure := by rfl
instance isProbabilityMeasure_perLimitStationary : IsProbabilityMeasure perLimitStationary := by
  rw [perLimitStationary_def]; infer_instance

/-- Unique stationary probability distribution `π_n` of `perApproxKernel n`. -/
def perApproxStationary (n : ℕ) : Measure ℕ := (perApproxPMF n).toMeasure
theorem perApproxStationary_def (n : ℕ) :
    perApproxStationary n = (perApproxPMF n).toMeasure := by rfl
instance isProbabilityMeasure_perApproxStationary (n : ℕ) :
    IsProbabilityMeasure (perApproxStationary n) := by
  rw [perApproxStationary_def]; infer_instance

private lemma perParam_tsum_step_zero {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {f : ℕ → ℝ≥0∞}
    (hrec : ∀ k, f (k + 1) = f 1 * (1 / 2 : ℝ≥0∞) ^ k) :
    (∑' x : ℕ, f x * perParamStepPMF p hp0 hp1 x 0) = f 0 * ENNReal.ofReal p + f 1 * (2 / 3) := by
  rw [tsum_split_zero_even_odd, tsum_eq_zero_iff.mpr fun k ↦ by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, perParamStepPMF_succ_zero,
        ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)), mul_zero], add_zero,
    show (fun k : ℕ ↦ f (2 * k + 1) * perParamStepPMF p hp0 hp1 (2 * k + 1) 0) = fun k ↦
      (f 1 * (1 / 2 : ℝ≥0∞)) * (1 / 4 : ℝ≥0∞) ^ k from funext fun k ↦ by
        rw [hrec (2 * k), perParamStepPMF_succ_zero, ite_eq_left (even_two_mul k), pow_mul,
          ennreal_half_sq]; ring,
    ENNReal.tsum_mul_left, tsum_quarter_pow_ennreal, mul_assoc, ennreal_toReal_eq (by finiteness)
      (by finiteness) (by simp; norm_num) (b := (2 / 3 : ℝ≥0∞)) (a := (1 / 2 : ℝ≥0∞) * (4 / 3)),
    perParamStepPMF_zero_apply, ite_eq_left rfl]
private lemma perParam_tsum_step_one {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {f : ℕ → ℝ≥0∞}
    (hrec : ∀ k, f (k + 1) = f 1 * (1 / 2 : ℝ≥0∞) ^ k) :
    (∑' x : ℕ, f x * perParamStepPMF p hp0 hp1 x 1) =
      f 0 * ENNReal.ofReal (1 - p) + f 1 * (1 / 3) := by
  have hhalf2 : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by rw [← sq, ennreal_half_sq]
  rw [tsum_split_zero_even_odd,
    show (fun k : ℕ ↦ f (2 * (k + 1)) * perParamStepPMF p hp0 hp1 (2 * (k + 1)) 1) = fun k ↦
      (f 1 * (1 / 4 : ℝ≥0∞)) * (1 / 4 : ℝ≥0∞) ^ k from funext fun k ↦ by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, perParamStepPMF_succ_one,
          ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)), hrec (2 * k + 1),
          pow_succ, pow_mul, ennreal_half_sq]; simp only [mul_assoc, hhalf2]; ring,
    ENNReal.tsum_mul_left, tsum_quarter_pow_ennreal, mul_assoc, ennreal_toReal_eq (by finiteness)
      (by finiteness) (by simp; norm_num) (b := (1 / 3 : ℝ≥0∞)) (a := (1 / 4 : ℝ≥0∞) * (4 / 3)),
    tsum_eq_zero_iff.mpr fun k ↦ by
      rw [perParamStepPMF_succ_one, ite_eq_left (even_two_mul k), mul_zero],
    add_zero, perParamStepPMF_zero_apply, ite_eq_right one_ne_zero, ite_eq_left rfl]
private lemma perParam_tsum_step_add_two {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (f : ℕ → ℝ≥0∞)
    (k : ℕ) : (∑' x : ℕ, f x * perParamStepPMF p hp0 hp1 x (k + 2)) = f (k + 1) * (1 / 2) := by
  rw [tsum_eq_single (k + 1) fun x _ ↦ ?_, perParamStepPMF_succ_add_two, ite_eq_left rfl]
  rcases x with _ | m <;>
    [simp [perParamStepPMF_zero_apply]; simp [perParamStepPMF_succ_add_two, show m ≠ k by omega]]

private lemma invariant_perParamKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (Kernel.ofPMF (perParamStepPMF p hp0 hp1.le)).Invariant
      (perParamPMF p hp0 hp1).toMeasure := by
  rw [Kernel.invariant_ofPMF_toMeasure_iff]
  have hrec : ∀ k, perParamPMF p hp0 hp1 (k + 1) =
      perParamPMF p hp0 hp1 1 * (1 / 2 : ℝ≥0∞) ^ k :=
    fun k ↦ by rw [perParamPMF_succ, perParamPMF_succ, pow_zero, mul_one]
  have hd : 4 - 3 * p ≠ 0 := by linarith
  have ha0 : 0 ≤ 1 / (4 - 3 * p) := div_nonneg zero_le_one (by linarith)
  have hb0 : 0 ≤ 3 * (1 - p) / (8 - 6 * p) := div_nonneg (by linarith) (by linarith)
  rintro (_ | _ | k)
  · rw [perParam_tsum_step_zero hrec, perParamPMF_zero, perParamPMF_succ, pow_zero, mul_one,
      show (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) by simp [ENNReal.ofReal_div_of_pos],
      ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hb0,
      ← ENNReal.ofReal_add (mul_nonneg ha0 hp0) (by positivity)]
    congr 1; rw [show 8 - 6 * p = 2 * (4 - 3 * p) by ring]; field_simp [hd]; ring
  · rw [perParam_tsum_step_one hrec, perParamPMF_zero, perParamPMF_succ, pow_zero, mul_one,
      show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by simp, ← ENNReal.ofReal_mul ha0,
      ← ENNReal.ofReal_mul hb0,
      ← ENNReal.ofReal_add (mul_nonneg ha0 (sub_nonneg.mpr hp1.le)) (by positivity)]
    congr 1; rw [show 8 - 6 * p = 2 * (4 - 3 * p) by ring]; field_simp [hd]; ring
  · rw [perParam_tsum_step_add_two, perParamPMF_succ, perParamPMF_succ, mul_assoc, ← pow_succ]

/-- `perLimitStationary` is invariant under `perLimitKernel`. -/
theorem invariant_perLimitKernel : perLimitKernel.Invariant perLimitStationary :=
  invariant_perParamKernel le_rfl zero_lt_one

/-- `perApproxStationary n` is invariant under `perApproxKernel n`. -/
theorem invariant_perApproxKernel (n : ℕ) :
    (perApproxKernel n).Invariant (perApproxStationary n) :=
  invariant_perParamKernel (by positivity) (perApproxParam_lt_one n)

private lemma eq_perParamStationary_of_invariant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : (Kernel.ofPMF (perParamStepPMF p hp0 hp1.le)).Invariant μ) :
    μ = (perParamPMF p hp0 hp1).toMeasure := by
  have hinv := Kernel.invariant_iff_singleton.mp hμ
  simp_rw [Kernel.ofPMF_apply_singleton] at hinv
  have hrec : ∀ k : ℕ, μ {k + 1} = μ {1} * (1 / 2 : ℝ≥0∞) ^ k := Nat.rec (by simp) fun k ih ↦ by
    have hk := (hinv (k + 2)).symm
    rw [perParam_tsum_step_add_two, ih, mul_assoc, ← pow_succ] at hk; exact hk
  have hne : ∀ s : Set ℕ, μ s ≠ ∞ := fun s ↦ measure_ne_top μ s
  have huniv : μ {0} + μ {1} * 2 = 1 := by
    rw [← (by simpa using μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ :
        (∑' y : ℕ, μ {y}) = 1), tsum_eq_zero_add' CompleteLattice.summable,
      tsum_congr hrec, ENNReal.tsum_mul_left, tsum_half_pow_ennreal]
  have huniv_r : μ.real {0} + μ.real {1} * 2 = 1 := by
    have h := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_add (hne {0}) (ENNReal.mul_ne_top (hne {1}) (by finiteness)),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h
  have h0eq_r : μ.real {0} = μ.real {0} * p + μ.real {1} * (2 / 3) := by
    have h := congrArg ENNReal.toReal
      ((hinv 0).symm.trans (perParam_tsum_step_zero (f := fun x ↦ μ {x}) hrec))
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (hne {0}) (by finiteness))
      (ENNReal.mul_ne_top (hne {1}) (by finiteness)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0, show ((2 / 3 : ℝ≥0∞)).toReal = 2 / 3 by simp] at h
  have hd1 : 4 - 3 * p ≠ 0 := by linarith
  have ha : μ.real {0} = 1 / (4 - 3 * p) := eq_div_of_mul_eq hd1 (by linarith)
  have hb : μ.real {1} = 3 * (1 - p) / (8 - 6 * p) := by
    rw [show μ.real {1} = (1 - μ.real {0}) / 2 by linarith, ha,
      show 8 - 6 * p = 2 * (4 - 3 * p) by ring]; field_simp [hd1]; ring
  refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  rcases y with _ | k
  · rw [← ENNReal.ofReal_toReal (hne {0}), ← Measure.real_def, ha, perParamPMF_zero]
  · rw [hrec k, show μ {1} = perParamPMF p hp0 hp1 1 from by
      rw [← ENNReal.ofReal_toReal (hne {1}), ← Measure.real_def, hb, perParamPMF_succ,
        pow_zero, mul_one], perParamPMF_succ, perParamPMF_succ, pow_zero, mul_one]

/-- `perLimitStationary` is the unique invariant probability measure of `perLimitKernel`. -/
theorem eq_perLimitStationary_of_invariant {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : perLimitKernel.Invariant μ) : μ = perLimitStationary :=
  eq_perParamStationary_of_invariant le_rfl zero_lt_one hμ

/-- `perApproxStationary n` is the unique invariant probability measure of `perApproxKernel n`. -/
theorem eq_perApproxStationary_of_invariant (n : ℕ) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : (perApproxKernel n).Invariant μ) : μ = perApproxStationary n :=
  eq_perParamStationary_of_invariant (by positivity) (perApproxParam_lt_one n) hμ

private lemma isIrreducible_perParamKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Kernel.IsIrreducible Measure.count (Kernel.ofPMF (perParamStepPMF p hp0 hp1.le)) := by
  let κ := Kernel.ofPMF (perParamStepPMF p hp0 hp1.le)
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have h01 : κ.Reaches 0 1 := Kernel.reaches_of_pos (by
    rw [Kernel.ofPMF_apply_singleton, perParamStepPMF_zero_apply]
    simpa using ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1))
  have h10 : κ.Reaches 1 0 := Kernel.reaches_of_pos
    (by rw [Kernel.ofPMF_apply_singleton, perParamStepPMF_succ_zero]; simp)
  have h0_all (y : ℕ) : κ.Reaches 0 y := Nat.casesOn y (Kernel.Reaches.refl 0)
    (Nat.rec h01 fun _ ih ↦ ih.trans (Kernel.reaches_of_pos
      (by rw [Kernel.ofPMF_apply_singleton, perParamStepPMF_succ_add_two]; simp)))
  have h_all0 (x : ℕ) : κ.Reaches x 0 := Nat.casesOn x (Kernel.Reaches.refl 0) fun k ↦ by
    by_cases hev : Even k <;> [exact Kernel.reaches_of_pos
      (by simp [κ, perParamStepPMF_succ_zero, hev]);
      exact (Kernel.reaches_of_pos (by simp [κ, perParamStepPMF_succ_one, hev])).trans h10]
  exact fun x y ↦ (h_all0 x).trans (h0_all y)

/-- `perLimitKernel` is `Measure.count`-irreducible on `ℕ`. -/
theorem isIrreducible_perLimitKernel : Kernel.IsIrreducible Measure.count perLimitKernel :=
  isIrreducible_perParamKernel le_rfl zero_lt_one

/-- `perApproxKernel n` is `Measure.count`-irreducible on `ℕ` for every `n : ℕ`. -/
theorem isIrreducible_perApproxKernel (n : ℕ) :
    Kernel.IsIrreducible Measure.count (perApproxKernel n) :=
  isIrreducible_perParamKernel (by positivity) (perApproxParam_lt_one n)

/-- Every `perApproxKernel n` is aperiodic because `perApproxKernel n 0 {0} = 1 / (n + 2) > 0`. -/
theorem isAperiodic_perApproxKernel (n : ℕ) : (perApproxKernel n).IsAperiodic := by
  have := isIrreducible_perApproxKernel n
  exact (Kernel.isAperiodic_iff_period_eq_one 0).mpr (Kernel.period_eq_one_of_pos_apply (by simp))

private lemma perLimitKernel_pow_parity {m x y : ℕ} (h : 0 < (perLimitKernel ^ m) x {y}) :
    (x + m) % 2 = y % 2 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)] at h
    by_cases hxy : x = y <;> simp [hxy] at h ⊢
  | succ m ih =>
    rw [Nat.add_comm m 1, Kernel.pow_add_apply_singleton, pow_one] at h
    obtain ⟨z, hz⟩ := not_forall.mp fun h0 ↦ h.ne' (tsum_eq_zero_iff.mpr h0)
    have hxz := pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz).1
    have hzy := pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz).2
    rw [perLimitKernel_apply_singleton, perLimitStepPMF_apply] at hxz
    have hor : z = (if Even x then 1 else 0) ∨ z = x + 1 := by
      by_contra hnot; push Not at hnot; simp [hnot.1, hnot.2] at hxz
    have hmod := ih hzy
    rcases hor with rfl | rfl
    · by_cases hev : Even x <;> simp only [hev, ↓reduceIte] at hmod <;>
        [have := Nat.even_iff.mp hev; have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)] <;>
        omega
    · omega

private lemma perLimitKernel_pow_odd_zero (k : ℕ) : (perLimitKernel ^ (2 * k + 1)) 0 {0} = 0 := by
  by_contra hne; have := perLimitKernel_pow_parity (pos_iff_ne_zero.mpr hne); omega

/-- Every state of `perLimitKernel` has period `2` (`perLimitKernel` is periodic). -/
theorem period_perLimitKernel (x : ℕ) : perLimitKernel.period x = 2 := by
  have := isIrreducible_perLimitKernel; rw [Kernel.period_eq_period x 0]
  refine Nat.dvd_antisymm ?_ (Kernel.dvd_period_iff.mpr fun m hm ↦ by
    have := perLimitKernel_pow_parity (Kernel.mem_returnLengths.mp hm).2; omega)
  refine Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.mpr ⟨by omega, ?_⟩)
  rw [show (2 : ℕ) = 1 + 1 by rfl, Kernel.pow_add_apply_singleton, pow_one]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by simp) (by simp [perLimitStepPMF_apply]))
    (le_tsum (fun z ↦ perLimitKernel 0 {z} * perLimitKernel z {0}) 1)

/-- Periodicity closing remark (`lines 629–642`): `perApproxKernel` and `perLimitKernel` on `ℕ`
satisfy one-step TV and weak convergence (Eq. `(4.6)`), TV and weak stationary convergence
`π_n → π_∞`, irreducibility and aperiodicity of every `P_n` with unique invariant law `π_n`, and
uniqueness of `π_∞` for irreducible `P_∞`, yet `P_∞` has period `2` (`¬ P_∞.IsAperiodic`),
fails hypothesis (ii) `(P_∞^m) 0 → π_∞`, and violates uniform-in-`m` TV interchange at `x = 0`.
-/
theorem exists_periodic_countable_interchange_counterexample :
    ∃ (P : ℕ → Kernel ℕ ℕ) (_ : ∀ n, IsMarkovKernel (P n))
      (P_inf : Kernel ℕ ℕ) (_ : IsMarkovKernel P_inf)
      (π : ℕ → Measure ℕ) (_ : ∀ n, IsProbabilityMeasure (π n))
      (π_inf : Measure ℕ) (_ : IsProbabilityMeasure π_inf),
      (∀ n, (P n).Invariant (π n)) ∧ P_inf.Invariant π_inf ∧
      (∀ n (μ : Measure ℕ) [IsProbabilityMeasure μ], (P n).Invariant μ → μ = π n) ∧
      (∀ (μ : Measure ℕ) [IsProbabilityMeasure μ], P_inf.Invariant μ → μ = π_inf) ∧
      (∀ n, Kernel.IsIrreducible Measure.count (P n) ∧ (P n).IsAperiodic) ∧
      (Kernel.IsIrreducible Measure.count P_inf ∧
        ∀ x, P_inf.period x = 2 ∧ ¬ P_inf.IsAperiodic) ∧
      (∀ x, TendstoInTV (fun n ↦ P n x) (P_inf x) ∧
        TendstoWeakly (fun n ↦ P n x) (P_inf x) atTop) ∧
      (TendstoInTV π π_inf ∧ TendstoWeakly π π_inf atTop) ∧
      ¬ TendstoWeakly (fun m ↦ (P_inf ^ m) 0) π_inf atTop ∧
      ¬ TendstoInTV (fun m ↦ (P_inf ^ m) 0) π_inf ∧
      ¬ Tendsto (fun n ↦ ⨆ m : ℕ, tvDist ((P n ^ m) 0) ((P_inf ^ m) 0)) atTop (𝓝 0) := by
  have hp_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1_tv : ∀ x, TendstoInTV (fun n ↦ perApproxKernel n x) (perLimitKernel x) := fun x ↦ by
    rw [tendstoInTV_iff]; simp_rw [tvDist_eq_tsum_abs_singleton]
    refine tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise _ _ fun y ↦ ?_
    simp_rw [Measure.real_def, perApproxKernel_apply_singleton, perLimitKernel_apply_singleton]
    rcases x with _ | k
    · rcases y with _ | _ | j
      · simpa [ENNReal.toReal_add] using hp_tend
      · simpa [ENNReal.toReal_add (ENNReal.natCast_ne_top _),
          show ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) from fun n ↦ by
            field_simp; ring] using tendsto_const_nhds.sub hp_tend
      · simp [perApproxStepPMF_apply]
    · simp
  have h3_tv : TendstoInTV perApproxStationary perLimitStationary := by
    rw [tendstoInTV_iff]; simp_rw [tvDist_eq_tsum_abs_singleton]
    refine tendsto_tsum_abs_measureReal_singleton_sub_of_pointwise _ _ fun y ↦ ?_
    simp_rw [perApproxStationary_def, perApproxPMF, perLimitStationary_def, perLimitPMF]
    rcases y with _ | k
    · simp_rw [perParamPMF_toMeasure_real_zero]; exact tendsto_const_nhds.div
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp_tend)) (by norm_num)
    · simp_rw [perParamPMF_toMeasure_real_succ]; exact ((tendsto_const_nhds.mul
        (tendsto_const_nhds.sub hp_tend)).div (tendsto_const_nhds.sub
          (tendsto_const_nhds.mul hp_tend)) (by norm_num)).mul_const _
  have h2_not_weak :
      ¬ TendstoWeakly (fun m ↦ (perLimitKernel ^ m) 0) perLimitStationary atTop := by
    intro hweak
    let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (Set.indicator {0} (1 : ℕ → ℝ)) 1 fun y ↦ by by_cases hy : y = 0 <;> simp [hy]
    have hodd := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendstoWeakly_iff.mp hweak)) f).comp (tendsto_atTop_mono (fun (k : ℕ) ↦
        show k ≤ 2 * k + 1 by omega) tendsto_id)
    simp_rw [Function.comp_def, Measure.coe_toProbabilityMeasure,
      show ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], ∫ y, f y ∂ν = ν.real {0} from fun _ _ ↦
        integral_indicator_one (measurableSet_singleton 0), perLimitStationary_def, perLimitPMF,
      perParamPMF_toMeasure_real_zero, Measure.real_def, perLimitKernel_pow_odd_zero,
      ENNReal.toReal_zero] at hodd
    linarith [tendsto_nhds_unique hodd tendsto_const_nhds]
  have hnot_unif : ¬ Tendsto (fun n ↦ ⨆ m : ℕ,
      tvDist ((perApproxKernel n ^ m) 0) ((perLimitKernel ^ m) 0)) atTop (𝓝 0) := by
    intro htend
    suffices ∀ n, (1 / 5 : ℝ) ≤
        ⨆ m : ℕ, tvDist ((perApproxKernel n ^ m) 0) ((perLimitKernel ^ m) 0) by
      linarith [ge_of_tendsto htend (Eventually.of_forall this)]
    intro n; have := isIrreducible_perApproxKernel n
    have hconv := (invariant_perApproxKernel n).tendsto_tvDist_pow_comp
      (isAperiodic_perApproxKernel n) (Measure.dirac 0)
    simp_rw [Measure.dirac_bind (Kernel.measurable _) 0] at hconv
    have hpi0 : (1 / 4 : ℝ) ≤ (perApproxStationary n).real {0} := by
      rw [perApproxStationary_def, perApproxPMF, perParamPMF_toMeasure_real_zero (by positivity)
        (perApproxParam_lt_one n)]
      exact one_div_le_one_div_of_le (by have := perApproxParam_lt_one n; linarith)
        (by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity])
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hconv) (1 / 20 : ℝ) (by norm_num)
    have htv := hM (2 * M + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at htv
    have hsub := (abs_measureReal_sub_le_tvDist (μ := (perApproxKernel n ^ (2 * M + 1)) 0)
      (ν := perApproxStationary n) (measurableSet_singleton 0)).trans htv.le
    have hm0 : (1 / 5 : ℝ) ≤ |((perApproxKernel n ^ (2 * M + 1)) 0).real {0} -
        ((perLimitKernel ^ (2 * M + 1)) 0).real {0}| := by
      rw [show ((perLimitKernel ^ (2 * M + 1)) 0).real {0} = 0 by
        simp [Measure.real, perLimitKernel_pow_odd_zero], sub_zero,
        abs_of_nonneg measureReal_nonneg]; linarith [(abs_le.mp hsub).1]
    exact (hm0.trans (abs_measureReal_sub_le_tvDist (measurableSet_singleton 0))).trans
      (le_ciSup (f := fun k ↦ tvDist ((perApproxKernel n ^ k) 0) ((perLimitKernel ^ k) 0))
        ⟨2, Set.forall_mem_range.mpr fun _ ↦ tvDist_le_two_of_isProbabilityMeasure _ _⟩ _)
  exact ⟨perApproxKernel, inferInstance, perLimitKernel, inferInstance, perApproxStationary,
    inferInstance, perLimitStationary, inferInstance, invariant_perApproxKernel,
    invariant_perLimitKernel, fun n _ _ ↦ eq_perApproxStationary_of_invariant n,
    fun _ _ ↦ eq_perLimitStationary_of_invariant,
    fun n ↦ ⟨isIrreducible_perApproxKernel n, isAperiodic_perApproxKernel n⟩,
    ⟨isIrreducible_perLimitKernel, fun x ↦ ⟨period_perLimitKernel x, fun h ↦ by
      have := period_perLimitKernel x; rw [Kernel.isAperiodic_iff.mp h x] at this; omega⟩⟩,
    fun x ↦ ⟨h1_tv x, tendstoWeakly_of_tendstoInTV (h1_tv x)⟩,
    ⟨h3_tv, tendstoWeakly_of_tendstoInTV h3_tv⟩, h2_not_weak,
    fun htv ↦ h2_not_weak (tendstoWeakly_of_tendstoInTV htv), hnot_unif⟩

end PeriodicityRemark

end Papers.arxiv_2505_03168

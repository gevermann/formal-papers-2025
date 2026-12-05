module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import Papers.arxiv_2508_05469.EmpiricalType
public import Papers.arxiv_2508_05469.MaxMutualInfo
public import Papers.arxiv_2508_05469.TailPartition
public import Papers.arxiv_2508_05469.TailCoupling
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Worst-Case Lower Bounds for Distribution-Free $f$-Mutual Information Estimators

This module formalizes the unconditional distribution-free worst-case lower bound, its
total-variation, Kullback–Leibler, and exponential sample-complexity
corollaries (Section 3.3, and Appendix F.2), the pair-coupling
counterexample, and a joint non-vacuity witness from
`Lets_Measure.tex` (`arXiv:2508.05469v4`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

The maximum-$f$-mutual-information lemma, tail-partition identities, and
product-coupling case bounds are factored into `Papers.arxiv_2508_05469.MaxMutualInfo`,
`Papers.arxiv_2508_05469.TailPartition`, and `Papers.arxiv_2508_05469.TailCoupling`.

## Main declarations

* `Papers.arxiv_2508_05469.wclb`: unconditional worst-case finite-sample upper bound on
  distribution-free $(1 - \delta)$ confidence lower bounds on $f$-mutual information for countable
  spaces.
* `Papers.arxiv_2508_05469.wclb_tvd`, `Papers.arxiv_2508_05469.wclb_kl`: polynomial
  ($1 - 1 / (2 k N^2)$) and logarithmic ($\log (2 k N^2)$) scaling corollaries for
  total-variation and Shannon KL mutual information.
* `Papers.arxiv_2508_05469.wclb_kl_sample_complexity`: exponential sample-complexity lower bound
  `Real.exp (s / 2) / Real.sqrt (2 * k) ≤ N` for certifying `s ≤ Real.log (2 * k * N ^ 2)` nats.
* `Papers.arxiv_2508_05469.wclb_kl_certifiable_sample_complexity`: end-to-end sample-complexity
  lower bound `Real.exp (s / 2) / Real.sqrt (2 * k) ≤ N` directly from a distribution-free
  $(1 - \delta)$ confidence lower bound `B` certifying `s` nats with probability strictly above
  `δ + 1 / k`.
* `Papers.arxiv_2508_05469.erratum_wclb_pair_coupling_gap`: counterexample on `Fin 3 × Fin 3`
  showing that pair-level purity on `Hᶜ` does not preserve `empiricalJointType`.
* `Papers.arxiv_2508_05469.wclb_nonvacuity_witness`: joint satisfiability witness for all
  hypotheses of `wclb` on `Fin 10 × Fin 10`.

## Source correspondence

Formalizes Section 3.3 (`\label{sec:limits}`, `Lets_Measure.tex:232-261`, Theorem 3.3
`\label{thm:wclb}`, and TVD/KL/sample-complexity consequences) and Appendix F.2
(`Lets_Measure.tex:1307-1351`) in `Lets_Measure.tex`
(`arXiv:2508.05469v4`).

## Formalization notes

* The proof of `\label{thm:wclb}` (`Lets_Measure.tex:1327`) aligns heavy *pairs* rather than heavy
  first-coordinate atoms, which does not preserve `empiricalJointType` on pair-pure samples
  (witnessed by `erratum_wclb_pair_coupling_gap`); the repaired proof groups by first-coordinate
  marginal mass via `wclb_case_zero`, `wclb_case_small_tail`, and `wclb_case_large_tail`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2508_05469

/-! ### Unconditional worst-case lower bound and scaling corollaries -/

section WCLB

/-- **Worst-case lower bound on distribution-free $f$-mutual information estimators**:
for any convex generator `f` on `[0, ∞)` with `f 1 = 0` and right limit `f 0` at `0`, and any
estimator `B` of `EmpiricalJointType α β` providing a `(1 - δ)` confidence lower bound on
`fMutualInfo f Q` from `N ≥ 2` i.i.d. samples, for every probability measure `P` on `α × β` and
every integer `k ≥ 1`, with probability at least `1 - δ - 1 / k` under `P^N`,
`B (empiricalJointType S) δ ≤ (1 / (2 * k * N ^ 2)) * f (2 * k * N ^ 2) +
  (1 - 1 / (2 * k * N ^ 2)) * f 0`. -/
theorem wclb {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P] :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤
        (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
          (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0} := by
  let μ : ℝ := P.fst.real {x : α | 0 < P.fst.real {x} ∧
    P.fst.real {x} < (1 : ℝ) / (2 * k * N ^ 2 : ℕ)}
  by_cases h0 : μ = 0
  · exact wclb_case_zero hf hf1 hcont0 B hk hN hB P h0
  · by_cases hle : μ ≤ 1 / ((k : ℝ) * N)
    · exact wclb_case_small_tail hf hf1 hcont0 B hk hN hB P hle
    · exact wclb_case_large_tail hf hf1 hcont0 B hk hN hB P (lt_of_not_ge hle)

/-- **Total-variation worst-case lower bound**: specializing `wclb` to `f(t) = |t - 1| / 2`, any
distribution-free `(1 - δ)` confidence lower bound `B` on `probTvDist Q (Q.fst.prod Q.snd)` is
bounded above by `1 - 1 / (2 * k * N ^ 2)` with `P^N`-probability at least `1 - δ - 1 / k`. -/
theorem wclb_tvd {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | B (empiricalJointType S) δ ≤ probTvDist Q (Q.fst.prod Q.snd)})
    (P : Measure (α × β)) [IsProbabilityMeasure P] :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤ 1 - 1 / (2 * k * N ^ 2 : ℝ)} := by
  let f : ℝ → ℝ := fun t ↦ |t - 1| / 2
  have hf : ConvexOn ℝ (Set.Ici 0) f := convexOn_tvGen
  have hf1 : f 1 = 0 := by simp [f]
  have hcont : Continuous f := by fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hB' : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q} := by
    intro Q _
    have hsub : {S : Fin N → α × β |
        B (empiricalJointType S) δ ≤ probTvDist Q (Q.fst.prod Q.snd)} ⊆
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q} := by
      intro S hS
      rw [fMutualInfo_abs_sub_one_div_two (absolutelyContinuous_fst_prod_snd Q)]
      exact ENNReal.ofReal_le_ofReal hS
    exact (hB Q).trans (measureReal_mono hsub (measure_ne_top _ _))
  have hw := wclb hf hf1 hcont0 B hk hN hB' P
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hM_ge : (1 : ℝ) ≤ (2 * k * N ^ 2 : ℝ) := by nlinarith
  have hceil : (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
      (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0 = 1 - 1 / (2 * k * N ^ 2 : ℝ) := by
    dsimp [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hM_ge), zero_sub, abs_neg, abs_one]
    have hM0 : (2 * k * N ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hM0]
    ring
  simpa only [hceil] using hw

/-- **Kullback–Leibler worst-case lower bound**: specializing `wclb` to `f(t) = t * Real.log t`,
any distribution-free `(1 - δ)` confidence lower bound `B` on `mutualInfo Q` is bounded above by
`Real.log (2 * k * N ^ 2)` with `P^N`-probability at least `1 - δ - 1 / k`. -/
theorem wclb_kl {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ mutualInfo Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P] :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤ Real.log (2 * k * N ^ 2 : ℝ)} := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t
  have hf1 : f 1 = 0 := by simp [f]
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hB' : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q} := by
    intro Q _
    simpa only [f, fMutualInfo_mul_log] using hB Q
  have hw := wclb Real.convexOn_mul_log hf1 hcont0 B hk hN hB' P
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hN)
  have hM0 : (2 * k * N ^ 2 : ℝ) ≠ 0 := by positivity
  have hceil : (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
      (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0 = Real.log (2 * k * N ^ 2 : ℝ) := by
    dsimp [f]
    rw [zero_mul, mul_zero, add_zero, ← mul_assoc, one_div_mul_cancel hM0, one_mul]
  dsimp only [f] at hceil
  simpa only [hceil] using hw

/-- **Exponential sample-complexity consequence of the KL worst-case lower bound**: certifying
`s ≤ Real.log (2 * k * N ^ 2)` nats of mutual information requires at least
`Real.exp (s / 2) / Real.sqrt (2 * k) ≤ N` samples (`k ≥ 1`, `N ≥ 2`). -/
theorem wclb_kl_sample_complexity {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) {s : ℝ}
    (hs : s ≤ Real.log (2 * (k : ℝ) * (N : ℝ) ^ 2)) :
    Real.exp (s / 2) / Real.sqrt (2 * (k : ℝ)) ≤ (N : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hN)
  have h2k_pos : 0 < 2 * (k : ℝ) := by positivity
  have hexp : Real.exp s ≤ (Real.sqrt (2 * (k : ℝ)) * (N : ℝ)) ^ 2 := by
    refine (Real.exp_le_exp.mpr hs).trans_eq ?_
    rw [Real.exp_log (by positivity), mul_pow, Real.sq_sqrt h2k_pos.le]
  have hmul : Real.exp (s / 2) ≤ Real.sqrt (2 * (k : ℝ)) * (N : ℝ) := by
    rw [Real.exp_half]
    exact (Real.sqrt_le_sqrt hexp).trans_eq (Real.sqrt_sq (by positivity))
  exact (div_le_iff₀' (Real.sqrt_pos.mpr h2k_pos)).mpr hmul

/-- **Certifiable KL mutual-information sample-complexity lower bound**: if a distribution-free
`(1 - δ)` confidence lower bound `B` on `mutualInfo Q` certifies at least `s` nats with
`P^N`-probability strictly greater than `δ + 1 / k` under some law `P` (`k ≥ 1`, `N ≥ 2`), then
the sample size satisfies `Real.exp (s / 2) / Real.sqrt (2 * k) ≤ N`. -/
theorem wclb_kl_certifiable_sample_complexity {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ mutualInfo Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P] {s : ℝ}
    (hs : δ + 1 / (k : ℝ) < (Measure.pi fun _ : Fin N ↦ P).real
      {S | s ≤ B (empiricalJointType S) δ}) :
    Real.exp (s / 2) / Real.sqrt (2 * (k : ℝ)) ≤ (N : ℝ) := by
  have hw := wclb_kl B hk hN hB P
  let μ : Measure (Fin N → α × β) := Measure.pi fun _ : Fin N ↦ P
  let A : Set (Fin N → α × β) := {S | s ≤ B (empiricalJointType S) δ}
  let C : Set (Fin N → α × β) :=
    {S | B (empiricalJointType S) δ ≤ Real.log (2 * (k : ℝ) * (N : ℝ) ^ 2)}
  have hnonempty : (A ∩ C).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint A C := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hempty)
    have hC_meas : MeasurableSet C := C.to_countable.measurableSet
    have hunion : μ.real (A ∪ C) = μ.real A + μ.real C :=
      measureReal_union hdisj hC_meas
    have hle1 : μ.real (A ∪ C) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  rcases hnonempty with ⟨S, hSA, hSC⟩
  exact wclb_kl_sample_complexity hk hN (hSA.trans hSC)

end WCLB

/-! ### Pair-coupling counterexample and joint non-vacuity witness -/

section CounterexampleAndWitness

/-- **Pair-coupling gap counterexample**: on `Fin 3 × Fin 3` (`N = 2`, `k = 1`) with head pair set
`H = {(0, 0), (0, 1), (1, 0), (1, 1)}`, the samples `S = ![(0, 0), (0, 2)]` and
`S_tilde = ![(0, 0), (2, 2)]` agree on `H` and have no repeated pairs outside `H`, yet have
distinct `typeMaxRowSum` values (`2 ≠ 1`) and hence distinct empirical joint types. -/
theorem erratum_wclb_pair_coupling_gap :
    let H : Set (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
    let S : Fin 2 → Fin 3 × Fin 3 := ![(0, 0), (0, 2)]
    let S_tilde : Fin 2 → Fin 3 × Fin 3 := ![(0, 0), (2, 2)]
    (∀ r : Fin 2, S r ∈ H ↔ S_tilde r ∈ H) ∧
      (∀ r : Fin 2, S r ∈ H → S_tilde r = S r) ∧
      (∀ r₁ r₂ : Fin 2, S r₁ ∉ H → S r₂ ∉ H → S r₁ = S r₂ → r₁ = r₂) ∧
      (∀ r₁ r₂ : Fin 2, S_tilde r₁ ∉ H → S_tilde r₂ ∉ H → S_tilde r₁ = S_tilde r₂ → r₁ = r₂) ∧
      typeMaxRowSum (empiricalJointType S) = 2 ∧
      typeMaxRowSum (empiricalJointType S_tilde) = 1 ∧
      empiricalJointType S ≠ empiricalJointType S_tilde := by
  let H : Set (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  let S : Fin 2 → Fin 3 × Fin 3 := ![(0, 0), (0, 2)]
  let S_tilde : Fin 2 → Fin 3 × Fin 3 := ![(0, 0), (2, 2)]
  have hmem : ∀ r : Fin 2, S r ∈ H ↔ S_tilde r ∈ H := by
    intro r
    fin_cases r <;> decide
  have hagree : ∀ r : Fin 2, S r ∈ H → S_tilde r = S r := by
    intro r hr
    fin_cases r <;> simp_all [S, S_tilde, H]
  have hinj1 : ∀ r₁ r₂ : Fin 2, S r₁ ∉ H → S r₂ ∉ H → S r₁ = S r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [S, H]
  have hinj2 : ∀ r₁ r₂ : Fin 2,
      S_tilde r₁ ∉ H → S_tilde r₂ ∉ H → S_tilde r₁ = S_tilde r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [S_tilde, H]
  have hmax1 : typeMaxRowSum (empiricalJointType S) = 2 := by
    rw [typeMaxRowSum_empiricalJointType]
    decide
  have hmax2 : typeMaxRowSum (empiricalJointType S_tilde) = 1 := by
    rw [typeMaxRowSum_empiricalJointType]
    decide
  have hne : empiricalJointType S ≠ empiricalJointType S_tilde := by
    intro heq
    have hval := congrArg typeMaxRowSum heq
    omega
  exact ⟨hmem, hagree, hinj1, hinj2, hmax1, hmax2, hne⟩

/-- **Joint non-vacuity witness for the worst-case lower bound**: on `Fin 10 × Fin 10` with the
uniform diagonal measure `P`, total-variation generator `f(t) = |t - 1| / 2`, `k = 2`, `N = 2`,
`δ = 1 / 10`, and constant lower bound `B := fun _ _ ↦ 0`, all hypotheses of `wclb` hold jointly
with nontrivial probability threshold `1 - δ - 1 / k = 2 / 5 > 0` and strictly positive mutual
information `(fMutualInfo f P).toReal = 9 / 10 > 0`. -/
theorem wclb_nonvacuity_witness :
    let f : ℝ → ℝ := fun t ↦ |t - 1| / 2
    let P : Measure (Fin 10 × Fin 10) :=
      (uniformOn (Set.univ : Set (Fin 10))).map fun i ↦ (i, i)
    let B : EmpiricalJointType (Fin 10) (Fin 10) → ℝ → ℝ := fun _ _ ↦ 0
    let δ : ℝ := 1 / 10
    let k : ℕ := 2
    let N : ℕ := 2
    ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      1 ≤ k ∧ 2 ≤ N ∧ IsProbabilityMeasure P ∧
      (∀ (Q : Measure (Fin 10 × Fin 10)) [IsProbabilityMeasure Q],
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
          {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q}) ∧
      1 - δ - 1 / (k : ℝ) = 2 / 5 ∧
      0 < 1 - δ - 1 / (k : ℝ) ∧
      (fMutualInfo f P).toReal = 9 / 10 ∧
      0 < (fMutualInfo f P).toReal := by
  let f : ℝ → ℝ := fun t ↦ |t - 1| / 2
  let P : Measure (Fin 10 × Fin 10) :=
    (uniformOn (Set.univ : Set (Fin 10))).map fun i ↦ (i, i)
  let B : EmpiricalJointType (Fin 10) (Fin 10) → ℝ → ℝ := fun _ _ ↦ 0
  let δ : ℝ := 1 / 10
  let k : ℕ := 2
  let N : ℕ := 2
  have hf : ConvexOn ℝ (Set.Ici 0) f := convexOn_tvGen
  have hf1 : f 1 = 0 := by simp [f]
  have hcont : Continuous f := by fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hB : ∀ (Q : Measure (Fin 10 × Fin 10)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q} := by
    intro Q _
    have huniv : {S : Fin N → Fin 10 × Fin 10 |
        ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q} = Set.univ := by
      ext S
      simp [B]
    rw [huniv, probReal_univ]
    norm_num [δ]
  have hthresh : 1 - δ - 1 / (k : ℝ) = 2 / 5 := by norm_num [δ, k]
  have hthresh_pos : 0 < 1 - δ - 1 / (k : ℝ) := by norm_num [δ, k]
  have hfmi_eq : fMutualInfo f P = ENNReal.ofReal (9 / 10) := by
    have heq := uniformMI_uniformOn_diag (M := 10) (by decide) hf hf1 hcont0
    refine heq.trans (congrArg ENNReal.ofReal ?_)
    norm_num [f]
  have htoReal : (fMutualInfo f P).toReal = 9 / 10 := by
    rw [hfmi_eq, ENNReal.toReal_ofReal (by norm_num)]
  have htoReal_pos : 0 < (fMutualInfo f P).toReal := by
    rw [htoReal]
    norm_num
  exact ⟨hf, hf1, hcont0, by decide, by decide, hP_prob, hB, hthresh, hthresh_pos, htoReal,
    htoReal_pos⟩

end CounterexampleAndWitness

end Papers.arxiv_2508_05469

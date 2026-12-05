module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Integer Renewal Processes and Equilibrium Length Distributions

Formalizes the integer renewal process analysis from Appendix `\ref{appb}` of
`paper.tex` (`arXiv:2510.17329v1`). Establishes almost-sure
strict monotonicity of the renewal epoch process `X_m`, unique interval characterization of the
renewal count `N_x`, measurability of `N_x`, `B_x`, and `E_x`, the double generating functions
for `N_x` (`\ref{lnres}`), `B_x` (`\ref{lbres}`), and `E_x` (`\ref{leres}`), the mean renewal
count generating function (`\ref{naveres}`), and the equilibrium limits as `z → 1⁻`
(`\ref{lbeq}` and `\ref{leeq}`).

## Main declarations

* `Papers.«arxiv-2510.17329».pmfGenFun`: generating series `∑_{k ≥ 0} p(k) z^k` of a discrete
  probability mass function `p : PMF ℕ`.
* `Papers.«arxiv-2510.17329».renewalCountGenFun`, `Papers.«arxiv-2510.17329».backwardLengthGenFun`,
  `Papers.«arxiv-2510.17329».forwardLengthGenFun`: double generating functions of the renewal
  count, backward length, and forward length.
* `Papers.«arxiv-2510.17329».ae_zero_and_strictMono_renewalLaw`: almost-sure initialization at `0`
  and strict monotonicity of renewal epochs when `p 0 = 0`.
* `Papers.«arxiv-2510.17329».renewalCountGenFun_eq`,
  `Papers.«arxiv-2510.17329».tsum_mean_renewalCount_mul_pow`: closed-form double generating
  function and mean generating series of the renewal count.
* `Papers.«arxiv-2510.17329».backwardLengthGenFun_eq`,
  `Papers.«arxiv-2510.17329».tendsto_one_sub_mul_backwardLengthGenFun`: double generating function
  and equilibrium limit of the backward renewal length.
* `Papers.«arxiv-2510.17329».forwardLengthGenFun_eq`,
  `Papers.«arxiv-2510.17329».tendsto_one_sub_mul_forwardLengthGenFun`: double generating function
  and equilibrium limit of the forward renewal length.
* `Papers.«arxiv-2510.17329».eqBackwardGenFun`, `Papers.«arxiv-2510.17329».eqForwardGenFun`,
  `Papers.«arxiv-2510.17329».eqForwardGenFun_eq_mul_eqBackwardGenFun`: equilibrium generating
  functions and the shift identity `E = B + 1` (`\ref{ebrel}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Appendix `\ref{appb}`
  (`\ref{nxdef}`--`\ref{ebrel}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Generating Functions -/

/-- Complex probability generating function `∑_{k ≥ 0} p(k) z^k` of a mass function `p : PMF ℕ`. -/
noncomputable def pmfGenFun (p : PMF ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((p k).toReal : ℂ) * z ^ k

/-- Unfolding lemma for `pmfGenFun`. -/
theorem pmfGenFun_def (p : PMF ℕ) (z : ℂ) :
    pmfGenFun p z = ∑' k : ℕ, ((p k).toReal : ℂ) * z ^ k := by rfl

/-- Double generating series `∑_{x ≥ 0} z^x 𝔼[y^{N_x}]` of the renewal event count `N_x`. -/
noncomputable def renewalCountGenFun (p : PMF ℕ) (y z : ℂ) : ℂ :=
  ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ renewalCount X x ∂renewalLaw p

/-- Unfolding lemma for `renewalCountGenFun`. -/
theorem renewalCountGenFun_def (p : PMF ℕ) (y z : ℂ) :
    renewalCountGenFun p y z =
      ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ renewalCount X x ∂renewalLaw p := by rfl

/-- Double generating series `∑_{x ≥ 0} z^x 𝔼[y^{B_x}]` of the backward renewal length `B_x`. -/
noncomputable def backwardLengthGenFun (p : PMF ℕ) (y z : ℂ) : ℂ :=
  ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ backwardLength X x ∂renewalLaw p

/-- Unfolding lemma for `backwardLengthGenFun`. -/
theorem backwardLengthGenFun_def (p : PMF ℕ) (y z : ℂ) :
    backwardLengthGenFun p y z =
      ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ backwardLength X x ∂renewalLaw p := by rfl

/-- Double generating series `∑_{x ≥ 0} z^x 𝔼[y^{E_x}]` of the forward renewal length `E_x`. -/
noncomputable def forwardLengthGenFun (p : PMF ℕ) (y z : ℂ) : ℂ :=
  ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ forwardLength X x ∂renewalLaw p

/-- Unfolding lemma for `forwardLengthGenFun`. -/
theorem forwardLengthGenFun_def (p : PMF ℕ) (y z : ℂ) :
    forwardLengthGenFun p y z =
      ∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, y ^ forwardLength X x ∂renewalLaw p := by rfl

/-- Equilibrium backward renewal length generating function `(1 - f̂(y)) / ((1 - y) μ)`. -/
noncomputable def eqBackwardGenFun (p : PMF ℕ) (y : ℂ) : ℂ :=
  (1 - pmfGenFun p y) / ((1 - y) * ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ))

/-- Unfolding lemma for `eqBackwardGenFun`. -/
theorem eqBackwardGenFun_def (p : PMF ℕ) (y : ℂ) :
    eqBackwardGenFun p y =
      (1 - pmfGenFun p y) / ((1 - y) * ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ)) := by rfl

/-- Equilibrium forward renewal length generating function `y (1 - f̂(y)) / ((1 - y) μ)`. -/
noncomputable def eqForwardGenFun (p : PMF ℕ) (y : ℂ) : ℂ :=
  y * (1 - pmfGenFun p y) / ((1 - y) * ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ))

/-- Unfolding lemma for `eqForwardGenFun`. -/
theorem eqForwardGenFun_def (p : PMF ℕ) (y : ℂ) :
    eqForwardGenFun p y =
      y * (1 - pmfGenFun p y) / ((1 - y) * ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ)) := by rfl

/-! ### Deterministic Renewal Interval Properties and Measurability -/

/-- For a strictly increasing sequence `X : ℕ → ℕ` with `X 0 = 0` and any position `x : ℕ`, there
exists a unique index `n : ℕ` satisfying `X n ≤ x < X (n + 1)`. -/
theorem existsUnique_renewal_interval {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X)
    (x : ℕ) : ∃! n : ℕ, X n ≤ x ∧ x < X (n + 1) := by
  let S : Set ℕ := {n : ℕ | x < X (n + 1)}
  have hS : S.Nonempty := ⟨x, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le (x + 1))⟩
  refine ⟨sInf S, ⟨?_, Nat.sInf_mem hS⟩, ?_⟩
  · cases hn : sInf S with
    | zero => simp [h0]
    | succ m =>
      have hm : m ∉ S := Nat.notMem_of_lt_sInf (hn ▸ Nat.lt_succ_self m)
      exact Nat.not_lt.mp hm
  · intro m hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : X (m + 1) ≤ X (sInf S) := hmono.monotone (Nat.succ_le_of_lt hlt)
      have h2 : X (sInf S) ≤ x := by
        cases hn : sInf S with
        | zero => simp [h0]
        | succ k =>
          have hk : k ∉ S := Nat.notMem_of_lt_sInf (hn ▸ Nat.lt_succ_self k)
          exact Nat.not_lt.mp hk
      omega
    · have h1 : X (sInf S + 1) ≤ X m := hmono.monotone (Nat.succ_le_of_lt hgt)
      have h2 : x < X (sInf S + 1) := Nat.sInf_mem hS
      omega

/-- Bracketing inequalities `X (N_x) ≤ x < X (N_x + 1)` for a strictly increasing epoch sequence
starting at `0`. -/
theorem renewalCount_spec {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X) (x : ℕ) :
    X (renewalCount X x) ≤ x ∧ x < X (renewalCount X x + 1) := by
  rw [renewalCount_def]
  have hS : {n : ℕ | x < X (n + 1)}.Nonempty :=
    ⟨x, Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le (x + 1))⟩
  refine ⟨?_, Nat.sInf_mem hS⟩
  cases hn : sInf {n : ℕ | x < X (n + 1)} with
  | zero => simp [h0]
  | succ m =>
    have hm : m ∉ {n : ℕ | x < X (n + 1)} := Nat.notMem_of_lt_sInf (hn ▸ Nat.lt_succ_self m)
    exact Nat.not_lt.mp hm

/-- Equivalence `N_x = n ↔ X n ≤ x ∧ x < X (n + 1)` for a strictly increasing epoch sequence
starting at `0`. -/
theorem renewalCount_eq_iff {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X) (x n : ℕ) :
    renewalCount X x = n ↔ X n ≤ x ∧ x < X (n + 1) := by
  constructor
  · rintro rfl
    exact renewalCount_spec h0 hmono x
  · intro hn
    exact (existsUnique_renewal_interval h0 hmono x).unique (renewalCount_spec h0 hmono x) hn

/-- Upper bound `N_x ≤ x` on the renewal count up to position `x`. -/
theorem renewalCount_le {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X) (x : ℕ) :
    renewalCount X x ≤ x :=
  le_trans (hmono.id_le _) (renewalCount_spec h0 hmono x).1

/-- Strict positivity `0 < E_x` of the forward renewal length at any position `x`. -/
theorem forwardLength_pos {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X) (x : ℕ) :
    0 < forwardLength X x := by
  rw [forwardLength_def]
  exact Nat.sub_pos_of_lt (renewalCount_spec h0 hmono x).2

/-- Upper bound `B_x ≤ x` on the backward renewal length at position `x`. -/
theorem backwardLength_le (X : ℕ → ℕ) (x : ℕ) : backwardLength X x ≤ x := by
  rw [backwardLength_def]
  exact Nat.sub_le x _

/-- Decomposition `B_x + E_x = X (N_x + 1) - X (N_x)` of the straddling renewal interval. -/
theorem backwardLength_add_forwardLength {X : ℕ → ℕ} (h0 : X 0 = 0) (hmono : StrictMono X)
    (x : ℕ) :
    backwardLength X x + forwardLength X x = X (renewalCount X x + 1) - X (renewalCount X x) := by
  rw [backwardLength_def, forwardLength_def]
  have hspec := renewalCount_spec h0 hmono x
  omega

/-- Measurability of the renewal count `X ↦ renewalCount X x` on `ℕ → ℕ`. -/
theorem measurable_renewalCount (x : ℕ) : Measurable (fun X : ℕ → ℕ ↦ renewalCount X x) := by
  refine measurable_to_countable fun X₀ ↦ ?_
  set m := renewalCount X₀ x
  have heq : (fun X : ℕ → ℕ ↦ renewalCount X x) ⁻¹' {m} =
      match m with
      | 0 => {X : ℕ → ℕ | x < X 1} ∪ ⋂ n : ℕ, {X : ℕ → ℕ | X (n + 1) ≤ x}
      | k + 1 => {X : ℕ → ℕ | x < X (k + 2)} ∩
          ⋂ j ∈ Finset.range (k + 1), {X : ℕ → ℕ | X (j + 1) ≤ x} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [renewalCount_def]
    cases m with
    | zero =>
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter]
      by_cases hne : {n : ℕ | x < X (n + 1)}.Nonempty
      · constructor
        · intro h0
          left
          have hmem : 0 ∈ {n : ℕ | x < X (n + 1)} := h0 ▸ Nat.sInf_mem hne
          exact hmem
        · rintro (h1 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h1)
          · rcases hne with ⟨n, hn⟩
            exact absurd hn (Nat.not_lt.mpr (hall n))
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Nat.sInf_empty, true_iff]
        right
        intro n
        have : n ∉ (∅ : Set ℕ) := Set.notMem_empty n
        rw [← hne, Set.mem_ofPred_eq, Nat.not_lt] at this
        exact this
    | succ k =>
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hne : {n : ℕ | x < X (n + 1)}.Nonempty := by
            by_contra hnot
            rw [Set.not_nonempty_iff_eq_empty] at hnot
            simp [hnot] at h
          have hmem : k + 1 ∈ {n : ℕ | x < X (n + 1)} := h ▸ Nat.sInf_mem hne
          exact hmem
        · have hnot : j ∉ {n : ℕ | x < X (n + 1)} := Nat.notMem_of_lt_sInf (h ▸ hj)
          exact Nat.not_lt.mp hnot
      · rintro ⟨hk1, hlt⟩
        have hle : sInf {n : ℕ | x < X (n + 1)} ≤ k + 1 := Nat.sInf_le hk1
        have hge : k + 1 ≤ sInf {n : ℕ | x < X (n + 1)} := by
          refine le_csInf ⟨k + 1, hk1⟩ fun n hn ↦ ?_
          by_contra hlt'
          exact absurd hn (Nat.not_lt.mpr (hlt n (Nat.lt_of_not_ge hlt')))
        exact le_antisymm hle hge
  rw [heq]
  cases m with
  | zero =>
    exact MeasurableSet.union (measurableSet_lt measurable_const (measurable_pi_apply 1))
      (MeasurableSet.iInter fun n ↦ measurableSet_le (measurable_pi_apply (n + 1)) measurable_const)
  | succ k =>
    exact MeasurableSet.inter (measurableSet_lt measurable_const (measurable_pi_apply (k + 2)))
      (Finset.measurableSet_biInter (Finset.range (k + 1)) fun j _ ↦
        measurableSet_le (measurable_pi_apply (j + 1)) measurable_const)

private theorem measurable_eval_apply {f : (ℕ → ℕ) → ℕ} (hf : Measurable f) :
    Measurable (fun X : ℕ → ℕ ↦ X (f X)) := by
  refine measurable_to_countable fun X₀ ↦ ?_
  have heq : (fun X : ℕ → ℕ ↦ X (f X)) ⁻¹' {X₀ (f X₀)} =
      ⋃ n : ℕ, ({X : ℕ → ℕ | f X = n} ∩ {X : ℕ → ℕ | X n = X₀ (f X₀)}) := by
    ext X
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    MeasurableSet.inter (hf (measurableSet_singleton n))
      (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)

/-- Measurability of the backward renewal length `X ↦ backwardLength X x` on `ℕ → ℕ`. -/
theorem measurable_backwardLength (x : ℕ) : Measurable (fun X : ℕ → ℕ ↦ backwardLength X x) := by
  have : (fun X : ℕ → ℕ ↦ backwardLength X x) = fun X ↦ x - X (renewalCount X x) := by
    ext X
    rw [backwardLength_def]
  rw [this]
  exact measurable_const.sub (measurable_eval_apply (measurable_renewalCount x))

/-- Measurability of the forward renewal length `X ↦ forwardLength X x` on `ℕ → ℕ`. -/
theorem measurable_forwardLength (x : ℕ) : Measurable (fun X : ℕ → ℕ ↦ forwardLength X x) := by
  have : (fun X : ℕ → ℕ ↦ forwardLength X x) = fun X ↦ X (renewalCount X x + 1) - x := by
    ext X
    rw [forwardLength_def]
  rw [this]
  exact (measurable_eval_apply ((measurable_renewalCount x).add measurable_const)).sub
    measurable_const

/-! ### Almost-Sure Monotonicity of Renewal Epochs -/

/-- Under `renewalLaw p` with `p 0 = 0`, almost every trajectory starts at `X 0 = 0` and is
strictly increasing. -/
theorem ae_zero_and_strictMono_renewalLaw {p : PMF ℕ} (hp0 : p 0 = 0) :
    ∀ᵐ X ∂renewalLaw p, X 0 = 0 ∧ StrictMono X := by
  refine Eventually.and ?_ ?_
  · rw [renewalLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero _ 0
  · have hstep : ∀ n : ℕ, ∀ᵐ X ∂renewalLaw p, X n < X (n + 1) := by
      intro n
      rw [ae_iff]
      have hset : {X : ℕ → ℕ | ¬ X n < X (n + 1)} =
          (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) ⁻¹' {ab : ℕ × ℕ | ab.2 ≤ ab.1} := by
        ext X
        simp
      rw [hset]
      have hmeas : MeasurableSet {ab : ℕ × ℕ | ab.2 ≤ ab.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hfun : Measurable (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
      rw [← Measure.map_apply hfun hmeas, renewalLaw_def,
        TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply hmeas]
      have hzero : ∀ a : ℕ,
          p.toMeasure.additiveWalk a (Prod.mk a ⁻¹' {ab : ℕ × ℕ | ab.2 ≤ ab.1}) = 0 := by
        intro a
        rw [Measure.additiveWalk_apply' _ _ (measurable_prodMk_left hmeas)]
        have hpre :
            (fun b : ℕ ↦ a + b) ⁻¹' (Prod.mk a ⁻¹' {ab : ℕ × ℕ | ab.2 ≤ ab.1}) = {0} := by
          ext b
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          omega
        rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), hp0]
      simp_rw [hzero]
      simp
    filter_upwards [ae_all_iff.mpr hstep] with X hX
    exact strictMono_nat_of_lt_succ hX

/-! ### Step Probability Generating Function Bounds and Continuity -/

private theorem pmf_summable_toReal (p : PMF ℕ) : Summable (fun k : ℕ ↦ (p k).toReal) :=
  ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)

private theorem pmf_tsum_toReal (p : PMF ℕ) : (∑' k : ℕ, (p k).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ p.apply_ne_top k), p.tsum_coe, ENNReal.toReal_one]

/-- Absolute summability of `∑_{k ≥ 0} p(k) z^k` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem summable_pmfGenFun (p : PMF ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ((p k).toReal : ℂ) * z ^ k) := by
  refine Summable.of_norm_bounded (pmf_summable_toReal p) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)

/-- Normalization `f̂(1) = 1` of the step probability generating function. -/
theorem pmfGenFun_one (p : PMF ℕ) : pmfGenFun p 1 = 1 := by
  rw [pmfGenFun_def]
  simp only [one_pow, mul_one]
  norm_cast
  exact pmf_tsum_toReal p

/-- Upper bound `‖f̂(z)‖ ≤ 1` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem pmfGenFun_norm_le_one (p : PMF ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖pmfGenFun p z‖ ≤ 1 := by
  rw [pmfGenFun_def]
  calc
    ‖∑' k : ℕ, ((p k).toReal : ℂ) * z ^ k‖
      ≤ ∑' k : ℕ, ‖((p k).toReal : ℂ) * z ^ k‖ :=
        norm_tsum_le_tsum_norm (summable_pmfGenFun p hz).norm
    _ ≤ ∑' k : ℕ, (p k).toReal := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (summable_pmfGenFun p hz).norm (pmf_summable_toReal p)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)
    _ = 1 := pmf_tsum_toReal p

/-- Strict contraction `‖f̂(z)‖ < 1` on the open unit disk `‖z‖ < 1` when `p 0 = 0`. -/
theorem pmfGenFun_norm_lt_one {p : PMF ℕ} (hp0 : p 0 = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖pmfGenFun p z‖ < 1 := by
  have hz1 : ‖z‖ ≤ 1 := le_of_lt hz
  rw [pmfGenFun_def, (summable_pmfGenFun p hz1).tsum_eq_zero_add]
  simp only [hp0, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul, zero_add]
  have hs1 : Summable (fun k : ℕ ↦ ((p (k + 1)).toReal : ℂ) * z ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_pmfGenFun p hz1)
  have hs2 : Summable (fun k : ℕ ↦ (p (k + 1)).toReal * ‖z‖) :=
    ((summable_nat_add_iff 1).mpr (pmf_summable_toReal p)).mul_right ‖z‖
  have hsum1 : ∑' k : ℕ, (p (k + 1)).toReal = 1 := by
    have h0 := pmf_tsum_toReal p
    rw [(pmf_summable_toReal p).tsum_eq_zero_add] at h0
    simpa [hp0] using h0
  calc
    ‖∑' k : ℕ, ((p (k + 1)).toReal : ℂ) * z ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖((p (k + 1)).toReal : ℂ) * z ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm hs1.norm
    _ ≤ ∑' k : ℕ, (p (k + 1)).toReal * ‖z‖ := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hs1.norm hs2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
        gcongr
        exact pow_le_of_le_one (norm_nonneg z) hz1 (Nat.succ_ne_zero k)
    _ = (∑' k : ℕ, (p (k + 1)).toReal) * ‖z‖ := tsum_mul_right
    _ = ‖z‖ := by rw [hsum1, one_mul]
    _ < 1 := hz

/-- Nonvanishing `1 - f̂(z) ≠ 0` on the open unit disk `‖z‖ < 1` when `p 0 = 0`. -/
theorem one_sub_pmfGenFun_ne_zero {p : PMF ℕ} (hp0 : p 0 = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - pmfGenFun p z ≠ 0 := by
  intro h
  have h1 : pmfGenFun p z = 1 := (sub_eq_zero.mp h).symm
  have hnorm := pmfGenFun_norm_lt_one hp0 hz
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private theorem continuousOn_pmfGenFun (p : PMF ℕ) :
    ContinuousOn (pmfGenFun p) {w : ℂ | ‖w‖ ≤ 1} := by
  have heq : pmfGenFun p = fun w : ℂ ↦ ∑' k : ℕ, ((p k).toReal : ℂ) * w ^ k := by
    ext w
    rw [pmfGenFun_def]
  rw [heq]
  refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
    (pmf_summable_toReal p) fun k w hw ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg w) hw)

/-! ### Prefix Increment Law and Double Generating Functions -/

private def incPrefix (n : ℕ) (k : Fin (n + 1) → ℕ) (i : Fin (n + 2)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < i.1), k j

private theorem incPrefix_zero (n : ℕ) (k : Fin (n + 1) → ℕ) : incPrefix n k 0 = 0 := by
  simp [incPrefix]

private theorem incPrefix_succ (n : ℕ) (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    incPrefix n k i.succ = incPrefix n k i.castSucc + k i := by
  have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < i.castSucc.1) := by
    simp
  rw [incPrefix, incPrefix, hset, Finset.sum_insert hnot, add_comm]

private theorem incPrefix_castSucc_last (n : ℕ) (k : Fin (n + 1) → ℕ) :
    incPrefix n k (Fin.castSucc (Fin.last n)) = ∑ j : Fin n, k j.castSucc := by
  have hset : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 < (Fin.castSucc (Fin.last n)).1) =
      Finset.univ.image Fin.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last,
      Finset.mem_image, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [incPrefix, hset, Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective n h)]

private theorem incPrefix_last (n : ℕ) (k : Fin (n + 1) → ℕ) :
    incPrefix n k (Fin.last (n + 1)) = (∑ j : Fin n, k j.castSucc) + k (Fin.last n) := by
  have hlast : Fin.last (n + 1) = (Fin.last n).succ := Fin.succ_last n
  rw [hlast, incPrefix_succ, incPrefix_castSucc_last]

private theorem renewalLaw_map_prefix_eq_pi_map (p : PMF ℕ) (n : ℕ) :
    (renewalLaw p).map (fun X (i : Fin (n + 2)) ↦ X i.1) =
      (Measure.pi (fun _ : Fin (n + 1) ↦ p.toMeasure)).map (incPrefix n) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hmeas : Measurable (incPrefix n) := measurable_of_countable _
  rw [renewalLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    Measure.map_apply hmeas (measurableSet_singleton w)]
  by_cases hw : w 0 = 0 ∧ ∀ i : Fin (n + 1), w i.castSucc ≤ w i.succ
  · rcases hw with ⟨hw0, hwm⟩
    have hpre : incPrefix n ⁻¹' {w} = {fun i : Fin (n + 1) ↦ w i.succ - w i.castSucc} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        ext i
        rw [incPrefix_succ]
        omega
      · rintro rfl
        ext i
        refine Fin.inductionOn i ?_ ?_
        · rw [incPrefix_zero, hw0]
        · intro j ih
          rw [incPrefix_succ, ih]
          have hle := hwm j
          omega
    rw [hpre, Measure.pi_singleton, Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton (w 0)),
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr hw0.symm)]
    simp only [Pi.one_apply, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.additiveWalk_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd (hwm i) h)]
  · push Not at hw
    have hpre : incPrefix n ⁻¹' {w} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      by_cases h0 : incPrefix n k 0 = 0
      · obtain ⟨i, hi⟩ := hw h0
        have hle : incPrefix n k i.castSucc ≤ incPrefix n k i.succ := by
          rw [incPrefix_succ]
          exact Nat.le_add_right _ _
        omega
      · exact h0 (incPrefix_zero n k)
    rw [hpre, measure_empty]
    by_cases h0 : w 0 = 0
    · obtain ⟨i, hi⟩ := hw h0
      have hzero : p.toMeasure.additiveWalk (w i.castSucc) {w i.succ} = 0 := by
        rw [Measure.additiveWalk_apply_singleton,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hi))]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
    · rw [Measure.dirac_apply' (0 : ℕ) (measurableSet_singleton (w 0)),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm h0)), zero_mul]

private theorem summable_pi_fin_prob (p : PMF ℕ) (n : ℕ) :
    Summable (fun k : Fin n → ℕ ↦ ∏ i : Fin n, (p (k i)).toReal) := by
  induction n with
  | zero => exact hasSum_fintype _ |>.summable
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [← e.summable_iff]
    have hterm : ((fun k : Fin (n + 1) → ℕ ↦ ∏ i : Fin (n + 1), (p (k i)).toReal) ∘ e) =
        fun mk : ℕ × (Fin n → ℕ) ↦ (p mk.1).toReal * ∏ j : Fin n, (p (mk.2 j)).toReal := by
      funext ⟨m, k'⟩
      simp only [Function.comp_apply, e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc,
        Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
    rw [hterm]
    exact (pmf_summable_toReal p).mul_of_nonneg ih
      (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private theorem tsum_pi_fin_prob (p : PMF ℕ) (n : ℕ) :
    (∑' k : Fin n → ℕ, ∏ i : Fin n, (p (k i)).toReal) = 1 := by
  have hint : Integrable (fun _ : Fin n → ℕ ↦ (1 : ℝ))
      (Measure.pi (fun _ : Fin n ↦ p.toMeasure)) := integrable_const 1
  have hone : (∫ _ : Fin n → ℕ, (1 : ℝ) ∂(Measure.pi (fun _ : Fin n ↦ p.toMeasure))) = 1 := by
    simp
  rw [← hone, integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem integral_pi_fin_eq_tsum (p : PMF ℕ) (n : ℕ) {g : (Fin n → ℕ) → ℂ}
    (hg : ∃ C, ∀ k, ‖g k‖ ≤ C) :
    ∫ k : Fin n → ℕ, g k ∂(Measure.pi (fun _ : Fin n ↦ p.toMeasure)) =
      ∑' k : Fin n → ℕ, (∏ i : Fin n, ((p (k i)).toReal : ℂ)) * g k := by
  rcases hg with ⟨C, hC⟩
  have hint : Integrable g (Measure.pi (fun _ : Fin n ↦ p.toMeasure)) :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod, Complex.real_smul]
  congr 1
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem integral_renewalLaw_pair_eq_tsum (p : PMF ℕ) (n : ℕ) {F : ℕ → ℕ → ℂ}
    (hF : ∃ C, ∀ a b, ‖F a b‖ ≤ C) :
    ∫ X : ℕ → ℕ, F (X n) (X (n + 1)) ∂renewalLaw p =
      ∑' k : Fin (n + 1) → ℕ, (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        F (∑ j : Fin n, k j.castSucc) ((∑ j : Fin n, k j.castSucc) + k (Fin.last n)) := by
  let proj : (ℕ → ℕ) → (Fin (n + 2) → ℕ) := fun X i ↦ X i.1
  let evalPair : (Fin (n + 2) → ℕ) → ℂ :=
    fun w ↦ F (w (Fin.castSucc (Fin.last n))) (w (Fin.last (n + 1)))
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have heq : (fun X : ℕ → ℕ ↦ F (X n) (X (n + 1))) = evalPair ∘ proj := by
    ext X
    simp [evalPair, proj]
  have h1 : ∫ X : ℕ → ℕ, F (X n) (X (n + 1)) ∂renewalLaw p =
      ∫ w : Fin (n + 2) → ℕ, evalPair w ∂((renewalLaw p).map proj) := by
    rw [heq, integral_map hproj_meas.aemeasurable
      (measurable_of_countable evalPair).aestronglyMeasurable]
    rfl
  rw [h1, renewalLaw_map_prefix_eq_pi_map p n,
    integral_map (measurable_of_countable (incPrefix n)).aemeasurable
      (measurable_of_countable evalPair).aestronglyMeasurable]
  have hcomp : ∀ k : Fin (n + 1) → ℕ, evalPair (incPrefix n k) =
      F (∑ j : Fin n, k j.castSucc) ((∑ j : Fin n, k j.castSucc) + k (Fin.last n)) := by
    intro k
    simp only [evalPair, incPrefix_castSucc_last, incPrefix_last]
  simp_rw [hcomp]
  rcases hF with ⟨C, hC⟩
  exact integral_pi_fin_eq_tsum p (n + 1) ⟨C, fun k ↦ hC _ _⟩

private theorem tsum_fin_prod_pow (p : PMF ℕ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' k : Fin n → ℕ, (∏ j : Fin n, ((p (k j)).toReal : ℂ)) * z ^ (∑ j : Fin n, k j) =
      (pmfGenFun p z) ^ n := by
  induction n with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [← e.tsum_eq]
    have hterm : ∀ mk : ℕ × (Fin n → ℕ),
        (∏ i : Fin (n + 1), ((p (e mk i)).toReal : ℂ)) * z ^ (∑ i : Fin (n + 1), e mk i) =
          (((p mk.1).toReal : ℂ) * z ^ mk.1) *
            ((∏ j : Fin n, ((p (mk.2 j)).toReal : ℂ)) * z ^ (∑ j : Fin n, mk.2 j)) := by
      rintro ⟨m, k'⟩
      simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_last,
        Fin.snoc_castSucc, Fin.sum_univ_castSucc, pow_add]
      ring
    simp_rw [hterm]
    have hs1 : Summable (fun m : ℕ ↦ ((p m).toReal : ℂ) * z ^ m) := summable_pmfGenFun p hz
    have hs2 : Summable (fun k' : Fin n → ℕ ↦
        (∏ j : Fin n, ((p (k' j)).toReal : ℂ)) * z ^ (∑ j : Fin n, k' j)) := by
      refine Summable.of_norm_bounded (summable_pi_fin_prob p n) fun k' ↦ ?_
      rw [norm_mul, norm_prod, norm_pow]
      have hprod : ∏ j : Fin n, ‖((p (k' j)).toReal : ℂ)‖ = ∏ j : Fin n, (p (k' j)).toReal :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      rw [hprod]
      exact mul_le_of_le_one_right
        (Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg)
        (pow_le_one₀ (norm_nonneg z) hz)
    have hsprod : Summable (fun mk : ℕ × (Fin n → ℕ) ↦
        (((p mk.1).toReal : ℂ) * z ^ mk.1) *
          ((∏ j : Fin n, ((p (mk.2 j)).toReal : ℂ)) * z ^ (∑ j : Fin n, mk.2 j))) := by
      refine Summable.of_norm_bounded
        (hs1.norm.mul_of_nonneg hs2.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
        fun mk ↦ ?_
      rw [norm_mul]
    rw [← hs1.tsum_mul_tsum hs2 hsprod, ih, ← pmfGenFun_def, pow_succ']

private theorem integral_finset_sum_renewalLaw (p : PMF ℕ) {s : Finset ℕ}
    {f : ℕ → (ℕ → ℕ) → ℂ} (hf : ∀ i ∈ s, Integrable (f i) (renewalLaw p)) :
    ∫ X, ∑ i ∈ s, f i X ∂renewalLaw p = ∑ i ∈ s, ∫ X, f i X ∂renewalLaw p := by
  classical
  have hboth : Integrable (fun X ↦ ∑ i ∈ s, f i X) (renewalLaw p) ∧
      ∫ X, ∑ i ∈ s, f i X ∂renewalLaw p = ∑ i ∈ s, ∫ X, f i X ∂renewalLaw p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a s ha ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, heq_s]⟩
  exact hboth.2

private theorem doubleGenFun_eq_tsum_interval (p : PMF ℕ) (hp0 : p 0 = 0) {z : ℂ} (hz : ‖z‖ < 1)
    {Φ : (ℕ → ℕ) → ℕ → ℂ} {ψ : ℕ → ℕ → ℕ → ℕ → ℂ}
    (hΦ : ∀ {X : ℕ → ℕ}, X 0 = 0 → StrictMono X → ∀ x n : ℕ,
      X n ≤ x → x < X (n + 1) → Φ X x = ψ n (X n) (X (n + 1)) x)
    (hψ_bound : ∀ n a b x : ℕ, n ≤ x → a ≤ x → x < b → ‖ψ n a b x‖ ≤ (x : ℝ) + 1) :
    (∑' x : ℕ, z ^ x * ∫ X : ℕ → ℕ, Φ X x ∂renewalLaw p) =
      ∑' n : ℕ, ∑' k : Fin (n + 1) → ℕ,
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          ∑ r ∈ Finset.range (k (Fin.last n)),
            z ^ ((∑ j : Fin n, k j.castSucc) + r) *
              ψ n (∑ j : Fin n, k j.castSucc)
                ((∑ j : Fin n, k j.castSucc) + k (Fin.last n))
                ((∑ j : Fin n, k j.castSucc) + r) := by
  let S (n : ℕ) (k : Fin (n + 1) → ℕ) : ℕ := ∑ j : Fin n, k j.castSucc
  let M (n : ℕ) (k : Fin (n + 1) → ℕ) : ℕ := k (Fin.last n)
  let w (n : ℕ) (k : Fin (n + 1) → ℕ) : ℂ := ∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)
  let term (x : ℕ) (nk : Σ n : ℕ, Fin (n + 1) → ℕ) : ℂ :=
    z ^ x * (w nk.1 nk.2 *
      (if S nk.1 nk.2 ≤ x ∧ x < S nk.1 nk.2 + M nk.1 nk.2
        then ψ nk.1 (S nk.1 nk.2) (S nk.1 nk.2 + M nk.1 nk.2) x else 0))
  have hvanish : ∀ (x n : ℕ) (k : Fin (n + 1) → ℕ), x < n → term x ⟨n, k⟩ = 0 := by
    intro x n k hxn
    by_cases hk0 : ∃ i : Fin (n + 1), k i = 0
    · obtain ⟨i, hi⟩ := hk0
      have hw0 : w n k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hp0])
      simp [term, hw0]
    · push Not at hk0
      have hnS : n ≤ S n k := by
        calc
          n = ∑ _ : Fin n, 1 := by simp
          _ ≤ ∑ j : Fin n, k j.castSucc :=
            Finset.sum_le_sum fun j _ ↦ Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hk0 j.castSucc))
      simp [term, show ¬ (S n k ≤ x ∧ x < S n k + M n k) by omega]
  have hterm_le : ∀ (x n : ℕ) (k : Fin (n + 1) → ℕ),
      ‖term x ⟨n, k⟩‖ ≤ (((x : ℝ) + 1) * ‖z‖ ^ x) * ∏ i : Fin (n + 1), (p (k i)).toReal := by
    intro x n k
    by_cases hxn : x < n
    · rw [hvanish x n k hxn, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg z) x))
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    · rw [norm_mul, norm_mul, norm_pow, norm_prod]
      have hprod : ∏ i : Fin (n + 1), ‖((p (k i)).toReal : ℂ)‖ =
          ∏ i : Fin (n + 1), (p (k i)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      rw [hprod]
      by_cases h : S n k ≤ x ∧ x < S n k + M n k
      · simp only [h, and_self, ↓reduceIte]
        calc
          ‖z‖ ^ x * ((∏ i, (p (k i)).toReal) * ‖ψ n (S n k) (S n k + M n k) x‖)
            ≤ ‖z‖ ^ x * ((∏ i, (p (k i)).toReal) * ((x : ℝ) + 1)) := by
              gcongr
              exact hψ_bound n _ _ x (not_lt.mp hxn) h.1 h.2
          _ = (((x : ℝ) + 1) * ‖z‖ ^ x) * ∏ i, (p (k i)).toReal := by ring
      · simp only [h, ↓reduceIte, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg z) x))
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have h_inner_norm : ∀ (x n : ℕ), Summable (fun k : Fin (n + 1) → ℕ ↦ ‖term x ⟨n, k⟩‖) :=
    fun x n ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hterm_le x n k) ((summable_pi_fin_prob p (n + 1)).mul_left _)
  have h_inner : ∀ (x n : ℕ), Summable (fun k : Fin (n + 1) → ℕ ↦ term x ⟨n, k⟩) :=
    fun x n ↦ (h_inner_norm x n).of_norm
  have hstep1 : ∀ x : ℕ, z ^ x * (∫ X : ℕ → ℕ, Φ X x ∂renewalLaw p) =
      ∑' nk : Σ n : ℕ, Fin (n + 1) → ℕ, term x nk := by
    intro x
    have hae : ∀ᵐ X ∂renewalLaw p, Φ X x =
        ∑ n ∈ Finset.range (x + 1),
          if X n ≤ x ∧ x < X (n + 1) then ψ n (X n) (X (n + 1)) x else 0 := by
      filter_upwards [ae_zero_and_strictMono_renewalLaw hp0] with X ⟨h0, hmono⟩
      obtain ⟨n₀, hn₀, huniq⟩ := existsUnique_renewal_interval h0 hmono x
      have hn₀_lt : n₀ ∈ Finset.range (x + 1) := by
        rw [Finset.mem_range]
        have hle : n₀ ≤ X n₀ := hmono.id_le n₀
        omega
      rw [Finset.sum_eq_single n₀]
      · simp [hn₀, hΦ h0 hmono x n₀ hn₀.1 hn₀.2]
      · intro n _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd (huniq n h) hne
      · intro hnot
        exact absurd hn₀_lt hnot
    have hint : ∫ X : ℕ → ℕ, Φ X x ∂renewalLaw p =
        ∑ n ∈ Finset.range (x + 1), ∑' k : Fin (n + 1) → ℕ, w n k *
          (if S n k ≤ x ∧ x < S n k + M n k then ψ n (S n k) (S n k + M n k) x else 0) := by
      rw [integral_congr_ae hae, integral_finset_sum_renewalLaw p]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnx : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact integral_renewalLaw_pair_eq_tsum p n
          (F := fun a b ↦ if a ≤ x ∧ x < b then ψ n a b x else 0)
          ⟨(x : ℝ) + 1, fun a b ↦ by
            split_ifs with h
            · exact hψ_bound n a b x hnx h.1 h.2
            · rw [norm_zero]
              positivity⟩
      · intro n hn
        have hnx : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hpair : Measurable (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) :=
          (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
        have hm : Measurable (fun X : ℕ → ℕ ↦
            if X n ≤ x ∧ x < X (n + 1) then ψ n (X n) (X (n + 1)) x else 0) :=
          Measurable.ite (MeasurableSet.inter
              (measurableSet_le (measurable_pi_apply n) measurable_const)
              (measurableSet_lt measurable_const (measurable_pi_apply (n + 1))))
            ((measurable_of_countable (fun ab : ℕ × ℕ ↦ ψ n ab.1 ab.2 x)).comp hpair)
            measurable_const
        refine Integrable.of_bound hm.aestronglyMeasurable ((x : ℝ) + 1) (ae_of_all _ fun X ↦ ?_)
        split_ifs with h
        · exact hψ_bound n _ _ x hnx h.1 h.2
        · rw [norm_zero]
          positivity
    rw [hint, Finset.mul_sum]
    have hsigma : Summable (fun nk : Σ n : ℕ, Fin (n + 1) → ℕ ↦ term x nk) := by
      rw [← summable_norm_iff, summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨h_inner_norm x, ?_⟩
      refine summable_of_ne_finset_zero (s := Finset.range (x + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [hvanish x n _ hn]
    rw [hsigma.tsum_sigma' (h_inner x), tsum_eq_sum (s := Finset.range (x + 1))]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [term, tsum_mul_left]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      simp [hvanish x n _ hn]
  have hnorm_sigma : ∀ x : ℕ, Summable (fun nk : Σ n : ℕ, Fin (n + 1) → ℕ ↦ ‖term x nk‖) := by
    intro x
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨h_inner_norm x, ?_⟩
    refine summable_of_ne_finset_zero (s := Finset.range (x + 1)) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    simp [hvanish x n _ hn]
  have hsum_all : Summable (Function.uncurry term) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨hnorm_sigma, ?_⟩
    have hmaj : Summable (fun x : ℕ ↦ ((x : ℝ) + 1) ^ 2 * ‖z‖ ^ x) := by
      have h2 : Summable (fun x : ℕ ↦ (x : ℝ) ^ 2 * ‖z‖ ^ x) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 2
          (r := ‖z‖) (by simpa using hz)
      have h1 : Summable (fun x : ℕ ↦ (x : ℝ) * ‖z‖ ^ x) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1
          (r := ‖z‖) (by simpa using hz)
      have h0 : Summable (fun x : ℕ ↦ ‖z‖ ^ x) :=
        summable_geometric_of_lt_one (norm_nonneg z) hz
      have hcomb : Summable (fun x : ℕ ↦
          (x : ℝ) ^ 2 * ‖z‖ ^ x + 2 * ((x : ℝ) * ‖z‖ ^ x) + ‖z‖ ^ x) :=
        (h2.add (h1.mul_left 2)).add h0
      refine hcomb.congr fun x ↦ by ring
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun x ↦ ?_) hmaj
    simp only [Function.uncurry_apply_pair]
    rw [(hnorm_sigma x).tsum_sigma' (h_inner_norm x), tsum_eq_sum (s := Finset.range (x + 1))]
    · calc
        ∑ n ∈ Finset.range (x + 1), ∑' k : Fin (n + 1) → ℕ, ‖term x ⟨n, k⟩‖
          ≤ ∑ n ∈ Finset.range (x + 1), (((x : ℝ) + 1) * ‖z‖ ^ x) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have h1 : ∑' k : Fin (n + 1) → ℕ,
                (((x : ℝ) + 1) * ‖z‖ ^ x) * ∏ i : Fin (n + 1), (p (k i)).toReal =
                  ((x : ℝ) + 1) * ‖z‖ ^ x := by
              rw [tsum_mul_left, tsum_pi_fin_prob, mul_one]
            rw [← h1]
            exact Summable.tsum_le_tsum (hterm_le x n) (h_inner_norm x n)
              ((summable_pi_fin_prob p (n + 1)).mul_left _)
        _ = ((x : ℝ) + 1) ^ 2 * ‖z‖ ^ x := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            ring
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      simp [hvanish x n _ hn]
  simp_rw [hstep1]
  rw [← hsum_all.tsum_comm]
  have hsigma2 : Summable (fun nk : Σ n : ℕ, Fin (n + 1) → ℕ ↦ ∑' x : ℕ, term x nk) :=
    ((Equiv.sigmaEquivProd (Σ n : ℕ, Fin (n + 1) → ℕ) ℕ).summable_iff.mpr hsum_all.prod_symm).sigma
  rw [hsigma2.tsum_sigma'
    (fun n ↦ hsigma2.comp_injective (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2))]
  refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
  rw [tsum_eq_sum (s := Finset.Ico (S n k) (S n k + M n k))]
  · rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < M n k := Finset.mem_range.mp hr
    have hcond : S n k ≤ S n k + r ∧ S n k + r < S n k + M n k := by omega
    simp only [term, S, M, w, hcond, and_self, ↓reduceIte]
    ring
  · intro x hx
    rw [Finset.mem_Ico] at hx
    simp [term, hx]

private theorem summable_pmf_mul_one_sub_pow_div (p : PMF ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) (c : ℂ) :
    Summable (fun m : ℕ ↦ ((p m).toReal : ℂ) * ((1 - w ^ m) / c)) := by
  have hdiv : ∀ m : ℕ, ((p m).toReal : ℂ) * ((1 - w ^ m) / c) =
      (((p m).toReal : ℂ) - ((p m).toReal : ℂ) * w ^ m) / c := fun _ ↦ by ring
  simp_rw [hdiv]
  exact ((Complex.ofRealCLM.summable (pmf_summable_toReal p)).sub
    (summable_pmfGenFun p hw)).div_const c

private theorem tsum_pmf_mul_one_sub_pow_div (p : PMF ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) (c : ℂ) :
    (∑' m : ℕ, ((p m).toReal : ℂ) * ((1 - w ^ m) / c)) = (1 - pmfGenFun p w) / c := by
  have hdiv : ∀ m : ℕ, ((p m).toReal : ℂ) * ((1 - w ^ m) / c) =
      (((p m).toReal : ℂ) - ((p m).toReal : ℂ) * w ^ m) / c := fun _ ↦ by ring
  have hs : Summable (fun m : ℕ ↦ ((p m).toReal : ℂ)) :=
    Complex.ofRealCLM.summable (pmf_summable_toReal p)
  simp_rw [hdiv, tsum_div_const]
  rw [hs.tsum_sub (summable_pmfGenFun p hw), pmfGenFun_def]
  congr 2
  norm_cast
  exact pmf_tsum_toReal p

private theorem tsum_fin_succ_factor (p : PMF ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) (f : ℕ → ℂ)
    (hf : ∃ C, ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1)) (g : ℕ → ℂ)
    (hg : Summable (fun m : ℕ ↦ ((p m).toReal : ℂ) * g m)) :
    (∑' n : ℕ, ∑' k : Fin (n + 1) → ℕ,
      (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        (f n * z ^ (∑ j : Fin n, k j.castSucc)) * g (k (Fin.last n))) =
      (∑' m : ℕ, ((p m).toReal : ℂ) * g m) * ∑' n : ℕ, f n * (pmfGenFun p z) ^ n := by
  rcases hf with ⟨C, hC⟩
  have hinner : ∀ n : ℕ,
      (∑' k : Fin (n + 1) → ℕ,
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          (f n * z ^ (∑ j : Fin n, k j.castSucc)) * g (k (Fin.last n))) =
        (∑' m : ℕ, ((p m).toReal : ℂ) * g m) * (f n * (pmfGenFun p z) ^ n) := by
    intro n
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [← e.tsum_eq]
    have hterm : ∀ mk : ℕ × (Fin n → ℕ),
        (∏ i : Fin (n + 1), ((p (e mk i)).toReal : ℂ)) *
          (f n * z ^ (∑ j : Fin n, e mk j.castSucc)) * g (e mk (Fin.last n)) =
          (((p mk.1).toReal : ℂ) * g mk.1) *
            ((∏ j : Fin n, ((p (mk.2 j)).toReal : ℂ)) * (f n * z ^ (∑ j : Fin n, mk.2 j))) := by
      rintro ⟨m, k'⟩
      simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_last,
        Fin.snoc_castSucc]
      ring
    simp_rw [hterm]
    have hs_k' : Summable (fun k' : Fin n → ℕ ↦
        (∏ j : Fin n, ((p (k' j)).toReal : ℂ)) * (f n * z ^ (∑ j : Fin n, k' j))) := by
      refine Summable.of_norm_bounded ((summable_pi_fin_prob p n).mul_left (|C| * ((n : ℝ) + 1)))
        fun k' ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_prod]
      have hprod : ∏ j : Fin n, ‖((p (k' j)).toReal : ℂ)‖ = ∏ j : Fin n, (p (k' j)).toReal :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      rw [hprod]
      calc
        (∏ j, (p (k' j)).toReal) * (‖f n‖ * ‖z‖ ^ ∑ j, k' j)
          ≤ (∏ j, (p (k' j)).toReal) * ((|C| * ((n : ℝ) + 1)) * 1) := by
            gcongr
            · exact le_trans (hC n) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            · exact pow_le_one₀ (norm_nonneg z) hz
        _ = |C| * ((n : ℝ) + 1) * ∏ j, (p (k' j)).toReal := by ring
    have hsprod : Summable (fun mk : ℕ × (Fin n → ℕ) ↦
        (((p mk.1).toReal : ℂ) * g mk.1) *
          ((∏ j : Fin n, ((p (mk.2 j)).toReal : ℂ)) * (f n * z ^ (∑ j : Fin n, mk.2 j)))) :=
      Summable.of_norm_bounded
        (hg.norm.mul_of_nonneg hs_k'.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
        fun mk ↦ by rw [norm_mul]
    have hmul : ∀ k' : Fin n → ℕ,
        (∏ j : Fin n, ((p (k' j)).toReal : ℂ)) * (f n * z ^ (∑ j : Fin n, k' j)) =
          f n * ((∏ j : Fin n, ((p (k' j)).toReal : ℂ)) * z ^ (∑ j : Fin n, k' j)) :=
      fun _ ↦ by ring
    rw [← hg.tsum_mul_tsum hs_k' hsprod]
    simp_rw [hmul, tsum_mul_left, tsum_fin_prod_pow p n hz]
  simp_rw [hinner, tsum_mul_left]

/-- Closed-form double generating function of the renewal count `N_x` on `‖y‖ ≤ 1` and
`‖z‖ < 1`. -/
theorem renewalCountGenFun_eq {p : PMF ℕ} (hp0 : p 0 = 0) {y z : ℂ} (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ < 1) :
    renewalCountGenFun p y z = (1 - pmfGenFun p z) / ((1 - z) * (1 - y * pmfGenFun p z)) := by
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  rw [renewalCountGenFun_def, doubleGenFun_eq_tsum_interval p hp0 hz
    (ψ := fun n _ _ _ ↦ y ^ n)
    (fun h0 hmono x n h1 h2 ↦ by rw [(renewalCount_eq_iff h0 hmono x n).mpr ⟨h1, h2⟩])
    (fun n _ _ x _ _ _ ↦ by
      rw [norm_pow]
      exact le_trans (pow_le_one₀ (norm_nonneg y) hy)
        (by linarith [Nat.cast_nonneg (α := ℝ) x]))]
  have hinner : ∀ (n : ℕ) (k : Fin (n + 1) → ℕ),
      (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        ∑ r ∈ Finset.range (k (Fin.last n)), z ^ ((∑ j : Fin n, k j.castSucc) + r) * y ^ n =
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          (y ^ n * z ^ (∑ j : Fin n, k j.castSucc)) *
            ((1 - z ^ k (Fin.last n)) / (1 - z)) := by
    intro n k
    have hgeom : ∑ r ∈ Finset.range (k (Fin.last n)), z ^ r =
        (1 - z ^ k (Fin.last n)) / (1 - z) := by
      rw [geom_sum_eq hz1, ← neg_sub (1 : ℂ) (z ^ _), ← neg_sub (1 : ℂ) z, neg_div_neg_eq]
    have hsum : ∑ r ∈ Finset.range (k (Fin.last n)),
          z ^ ((∑ j : Fin n, k j.castSucc) + r) * y ^ n =
        y ^ n * z ^ (∑ j : Fin n, k j.castSucc) *
          ∑ r ∈ Finset.range (k (Fin.last n)), z ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]
      ring
    rw [hsum, hgeom]
    ring
  simp_rw [hinner]
  rw [tsum_fin_succ_factor p (le_of_lt hz) (fun n ↦ y ^ n)
    ⟨1, fun n ↦ by
      rw [norm_pow, one_mul]
      exact le_trans (pow_le_one₀ (norm_nonneg y) hy) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    (fun m ↦ (1 - z ^ m) / (1 - z)) (summable_pmf_mul_one_sub_pow_div p (le_of_lt hz) (1 - z)),
    tsum_pmf_mul_one_sub_pow_div p (le_of_lt hz) (1 - z)]
  have hpow : ∀ n : ℕ, y ^ n * (pmfGenFun p z) ^ n = (y * pmfGenFun p z) ^ n := fun n ↦ by ring
  have hyf : ‖y * pmfGenFun p z‖ < 1 := by
    rw [norm_mul]
    calc
      ‖y‖ * ‖pmfGenFun p z‖ ≤ 1 * ‖pmfGenFun p z‖ :=
        mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = ‖pmfGenFun p z‖ := one_mul _
      _ < 1 := pmfGenFun_norm_lt_one hp0 hz
  simp_rw [hpow]
  rw [tsum_geometric_of_norm_lt_one hyf, div_mul_eq_div_div]
  exact (div_eq_mul_inv _ _).symm

/-- Generating series of the mean renewal count `𝔼[N_x]` on `‖z‖ < 1`. -/
theorem tsum_mean_renewalCount_mul_pow {p : PMF ℕ} (hp0 : p 0 = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' x : ℕ, (∫ X : ℕ → ℕ, (renewalCount X x : ℝ) ∂renewalLaw p : ℂ) * z ^ x) =
      pmfGenFun p z / ((1 - z) * (1 - pmfGenFun p z)) := by
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  have hint_eq : ∀ x : ℕ, (∫ X : ℕ → ℕ, (renewalCount X x : ℝ) ∂renewalLaw p : ℂ) =
      ∫ X : ℕ → ℕ, (renewalCount X x : ℂ) ∂renewalLaw p :=
    fun x ↦ integral_congr_ae (ae_of_all _ fun X ↦ by simp)
  simp_rw [hint_eq, mul_comm _ (z ^ _)]
  rw [doubleGenFun_eq_tsum_interval p hp0 hz
    (ψ := fun n _ _ _ ↦ (n : ℂ))
    (fun h0 hmono x n h1 h2 ↦ by rw [(renewalCount_eq_iff h0 hmono x n).mpr ⟨h1, h2⟩])
    (fun n _ _ x hnx _ _ ↦ by
      rw [Complex.norm_natCast]
      exact le_trans (Nat.cast_le.mpr hnx) (by linarith))]
  have hinner : ∀ (n : ℕ) (k : Fin (n + 1) → ℕ),
      (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        ∑ r ∈ Finset.range (k (Fin.last n)), z ^ ((∑ j : Fin n, k j.castSucc) + r) * (n : ℂ) =
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          ((n : ℂ) * z ^ (∑ j : Fin n, k j.castSucc)) *
            ((1 - z ^ k (Fin.last n)) / (1 - z)) := by
    intro n k
    have hgeom : ∑ r ∈ Finset.range (k (Fin.last n)), z ^ r =
        (1 - z ^ k (Fin.last n)) / (1 - z) := by
      rw [geom_sum_eq hz1, ← neg_sub (1 : ℂ) (z ^ _), ← neg_sub (1 : ℂ) z, neg_div_neg_eq]
    have hsum : ∑ r ∈ Finset.range (k (Fin.last n)),
          z ^ ((∑ j : Fin n, k j.castSucc) + r) * (n : ℂ) =
        (n : ℂ) * z ^ (∑ j : Fin n, k j.castSucc) *
          ∑ r ∈ Finset.range (k (Fin.last n)), z ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add]
      ring
    rw [hsum, hgeom]
    ring
  simp_rw [hinner]
  rw [tsum_fin_succ_factor p (le_of_lt hz) (fun n ↦ (n : ℂ))
    ⟨1, fun n ↦ by rw [Complex.norm_natCast, one_mul]; linarith⟩
    (fun m ↦ (1 - z ^ m) / (1 - z)) (summable_pmf_mul_one_sub_pow_div p (le_of_lt hz) (1 - z)),
    tsum_pmf_mul_one_sub_pow_div p (le_of_lt hz) (1 - z)]
  set r := pmfGenFun p z
  have hr : ‖r‖ < 1 := pmfGenFun_norm_lt_one hp0 hz
  have hsum_nr : Summable (fun n : ℕ ↦ (n : ℂ) * r ^ n) := by
    refine Summable.of_norm_bounded
      (by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖r‖) (by simpa using hr))
      fun n ↦ by simp [norm_pow]
  have harith : (∑' n : ℕ, (n : ℂ) * r ^ n) = r / (1 - r) ^ 2 := by
    have hshift := hsum_nr.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
    have hshift_mul : (∑' n : ℕ, (n : ℂ) * r ^ (n + 1)) = (∑' n : ℕ, (n : ℂ) * r ^ n) * r := by
      rw [← tsum_mul_right]
      exact tsum_congr fun n ↦ by rw [pow_succ]; ring
    have hsub : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * r ^ (n + 1)) - (∑' n : ℕ, (n : ℂ) * r ^ (n + 1)) =
        ∑' n : ℕ, r ^ (n + 1) := by
      have hmul_r : (∑' n : ℕ, (n : ℂ) * r ^ n) * r = ∑' n : ℕ, ((n : ℂ) * r ^ n) * r :=
        tsum_mul_right.symm
      rw [hshift_mul, hmul_r,
        ← ((summable_nat_add_iff 1).mpr hsum_nr).tsum_sub (hsum_nr.mul_right r)]
      refine tsum_congr fun n ↦ ?_
      push_cast
      ring
    have hmul1 : (1 - r) * (∑' n : ℕ, (n : ℂ) * r ^ n) = r * (1 - r)⁻¹ := by
      calc
        (1 - r) * (∑' n : ℕ, (n : ℂ) * r ^ n)
          = (∑' n : ℕ, (n : ℂ) * r ^ n) - (∑' n : ℕ, (n : ℂ) * r ^ (n + 1)) := by
            rw [sub_mul, one_mul, mul_comm r _, hshift_mul]
        _ = ∑' n : ℕ, r ^ (n + 1) := by rw [hshift, hsub]
        _ = r * ∑' n : ℕ, r ^ n := by
            rw [← tsum_mul_left]
            exact tsum_congr fun n ↦ pow_succ' r n
        _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hr]
    have h1r : 1 - r ≠ 0 := one_sub_pmfGenFun_ne_zero hp0 hz
    rw [eq_div_iff (pow_ne_zero 2 h1r)]
    calc
      (∑' n : ℕ, (n : ℂ) * r ^ n) * (1 - r) ^ 2
        = ((1 - r) * (∑' n : ℕ, (n : ℂ) * r ^ n)) * (1 - r) := by ring
      _ = r * ((1 - r)⁻¹ * (1 - r)) := by rw [hmul1]; ring
      _ = r := by rw [inv_mul_cancel₀ h1r, mul_one]
  rw [harith]
  have h1r : 1 - r ≠ 0 := one_sub_pmfGenFun_ne_zero hp0 hz
  field_simp [h1r, hz1]

/-- Closed-form double generating function of the backward length `B_x` on `‖y‖ ≤ 1` and
`‖z‖ < 1`. -/
theorem backwardLengthGenFun_eq {p : PMF ℕ} (hp0 : p 0 = 0) {y z : ℂ} (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ < 1) :
    backwardLengthGenFun p y z =
      (1 - pmfGenFun p (y * z)) / ((1 - y * z) * (1 - pmfGenFun p z)) := by
  have hyz : ‖y * z‖ < 1 := by
    rw [norm_mul]
    calc
      ‖y‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hyz1 : y * z ≠ 1 := by rintro h; rw [h, norm_one] at hyz; exact lt_irrefl 1 hyz
  rw [backwardLengthGenFun_def, doubleGenFun_eq_tsum_interval p hp0 hz
    (ψ := fun _ a _ x ↦ y ^ (x - a))
    (fun h0 hmono x n h1 h2 ↦ by
      rw [backwardLength_def, (renewalCount_eq_iff h0 hmono x n).mpr ⟨h1, h2⟩])
    (fun _ a _ x _ _ _ ↦ by
      rw [norm_pow]
      exact le_trans (pow_le_one₀ (norm_nonneg y) hy)
        (by linarith [Nat.cast_nonneg (α := ℝ) x]))]
  have hinner : ∀ (n : ℕ) (k : Fin (n + 1) → ℕ),
      (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        ∑ r ∈ Finset.range (k (Fin.last n)),
          z ^ ((∑ j : Fin n, k j.castSucc) + r) *
            y ^ ((∑ j : Fin n, k j.castSucc) + r - ∑ j : Fin n, k j.castSucc) =
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          (1 * z ^ (∑ j : Fin n, k j.castSucc)) *
            ((1 - (y * z) ^ k (Fin.last n)) / (1 - y * z)) := by
    intro n k
    have hgeom : ∑ r ∈ Finset.range (k (Fin.last n)), (y * z) ^ r =
        (1 - (y * z) ^ k (Fin.last n)) / (1 - y * z) := by
      rw [geom_sum_eq hyz1, ← neg_sub (1 : ℂ) ((y * z) ^ _), ← neg_sub (1 : ℂ) (y * z),
        neg_div_neg_eq]
    have hsum : ∑ r ∈ Finset.range (k (Fin.last n)),
          z ^ ((∑ j : Fin n, k j.castSucc) + r) *
            y ^ ((∑ j : Fin n, k j.castSucc) + r - ∑ j : Fin n, k j.castSucc) =
        z ^ (∑ j : Fin n, k j.castSucc) * ∑ r ∈ Finset.range (k (Fin.last n)), (y * z) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [add_tsub_cancel_left, pow_add, mul_pow]
      ring
    rw [hsum, hgeom]
    ring
  simp_rw [hinner]
  rw [tsum_fin_succ_factor p (le_of_lt hz) (fun _ ↦ (1 : ℂ))
    ⟨1, fun n ↦ by rw [norm_one, one_mul]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    (fun m ↦ (1 - (y * z) ^ m) / (1 - y * z))
    (summable_pmf_mul_one_sub_pow_div p (le_of_lt hyz) (1 - y * z)),
    tsum_pmf_mul_one_sub_pow_div p (le_of_lt hyz) (1 - y * z)]
  simp_rw [one_mul]
  rw [tsum_geometric_of_norm_lt_one (pmfGenFun_norm_lt_one hp0 hz), div_mul_eq_div_div]
  exact (div_eq_mul_inv _ _).symm

/-- Closed-form double generating function of the forward length `E_x` on `‖y‖ < 1`,
`‖z‖ < 1`, and `z ≠ y`. -/
theorem forwardLengthGenFun_eq {p : PMF ℕ} (hp0 : p 0 = 0) {y z : ℂ} (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hzy : z ≠ y) :
    forwardLengthGenFun p y z =
      y * (pmfGenFun p z - pmfGenFun p y) / ((z - y) * (1 - pmfGenFun p z)) := by
  have hy1 : ‖y‖ ≤ 1 := le_of_lt hy
  have hzy0 : z - y ≠ 0 := sub_ne_zero.mpr hzy
  rw [forwardLengthGenFun_def, doubleGenFun_eq_tsum_interval p hp0 hz
    (ψ := fun _ _ b x ↦ y ^ (b - x))
    (fun h0 hmono x n h1 h2 ↦ by
      rw [forwardLength_def, (renewalCount_eq_iff h0 hmono x n).mpr ⟨h1, h2⟩])
    (fun _ _ _ x _ _ _ ↦ by
      rw [norm_pow]
      exact le_trans (pow_le_one₀ (norm_nonneg y) hy1) (by linarith [Nat.cast_nonneg (α := ℝ) x]))]
  have hinner : ∀ (n : ℕ) (k : Fin (n + 1) → ℕ),
      (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
        ∑ r ∈ Finset.range (k (Fin.last n)),
          z ^ ((∑ j : Fin n, k j.castSucc) + r) *
            y ^ ((∑ j : Fin n, k j.castSucc) + k (Fin.last n) -
              ((∑ j : Fin n, k j.castSucc) + r)) =
        (∏ i : Fin (n + 1), ((p (k i)).toReal : ℂ)) *
          (1 * z ^ (∑ j : Fin n, k j.castSucc)) *
            (y * (z ^ k (Fin.last n) - y ^ k (Fin.last n)) / (z - y)) := by
    intro n k
    set m := k (Fin.last n)
    have hgeom : ∑ r ∈ Finset.range m, z ^ r * y ^ (m - 1 - r) = (z ^ m - y ^ m) / (z - y) := by
      rw [eq_div_iff hzy0]
      exact geom_sum₂_mul z y m
    have hsum : ∑ r ∈ Finset.range m,
          z ^ ((∑ j : Fin n, k j.castSucc) + r) *
            y ^ ((∑ j : Fin n, k j.castSucc) + m - ((∑ j : Fin n, k j.castSucc) + r)) =
        z ^ (∑ j : Fin n, k j.castSucc) * (y * ∑ r ∈ Finset.range m, z ^ r * y ^ (m - 1 - r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < m := Finset.mem_range.mp hr
      have hsub : (∑ j : Fin n, k j.castSucc) + m - ((∑ j : Fin n, k j.castSucc) + r) =
          (m - 1 - r) + 1 := by omega
      rw [hsub, pow_add, pow_succ]
      ring
    rw [hsum, hgeom]
    ring
  simp_rw [hinner]
  have hrewrite : ∀ m : ℕ, ((p m).toReal : ℂ) * (y * (z ^ m - y ^ m) / (z - y)) =
      (y / (z - y)) * (((p m).toReal : ℂ) * z ^ m - ((p m).toReal : ℂ) * y ^ m) := fun _ ↦ by ring
  have hg : Summable (fun m : ℕ ↦ ((p m).toReal : ℂ) * (y * (z ^ m - y ^ m) / (z - y))) := by
    simp_rw [hrewrite]
    exact ((summable_pmfGenFun p (le_of_lt hz)).sub (summable_pmfGenFun p hy1)).mul_left _
  have hg_sum : (∑' m : ℕ, ((p m).toReal : ℂ) * (y * (z ^ m - y ^ m) / (z - y))) =
      y * (pmfGenFun p z - pmfGenFun p y) / (z - y) := by
    simp_rw [hrewrite, tsum_mul_left,
      (summable_pmfGenFun p (le_of_lt hz)).tsum_sub (summable_pmfGenFun p hy1), pmfGenFun_def]
    ring
  rw [tsum_fin_succ_factor p (le_of_lt hz) (fun _ ↦ (1 : ℂ))
    ⟨1, fun n ↦ by rw [norm_one, one_mul]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    (fun m ↦ y * (z ^ m - y ^ m) / (z - y)) hg, hg_sum]
  simp_rw [one_mul]
  rw [tsum_geometric_of_norm_lt_one (pmfGenFun_norm_lt_one hp0 hz), div_mul_eq_div_div]
  exact (div_eq_mul_inv _ _).symm

/-! ### Equilibrium Limits -/

private theorem tendsto_one_sub_pmfGenFun_div (p : PMF ℕ)
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (p k).toReal)) :
    Tendsto (fun z : ℝ ↦ (1 - pmfGenFun p z) / (1 - (z : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ)) := by
  let g (k : ℕ) (z : ℝ) : ℂ := ((p k).toReal : ℂ) * ∑ j ∈ Finset.range k, (z : ℂ) ^ j
  have hcont_poly : ∀ k : ℕ, Continuous (fun z : ℝ ↦ ∑ j ∈ Finset.range k, (z : ℂ) ^ j) := by
    intro k
    induction k with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (Complex.continuous_ofReal.pow k)
  have hcont : ContinuousOn (fun z : ℝ ↦ ∑' k : ℕ, g k z) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun k ↦ (continuous_const.mul (hcont_poly k)).continuousOn)
      hmean fun k z hz ↦ ?_
    rcases hz with ⟨hz0, hz1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      (p k).toReal * ‖∑ j ∈ Finset.range k, (z : ℂ) ^ j‖
        ≤ (p k).toReal * ∑ j ∈ Finset.range k, ‖(z : ℂ) ^ j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) ENNReal.toReal_nonneg
      _ ≤ (p k).toReal * ∑ _ ∈ Finset.range k, (1 : ℝ) := by
          gcongr with j _
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz0]
          exact pow_le_one₀ hz0 hz1
      _ = (k : ℝ) * (p k).toReal := by simp [mul_comm]
  have hval1 : (∑' k : ℕ, g k 1) = ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [g, mul_comm]
  have heq : ∀ᶠ z : ℝ in nhdsWithin 1 (Set.Iio 1),
      (∑' k : ℕ, g k z) = (1 - pmfGenFun p z) / (1 - (z : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with z hz
    have hz_ne : (z : ℂ) ≠ 1 := by exact_mod_cast ne_of_lt hz.2
    have hnorm : ‖(z : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz.1)]
      exact le_of_lt hz.2
    have hterm : ∀ k : ℕ, g k z = ((p k).toReal : ℂ) * ((1 - (z : ℂ) ^ k) / (1 - (z : ℂ))) := by
      intro k
      simp only [g, geom_sum_eq hz_ne, ← neg_sub (1 : ℂ) ((z : ℂ) ^ k), ← neg_sub (1 : ℂ) z,
        neg_div_neg_eq]
    simp_rw [hterm]
    exact tsum_pmf_mul_one_sub_pow_div p hnorm (1 - (z : ℂ))
  have hwithin : Tendsto (fun z : ℝ ↦ ∑' k : ℕ, g k z) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑' k : ℕ, g k 1)) :=
    ((hcont.continuousWithinAt (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)).mono
      Set.Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))))
  rw [hval1] at hwithin
  exact hwithin.congr' heq

private theorem mean_step_pos {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (p k).toReal)) :
    0 < ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
  by_contra hle
  push Not at hle
  have hnonneg : ∀ k : ℕ, 0 ≤ (k : ℝ) * (p k).toReal :=
    fun k ↦ mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
  have hsum_zero : (∑' k : ℕ, (k : ℝ) * (p k).toReal) = 0 :=
    le_antisymm hle (tsum_nonneg hnonneg)
  have hzero : ∀ k : ℕ, (k : ℝ) * (p k).toReal = 0 := by
    intro k
    have hle_k := hmean.le_tsum k (fun i _ ↦ hnonneg i)
    linarith [hnonneg k]
  have hall0 : ∀ k : ℕ, (p k).toReal = 0 := by
    intro k
    cases k with
    | zero => simp [hp0]
    | succ k =>
      have hk := hzero (k + 1)
      simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_or] at hk
      exact hk
  have hsum0 : (∑' k : ℕ, (p k).toReal) = 0 := by simp [hall0]
  rw [pmf_tsum_toReal p] at hsum0
  exact one_ne_zero hsum0

/-- Equilibrium limit of `(1 - z) L_B(y, z)` as `z → 1⁻` for `‖y‖ < 1`. -/
theorem tendsto_one_sub_mul_backwardLengthGenFun {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (p k).toReal)) {y : ℂ} (hy : ‖y‖ < 1) :
    Tendsto (fun z : ℝ ↦ (1 - (z : ℂ)) * backwardLengthGenFun p y z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (eqBackwardGenFun p y)) := by
  have hy1 : ‖y‖ ≤ 1 := le_of_lt hy
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hy)
  have hμ : ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (mean_step_pos hp0 hmean))
  have hnum : Tendsto (fun z : ℝ ↦ 1 - pmfGenFun p (y * z))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - pmfGenFun p y)) := by
    have hcont : ContinuousWithinAt (fun z : ℝ ↦ pmfGenFun p (y * z)) (Set.Ioo 0 1) 1 := by
      refine (((continuousOn_pmfGenFun p).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn fun z hz ↦
          ?_).continuousWithinAt
        (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)).mono Set.Ioo_subset_Icc_self
      dsimp only [Pi.mul_apply]
      rw [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.1]
      calc
        ‖y‖ * z ≤ 1 * z := mul_le_mul_of_nonneg_right hy1 hz.1
        _ = z := one_mul z
        _ ≤ 1 := hz.2
    have h1 : Tendsto (fun z : ℝ ↦ pmfGenFun p (y * z))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (pmfGenFun p y)) := by
      rw [show pmfGenFun p y = pmfGenFun p (y * ((1 : ℝ) : ℂ)) by simp]
      exact hcont.tendsto.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))))
    exact tendsto_const_nhds.sub h1
  have hden1 : Tendsto (fun z : ℝ ↦ 1 - y * (z : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - y)) := by
    have hcont : Continuous (fun z : ℝ ↦ 1 - y * (z : ℂ)) :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    rw [show (1 - y : ℂ) = 1 - y * ((1 : ℝ) : ℂ) by simp]
    exact hcont.continuousWithinAt.tendsto
  have hlim : Tendsto (fun z : ℝ ↦ (1 - pmfGenFun p (y * z)) /
      ((1 - y * (z : ℂ)) * ((1 - pmfGenFun p z) / (1 - (z : ℂ)))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (eqBackwardGenFun p y)) := by
    rw [eqBackwardGenFun_def]
    exact hnum.div (hden1.mul (tendsto_one_sub_pmfGenFun_div p hmean)) (mul_ne_zero h1y hμ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with z hz
  have hznorm : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz.1)]
    exact hz.2
  have hz1 : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hz.2)
  rw [backwardLengthGenFun_eq hp0 hy1 hznorm]
  field_simp [hz1, one_sub_pmfGenFun_ne_zero hp0 hznorm]

/-- Equilibrium limit of `(1 - z) L_E(y, z)` as `z → 1⁻` for `‖y‖ < 1`. -/
theorem tendsto_one_sub_mul_forwardLengthGenFun {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun k : ℕ ↦ (k : ℝ) * (p k).toReal)) {y : ℂ} (hy : ‖y‖ < 1) :
    Tendsto (fun z : ℝ ↦ (1 - (z : ℂ)) * forwardLengthGenFun p y z)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (eqForwardGenFun p y)) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hy)
  have hμ : ((∑' k : ℕ, (k : ℝ) * (p k).toReal : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (mean_step_pos hp0 hmean))
  have hnum : Tendsto (fun z : ℝ ↦ y * (pmfGenFun p z - pmfGenFun p y))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (y * (1 - pmfGenFun p y))) := by
    have hcont : ContinuousWithinAt (fun z : ℝ ↦ pmfGenFun p z) (Set.Ioo 0 1) 1 := by
      refine (((continuousOn_pmfGenFun p).comp
        Complex.continuous_ofReal.continuousOn fun z hz ↦ ?_).continuousWithinAt
        (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)).mono Set.Ioo_subset_Icc_self
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hz.1]
      exact hz.2
    have h1 : Tendsto (fun z : ℝ ↦ pmfGenFun p z) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      rw [show (1 : ℂ) = pmfGenFun p ((1 : ℝ) : ℂ) by simp [pmfGenFun_one p]]
      exact hcont.tendsto.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))))
    exact tendsto_const_nhds.mul (h1.sub tendsto_const_nhds)
  have hden1 : Tendsto (fun z : ℝ ↦ (z : ℂ) - y) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - y)) := by
    have hcont : Continuous (fun z : ℝ ↦ (z : ℂ) - y) :=
      Complex.continuous_ofReal.sub continuous_const
    rw [show (1 - y : ℂ) = ((1 : ℝ) : ℂ) - y by simp]
    exact hcont.continuousWithinAt.tendsto
  have hlim : Tendsto (fun z : ℝ ↦ (y * (pmfGenFun p z - pmfGenFun p y)) /
      (((z : ℂ) - y) * ((1 - pmfGenFun p z) / (1 - (z : ℂ)))))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (eqForwardGenFun p y)) := by
    rw [eqForwardGenFun_def]
    exact hnum.div (hden1.mul (tendsto_one_sub_pmfGenFun_div p hmean)) (mul_ne_zero h1y hμ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hy] with z hz
  have hz0 : 0 < z := lt_of_le_of_lt (norm_nonneg y) hz.1
  have hznorm : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz0)]
    exact hz.2
  have hzy : (z : ℂ) ≠ y := by
    intro h
    have hnorm : ‖(z : ℂ)‖ = ‖y‖ := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz0)] at hnorm
    linarith [hz.1]
  have hz1 : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hz.2)
  rw [forwardLengthGenFun_eq hp0 hy hznorm hzy]
  field_simp [hz1, one_sub_pmfGenFun_ne_zero hp0 hznorm]

/-- Shift identity `eqForwardGenFun p y = y * eqBackwardGenFun p y` relating the equilibrium
forward and backward generating functions. -/
theorem eqForwardGenFun_eq_mul_eqBackwardGenFun (p : PMF ℕ) (y : ℂ) :
    eqForwardGenFun p y = y * eqBackwardGenFun p y := by
  rw [eqForwardGenFun_def, eqBackwardGenFun_def, mul_div_assoc]

end

end Papers.arxiv_2510_17329

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.MirrorMap
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Markov Chain Ergodicity, Uniform Geometric Mixing, and Stationary Perturbation

Markov chain mixing and perturbation results for *Policy Mirror Descent with Temporal Difference
Learning: Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`), built on
`PaperLib.Probability.MarkovChain.FiniteMixing` and
`PaperLib.Probability.MarkovChain.OcinneidePerturbation`:

- **Proposition `\label{pro:MDP-ergodicity}`**: existence, strict positivity, and uniqueness of the
  stationary distribution $\nu^{\pi_b}$ for any primitive finite stochastic matrix, together with
  geometric mixing in total variation via Dobrushin contraction.
- **Proposition `\label{pro:MDP-ergodicity-2}`**: uniform stationary lower bound $\tilde{\nu} > 0$
  and uniform geometric mixing parameters $(m, \kappa)$ over all policies $\pi \in \Pi$ when
  $P^{\pi_b \circ \pi}_{\mathcal{S}}$ is primitive for every $\pi \in \Pi$, proved via
  compactness of $\Pi = \Delta(\mathcal{A})^{\mathcal{S}}$.
- **Lemma `\label{lem:perturbated-chain-stationary-diff}`** (Mitrophanov Corollary 3.1): sharp
  repaired stationary perturbation bound with $\max(0, \lceil \log_\kappa m^{-1} \rceil) +
  (1 - \kappa)^{-1}$, together with a compiling 2-state counterexample to the unguarded
  $\lceil \log_\kappa m^{-1} \rceil$ expression when $m < 1$.

## Source correspondence

- `manuscript.tex`:
  - Proposition `\label{pro:MDP-ergodicity}`: `existsUnique_stationary_of_isPrimitive`,
    `exists_geom_mixing_of_isPrimitive`.
  - Proposition `\label{pro:MDP-ergodicity-2}`: `exists_uniform_ergodicity_comp`.
  - Lemma `\label{lem:perturbated-chain-stationary-diff}`: `mitrophanov_stationary_tv_le` and
    `mitrophanov_raw_counterexample` (see `README.md#formalization-notes`).

## Formalization Notes

See `README.md#formalization-notes` and `mitrophanov_raw_counterexample` for
`\label{lem:perturbated-chain-stationary-diff}` (`manuscript.tex`, line 1092).
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Filter Finset ProbabilityTheory Set

/-! ### 1. Dobrushin Contraction and Primitive Ergodicity -/

section DobrushinAndSingleChain

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

omit [Nonempty S] [DecidableEq S] in
/-- **Dobrushin contraction** for a stochastic matrix $M$ with uniform entrywise lower bound
$\varepsilon \le M_{ij}$: for any two distributions $\mu_1, \mu_2$ with equal total mass,
$d_{\mathrm{TV}}(\mu_1 M, \mu_2 M) \le (1 - |\mathcal{S}|\varepsilon)\,
d_{\mathrm{TV}}(\mu_1, \mu_2)$. -/
lemma tvDistVec_vecMul_le_of_entry_ge {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {ε : ℝ} (hε : ∀ i j, ε ≤ M i j) {μ₁ μ₂ : S → ℝ}
    (heq : ∑ s : S, μ₁ s = ∑ s : S, μ₂ s) :
    tvDistVec (μ₁ ᵥ* M) (μ₂ ᵥ* M) ≤ (1 - (Fintype.card S : ℝ) * ε) * tvDistVec μ₁ μ₂ := by
  have hM'_nn : ∀ i j, 0 ≤ M i j - ε := fun i j ↦ sub_nonneg.mpr (hε i j)
  have hM'_row : ∀ i, ∑ j : S, (M i j - ε) = 1 - (Fintype.card S : ℝ) * ε := by
    intro i
    rw [sum_sub_distrib, hM.row_sum i, sum_const, card_univ, nsmul_eq_mul]
  have hdiff : ∀ j : S, (μ₁ ᵥ* M) j - (μ₂ ᵥ* M) j = ∑ i : S, (μ₁ i - μ₂ i) * (M i j - ε) := by
    intro j
    have h0 : ∑ i : S, (μ₁ i - μ₂ i) * ε = 0 := by
      rw [← sum_mul, sum_sub_distrib, heq, sub_self, zero_mul]
    calc (μ₁ ᵥ* M) j - (μ₂ ᵥ* M) j
        = ∑ i : S, μ₁ i * M i j - ∑ i : S, μ₂ i * M i j := rfl
      _ = ∑ i : S, (μ₁ i * M i j - μ₂ i * M i j) := (sum_sub_distrib _ _).symm
      _ = ∑ i : S, (μ₁ i - μ₂ i) * M i j - 0 := by
          rw [sub_zero]; exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : S, (μ₁ i - μ₂ i) * M i j - ∑ i : S, (μ₁ i - μ₂ i) * ε := by rw [h0]
      _ = ∑ i : S, (μ₁ i - μ₂ i) * (M i j - ε) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  have hsum : ∑ j : S, |(μ₁ ᵥ* M) j - (μ₂ ᵥ* M) j| ≤
      (1 - (Fintype.card S : ℝ) * ε) * ∑ i : S, |μ₁ i - μ₂ i| := by
    calc ∑ j : S, |(μ₁ ᵥ* M) j - (μ₂ ᵥ* M) j|
        = ∑ j : S, |∑ i : S, (μ₁ i - μ₂ i) * (M i j - ε)| :=
          sum_congr rfl fun j _ ↦ by rw [hdiff j]
      _ ≤ ∑ j : S, ∑ i : S, |(μ₁ i - μ₂ i) * (M i j - ε)| :=
          sum_le_sum fun j _ ↦ abs_sum_le_sum_abs _ _
      _ = ∑ i : S, |μ₁ i - μ₂ i| * ∑ j : S, (M i j - ε) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hM'_nn i j)]
      _ = (1 - (Fintype.card S : ℝ) * ε) * ∑ i : S, |μ₁ i - μ₂ i| := by
          simp_rw [hM'_row, ← sum_mul, mul_comm]
  simp only [tvDistVec_apply]
  linarith

omit [Nonempty S] in
private lemma isStochasticMatrix_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (k : ℕ) :
    IsStochasticMatrix (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hP

omit [Nonempty S] in
private lemma pow_apply_pos_of_forall_pos {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {k₀ : ℕ} (hpos : ∀ i j, 0 < (P ^ k₀) i j) {m : ℕ} (hm : k₀ ≤ m) (i j : S) :
    0 < (P ^ m) i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hstep : ∀ n : ℕ, ∀ x y : S, 0 < (P ^ (k₀ + n)) x y := by
    intro n
    induction n with
    | zero => intro x y; simpa using hpos x y
    | succ n ih =>
      intro x y
      rw [← add_assoc, pow_succ', Matrix.mul_apply]
      have hrowP : ∑ z : S, P x z = 1 := hP.row_sum x
      obtain ⟨z₁, hz₁⟩ : ∃ z₁ : S, 0 < P x z₁ := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ z : S, P x z = 0 :=
          sum_eq_zero fun z _ ↦ le_antisymm (hnone z) (hP.nonneg x z)
        linarith
      exact sum_pos' (fun z _ ↦ mul_nonneg (hP.nonneg x z)
        ((isStochasticMatrix_pow hP (k₀ + n)).nonneg z y))
        ⟨z₁, Finset.mem_univ z₁, mul_pos hz₁ (ih z₁ y)⟩
  exact hstep d i j

private lemma geom_mixing_of_pow_entry_ge {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {ν : S → ℝ} (hν_prob : IsProbDist ν) (hν_stat : IsStationaryMeasure P ν)
    {k₀ : ℕ} (hk₀ : 0 < k₀) {ε : ℝ} (hε_pos : 0 < ε) (hε : ∀ i j, ε ≤ (P ^ k₀) i j) :
    ∃ m > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s : S, ∀ t : ℕ, tvDistVec ((P ^ t) s) ν ≤ m * κ ^ t := by
  let θ : ℝ := max (1 / 2 : ℝ) (1 - ε)
  have hε_le1 : ε ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty S›
    calc ε ≤ (P ^ k₀) i₀ i₀ := hε i₀ i₀
      _ ≤ ∑ j : S, (P ^ k₀) i₀ j :=
          single_le_sum (fun j _ ↦ (isStochasticMatrix_pow hP k₀).nonneg i₀ j)
            (Finset.mem_univ i₀)
      _ = 1 := (isStochasticMatrix_pow hP k₀).row_sum i₀
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hcard1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hcontr_step : 1 - (Fintype.card S : ℝ) * ε ≤ θ := by
    have : 1 - (Fintype.card S : ℝ) * ε ≤ 1 - ε := by nlinarith
    exact this.trans (le_max_right _ _)
  have hPk₀ := isStochasticMatrix_pow hP k₀
  have hstat_k₀ : IsStationaryMeasure (P ^ k₀) ν := by
    have hpow : ∀ q : ℕ, ν ᵥ* P ^ q = ν := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hν_stat]
    exact hpow k₀
  let κ : ℝ := θ ^ ((k₀ : ℝ)⁻¹)
  have hk₀_real : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hθ_pos _
  have hκ_lt1 : κ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 (inv_pos.mpr hk₀_real)
  refine ⟨θ⁻¹, inv_pos.mpr hθ_pos, κ, ⟨hκ_pos, hκ_lt1⟩, fun s t ↦ ?_⟩
  let q := t / k₀
  let r := t % k₀
  have htr : t = k₀ * q + r := (Nat.div_add_mod t k₀).symm
  have hr_lt : r < k₀ := Nat.mod_lt t hk₀
  have hPr : IsStochasticMatrix (P ^ r) := isStochasticMatrix_pow hP r
  have hstep : ∀ n : ℕ, ∀ μ : S → ℝ, IsProbDist μ →
      tvDistVec (μ ᵥ* (P ^ k₀) ^ n) ν ≤ θ ^ n * tvDistVec μ ν := by
    intro n
    induction n with
    | zero => intro μ _; simp
    | succ n ih =>
      intro μ hμ
      rw [pow_succ', ← Matrix.vecMul_vecMul]
      have hμ' : IsProbDist (μ ᵥ* P ^ k₀) := hPk₀.vecMul_isProbDist hμ
      have h1 := ih (μ ᵥ* P ^ k₀) hμ'
      have h2 := tvDistVec_vecMul_le_of_entry_ge hPk₀ hε (μ₁ := μ) (μ₂ := ν)
        (by rw [hμ.sum_eq_one, hν_prob.sum_eq_one])
      rw [hstat_k₀] at h2
      have h3 : tvDistVec (μ ᵥ* P ^ k₀) ν ≤ θ * tvDistVec μ ν :=
        h2.trans (mul_le_mul_of_nonneg_right hcontr_step (tvDistVec_nonneg μ ν))
      calc tvDistVec ((μ ᵥ* P ^ k₀) ᵥ* (P ^ k₀) ^ n) ν
          ≤ θ ^ n * tvDistVec (μ ᵥ* P ^ k₀) ν := h1
        _ ≤ θ ^ n * (θ * tvDistVec μ ν) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hθ_pos.le n)
        _ = θ ^ (n + 1) * tvDistVec μ ν := by rw [pow_succ']; ring
  have hdirac_prob : IsProbDist (Pi.single s (1 : ℝ) ᵥ* P ^ r) :=
    hPr.vecMul_isProbDist (isProbDist_pi_single s)
  have hvec_eq : (P ^ t) s = (Pi.single s (1 : ℝ) ᵥ* P ^ r) ᵥ* (P ^ k₀) ^ q := by
    have hpow_eq : P ^ t = P ^ r * (P ^ k₀) ^ q := by
      conv_lhs => rw [htr, add_comm, pow_add, pow_mul]
    rw [hpow_eq]
    ext j
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [hvec_eq]
  have htv_le1 : tvDistVec (Pi.single s (1 : ℝ) ᵥ* P ^ r) ν ≤ 1 :=
    tvDistVec_le_one hdirac_prob hν_prob
  have hpow_le : θ ^ q ≤ θ⁻¹ * κ ^ t := by
    have hq_ge : (t : ℝ) / k₀ - 1 ≤ (q : ℝ) := by
      have h1 : (t : ℝ) = (k₀ : ℝ) * q + r := by exact_mod_cast htr
      have h2 : (r : ℝ) < k₀ := by exact_mod_cast hr_lt
      rw [h1, div_eq_mul_inv]
      have hdiv : ((k₀ : ℝ) * q + r) * (k₀ : ℝ)⁻¹ = q + r * (k₀ : ℝ)⁻¹ := by
        field_simp [hk₀_real.ne']
      rw [hdiv]
      have hrk : (r : ℝ) * (k₀ : ℝ)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hk₀_real]; exact h2
      linarith
    have h1 : θ ^ (q : ℝ) ≤ θ ^ ((t : ℝ) / k₀ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le hq_ge
    rw [Real.rpow_natCast] at h1
    refine h1.trans_eq ?_
    have hκ_t : κ ^ t = θ ^ ((t : ℝ) / k₀) := by
      calc κ ^ t
          = (θ ^ ((k₀ : ℝ)⁻¹)) ^ (t : ℝ) := (Real.rpow_natCast κ t).symm
        _ = θ ^ ((k₀ : ℝ)⁻¹ * (t : ℝ)) := (Real.rpow_mul hθ_pos.le _ _).symm
        _ = θ ^ ((t : ℝ) / k₀) := by rw [mul_comm, div_eq_mul_inv]
    rw [hκ_t, mul_comm, sub_eq_add_neg, Real.rpow_add hθ_pos, Real.rpow_neg_one]
  calc tvDistVec ((Pi.single s (1 : ℝ) ᵥ* P ^ r) ᵥ* (P ^ k₀) ^ q) ν
      ≤ θ ^ q * tvDistVec (Pi.single s (1 : ℝ) ᵥ* P ^ r) ν := hstep q _ hdirac_prob
    _ ≤ θ ^ q * 1 := mul_le_mul_of_nonneg_left htv_le1 (pow_nonneg hθ_pos.le q)
    _ = θ ^ q := mul_one _
    _ ≤ θ⁻¹ * κ ^ t := hpow_le

/-- **Existence, strict positivity, and uniqueness of stationary distribution**
(`\label{pro:MDP-ergodicity}` part 1): every primitive stochastic matrix has a unique stationary
probability distribution $\nu$, with $\min_{s} \nu(s) > 0$. -/
theorem existsUnique_stationary_of_isPrimitive {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) :
    ∃! ν : S → ℝ, IsProbDist ν ∧ IsStationaryMeasure P ν ∧ ∀ s, 0 < ν s := by
  have hIrr : P.IsIrreducible := hPrim.isIrreducible
  have hsum_pos : 0 < ∑ r : S, Matrix.treeWeightSum P r := by
    obtain ⟨r₀⟩ := ‹Nonempty S›
    exact sum_pos' (fun r _ ↦ (Matrix.treeWeightSum_pos_of_isIrreducible hIrr r).le)
      ⟨r₀, Finset.mem_univ r₀, Matrix.treeWeightSum_pos_of_isIrreducible hIrr r₀⟩
  let ν : S → ℝ := fun r ↦ Matrix.treeWeightSum P r / ∑ s : S, Matrix.treeWeightSum P s
  have hν_pos : ∀ r, 0 < ν r := fun r ↦
    div_pos (Matrix.treeWeightSum_pos_of_isIrreducible hIrr r) hsum_pos
  have hν_prob : IsProbDist ν := ⟨fun r ↦ (hν_pos r).le, by
    simp only [ν, ← sum_div, div_self hsum_pos.ne']⟩
  have hν_stat : IsStationaryMeasure P ν := by
    have hstat := Matrix.isStationaryMeasure_treeWeightSum hP
    ext j
    simp only [Matrix.vecMul, dotProduct, ν, div_eq_mul_inv]
    have hj := congrFun hstat j
    simp only [Matrix.vecMul, dotProduct] at hj
    calc ∑ x : S, Matrix.treeWeightSum P x * (∑ s : S, Matrix.treeWeightSum P s)⁻¹ * P x j
        = (∑ x : S, Matrix.treeWeightSum P x * P x j) *
            (∑ s : S, Matrix.treeWeightSum P s)⁻¹ := by
          rw [sum_mul]; exact sum_congr rfl fun x _ ↦ by ring
      _ = Matrix.treeWeightSum P j * (∑ s : S, Matrix.treeWeightSum P s)⁻¹ := by rw [hj]
  refine ⟨ν, ⟨hν_prob, hν_stat, hν_pos⟩, fun ν' ⟨hν'_prob, hν'_stat, _⟩ ↦ ?_⟩
  exact Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hν'_stat hν'_prob hν_stat
    hν_prob

/-- **Geometric mixing for a primitive stochastic matrix** (`\label{pro:MDP-ergodicity}` part 2):
there exist $m > 0$ and $\kappa \in (0, 1)$ such that
$d_{\mathrm{TV}}((P^t)_s, \nu) \le m \kappa^t$ for all $s \in \mathcal{S}$ and $t \ge 0$. -/
theorem exists_geom_mixing_of_isPrimitive {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) {ν : S → ℝ} (hν_prob : IsProbDist ν)
    (hν_stat : IsStationaryMeasure P ν) :
    ∃ m > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s : S, ∀ t : ℕ, tvDistVec ((P ^ t) s) ν ≤ m * κ ^ t := by
  obtain ⟨k₀, hk₀, hpos⟩ := hPrim.exists_pos_pow
  let allPairs : Finset (S × S) := Finset.univ ×ˢ Finset.univ
  let hnePairs : allPairs.Nonempty := Finset.univ_nonempty.product Finset.univ_nonempty
  let ε : ℝ := allPairs.inf' hnePairs (fun ij : S × S ↦ (P ^ k₀) ij.1 ij.2)
  have hε_pos : 0 < ε := by
    obtain ⟨⟨i₀, j₀⟩, _, hmem⟩ :=
      exists_mem_eq_inf' hnePairs (fun ij : S × S ↦ (P ^ k₀) ij.1 ij.2)
    dsimp only [ε]
    rw [hmem]
    exact hpos i₀ j₀
  have hε_le : ∀ i j, ε ≤ (P ^ k₀) i j := fun i j ↦
    allPairs.inf'_le (fun ij : S × S ↦ (P ^ k₀) ij.1 ij.2)
      (by simp [allPairs] : (i, j) ∈ allPairs)
  exact geom_mixing_of_pow_entry_ge hP hν_prob hν_stat hk₀ hε_pos hε_le

end DobrushinAndSingleChain

/-! ### 2. Uniform Ergodicity for Mixed-Policy Chains -/

section UniformErgodicity

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S]

omit [Fintype S] [Nonempty S] [Nonempty A] [DecidableEq S] in
/-- Composition transition matrix $P^{\pi \circ \pi'}_{\mathcal{S}} = P^\pi_{\mathcal{S}}
P^{\pi'}_{\mathcal{S}}$ for two-step alternating sampling in Approximate TD-PMD. -/
noncomputable def compStateTransitionMatrix (M : FiniteMDP S A) (π π' : S → PMF A) :
    Matrix S S ℝ :=
  stateTransitionMatrix M π * stateTransitionMatrix M π'

omit [Nonempty S] [Nonempty A] [DecidableEq S] in
lemma compStateTransitionMatrix_def (M : FiniteMDP S A) (π π' : S → PMF A) :
    compStateTransitionMatrix M π π' = stateTransitionMatrix M π * stateTransitionMatrix M π' := rfl

omit [Nonempty S] [Nonempty A] [DecidableEq S] in
lemma isStochasticMatrix_compStateTransitionMatrix (M : FiniteMDP S A) (π π' : S → PMF A) :
    IsStochasticMatrix (compStateTransitionMatrix M π π') :=
  (isStochasticMatrix_stateTransitionMatrix M π).mul (isStochasticMatrix_stateTransitionMatrix M π')

private noncomputable def stateTransitionOfVec (M : FiniteMDP S A) (πv : S → A → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, πv s a * (M.P s a s').toReal

omit [Fintype S] [Nonempty S] [Nonempty A] [DecidableEq S] in
private lemma continuous_stateTransitionOfVec (M : FiniteMDP S A) :
    Continuous (stateTransitionOfVec M) := by
  refine continuous_matrix fun s s' ↦ ?_
  have hs : Continuous (fun πv : S → A → ℝ ↦ πv s) := continuous_apply s
  exact continuous_finsetSum Finset.univ fun a _ ↦
    ((continuous_apply a).comp hs).mul continuous_const

omit [Nonempty S] in
private lemma continuous_pow_entry (i j : S) (k : ℕ) :
    Continuous (fun P : Matrix S S ℝ ↦ (P ^ k) i j) := by
  have hpow : Continuous (fun P : Matrix S S ℝ ↦ P ^ k) := continuous_pow k
  exact ((continuous_apply j).comp (continuous_apply i)).comp hpow

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs fun a ↦ f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hcont_t : Continuous (fun x ↦ t.inf' ht fun b ↦ f b x) :=
        ih ht fun b hb ↦ hf b (mem_insert_of_mem hb)
      have hcont_a : Continuous (f a) := hf a (mem_insert_self a t)
      have heq : (fun x ↦ (insert a t).inf' hs fun b ↦ f b x) =
          fun x ↦ f a x ⊓ (t.inf' ht fun b ↦ f b x) := by
        ext x; exact inf'_insert (H := ht) (f := fun b ↦ f b x)
      rw [heq]
      exact hcont_a.min hcont_t
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun x ↦ (insert a ∅ : Finset α).inf' hs fun b ↦ f b x) = f a := by
        ext x; simp
      rw [heq]
      exact hf a (mem_singleton_self a)

/-- **Uniform ergodicity and geometric mixing**:
if $P^{\pi_b \circ \pi}_{\mathcal{S}}$ is primitive for every policy $\pi$, then there exist
uniform $\tilde{\nu} > 0$, $m > 0$, and $\kappa \in (0, 1)$ independent of $\pi$ such that
every stationary distribution $\nu^{\pi_b \circ \pi}$ satisfies $\nu^{\pi_b \circ \pi}(s) \ge
\tilde{\nu}$ and every chain mixes at rate $m \kappa^t$. -/
theorem exists_uniform_ergodicity_comp (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π : S → PMF A, (compStateTransitionMatrix M πb π).IsPrimitive) :
    ∃ ν_min > 0, ∃ m > 0, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ π : S → PMF A, ∃ ν : S → ℝ,
        IsProbDist ν ∧ IsStationaryMeasure (compStateTransitionMatrix M πb π) ν ∧
        (∀ s : S, ν_min ≤ ν s) ∧
        (∀ s : S, ∀ t : ℕ,
          tvDistVec (((compStateTransitionMatrix M πb π) ^ t) s) ν ≤ m * κ ^ t) := by
  let policySet : Set (S → A → ℝ) := Set.pi Set.univ fun _ ↦ simplex A
  have hcomp_pi : IsCompact policySet :=
    isCompact_univ_pi fun _ ↦ isCompact_simplex A
  have hne_pi : policySet.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := nonempty_simplex (A := A)
    exact ⟨fun _ ↦ p₀, fun _ _ ↦ hp₀⟩
  let P_map : (S → A → ℝ) → Matrix S S ℝ :=
    fun πv ↦ stateTransitionMatrix M πb * stateTransitionOfVec M πv
  have hP_cont : Continuous P_map :=
    continuous_const.mul (continuous_stateTransitionOfVec M)
  have hP_stoch : ∀ πv ∈ policySet, IsStochasticMatrix (P_map πv) := by
    intro πv hπv
    have h1 : IsStochasticMatrix (stateTransitionMatrix M πb) :=
      isStochasticMatrix_stateTransitionMatrix M πb
    have h2 : IsStochasticMatrix (stateTransitionOfVec M πv) := by
      refine ⟨fun s s' ↦ sum_nonneg fun a _ ↦
          mul_nonneg ((hπv s trivial).1 a) ENNReal.toReal_nonneg, fun s ↦ ?_⟩
      simp only [stateTransitionOfVec, Matrix.of_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, PMF.sum_toReal_eq_one, mul_one]
      exact (hπv s trivial).2
    exact h1.mul h2
  have hP_eq_comp : ∀ π : S → PMF A,
      P_map (fun s ↦ pmfToVec (π s)) = compStateTransitionMatrix M πb π := by
    intro π
    simp only [P_map, compStateTransitionMatrix, stateTransitionOfVec]
    congr 1
  have hcov : ∀ πv ∈ policySet, ∃ k : ℕ, 0 < k ∧ ∀ i j : S, 0 < ((P_map πv) ^ k) i j := by
    intro πv hπv
    let π : S → PMF A := fun s ↦ vecToPMF (hπv s trivial)
    have hP_eq : P_map πv = compStateTransitionMatrix M πb π := by
      rw [← hP_eq_comp π]
      congr 1
      ext s a
      simp only [π, pmfToVec_apply, vecToPMF_apply]
      exact (ENNReal.toReal_ofReal ((hπv s trivial).1 a)).symm
    rw [hP_eq]
    exact (hErg π).exists_pos_pow
  choose k_of hk_pos hk_entry using fun πv (h : πv ∈ policySet) ↦ hcov πv h
  let U : ∀ πv, πv ∈ policySet → Set (S → A → ℝ) := fun πv h ↦
    {πv' | ∀ i j : S, 0 < ((P_map πv') ^ (k_of πv h)) i j}
  have hU_open : ∀ πv (h : πv ∈ policySet), IsOpen (U πv h) := fun πv h ↦ by
    have : U πv h = ⋂ i : S, ⋂ j : S, {πv' | 0 < ((P_map πv') ^ (k_of πv h)) i j} := by
      ext πv'; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((continuous_pow_entry i j (k_of πv h)).comp hP_cont)
  let fam : policySet → Set (S → A → ℝ) := fun x ↦ U x.1 x.2
  have hfam_open : ∀ x : policySet, IsOpen (fam x) := fun x ↦ hU_open x.1 x.2
  have hfam_sub : policySet ⊆ ⋃ x : policySet, fam x := fun πv hπv ↦
    Set.mem_iUnion.mpr ⟨⟨πv, hπv⟩, hk_entry πv hπv⟩
  obtain ⟨t_fin, ht_sub⟩ := hcomp_pi.elim_finite_subcover fam hfam_open hfam_sub
  let K₀ : ℕ := 1 + t_fin.sup (fun x ↦ k_of x.1 x.2)
  have hK₀_pos : 0 < K₀ := by omega
  have hK₀_all : ∀ πv ∈ policySet, ∀ i j : S, 0 < ((P_map πv) ^ K₀) i j := by
    intro πv hπv i j
    have hmem := ht_sub hπv
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨x, hx_mem, hx_U⟩ := hmem
    have hle : k_of x.1 x.2 ≤ K₀ :=
      (le_sup (f := fun y : policySet ↦ k_of y.1 y.2) hx_mem).trans (by omega)
    exact pow_apply_pos_of_forall_pos (hP_stoch πv hπv) hx_U hle i j
  let allPairs : Finset (S × S) := Finset.univ ×ˢ Finset.univ
  let hnePairs : allPairs.Nonempty := Finset.univ_nonempty.product Finset.univ_nonempty
  let minEntry : (S → A → ℝ) → ℝ := fun πv ↦
    allPairs.inf' hnePairs (fun ij : S × S ↦ ((P_map πv) ^ K₀) ij.1 ij.2)
  have hminEntry_cont : Continuous minEntry := by
    refine continuous_finset_inf' allPairs hnePairs
      (fun ij πv ↦ ((P_map πv) ^ K₀) ij.1 ij.2) fun ij _ ↦ ?_
    exact (continuous_pow_entry ij.1 ij.2 K₀).comp hP_cont
  obtain ⟨πv₀, hπv₀_mem, hπv₀_min⟩ :=
    hcomp_pi.exists_isMinOn hne_pi hminEntry_cont.continuousOn
  let ε₀ : ℝ := minEntry πv₀
  have hε₀_pos : 0 < ε₀ := by
    obtain ⟨⟨i₀, j₀⟩, _, hmem⟩ := exists_mem_eq_inf' hnePairs
      (fun ij : S × S ↦ ((P_map πv₀) ^ K₀) ij.1 ij.2)
    dsimp only [ε₀, minEntry]
    rw [hmem]
    exact hK₀_all πv₀ hπv₀_mem i₀ j₀
  have hε₀_le : ∀ πv ∈ policySet, ∀ i j : S, ε₀ ≤ ((P_map πv) ^ K₀) i j := by
    intro πv hπv i j
    calc ε₀ = minEntry πv₀ := rfl
      _ ≤ minEntry πv := hπv₀_min hπv
      _ ≤ ((P_map πv) ^ K₀) i j :=
          allPairs.inf'_le (fun ij : S × S ↦ ((P_map πv) ^ K₀) ij.1 ij.2)
            (by simp [allPairs] : (i, j) ∈ allPairs)
  let θ : ℝ := max (1 / 2 : ℝ) (1 - ε₀)
  have hε₀_le1 : ε₀ ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty S›
    calc ε₀ ≤ ((P_map πv₀) ^ K₀) i₀ i₀ := hε₀_le πv₀ hπv₀_mem i₀ i₀
      _ ≤ ∑ j : S, ((P_map πv₀) ^ K₀) i₀ j :=
          single_le_sum (fun j _ ↦ (isStochasticMatrix_pow (hP_stoch πv₀ hπv₀_mem) K₀).nonneg i₀ j)
            (Finset.mem_univ i₀)
      _ = 1 := (isStochasticMatrix_pow (hP_stoch πv₀ hπv₀_mem) K₀).row_sum i₀
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt1 : θ < 1 := max_lt (by norm_num) (by linarith)
  let κ : ℝ := θ ^ ((K₀ : ℝ)⁻¹)
  have hK₀_real : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀_pos
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hθ_pos _
  have hκ_lt1 : κ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 (inv_pos.mpr hK₀_real)
  refine ⟨ε₀, hε₀_pos, θ⁻¹, inv_pos.mpr hθ_pos, κ, ⟨hκ_pos, hκ_lt1⟩, fun π ↦ ?_⟩
  let Pπ := compStateTransitionMatrix M πb π
  have hPπ : IsStochasticMatrix Pπ := isStochasticMatrix_compStateTransitionMatrix M πb π
  obtain ⟨ν, ⟨hν_prob, hν_stat, _⟩, _⟩ :=
    existsUnique_stationary_of_isPrimitive hPπ (hErg π)
  have hπv_mem : (fun s ↦ pmfToVec (π s)) ∈ policySet := fun s _ ↦ pmfToVec_mem_simplex (π s)
  have hε₀_Pπ : ∀ i j : S, ε₀ ≤ (Pπ ^ K₀) i j := by
    intro i j
    have h := hε₀_le (fun s ↦ pmfToVec (π s)) hπv_mem i j
    rwa [hP_eq_comp π] at h
  have hν_stat_pow : ∀ n : ℕ, ν ᵥ* Pπ ^ n = ν := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hν_stat]
  have hν_ge : ∀ s : S, ε₀ ≤ ν s := by
    intro s
    have hs := congrFun (hν_stat_pow K₀) s
    simp only [Matrix.vecMul, dotProduct] at hs
    calc ε₀ = ∑ i : S, ν i * ε₀ := by rw [← sum_mul, hν_prob.sum_eq_one, one_mul]
      _ ≤ ∑ i : S, ν i * (Pπ ^ K₀) i s :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hε₀_Pπ i s) (hν_prob.nonneg i)
      _ = ν s := hs
  refine ⟨ν, hν_prob, hν_stat, hν_ge, fun s t ↦ ?_⟩
  let hPK₀ := isStochasticMatrix_pow hPπ K₀
  have hcard1 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hcontr_step : 1 - (Fintype.card S : ℝ) * ε₀ ≤ θ := by
    have : 1 - (Fintype.card S : ℝ) * ε₀ ≤ 1 - ε₀ := by nlinarith
    exact this.trans (le_max_right _ _)
  let q := t / K₀
  let r := t % K₀
  have htr : t = K₀ * q + r := (Nat.div_add_mod t K₀).symm
  have hr_lt : r < K₀ := Nat.mod_lt t hK₀_pos
  have hPr : IsStochasticMatrix (Pπ ^ r) := isStochasticMatrix_pow hPπ r
  have hstep : ∀ n : ℕ, ∀ μ : S → ℝ, IsProbDist μ →
      tvDistVec (μ ᵥ* (Pπ ^ K₀) ^ n) ν ≤ θ ^ n * tvDistVec μ ν := by
    intro n
    induction n with
    | zero => intro μ _; simp
    | succ n ih =>
      intro μ hμ
      rw [pow_succ', ← Matrix.vecMul_vecMul]
      have hμ' : IsProbDist (μ ᵥ* Pπ ^ K₀) := hPK₀.vecMul_isProbDist hμ
      have h1 := ih (μ ᵥ* Pπ ^ K₀) hμ'
      have h2 := tvDistVec_vecMul_le_of_entry_ge hPK₀ hε₀_Pπ (μ₁ := μ) (μ₂ := ν)
        (by rw [hμ.sum_eq_one, hν_prob.sum_eq_one])
      rw [hν_stat_pow K₀] at h2
      have h3 : tvDistVec (μ ᵥ* Pπ ^ K₀) ν ≤ θ * tvDistVec μ ν :=
        h2.trans (mul_le_mul_of_nonneg_right hcontr_step (tvDistVec_nonneg μ ν))
      calc tvDistVec ((μ ᵥ* Pπ ^ K₀) ᵥ* (Pπ ^ K₀) ^ n) ν
          ≤ θ ^ n * tvDistVec (μ ᵥ* Pπ ^ K₀) ν := h1
        _ ≤ θ ^ n * (θ * tvDistVec μ ν) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hθ_pos.le n)
        _ = θ ^ (n + 1) * tvDistVec μ ν := by rw [pow_succ']; ring
  have hdirac_prob : IsProbDist (Pi.single s (1 : ℝ) ᵥ* Pπ ^ r) :=
    hPr.vecMul_isProbDist (isProbDist_pi_single s)
  have hvec_eq : (Pπ ^ t) s = (Pi.single s (1 : ℝ) ᵥ* Pπ ^ r) ᵥ* (Pπ ^ K₀) ^ q := by
    have hpow_eq : Pπ ^ t = Pπ ^ r * (Pπ ^ K₀) ^ q := by
      conv_lhs => rw [htr, add_comm, pow_add, pow_mul]
    rw [hpow_eq]
    ext j
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [hvec_eq]
  have htv_le1 : tvDistVec (Pi.single s (1 : ℝ) ᵥ* Pπ ^ r) ν ≤ 1 :=
    tvDistVec_le_one hdirac_prob hν_prob
  have hpow_le : θ ^ q ≤ θ⁻¹ * κ ^ t := by
    have hq_ge : (t : ℝ) / K₀ - 1 ≤ (q : ℝ) := by
      have h1 : (t : ℝ) = (K₀ : ℝ) * q + r := by exact_mod_cast htr
      have h2 : (r : ℝ) < K₀ := by exact_mod_cast hr_lt
      rw [h1, div_eq_mul_inv]
      have hdiv : ((K₀ : ℝ) * q + r) * (K₀ : ℝ)⁻¹ = q + r * (K₀ : ℝ)⁻¹ := by
        field_simp [hK₀_real.ne']
      rw [hdiv]
      have hrk : (r : ℝ) * (K₀ : ℝ)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hK₀_real]; exact h2
      linarith
    have h1 : θ ^ (q : ℝ) ≤ θ ^ ((t : ℝ) / K₀ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le hq_ge
    rw [Real.rpow_natCast] at h1
    refine h1.trans_eq ?_
    have hκ_t : κ ^ t = θ ^ ((t : ℝ) / K₀) := by
      calc κ ^ t
          = (θ ^ ((K₀ : ℝ)⁻¹)) ^ (t : ℝ) := (Real.rpow_natCast κ t).symm
        _ = θ ^ ((K₀ : ℝ)⁻¹ * (t : ℝ)) := (Real.rpow_mul hθ_pos.le _ _).symm
        _ = θ ^ ((t : ℝ) / K₀) := by rw [mul_comm, div_eq_mul_inv]
    rw [hκ_t, mul_comm, sub_eq_add_neg, Real.rpow_add hθ_pos, Real.rpow_neg_one]
  calc tvDistVec ((Pi.single s (1 : ℝ) ᵥ* Pπ ^ r) ᵥ* (Pπ ^ K₀) ^ q) ν
      ≤ θ ^ q * tvDistVec (Pi.single s (1 : ℝ) ᵥ* Pπ ^ r) ν := hstep q _ hdirac_prob
    _ ≤ θ ^ q * 1 := mul_le_mul_of_nonneg_left htv_le1 (pow_nonneg hθ_pos.le q)
    _ = θ ^ q := mul_one _
    _ ≤ θ⁻¹ * κ ^ t := hpow_le

end UniformErgodicity

/-! ### 3. Repaired Mitrophanov Perturbation Bound
and 2-State Counterexample -/

section MitrophanovPerturbation

variable {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]

/-- **Repaired Mitrophanov stationary perturbation bound** (Mitrophanov 2005 Corollary 3.1;
repaired `\label{lem:perturbated-chain-stationary-diff}`, `manuscript.tex` line 1092): if
$P, \tilde{P}$ are stochastic matrices with stationary distributions $\nu, \tilde{\nu}$ and $P$
mixes geometrically with $d_{\mathrm{TV}}((P^t)_x, \nu) \le m \kappa^t$, then
$d_{\mathrm{TV}}(\nu, \tilde{\nu}) \le \bigl(\max(0, \lceil \log_\kappa m^{-1} \rceil) +
(1 - \kappa)^{-1}\bigr) \|P - \tilde{P}\|_\infty$. -/
theorem mitrophanov_stationary_tv_le {P P' : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hP' : IsStochasticMatrix P')
    {ν ν' : X → ℝ} (hν_prob : IsProbDist ν) (hν'_prob : IsProbDist ν')
    (hν_stat : IsStationaryMeasure P ν) (hν'_stat : IsStationaryMeasure P' ν')
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ x : X, ∀ t : ℕ, tvDistVec ((P ^ t) x) ν ≤ m * κ ^ t) :
    tvDistVec ν ν' ≤
      ((max (0 : ℝ) (Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ)) + (1 - κ)⁻¹) *
        matInfNorm (P - P') := by
  have hlogκ_neg : Real.log κ < 0 := Real.log_neg hκ.1 hκ.2
  have hone_sub_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  let ceilVal : ℤ := Int.ceil (Real.log m⁻¹ / Real.log κ)
  let n₀ : ℕ := Int.toNat ceilVal
  have hn₀_cast : (n₀ : ℝ) = max (0 : ℝ) (ceilVal : ℝ) := by
    by_cases hneg : ceilVal ≤ 0
    · have h0 : n₀ = 0 := Int.toNat_eq_zero.mpr hneg
      have hr : (ceilVal : ℝ) ≤ 0 := Int.cast_nonpos.mpr hneg
      rw [h0, Nat.cast_zero, max_eq_left hr]
    · have hpos : 0 ≤ ceilVal := le_of_not_ge hneg
      have hn : (n₀ : ℤ) = ceilVal := Int.toNat_of_nonneg hpos
      have hr : (0 : ℝ) ≤ (ceilVal : ℝ) := by exact_mod_cast hpos
      rw [← Int.cast_natCast n₀, hn, max_eq_right hr]
  have hlog_le : Real.log m⁻¹ / Real.log κ ≤ (n₀ : ℝ) := by
    have hc : Real.log m⁻¹ / Real.log κ ≤ (ceilVal : ℝ) := Int.le_ceil _
    exact hc.trans (by rw [hn₀_cast]; exact le_max_right _ _)
  have hmκ_le1 : m * κ ^ n₀ ≤ 1 := by
    have hmul : (n₀ : ℝ) * Real.log κ ≤ Real.log m⁻¹ := by
      have h := mul_le_mul_of_nonpos_left hlog_le hlogκ_neg.le
      have hdiv : Real.log κ * (Real.log m⁻¹ / Real.log κ) = Real.log m⁻¹ :=
        mul_div_cancel₀ _ hlogκ_neg.ne
      rw [hdiv] at h
      linarith
    rw [Real.log_inv] at hmul
    have hlog_prod : Real.log (m * κ ^ n₀) ≤ 0 := by
      rw [Real.log_mul hm.ne' (pow_pos hκ.1 n₀).ne', Real.log_pow]
      linarith
    exact (Real.log_nonpos_iff (mul_pos hm (pow_pos hκ.1 n₀)).le).mp hlog_prod
  by_contra hlt
  push Not at hlt
  let eps : ℝ := tvDistVec ν ν' -
    ((max (0 : ℝ) (ceilVal : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P'))
  have heps_pos : 0 < eps := sub_pos.mpr hlt
  have hν_stat_pow : ∀ N : ℕ, ν ᵥ* P ^ N = ν := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hν_stat]
  let w : X → ℝ := ν' ᵥ* (P' - P)
  have hw_sum : ∑ x : X, w x = 0 := by
    have h1 : ∑ x : X, (ν' ᵥ* P') x = 1 := (hP'.vecMul_isProbDist hν'_prob).sum_eq_one
    have h2 : ∑ x : X, (ν' ᵥ* P) x = 1 := (hP.vecMul_isProbDist hν'_prob).sum_eq_one
    calc ∑ x : X, w x
        = ∑ x : X, ((ν' ᵥ* P') x - (ν' ᵥ* P) x) :=
          sum_congr rfl fun x _ ↦ by
            simp only [w, Matrix.vecMul, dotProduct, Matrix.sub_apply, mul_sub, sum_sub_distrib]
      _ = 1 - 1 := by rw [sum_sub_distrib, h1, h2]
      _ = 0 := sub_self 1
  have hw_l1 : ∑ x : X, |w x| ≤ matInfNorm (P - P') := by
    calc ∑ x : X, |w x|
        = ∑ x : X, |∑ i : X, ν' i * (P' i x - P i x)| :=
          sum_congr rfl fun x _ ↦ by simp [w, Matrix.vecMul, dotProduct, Matrix.sub_apply]
      _ ≤ ∑ x : X, ∑ i : X, |ν' i * (P' i x - P i x)| :=
          sum_le_sum fun x _ ↦ abs_sum_le_sum_abs _ _
      _ = ∑ i : X, ν' i * ∑ x : X, |P i x - P' i x| := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (hν'_prob.nonneg i), abs_sub_comm]
      _ ≤ ∑ i : X, ν' i * matInfNorm (P - P') := by
          refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hν'_prob.nonneg i)
          simpa [Matrix.sub_apply] using row_sum_abs_le_matInfNorm (P - P') i
      _ = matInfNorm (P - P') := by rw [← sum_mul, hν'_prob.sum_eq_one, one_mul]
  have hw_eq : w = ν' - ν' ᵥ* P := by
    ext x
    have hstatx : (ν' ᵥ* P') x = ν' x := congrFun hν'_stat x
    simp only [w, Pi.sub_apply, Matrix.vecMul, dotProduct, Matrix.sub_apply, mul_sub,
      sum_sub_distrib]
    change (ν' ᵥ* P') x - (ν' ᵥ* P) x = ν' x - (ν' ᵥ* P) x
    rw [hstatx]
  have htele : ∀ N : ℕ, ν' - ν' ᵥ* P ^ N = ∑ k ∈ range N, w ᵥ* P ^ k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← ih]
      have hpow_eq : ν' ᵥ* P ^ (N + 1) = (ν' ᵥ* P) ᵥ* P ^ N := by
        rw [pow_succ', ← Matrix.vecMul_vecMul]
      have hw_pow : w ᵥ* P ^ N = ν' ᵥ* P ^ N - (ν' ᵥ* P) ᵥ* P ^ N := by
        rw [hw_eq, Matrix.sub_vecMul]
      rw [hpow_eq, hw_pow]
      ext x
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
  have hwk_norm : ∀ k : ℕ, (1 / 2 : ℝ) * ∑ j : X, |(w ᵥ* P ^ k) j| ≤
      min 1 (m * κ ^ k) * matInfNorm (P - P') := by
    intro k
    have hcoord : ∀ j : X, (w ᵥ* P ^ k) j = ∑ i : X, w i * ((P ^ k) i j - ν j) := by
      intro j
      calc (w ᵥ* P ^ k) j
          = ∑ i : X, w i * (P ^ k) i j - (∑ i : X, w i) * ν j := by
            rw [hw_sum, zero_mul, sub_zero]; rfl
        _ = ∑ i : X, w i * ((P ^ k) i j - ν j) := by
            rw [sum_mul, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ ↦ by ring
    have htv_bd : ∀ i : X, (1 / 2 : ℝ) * ∑ j : X, |(P ^ k) i j - ν j| ≤ min 1 (m * κ ^ k) := by
      intro i
      have h1 : tvDistVec ((P ^ k) i) ν ≤ 1 := by
        refine tvDistVec_le_one ?_ hν_prob
        have hPk := isStochasticMatrix_pow hP k
        exact ⟨fun j ↦ hPk.nonneg i j, hPk.row_sum i⟩
      have h2 := le_min h1 (hmix i k)
      rwa [tvDistVec_apply] at h2
    calc (1 / 2 : ℝ) * ∑ j : X, |(w ᵥ* P ^ k) j|
        = (1 / 2 : ℝ) * ∑ j : X, |∑ i : X, w i * ((P ^ k) i j - ν j)| := by
          congr 1; exact sum_congr rfl fun j _ ↦ by rw [hcoord j]
      _ ≤ (1 / 2 : ℝ) * ∑ j : X, ∑ i : X, |w i * ((P ^ k) i j - ν j)| := by
          gcongr with j
          exact abs_sum_le_sum_abs _ _
      _ = ∑ i : X, |w i| * ((1 / 2 : ℝ) * ∑ j : X, |(P ^ k) i j - ν j|) := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [abs_mul]; ring
      _ ≤ ∑ i : X, |w i| * min 1 (m * κ ^ k) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (htv_bd i) (abs_nonneg _)
      _ = min 1 (m * κ ^ k) * ∑ i : X, |w i| := by rw [← sum_mul, mul_comm]
      _ ≤ min 1 (m * κ ^ k) * matInfNorm (P - P') :=
          mul_le_mul_of_nonneg_left hw_l1
            (le_min zero_le_one (mul_nonneg hm.le (pow_nonneg hκ.1.le k)))
  have hsum_min : ∀ N : ℕ,
      ∑ k ∈ range N, min 1 (m * κ ^ k) ≤ (n₀ : ℝ) + (1 - κ)⁻¹ := by
    intro N
    have hle_split : ∀ k : ℕ,
        min 1 (m * κ ^ k) ≤ if k < n₀ then (1 : ℝ) else κ ^ (k - n₀) := by
      intro k
      split_ifs with hk
      · exact min_le_left _ _
      · have hk_ge : n₀ ≤ k := le_of_not_gt hk
        have hpow_split : m * κ ^ k = (m * κ ^ n₀) * κ ^ (k - n₀) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk_ge]
        calc min 1 (m * κ ^ k) ≤ m * κ ^ k := min_le_right _ _
          _ = (m * κ ^ n₀) * κ ^ (k - n₀) := hpow_split
          _ ≤ 1 * κ ^ (k - n₀) := mul_le_mul_of_nonneg_right hmκ_le1 (pow_nonneg hκ.1.le _)
          _ = κ ^ (k - n₀) := one_mul _
    calc ∑ k ∈ range N, min 1 (m * κ ^ k)
        ≤ ∑ k ∈ range N, (if k < n₀ then (1 : ℝ) else κ ^ (k - n₀)) :=
          sum_le_sum fun k _ ↦ hle_split k
      _ ≤ ∑ k ∈ range (max N n₀), (if k < n₀ then (1 : ℝ) else κ ^ (k - n₀)) := by
          refine sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left N n₀)) fun k _ _ ↦ ?_
          split_ifs
          · exact zero_le_one
          · exact pow_nonneg hκ.1.le _
      _ = ∑ k ∈ range n₀, (1 : ℝ) + ∑ j ∈ range (max N n₀ - n₀), κ ^ j := by
          have hdisj : range (max N n₀) = range n₀ ∪ Ico n₀ (max N n₀) := by
            ext k
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            omega
          have hdisj_sets : Disjoint (range n₀) (Ico n₀ (max N n₀)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            have hlt1 : k < n₀ := Finset.mem_range.mp hk1
            have hle2 : n₀ ≤ k := (Finset.mem_Ico.mp hk2).1
            omega
          rw [hdisj, sum_union hdisj_sets]
          congr 1
          · refine sum_congr rfl fun k hk ↦ ?_
            simp [Finset.mem_range.mp hk]
          · have hIco : ∑ k ∈ Ico n₀ (max N n₀), (if k < n₀ then (1 : ℝ) else κ ^ (k - n₀)) =
                ∑ k ∈ Ico n₀ (max N n₀), κ ^ (k - n₀) := by
              refine sum_congr rfl fun k hk ↦ ?_
              simp [not_lt.mpr (Finset.mem_Ico.mp hk).1]
            rw [hIco]
            refine sum_nbij' (fun k ↦ k - n₀) (fun j ↦ n₀ + j) ?_ ?_ ?_ ?_ ?_
            · intro k hk
              have hmem := Finset.mem_Ico.mp hk
              exact Finset.mem_range.mpr (by omega)
            · intro j hj
              have hmem := Finset.mem_range.mp hj
              exact Finset.mem_Ico.mpr ⟨Nat.le_add_right n₀ j, by omega⟩
            · intro k hk
              exact Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1
            · intro j _
              exact Nat.add_sub_cancel_left n₀ j
            · intro k _
              rfl
      _ ≤ (n₀ : ℝ) + (1 - κ)⁻¹ := by
          have h1 : ∑ k ∈ range n₀, (1 : ℝ) = (n₀ : ℝ) := by simp
          have h2 : ∑ j ∈ range (max N n₀ - n₀), κ ^ j ≤ (1 - κ)⁻¹ := by
            rw [geom_sum_eq hκ.2.ne]
            have hle : (κ ^ (max N n₀ - n₀) - 1) / (κ - 1) =
                (1 - κ ^ (max N n₀ - n₀)) / (1 - κ) := by
              field_simp [hone_sub_pos.ne', sub_ne_zero.mpr hκ.2.ne]
              ring
            rw [hle, div_le_iff₀ hone_sub_pos, inv_mul_cancel₀ hone_sub_pos.ne']
            linarith [pow_nonneg hκ.1.le (max N n₀ - n₀)]
          exact add_le_add h1.le h2
  have hbound_N : ∀ N : ℕ,
      tvDistVec ν ν' ≤ m * κ ^ N +
        ((max (0 : ℝ) (ceilVal : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P')) := by
    intro N
    have hP_mixN : tvDistVec (ν' ᵥ* P ^ N) ν ≤ m * κ ^ N := by
      have hcoord : ∀ j : X, (ν' ᵥ* P ^ N) j - ν j = ∑ x : X, ν' x * ((P ^ N) x j - ν j) := by
        intro j
        calc (ν' ᵥ* P ^ N) j - ν j
            = ∑ x : X, ν' x * (P ^ N) x j - (∑ x : X, ν' x) * ν j := by
              rw [hν'_prob.sum_eq_one, one_mul]; rfl
          _ = ∑ x : X, ν' x * ((P ^ N) x j - ν j) := by
              rw [sum_mul, ← sum_sub_distrib]
              exact sum_congr rfl fun x _ ↦ by ring
      rw [tvDistVec_apply]
      have hsum : ∑ j : X, |(ν' ᵥ* P ^ N) j - ν j| ≤ 2 * (m * κ ^ N) := by
        calc ∑ j : X, |(ν' ᵥ* P ^ N) j - ν j|
            = ∑ j : X, |∑ x : X, ν' x * ((P ^ N) x j - ν j)| :=
              sum_congr rfl fun j _ ↦ by rw [hcoord j]
          _ ≤ ∑ j : X, ∑ x : X, |ν' x * ((P ^ N) x j - ν j)| :=
              sum_le_sum fun j _ ↦ abs_sum_le_sum_abs _ _
          _ = ∑ x : X, ν' x * ∑ j : X, |(P ^ N) x j - ν j| := by
              rw [sum_comm]
              refine sum_congr rfl fun x _ ↦ ?_
              rw [mul_sum]
              exact sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hν'_prob.nonneg x)]
          _ ≤ ∑ x : X, ν' x * (2 * (m * κ ^ N)) := by
              refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hν'_prob.nonneg x)
              have hx := hmix x N
              rw [tvDistVec_apply] at hx
              linarith
          _ = 2 * (m * κ ^ N) := by rw [← sum_mul, hν'_prob.sum_eq_one, one_mul]
      linarith
    have hdiffN : tvDistVec (ν' ᵥ* P ^ N) ν' ≤
        ((max (0 : ℝ) (ceilVal : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P')) := by
      rw [tvDistVec_comm, tvDistVec_apply]
      have hsum_tele : ∑ j : X, |ν' j - (ν' ᵥ* P ^ N) j| ≤
          ∑ k ∈ range N, ∑ j : X, |(w ᵥ* P ^ k) j| := by
        calc ∑ j : X, |ν' j - (ν' ᵥ* P ^ N) j|
            = ∑ j : X, |∑ k ∈ range N, (w ᵥ* P ^ k) j| := by
              refine sum_congr rfl fun j _ ↦ ?_
              have hj := congrFun (htele N) j
              simp only [Pi.sub_apply, Finset.sum_apply] at hj
              rw [hj]
          _ ≤ ∑ j : X, ∑ k ∈ range N, |(w ᵥ* P ^ k) j| :=
              sum_le_sum fun j _ ↦ abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ range N, ∑ j : X, |(w ᵥ* P ^ k) j| := sum_comm
      calc (1 / 2 : ℝ) * ∑ j : X, |ν' j - (ν' ᵥ* P ^ N) j|
          ≤ (1 / 2 : ℝ) * ∑ k ∈ range N, ∑ j : X, |(w ᵥ* P ^ k) j| :=
            mul_le_mul_of_nonneg_left hsum_tele (by norm_num)
        _ = ∑ k ∈ range N, (1 / 2 : ℝ) * ∑ j : X, |(w ᵥ* P ^ k) j| := mul_sum ..
        _ ≤ ∑ k ∈ range N, min 1 (m * κ ^ k) * matInfNorm (P - P') :=
            sum_le_sum fun k _ ↦ hwk_norm k
        _ = (∑ k ∈ range N, min 1 (m * κ ^ k)) * matInfNorm (P - P') := (sum_mul ..).symm
        _ ≤ ((n₀ : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P') :=
            mul_le_mul_of_nonneg_right (hsum_min N) (matInfNorm_nonneg (P - P'))
        _ = (max (0 : ℝ) (ceilVal : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P') := by
            rw [hn₀_cast]
    have htri := tvDistVec_triangle (ν ᵥ* P ^ N) (ν' ᵥ* P ^ N) ν'
    rw [hν_stat_pow N, tvDistVec_comm ν (ν' ᵥ* P ^ N)] at htri
    exact htri.trans (add_le_add hP_mixN hdiffN)
  have htend : Tendsto (fun N : ℕ ↦ m * κ ^ N) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hκ.1.le hκ.2
    simpa using tendsto_const_nhds.mul h0
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds heps_pos)).exists
  have hbd := hbound_N N
  dsimp only [eps] at hN
  linarith

/-- Concrete 2-state Markov chain counterexample showing why the unguarded expression
$\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1}$
in `\label{lem:perturbated-chain-stationary-diff}` (`manuscript.tex`, line 1092) can underestimate
$d_{\mathrm{TV}}(\nu, \tilde\nu)$ when $m < 1$:
with $P = \begin{pmatrix} 19/20 & 1/20 \\ 1/20 & 19/20 \end{pmatrix}$,
$\tilde P = \begin{pmatrix} 24/25 & 1/25 \\ 3/50 & 47/50 \end{pmatrix}$,
$m = 1/2$, $\kappa = 9/10$, we have $d_{\mathrm{TV}}((P^t)_x, \nu) = \frac{1}{2}(9/10)^t$ for all
$x, t$, $\lceil \log_{9/10}(2) \rceil = -6$, and the raw multiplier gives
$(-6 + 10) \|P - \tilde P\|_\infty = 4 \cdot \frac{1}{50} = \frac{2}{25} < \frac{1}{10} =
d_{\mathrm{TV}}(\nu, \tilde\nu)$. -/
theorem mitrophanov_raw_counterexample :
    ∃ (P P' : Matrix (Fin 2) (Fin 2) ℝ) (ν ν' : Fin 2 → ℝ) (m κ : ℝ),
      IsStochasticMatrix P ∧ IsStochasticMatrix P' ∧
      IsProbDist ν ∧ IsProbDist ν' ∧
      IsStationaryMeasure P ν ∧ IsStationaryMeasure P' ν' ∧
      0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x : Fin 2, ∀ t : ℕ, tvDistVec ((P ^ t) x) ν ≤ m * κ ^ t) ∧
      ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹) * matInfNorm (P - P') <
        tvDistVec ν ν' := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 19 / 20 else 1 / 20
  let P' : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 24 / 25 else 1 / 25)
      else (if j = 0 then 3 / 50 else 47 / 50)
  let ν : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ν' : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 5 else 2 / 5
  have hP : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P], fun i ↦ ?_⟩
    fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hP' : IsStochasticMatrix P' := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P'], fun i ↦ ?_⟩
    fin_cases i <;> norm_num [P', Fin.sum_univ_two]
  have hν_prob : IsProbDist ν := ⟨fun _ ↦ by norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hν'_prob : IsProbDist ν' :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [ν'], by norm_num [ν', Fin.sum_univ_two]⟩
  have hν_stat : IsStationaryMeasure P ν := by
    ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, P, ν, Fin.sum_univ_two]
  have hν'_stat : IsStationaryMeasure P' ν' := by
    ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, P', ν', Fin.sum_univ_two]
  have hpow : ∀ t : ℕ, ∀ i j : Fin 2,
      (P ^ t) i j = 1 / 2 + (if i = j then (1 / 2 : ℝ) else -1 / 2) * (9 / 10 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    | succ t ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih i 0, ih i 1]
      fin_cases i <;> fin_cases j <;> norm_num [P, pow_succ] <;> ring
  have hmix : ∀ x : Fin 2, ∀ t : ℕ, tvDistVec ((P ^ t) x) ν ≤ (1 / 2 : ℝ) * (9 / 10 : ℝ) ^ t := by
    intro x t
    rw [tvDistVec_apply, Fin.sum_univ_two, hpow t x 0, hpow t x 1]
    fin_cases x <;> norm_num [ν] <;> linarith
  refine ⟨P, P', ν, ν', 1 / 2, 9 / 10, hP, hP', hν_prob, hν'_prob, hν_stat, hν'_stat,
    by norm_num, ⟨by norm_num, by norm_num⟩, hmix, ?_⟩
  have hmat : matInfNorm (P - P') = 1 / 50 := by
    rw [matInfNorm_def]
    have hr0 : (∑ j : Fin 2, |(P - P') 0 j|) = 1 / 50 := by
      simp [Fin.sum_univ_two, P, P']; norm_num
    have hr1 : (∑ j : Fin 2, |(P - P') 1 j|) = 1 / 50 := by
      simp [Fin.sum_univ_two, P, P']; norm_num
    have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ ∑ j : Fin 2, |(P - P') i j|) =
        max (∑ j : Fin 2, |(P - P') 0 j|) (∑ j : Fin 2, |(P - P') 1 j|) := by
      exact le_antisymm
        (Finset.sup'_le _ _ fun i _ ↦ by
          fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
        (max_le (Finset.le_sup' (fun i ↦ ∑ j : Fin 2, |(P - P') i j|) (Finset.mem_univ 0))
          (Finset.le_sup' (fun i ↦ ∑ j : Fin 2, |(P - P') i j|) (Finset.mem_univ 1)))
    rw [hsup, hr0, hr1, max_self]
  have htv : tvDistVec ν ν' = 1 / 10 := by
    rw [tvDistVec_apply, Fin.sum_univ_two]
    norm_num [ν, ν']
  have hceil_le : Int.ceil (Real.log (1 / 2 : ℝ)⁻¹ / Real.log (9 / 10 : ℝ)) ≤ (-6 : ℤ) := by
    rw [Int.ceil_le]
    have hlogκ_neg : Real.log (9 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [div_le_iff_of_neg hlogκ_neg]
    have h1 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h1]
    have heq_mul : ((-6 : ℤ) : ℝ) * Real.log (9 / 10 : ℝ) = Real.log ((10 / 9 : ℝ) ^ 6) := by
      rw [Int.cast_neg, Int.cast_ofNat, ← Real.log_rpow (by norm_num : (0 : ℝ) < 9 / 10)]
      have hpow : (9 / 10 : ℝ) ^ (-6 : ℝ) = (10 / 9 : ℝ) ^ 6 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
        norm_num
      rw [hpow]
    rw [heq_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hceil_real : (Int.ceil (Real.log (1 / 2 : ℝ)⁻¹ / Real.log (9 / 10 : ℝ)) : ℝ) ≤ -6 := by
    exact_mod_cast hceil_le
  have hone_sub : (1 - (9 / 10 : ℝ))⁻¹ = 10 := by norm_num
  rw [hmat, htv, hone_sub]
  nlinarith

end MitrophanovPerturbation

end Papers.arxiv_2512_24056

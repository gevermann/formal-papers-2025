module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Steven D Miller,
"The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes", arXiv:2502.16859 (v1),
https://arxiv.org/abs/2502.16859. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Binomial
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Shannon Informational Entropy for Stochastic Binary Games

Formalization of Section 2.1 ("Shannon informational entropy") of Steven D Miller,
*The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes* (`arXiv:2502.16859v1`,
`KELLYBINARYFINAL.tex`, lines 242–321), proved under standard Lean axioms.

We formalize the two-outcome binary game entropy $\mathscr{H}(p, q) = -p \log p - q \log q$,
connect it to `Real.binEntropy` and `InformationTheory.shannonEntropy` on the $\pm 1$ Bernoulli
measure `Ber(1, -1, p)`, establish strict concavity, the unique global maximum $\log 2$ at
$p = q = 1/2$, the critical-point derivative identity $\frac{d}{dp}\mathscr{H}(p, 1 - p) =
\log\frac{1 - p}{p}$, and the deterministic zero-entropy boundary characterizations, and analyze
the discrete Shannon entropy of the binomial win-count and loss-count distributions `Bin(N, p)` and
`Bin(N, unitInterval.symm p)`.

## Main declarations

- `binaryGameEntropy`: two-argument binary game entropy
  $\mathscr{H}(p, q) = -p \log p - q \log q$, with `binaryGameEntropy_one_sub`,
  `binaryGameEntropy_symm`, and `shannonEntropy_bernoulliMeasure_pm_one`.
- `strictConcaveOn_binaryGameEntropy`, `binaryGameEntropy_half`, `binaryGameEntropy_le_log_two`,
  `binaryGameEntropy_eq_log_two_iff`, `hasDerivAt_binaryGameEntropy_one_sub`,
  `log_one_sub_div_eq_zero_iff`, `binaryGameEntropy_one_sub_eq_zero_iff`: concavity, unique
  maximizer at $p = 1/2$, interior derivative, and deterministic boundary characterizations.
- `binomialShannonEntropy`: real-valued discrete Shannon entropy of `Bin(N, p)`,
  with `shannonEntropy_binomial`, `binomialShannonEntropy_symm`,
  `binomialShannonEntropy_eq_three_sums`, `binomialShannonEntropy_symm_eq_three_sums`, and
  `binomialShannonEntropy_eq_neg_sum_log_choose_add_mul_binEntropy`.
- `binomialShannonEntropy_one`, `binomialShannonEntropy_zero`,
  `shannonEntropy_binomial_one`, `shannonEntropy_binomial_zero`,
  `binomialShannonEntropy_one_trial`, `binomialShannonEntropy_one_trial_eq_binaryGameEntropy`:
  deterministic ($p = 1$ and $p = 0$) and single-trial ($N = 1$) specializations.
- `errata_lem_2_8_exponent_typo`, `errata_lem_2_8_exponent_typo_three_fifths`,
  `errata_lem_2_8_loss_typo`, `errata_lem_2_8_loss_typo_three_fifths`: statement discrepancy
  witnesses for the literal three-sum displays in `arXiv:2502.16859v1`.

## Source correspondence

In `KELLYBINARYFINAL.tex` (`arXiv:2502.16859v1`, Section 2.1):
- Definition 2.6 (`KELLYBINARYFINAL.tex:244-255`, eqs. (2.25)–(2.26)):
  `binaryGameEntropy`, `binaryGameEntropy_def`, `binaryGameEntropy_eq_negMulLog_add`,
  `binaryGameEntropy_one_sub`, `binaryGameEntropy_symm`, `shannonEntropy_bernoulliMeasure_pm_one`.
- Lemma 2.7 (`KELLYBINARYFINAL.tex:256-278`, eqs. (2.27)–(2.30)):
  `strictConcaveOn_binaryGameEntropy`, `binaryGameEntropy_half`, `binaryGameEntropy_le_log_two`,
  `binaryGameEntropy_eq_log_two_iff`, `hasDerivAt_binaryGameEntropy_one_sub`,
  `deriv_binaryGameEntropy_one_sub`, `log_one_sub_div_eq_zero_iff`,
  `deriv_binaryGameEntropy_one_sub_eq_zero_iff`, `binaryGameEntropy_one_zero`,
  `binaryGameEntropy_zero_one`, `binaryGameEntropy_one_sub_eq_zero_iff`.
- Lemma 2.8 (`KELLYBINARYFINAL.tex:279-307`, eqs. (2.31)–(2.34)):
  `binomialShannonEntropy`, `binomialShannonEntropy_def`, `binomialShannonEntropy_nonneg`,
  `shannonEntropy_binomial`, `binomialShannonEntropy_symm`, `binomialShannonEntropy_eq_three_sums`,
  `binomialShannonEntropy_symm_eq_three_sums`,
  `binomialShannonEntropy_eq_neg_sum_log_choose_add_mul_binEntropy`.
- Corollary 2.9 (`KELLYBINARYFINAL.tex:308-311`):
  `binomialShannonEntropy_one`, `binomialShannonEntropy_zero`, `shannonEntropy_binomial_one`,
  `shannonEntropy_binomial_zero`.
- Corollary 2.10 (`KELLYBINARYFINAL.tex:312-321`, eq. (2.35)):
  `binomialShannonEntropy_one_trial`, `binomialShannonEntropy_one_trial_eq_binaryGameEntropy`,
  `shannonEntropy_binomial_one_trial`.
-/

@[expose] public section

namespace Papers.arxiv_2502_16859

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

/-! ### Two-outcome binary game entropy -/

/-- Two-outcome Shannon informational entropy $\mathscr{H}(p, q) = -p \log p - q \log q$ (in nats)
associated with outcome probabilities $p$ and $q$. -/
noncomputable def binaryGameEntropy (p q : ℝ) : ℝ :=
  -p * Real.log p - q * Real.log q

/-- Definitional unfolding of `binaryGameEntropy`. -/
lemma binaryGameEntropy_def (p q : ℝ) :
    binaryGameEntropy p q = -p * Real.log p - q * Real.log q := rfl

/-- Decomposition of `binaryGameEntropy` as a sum of `Real.negMulLog` terms. -/
lemma binaryGameEntropy_eq_negMulLog_add (p q : ℝ) :
    binaryGameEntropy p q = Real.negMulLog p + Real.negMulLog q := by
  rw [binaryGameEntropy_def, Real.negMulLog, Real.negMulLog]
  ring

/-- Along $q = 1 - p$, `binaryGameEntropy p (1 - p)` coincides with `Real.binEntropy p`. -/
@[simp, grind =]
theorem binaryGameEntropy_one_sub (p : ℝ) :
    binaryGameEntropy p (1 - p) = Real.binEntropy p := by
  rw [binaryGameEntropy_eq_negMulLog_add, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Symmetry of `binaryGameEntropy` in its two probability arguments. -/
theorem binaryGameEntropy_symm (p q : ℝ) :
    binaryGameEntropy p q = binaryGameEntropy q p := by
  rw [binaryGameEntropy_def, binaryGameEntropy_def]
  ring

/-- Discrete Shannon entropy of the $\pm 1$-valued Bernoulli game law `Ber((1 : ℝ), (-1 : ℝ), p)`
equals `ENNReal.ofReal (Real.binEntropy p)`. -/
theorem shannonEntropy_bernoulliMeasure_pm_one (p : unitInterval) :
    InformationTheory.shannonEntropy (Ber((1 : ℝ), (-1 : ℝ), p)) =
      ENNReal.ofReal (Real.binEntropy p) := by
  rw [InformationTheory.shannonEntropy_def,
    tsum_eq_sum (s := ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ))]
  · have hne : (1 : ℝ) ≠ (-1 : ℝ) := by norm_num
    have hx1 : (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := Set.mem_singleton 1
    have hy1 : (-1 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by simp [Ne.symm hne]
    have hx2 : (1 : ℝ) ∉ ({(-1 : ℝ)} : Set ℝ) := by simp [hne]
    have hy2 : (-1 : ℝ) ∈ ({(-1 : ℝ)} : Set ℝ) := Set.mem_singleton (-1)
    rw [Finset.sum_pair hne,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) hx1 hy1,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) hx2 hy2,
      ← ENNReal.ofReal_add
        (Real.negMulLog_nonneg p.2.1 p.2.2)
        (Real.negMulLog_nonneg (sub_nonneg.2 p.2.2) (sub_le_self _ p.2.1)),
      ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hx1 : (1 : ℝ) ∉ ({x} : Set ℝ) := by simp [Ne.symm hx.1]
    have hy1 : (-1 : ℝ) ∉ ({x} : Set ℝ) := by simp [Ne.symm hx.2]
    rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton _) hx1 hy1,
      Real.negMulLog_zero, ENNReal.ofReal_zero]

/-! ### Concavity, unique maximum at a fair game, and boundary values -/

/-- The single-parameter binary game entropy `p ↦ binaryGameEntropy p (1 - p)` is strictly concave
on `[0, 1]`. -/
theorem strictConcaveOn_binaryGameEntropy :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p ↦ binaryGameEntropy p (1 - p)) := by
  simpa only [binaryGameEntropy_one_sub] using Real.strictConcave_binEntropy

/-- At a fair game $p = q = 1/2$, `binaryGameEntropy (1 / 2) (1 / 2)` equals $\log 2$. -/
theorem binaryGameEntropy_half :
    binaryGameEntropy (1 / 2) (1 / 2) = Real.log 2 := by
  have h : binaryGameEntropy (1 / 2) (1 / 2) = binaryGameEntropy (1 / 2) (1 - 1 / 2) := by
    congr 1
    ring
  rw [h, binaryGameEntropy_one_sub, one_div, Real.binEntropy_two_inv]

/-- For every $p \in \mathbb{R}$, `binaryGameEntropy p (1 - p) ≤ Real.log 2`. -/
theorem binaryGameEntropy_le_log_two (p : ℝ) :
    binaryGameEntropy p (1 - p) ≤ Real.log 2 := by
  rw [binaryGameEntropy_one_sub]
  exact Real.binEntropy_le_log_two

/-- `binaryGameEntropy p (1 - p)` attains its global upper bound $\log 2$ if and only if
$p = 1/2$. -/
theorem binaryGameEntropy_eq_log_two_iff (p : ℝ) :
    binaryGameEntropy p (1 - p) = Real.log 2 ↔ p = 1 / 2 := by
  rw [binaryGameEntropy_one_sub, Real.binEntropy_eq_log_two, one_div]

/-- For every interior probability $p \in (0, 1)$, `x ↦ binaryGameEntropy x (1 - x)` has derivative
$\log\frac{1 - p}{p}$ at $p$. -/
theorem hasDerivAt_binaryGameEntropy_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ binaryGameEntropy x (1 - x)) (Real.log ((1 - p) / p)) p := by
  have hfun : (fun x ↦ binaryGameEntropy x (1 - x)) = Real.binEntropy :=
    funext binaryGameEntropy_one_sub
  rw [hfun, Real.log_div (sub_pos.2 hp.2).ne' hp.1.ne']
  exact Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne

/-- On the open interval $(0, 1)$, the derivative of `x ↦ binaryGameEntropy x (1 - x)` at $p$ is
$\log\frac{1 - p}{p}$. -/
theorem deriv_binaryGameEntropy_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun x ↦ binaryGameEntropy x (1 - x)) p = Real.log ((1 - p) / p) :=
  (hasDerivAt_binaryGameEntropy_one_sub hp).deriv

/-- For $p \in (0, 1)$, the log-odds $\log\frac{1 - p}{p}$ vanishes if and only if $p = 1/2$. -/
theorem log_one_sub_div_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((1 - p) / p) = 0 ↔ p = 1 / 2 := by
  have hq : 0 < 1 - p := sub_pos.2 hp.2
  have hpos : 0 < (1 - p) / p := div_pos hq hp.1
  rw [Real.log_eq_zero, or_iff_right hpos.ne', or_iff_left (by linarith : (1 - p) / p ≠ -1),
    div_eq_one_iff_eq hp.1.ne']
  constructor <;> intro h <;> linarith

/-- For $p \in (0, 1)$, the derivative of `x ↦ binaryGameEntropy x (1 - x)` at $p$ vanishes if and
only if $p = 1/2$. -/
theorem deriv_binaryGameEntropy_one_sub_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun x ↦ binaryGameEntropy x (1 - x)) p = 0 ↔ p = 1 / 2 := by
  rw [deriv_binaryGameEntropy_one_sub hp, log_one_sub_div_eq_zero_iff hp]

/-- Deterministic win certainty ($p = 1, q = 0$) has zero binary game entropy. -/
@[simp, grind =]
theorem binaryGameEntropy_one_zero : binaryGameEntropy 1 0 = 0 := by
  simp [binaryGameEntropy_def]

/-- Deterministic loss certainty ($p = 0, q = 1$) has zero binary game entropy. -/
@[simp, grind =]
theorem binaryGameEntropy_zero_one : binaryGameEntropy 0 1 = 0 := by
  simp [binaryGameEntropy_def]

/-- For $p \in [0, 1]$, `binaryGameEntropy p (1 - p) = 0` if and only if $p = 0$ or $p = 1$. -/
theorem binaryGameEntropy_one_sub_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binaryGameEntropy p (1 - p) = 0 ↔ p = 0 ∨ p = 1 := by
  rw [binaryGameEntropy_one_sub]
  obtain rfl | hp₀ := hp.1.eq_or_lt
  · simp
  obtain rfl | hp₁ := hp.2.eq_or_lt
  · simp
  simpa [hp₀.ne', hp₁.ne] using (Real.binEntropy_pos hp₀ hp₁).ne'

/-! ### Binomial Shannon entropy, three-sum expansion, and discrepancy analysis -/

/-- Real-valued discrete Shannon entropy of the binomial distribution `Bin(N, p)` over `N`
independent Bernoulli trials with win probability `p`. -/
noncomputable def binomialShannonEntropy (N : ℕ) (p : unitInterval) : ℝ :=
  ∑ α ∈ Finset.range (N + 1), Real.negMulLog (Bin(N, p).real {α})

/-- Definitional unfolding of `binomialShannonEntropy`. -/
lemma binomialShannonEntropy_def (N : ℕ) (p : unitInterval) :
    binomialShannonEntropy N p =
      ∑ α ∈ Finset.range (N + 1), Real.negMulLog (Bin(N, p).real {α}) := rfl

private lemma binomial_measureReal_singleton_le_one (N α : ℕ) (p : unitInterval) :
    Bin(N, p).real {α} ≤ 1 := by
  have h := measureReal_mono (μ := Bin(N, p)) (Set.subset_univ ({α} : Set ℕ))
  rwa [probReal_univ] at h

/-- The real-valued discrete Shannon entropy of `Bin(N, p)` is nonnegative. -/
theorem binomialShannonEntropy_nonneg (N : ℕ) (p : unitInterval) :
    0 ≤ binomialShannonEntropy N p :=
  Finset.sum_nonneg fun α _ ↦
    Real.negMulLog_nonneg measureReal_nonneg (binomial_measureReal_singleton_le_one N α p)

/-- Extended discrete Shannon entropy `InformationTheory.shannonEntropy Bin(N, p)` equals
`ENNReal.ofReal (binomialShannonEntropy N p)`. -/
theorem shannonEntropy_binomial (N : ℕ) (p : unitInterval) :
    InformationTheory.shannonEntropy Bin(N, p) =
      ENNReal.ofReal (binomialShannonEntropy N p) := by
  rw [InformationTheory.shannonEntropy_def, tsum_eq_sum (s := Finset.range (N + 1)),
    binomialShannonEntropy_def, ENNReal.ofReal_sum_of_nonneg]
  · intro α _
    exact Real.negMulLog_nonneg measureReal_nonneg (binomial_measureReal_singleton_le_one N α p)
  · intro α hα
    have hgt : N < α := Nat.lt_of_not_ge fun hle ↦ hα (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul,
      Real.negMulLog_zero, ENNReal.ofReal_zero]

/-- Symmetry of binomial Shannon entropy under replacing `p` by `unitInterval.symm p` ($q = 1 - p$),
reflecting that the win count $U \sim \mathrm{Bin}(N, p)$ and loss count
$V = N - U \sim \mathrm{Bin}(N, 1 - p)$ have equal Shannon entropies. -/
@[simp, grind =]
theorem binomialShannonEntropy_symm (N : ℕ) (p : unitInterval) :
    binomialShannonEntropy N (unitInterval.symm p) = binomialShannonEntropy N p := by
  rw [binomialShannonEntropy_def, binomialShannonEntropy_def,
    ← Finset.sum_range_reflect (fun α ↦ Real.negMulLog (Bin(N, p).real {α})) (N + 1)]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hle : β ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hβ)
  have hsub : N + 1 - 1 - β = N - β := Nat.succ_sub_one N ▸ rfl
  rw [hsub, binomial_real_singleton, binomial_real_singleton, unitInterval.coe_symm_eq,
    sub_sub_cancel, Nat.choose_symm hle, Nat.sub_sub_self hle]
  ring_nf

private lemma sum_binomial_prob (N : ℕ) (p : ℝ) :
    ∑ α ∈ Finset.range (N + 1), (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α) = 1 := by
  have h := (add_pow p (1 - p) N).symm
  rw [add_sub_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans h
  ring

private lemma sum_binomial_mul_index (N : ℕ) (p : ℝ) :
    ∑ α ∈ Finset.range (N + 1),
        (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α) * (α : ℝ) = (N : ℝ) * p := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    calc
      ∑ x ∈ Finset.range (n + 1),
          ((n + 1).choose (x + 1) : ℝ) * p ^ (x + 1) * (1 - p) ^ (n + 1 - (x + 1)) *
            ((x + 1 : ℕ) : ℝ)
        = ∑ x ∈ Finset.range (n + 1),
            ((n + 1 : ℝ) * p) * ((n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hch : (((n + 1).choose (x + 1) : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (n.choose x : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n x).symm
          rw [Nat.succ_sub_succ_eq_sub, pow_succ]
          push_cast at hch ⊢
          linear_combination p * p ^ x * (1 - p) ^ (n - x) * hch
      _ = ((n + 1 : ℝ) * p) *
            ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) := by
          rw [Finset.mul_sum]
      _ = ((n + 1 : ℕ) : ℝ) * p := by
          rw [sum_binomial_prob, mul_one, Nat.cast_add, Nat.cast_one]

private lemma sum_binomial_mul_sub_index (N : ℕ) (p : ℝ) :
    ∑ α ∈ Finset.range (N + 1),
        (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α) * ((N - α : ℕ) : ℝ) =
      (N : ℝ) * (1 - p) := by
  have hsplit :
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α) * ((N - α : ℕ) : ℝ) =
        (N : ℝ) * (∑ α ∈ Finset.range (N + 1), (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α)) -
          ∑ α ∈ Finset.range (N + 1),
            (N.choose α : ℝ) * p ^ α * (1 - p) ^ (N - α) * (α : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hle : α ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hα)
    rw [Nat.cast_sub hle]
    ring
  rw [hsplit, sum_binomial_prob, sum_binomial_mul_index]
  ring

/-- Three-sum decomposition of `binomialShannonEntropy N p` for $0 < p < 1$, expanding
$\log\bigl(\binom{N}{\alpha} p^\alpha (1 - p)^{N - \alpha}\bigr)$ into its binomial-coefficient,
win-exponent $\alpha \log p$, and loss-exponent $(N - \alpha) \log(1 - p)$ contributions. -/
theorem binomialShannonEntropy_eq_three_sums (N : ℕ) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    binomialShannonEntropy N p =
      -(∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * Real.log (N.choose α))
      - (∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((α : ℝ) * Real.log (p : ℝ)))
      - (∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ)))) := by
  have hq₀ : 0 < 1 - (p : ℝ) := sub_pos.2 hp₁
  rw [binomialShannonEntropy_def]
  have hterm :
      ∀ α ∈ Finset.range (N + 1),
        Real.negMulLog (Bin(N, p).real {α}) =
          -((N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * Real.log (N.choose α)) -
            ((N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
              ((α : ℝ) * Real.log (p : ℝ))) -
            ((N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
              (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ)))) := by
    intro α hα
    have hle : α ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hα)
    have hch : (0 : ℝ) < (N.choose α : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hle)
    have hpa : (p : ℝ) ^ α ≠ 0 := pow_ne_zero α hp₀.ne'
    have hqa : (1 - (p : ℝ)) ^ (N - α) ≠ 0 := pow_ne_zero (N - α) hq₀.ne'
    rw [binomial_real_singleton, Real.negMulLog,
      Real.log_mul (mul_ne_zero hch.ne' hpa) hqa, Real.log_mul hch.ne' hpa,
      Real.log_pow, Real.log_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]

/-- Symmetric three-sum decomposition of the loss-count binomial entropy
`binomialShannonEntropy N (unitInterval.symm p)` for $0 < p < 1$, expressed in terms of the loss
probability $q = 1 - p$ and win probability $1 - q = p$. -/
theorem binomialShannonEntropy_symm_eq_three_sums (N : ℕ) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    binomialShannonEntropy N (unitInterval.symm p) =
      -(∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) * Real.log (N.choose β))
      - (∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            ((β : ℝ) * Real.log (1 - (p : ℝ))))
      - (∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            (((N - β : ℕ) : ℝ) * Real.log (p : ℝ))) := by
  have hsymm₀ : 0 < (unitInterval.symm p : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.2 hp₁
  have hsymm₁ : (unitInterval.symm p : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  simpa only [unitInterval.coe_symm_eq, sub_sub_cancel] using
    binomialShannonEntropy_eq_three_sums N hsymm₀ hsymm₁

/-- Simplified closed-sum representation of `binomialShannonEntropy N p` valid for all
$p \in [0, 1]$: separating out the expectation of the Bernoulli log-probabilities yields
$-\sum_{\alpha = 0}^N \binom{N}{\alpha} p^\alpha (1 - p)^{N - \alpha} \log \binom{N}{\alpha} +
N \, h_{\mathrm{bin}}(p)$. -/
theorem binomialShannonEntropy_eq_neg_sum_log_choose_add_mul_binEntropy (N : ℕ)
    (p : unitInterval) :
    binomialShannonEntropy N p =
      -(∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * Real.log (N.choose α)) +
        (N : ℝ) * Real.binEntropy (p : ℝ) := by
  obtain hp₀ | hp₀ := p.2.1.eq_or_lt
  · have hpz : p = 0 := Subtype.ext hp₀.symm
    subst hpz
    have hc0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [binomialShannonEntropy_def, hc0, Real.binEntropy_zero, mul_zero, add_zero]
    have hsum1 : ∑ α ∈ Finset.range (N + 1), Real.negMulLog (Bin(N, 0).real {α}) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rcases eq_or_ne α 0 with rfl | hα
      · simp
      · simp [binomial_real_singleton, zero_pow hα]
    have hsum2 :
        ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (0 : ℝ) ^ α * (1 - 0) ^ (N - α) * Real.log (N.choose α) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rcases eq_or_ne α 0 with rfl | hα
      · simp
      · simp [zero_pow hα]
    rw [hsum1, hsum2, neg_zero]
  obtain hp₁ | hp₁ := p.2.2.eq_or_lt
  · have hpo : p = 1 := Subtype.ext hp₁
    subst hpo
    have hc1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [binomialShannonEntropy_def, hc1, Real.binEntropy_one, mul_zero, add_zero]
    have hsum1 : ∑ α ∈ Finset.range (N + 1), Real.negMulLog (Bin(N, 1).real {α}) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hle : α ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hα)
      rcases hle.eq_or_lt with rfl | hlt
      · simp
      · simp [binomial_real_singleton, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    have hsum2 :
        ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (1 : ℝ) ^ α * (1 - 1) ^ (N - α) * Real.log (N.choose α) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hle : α ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hα)
      rcases hle.eq_or_lt with rfl | hlt
      · simp
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    rw [hsum1, hsum2, neg_zero]
  rw [binomialShannonEntropy_eq_three_sums N hp₀ hp₁]
  have hs2 :
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((α : ℝ) * Real.log (p : ℝ)) =
        (N : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((α : ℝ) * Real.log (p : ℝ))
        = (∑ α ∈ Finset.range (N + 1),
            (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * (α : ℝ)) *
              Real.log (p : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by rw [sum_binomial_mul_index]
  have hs3 :
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ))) =
        (N : ℝ) * (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) := by
    calc
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ)))
        = (∑ α ∈ Finset.range (N + 1),
            (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((N - α : ℕ) : ℝ)) *
              Real.log (1 - (p : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) := by rw [sum_binomial_mul_sub_index]
  rw [hs2, hs3, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

/-- Exact difference between the three-sum expression with $\alpha \log(1 - p)$ in the third sum
and `binomialShannonEntropy N p` for $0 < p < 1$: the discrepancy equals
$-N (2p - 1) \log(1 - p)$. -/
theorem binomialShannonEntropy_sub_eq_231_rhs (N : ℕ) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (-(∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * Real.log (N.choose α))
      - (∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((α : ℝ) * Real.log (p : ℝ)))
      - (∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            ((α : ℝ) * Real.log (1 - (p : ℝ))))) -
        binomialShannonEntropy N p =
      -(N : ℝ) * (2 * (p : ℝ) - 1) * Real.log (1 - (p : ℝ)) := by
  rw [binomialShannonEntropy_eq_three_sums N hp₀ hp₁]
  have h1 :
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            ((α : ℝ) * Real.log (1 - (p : ℝ))) =
        (N : ℝ) * (p : ℝ) * Real.log (1 - (p : ℝ)) := by
    calc
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            ((α : ℝ) * Real.log (1 - (p : ℝ)))
        = (∑ α ∈ Finset.range (N + 1),
            (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * (α : ℝ)) *
              Real.log (1 - (p : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (p : ℝ) * Real.log (1 - (p : ℝ)) := by rw [sum_binomial_mul_index]
  have h2 :
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ))) =
        (N : ℝ) * (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) := by
    calc
      ∑ α ∈ Finset.range (N + 1),
          (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
            (((N - α : ℕ) : ℝ) * Real.log (1 - (p : ℝ)))
        = (∑ α ∈ Finset.range (N + 1),
            (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((N - α : ℕ) : ℝ)) *
              Real.log (1 - (p : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) := by rw [sum_binomial_mul_sub_index]
  rw [h1, h2]
  ring

/-- For every trial count $N \ge 1$ and biased win probability $1/2 < p < 1$, replacing
$(N - \alpha) \log(1 - p)$ by $\alpha \log(1 - p)$ in the third sum of the binomial entropy
expansion yields a value strictly unequal to `binomialShannonEntropy N p`. -/
theorem errata_lem_2_8_exponent_typo {N : ℕ} (hN : 1 ≤ N) {p : unitInterval}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) :
    -(∑ α ∈ Finset.range (N + 1),
        (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * Real.log (N.choose α))
    - (∑ α ∈ Finset.range (N + 1),
        (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) * ((α : ℝ) * Real.log (p : ℝ)))
    - (∑ α ∈ Finset.range (N + 1),
        (N.choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (N - α) *
          ((α : ℝ) * Real.log (1 - (p : ℝ)))) ≠
      binomialShannonEntropy N p := by
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hdiff := binomialShannonEntropy_sub_eq_231_rhs N hp₀ hp_one
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hN))
  have hedge : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hlog : Real.log (1 - (p : ℝ)) < 0 := Real.log_neg (sub_pos.2 hp_one) (by linarith)
  have hprod : 0 < -(N : ℝ) * (2 * (p : ℝ) - 1) * Real.log (1 - (p : ℝ)) := by
    have hneg : (N : ℝ) * (2 * (p : ℝ) - 1) * Real.log (1 - (p : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hN_pos hedge) hlog
    linarith
  intro heq
  rw [heq, sub_self] at hdiff
  linarith

/-- Concrete specialization at $N = 1$ and $p = 3/5$ witnessing that the three-sum expression with
$\alpha \log(1 - p)$ in place of $(N - \alpha) \log(1 - p)$ does not equal
`binomialShannonEntropy 1 ⟨3 / 5, _⟩`. -/
theorem errata_lem_2_8_exponent_typo_three_fifths :
    let p : unitInterval := ⟨3 / 5, by constructor <;> norm_num⟩;
    -(∑ α ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (1 - α) *
          Real.log ((1 : ℕ).choose α))
    - (∑ α ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (1 - α) *
          ((α : ℝ) * Real.log (p : ℝ)))
    - (∑ α ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose α : ℝ) * (p : ℝ) ^ α * (1 - (p : ℝ)) ^ (1 - α) *
          ((α : ℝ) * Real.log (1 - (p : ℝ)))) ≠
      binomialShannonEntropy 1 p :=
  errata_lem_2_8_exponent_typo (p := ⟨3 / 5, by constructor <;> norm_num⟩)
    le_rfl (by norm_num) (by norm_num)

/-- For every trial count $N \ge 1$ and biased win probability $1/2 < p < 1$ (with loss probability
$q = 1 - p$), the three-sum expression writing $p^\beta (1 - q)^{N - \beta}$ in the first sum and
$\beta \log(1 - q)$ in the third sum is strictly unequal to
`binomialShannonEntropy N (unitInterval.symm p)`. -/
theorem errata_lem_2_8_loss_typo {N : ℕ} (hN : 1 ≤ N) {p : unitInterval}
    (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) :
    let q : ℝ := (unitInterval.symm p : ℝ);
    -(∑ β ∈ Finset.range (N + 1),
        (N.choose β : ℝ) * (p : ℝ) ^ β * (1 - q) ^ (N - β) * Real.log (N.choose β))
    - (∑ β ∈ Finset.range (N + 1),
        (N.choose β : ℝ) * q ^ β * (1 - q) ^ (N - β) * ((β : ℝ) * Real.log q))
    - (∑ β ∈ Finset.range (N + 1),
        (N.choose β : ℝ) * q ^ β * (1 - q) ^ (N - β) * ((β : ℝ) * Real.log (1 - q))) ≠
      binomialShannonEntropy N (unitInterval.symm p) := by
  intro q
  have hq_eq : q = 1 - (p : ℝ) := unitInterval.coe_symm_eq p
  have hp₀ : 0 < (p : ℝ) := by linarith
  rw [binomialShannonEntropy_symm_eq_three_sums N hp₀ hp_one]
  simp only [hq_eq, sub_sub_cancel]
  have hs1 :
      ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) * Real.log (N.choose β) ≤
        ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (p : ℝ) ^ β * (p : ℝ) ^ (N - β) * Real.log (N.choose β) := by
    refine Finset.sum_le_sum fun β hβ ↦ ?_
    have hle : β ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hβ)
    have hch_one : (1 : ℝ) ≤ (N.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hle
    have hlog_nn : 0 ≤ Real.log (N.choose β) := Real.log_nonneg hch_one
    have hpow : (1 - (p : ℝ)) ^ β ≤ (p : ℝ) ^ β :=
      pow_le_pow_left₀ (by linarith) (by linarith) β
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
      hlog_nn
  have hs3_lit :
      ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            ((β : ℝ) * Real.log (p : ℝ)) =
        (N : ℝ) * (1 - (p : ℝ)) * Real.log (p : ℝ) := by
    calc
      ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            ((β : ℝ) * Real.log (p : ℝ))
        = (∑ β ∈ Finset.range (N + 1),
            (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (1 - (1 - (p : ℝ))) ^ (N - β) * (β : ℝ)) *
              Real.log (p : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (1 - (p : ℝ)) * Real.log (p : ℝ) := by rw [sum_binomial_mul_index]
  have hs3_true :
      ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            (((N - β : ℕ) : ℝ) * Real.log (p : ℝ)) =
        (N : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ β ∈ Finset.range (N + 1),
          (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β * (p : ℝ) ^ (N - β) *
            (((N - β : ℕ) : ℝ) * Real.log (p : ℝ))
        = (∑ β ∈ Finset.range (N + 1),
            (N.choose β : ℝ) * (1 - (p : ℝ)) ^ β *
              (1 - (1 - (p : ℝ))) ^ (N - β) * ((N - β : ℕ) : ℝ)) * Real.log (p : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (N : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
          rw [sum_binomial_mul_sub_index, sub_sub_cancel]
  rw [hs3_lit, hs3_true]
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hN))
  have hedge : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hlog_neg : Real.log (p : ℝ) < 0 := Real.log_neg hp₀ hp_one
  have hstrict :
      (N : ℝ) * (p : ℝ) * Real.log (p : ℝ) <
        (N : ℝ) * (1 - (p : ℝ)) * Real.log (p : ℝ) := by
    have hmul : (N : ℝ) * (2 * (p : ℝ) - 1) * Real.log (p : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hN_pos hedge) hlog_neg
    linarith
  linarith

/-- Concrete specialization at $N = 1$ and $p = 3/5$ ($q = 2/5$) witnessing that the literal
loss-count three-sum display does not equal
`binomialShannonEntropy 1 (unitInterval.symm ⟨3 / 5, _⟩)`. -/
theorem errata_lem_2_8_loss_typo_three_fifths :
    let p : unitInterval := ⟨3 / 5, by constructor <;> norm_num⟩;
    let q : ℝ := (unitInterval.symm p : ℝ);
    -(∑ β ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose β : ℝ) * (p : ℝ) ^ β * (1 - q) ^ (1 - β) *
          Real.log ((1 : ℕ).choose β))
    - (∑ β ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose β : ℝ) * q ^ β * (1 - q) ^ (1 - β) * ((β : ℝ) * Real.log q))
    - (∑ β ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose β : ℝ) * q ^ β * (1 - q) ^ (1 - β) * ((β : ℝ) * Real.log (1 - q))) ≠
      binomialShannonEntropy 1 (unitInterval.symm p) :=
  errata_lem_2_8_loss_typo (p := ⟨3 / 5, by constructor <;> norm_num⟩)
    le_rfl (by norm_num) (by norm_num)

/-! ### Deterministic boundary and single-trial specializations -/

/-- At deterministic win probability $p = 1$, `binomialShannonEntropy N 1` vanishes for every
`N`. -/
@[simp, grind =]
theorem binomialShannonEntropy_one (N : ℕ) : binomialShannonEntropy N 1 = 0 := by
  have hc1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [binomialShannonEntropy_eq_neg_sum_log_choose_add_mul_binEntropy, hc1,
    Real.binEntropy_one, mul_zero, add_zero, neg_eq_zero]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hle : α ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hα)
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

/-- At deterministic loss probability $p = 0$, `binomialShannonEntropy N 0` vanishes for every
`N`. -/
@[simp, grind =]
theorem binomialShannonEntropy_zero (N : ℕ) : binomialShannonEntropy N 0 = 0 := by
  have hz : (0 : unitInterval) = unitInterval.symm 1 := by ext; simp
  rw [hz, binomialShannonEntropy_symm, binomialShannonEntropy_one]

/-- Extended discrete Shannon entropy of `Bin(N, 1)` vanishes. -/
theorem shannonEntropy_binomial_one (N : ℕ) :
    InformationTheory.shannonEntropy Bin(N, 1) = 0 := by
  rw [shannonEntropy_binomial, binomialShannonEntropy_one, ENNReal.ofReal_zero]

/-- Extended discrete Shannon entropy of `Bin(N, 0)` vanishes. -/
theorem shannonEntropy_binomial_zero (N : ℕ) :
    InformationTheory.shannonEntropy Bin(N, 0) = 0 := by
  rw [shannonEntropy_binomial, binomialShannonEntropy_zero, ENNReal.ofReal_zero]

/-- For a single trial ($N = 1$), `binomialShannonEntropy 1 p` reduces to `Real.binEntropy p`. -/
@[simp, grind =]
theorem binomialShannonEntropy_one_trial (p : unitInterval) :
    binomialShannonEntropy 1 p = Real.binEntropy (p : ℝ) := by
  rw [binomialShannonEntropy_def, Finset.sum_range_succ, Finset.sum_range_one,
    binomial_real_zero, binomial_real_self, pow_one, pow_one,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

/-- For a single trial ($N = 1$), `binomialShannonEntropy 1 p` equals
`binaryGameEntropy p (1 - p)`. -/
theorem binomialShannonEntropy_one_trial_eq_binaryGameEntropy (p : unitInterval) :
    binomialShannonEntropy 1 p = binaryGameEntropy (p : ℝ) (1 - (p : ℝ)) := by
  rw [binomialShannonEntropy_one_trial, binaryGameEntropy_one_sub]

/-- Extended discrete Shannon entropy of `Bin(1, p)` equals `ENNReal.ofReal (Real.binEntropy p)`. -/
theorem shannonEntropy_binomial_one_trial (p : unitInterval) :
    InformationTheory.shannonEntropy Bin(1, p) = ENNReal.ofReal (Real.binEntropy (p : ℝ)) := by
  rw [shannonEntropy_binomial, binomialShannonEntropy_one_trial]

end Papers.arxiv_2502_16859

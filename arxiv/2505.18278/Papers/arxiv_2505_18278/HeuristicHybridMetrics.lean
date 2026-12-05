module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabab Alkhalifa, Fatima Alkhomayes, Boushra
   Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib, "A Comparative Review of
   Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the
   Traveling Salesman Problem", arXiv:2505.18278, https://arxiv.org/abs/2505.18278. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heuristic and Hybrid Metaheuristic Evaluation Metrics

Formalizes all heuristic-based and hybrid-metaheuristic evaluation metrics introduced in
Sections 4.3 and 4.4 of `arXiv:2505.18278`:

- **Eq. (9)** (§4.3.1, `main.tex:546-551`): Heuristic Robustness Index (`HRI`),
  nonnegativity, zero-iff-constant characterization, scale invariance, and variance / second-moment
  identities.
- **Eq. (10)** (§4.3.2, `main.tex:558-563`): Asymptotic convergence rate
  $C = \mathcal{O}(f(n, \theta))$ via `Asymptotics.IsBigO`.
- **Eq. (11)** (§4.3.3, `main.tex:574-579`): Shannon–Wiener diversity index
  (entropy) $E = -\sum_{i=1}^R p_i \log(p_i)$, exact bridge to `Cslib.Probability.PMF.entropy`,
  Gibbs upper bound $0 \le E(p) \le \log R$, strict uniqueness of the uniform maximizer, and
  point-mass characterization of zero entropy.
- **Eq. (12)** (§4.3.3, `main.tex:585-590`): Spread factor (`SF`), equivalence to
  coordinate mean absolute deviation, translation invariance, positive homogeneity,
  zero-iff-constant characterization, and Cauchy–Schwarz bound by the coordinate standard deviation.
- **Eq. (13)** (§4.4.1, `main.tex:606-611`): Hybrid Integration Ratio (`HIR`) and
  component-coupled `hybridIntegrationRatioOfComponents`.
- **Eq. (14)** (§4.4.2, `main.tex:620-630`): Algorithmic Synergy Index (`ASI`),
  synergy (`ASI > 1`) and redundancy (`ASI < 1`) characterizations, scale invariance, and the
  quantitative coupling `ASI ≤ 1 + HIR / 100` showing `ASI > 1 → HIR > 0`.
-/

public section

namespace Papers.arxiv_2505_18278

/-! ## Eq. (9): Heuristic Robustness Index (§4.3.1, L546–551) -/

/-- Sample mean $\bar{Q} = \frac{1}{n} \sum_{i=1}^n Q_i$ of solution qualities across `n`
benchmark instances. -/
@[expose] noncomputable def meanQuality {n : ℕ} (Q : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, Q i) / (n : ℝ)

/-- **Eq. (9)** (§4.3.1, `main.tex:546-549`): Heuristic Robustness Index
$\mathrm{HRI} = \frac{1}{n} \sum_{i=1}^n \left(\frac{Q_i - \bar{Q}}{\bar{Q}}\right)^2$. -/
@[expose] noncomputable def heuristicRobustnessIndex {n : ℕ} (Q : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ((Q i - meanQuality Q) / meanQuality Q) ^ 2

theorem meanQuality_const {n : ℕ} (hn : 0 < n) (q : ℝ) :
    meanQuality (fun _ : Fin n => q) = q := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [meanQuality, hnne]

theorem meanQuality_scale {n : ℕ} (c : ℝ) (Q : Fin n → ℝ) :
    meanQuality (fun i => c * Q i) = c * meanQuality Q := by
  simp only [meanQuality, ← Finset.mul_sum, mul_div_assoc]

theorem meanQuality_eq_iff {n : ℕ} (hn : 0 < n) {Q : Fin n → ℝ} {m : ℝ} :
    meanQuality Q = m ↔ ∑ i : Fin n, Q i = (n : ℝ) * m := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold meanQuality
  rw [div_eq_iff hnne, mul_comm]

theorem heuristicRobustnessIndex_nonneg {n : ℕ} (Q : Fin n → ℝ) :
    0 ≤ heuristicRobustnessIndex Q := by
  unfold heuristicRobustnessIndex
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Dimensionless scale invariance: rescaling all solution qualities by `c ≠ 0` leaves `HRI`
unchanged. -/
theorem heuristicRobustnessIndex_scale {n : ℕ} {c : ℝ} (hc : c ≠ 0) (Q : Fin n → ℝ) :
    heuristicRobustnessIndex (fun i => c * Q i) = heuristicRobustnessIndex Q := by
  unfold heuristicRobustnessIndex
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [meanQuality_scale, ← mul_sub, mul_div_mul_left _ _ hc]

/-- `HRI` equals the normalized empirical variance $\mathrm{Var}(Q) / \bar{Q}^2$. -/
theorem heuristicRobustnessIndex_eq_variance_div_mean_sq {n : ℕ} (Q : Fin n → ℝ) :
    heuristicRobustnessIndex Q =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (Q i - meanQuality Q) ^ 2) / (meanQuality Q) ^ 2 := by
  unfold heuristicRobustnessIndex
  simp_rw [div_pow]
  rw [← Finset.sum_div, mul_div_assoc]

/-- Second-moment identity: for `n > 0` and `meanQuality Q ≠ 0`,
$\mathrm{HRI}(Q) = \frac{\frac{1}{n} \sum_i Q_i^2}{\bar{Q}^2} - 1$. -/
theorem heuristicRobustnessIndex_eq_secondMoment_sub_one {n : ℕ} (hn : 0 < n)
    {Q : Fin n → ℝ} (hm : meanQuality Q ≠ 0) :
    heuristicRobustnessIndex Q =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (Q i) ^ 2) / (meanQuality Q) ^ 2 - 1 := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hsumQ : ∑ i : Fin n, Q i = (n : ℝ) * meanQuality Q := by
    unfold meanQuality
    field_simp
  have hvar : ∑ i : Fin n, (Q i - meanQuality Q) ^ 2 =
      (∑ i : Fin n, (Q i) ^ 2) - (n : ℝ) * (meanQuality Q) ^ 2 := by
    calc
      ∑ i : Fin n, (Q i - meanQuality Q) ^ 2
        = ∑ i : Fin n, ((Q i) ^ 2 - 2 * meanQuality Q * Q i + (meanQuality Q) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin n, (Q i) ^ 2) - 2 * meanQuality Q * (∑ i : Fin n, Q i) +
            (n : ℝ) * (meanQuality Q) ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, (Q i) ^ 2) - (n : ℝ) * (meanQuality Q) ^ 2 := by
          rw [hsumQ]
          ring
  rw [heuristicRobustnessIndex_eq_variance_div_mean_sq, hvar]
  field_simp

/-- Zero-robustness characterization (§4.3.1, `main.tex:551`): for `n > 0` and nonzero mean,
$\mathrm{HRI}(Q) = 0$ iff solution quality is completely constant across all instances. -/
theorem heuristicRobustnessIndex_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {Q : Fin n → ℝ} (hm : meanQuality Q ≠ 0) :
    heuristicRobustnessIndex Q = 0 ↔ ∀ i : Fin n, Q i = meanQuality Q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  unfold heuristicRobustnessIndex
  constructor
  · intro h i
    have hsum : ∑ k : Fin n, ((Q k - meanQuality Q) / meanQuality Q) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (ne_of_gt hinv_pos)
    have hterm : ((Q i - meanQuality Q) / meanQuality Q) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hdiv : (Q i - meanQuality Q) / meanQuality Q = 0 := sq_eq_zero_iff.mp hterm
    have hsub : Q i - meanQuality Q = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hm
    linarith
  · intro hall
    have hsum : ∑ k : Fin n, ((Q k - meanQuality Q) / meanQuality Q) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hall k]; simp
    rw [hsum, mul_zero]

theorem heuristicRobustnessIndex_const {n : ℕ} (hn : 0 < n) (q : ℝ) :
    heuristicRobustnessIndex (fun _ : Fin n => q) = 0 := by
  unfold heuristicRobustnessIndex
  simp [meanQuality_const hn q]

/-! ## Eq. (10): Convergence Rate (§4.3.2, L558–563) -/

/-- **Eq. (10)** (§4.3.2, `main.tex:558-561`): asymptotic iteration-count
convergence rate $C(n, \theta) = \mathcal{O}(f(n, \theta))$ as problem size $n \to \infty$. -/
@[expose] def HasConvergenceRate {Θ : Type*} (C f : ℕ → Θ → ℝ) (θ : Θ) : Prop :=
  (fun n => C n θ) =O[Filter.atTop] (fun n => f n θ)

theorem hasConvergenceRate_refl {Θ : Type*} (f : ℕ → Θ → ℝ) (θ : Θ) :
    HasConvergenceRate f f θ :=
  Asymptotics.isBigO_refl _ _

theorem hasConvergenceRate_trans {Θ : Type*} {C f g : ℕ → Θ → ℝ} {θ : Θ}
    (h₁ : HasConvergenceRate C f θ) (h₂ : HasConvergenceRate f g θ) :
    HasConvergenceRate C g θ :=
  h₁.trans h₂

theorem hasConvergenceRate_add {Θ : Type*} {C₁ C₂ f : ℕ → Θ → ℝ} {θ : Θ}
    (h₁ : HasConvergenceRate C₁ f θ) (h₂ : HasConvergenceRate C₂ f θ) :
    HasConvergenceRate (fun n θ' => C₁ n θ' + C₂ n θ') f θ :=
  h₁.add h₂

theorem hasConvergenceRate_const_mul {Θ : Type*} {C f : ℕ → Θ → ℝ} {θ : Θ} (k : ℝ)
    (h : HasConvergenceRate C f θ) :
    HasConvergenceRate (fun n θ' => k * C n θ') f θ :=
  h.const_mul_left k

/-! ## Eq. (11): Shannon–Wiener Diversity Index / Entropy (§4.3.3, L574–579) -/

/-- A finite real vector `p : Fin R → ℝ` forms a discrete probability distribution on `R`
categories. -/
@[expose] def IsProbDist {R : ℕ} (p : Fin R → ℝ) : Prop :=
  (∀ i : Fin R, 0 ≤ p i) ∧ ∑ i : Fin R, p i = 1

/-- **Eq. (11)** (§4.3.3, `main.tex:574-577`): Shannon–Wiener diversity index
$E = -\sum_{i=1}^R p_i \log(p_i)$ (in nats, with convention $0 \log 0 = 0$ matching
`Real.log 0 = 0`). -/
@[expose] noncomputable def shannonWienerEntropy {R : ℕ} (p : Fin R → ℝ) : ℝ :=
  -∑ i : Fin R, p i * Real.log (p i)

theorem shannonWienerEntropy_eq_sum_negMulLog {R : ℕ} (p : Fin R → ℝ) :
    shannonWienerEntropy p = ∑ i : Fin R, Real.negMulLog (p i) := by
  unfold shannonWienerEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog]

/-- Exact bridge to upstream `Cslib.Probability.PMF.entropy` (which is measured in bits):
natural-log Shannon–Wiener entropy equals `entropy p * Real.log 2`. -/
theorem shannonWienerEntropy_pmf_eq {R : ℕ} (p : PMF (Fin R)) :
    shannonWienerEntropy (fun i => (p i).toReal) =
      Cslib.Probability.PMF.entropy p * Real.log 2 := by
  rw [shannonWienerEntropy_eq_sum_negMulLog, Cslib.Probability.PMF.entropy_eq_sum]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [div_mul_cancel₀ _ hlog2]

theorem shannonWienerEntropy_nonneg {R : ℕ} {p : Fin R → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonWienerEntropy p := by
  rw [shannonWienerEntropy_eq_sum_negMulLog]
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hp.1 i) ?_
  calc
    p i ≤ ∑ j : Fin R, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

/-- Uniform distribution over `R > 0` categories achieves Shannon–Wiener entropy $\log R$. -/
theorem shannonWienerEntropy_uniform {R : ℕ} (hR : 0 < R) :
    shannonWienerEntropy (fun _ : Fin R => (1 : ℝ) / (R : ℝ)) = Real.log (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
  rw [shannonWienerEntropy_eq_sum_negMulLog]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog,
    one_div, Real.log_inv]
  field_simp

/-- **Gibbs maximum-diversity bound**: every probability distribution on `R > 0` categories
satisfies $E(p) \le \log R$. -/
theorem shannonWienerEntropy_le_log_card {R : ℕ} (hR : 0 < R) {p : Fin R → ℝ}
    (hp : IsProbDist p) :
    shannonWienerEntropy p ≤ Real.log (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsum : ∑ i : Fin R, Real.negMulLog ((R : ℝ) * p i) ≤ ∑ i : Fin R, (1 - (R : ℝ) * p i) :=
    Finset.sum_le_sum fun i _ =>
      Real.negMulLog_le_one_sub_self (mul_nonneg (le_of_lt hRpos) (hp.1 i))
  have hlhs : ∑ i : Fin R, Real.negMulLog ((R : ℝ) * p i) =
      (R : ℝ) * shannonWienerEntropy p - (R : ℝ) * Real.log (R : ℝ) := by
    simp_rw [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2, one_mul,
      ← shannonWienerEntropy_eq_sum_negMulLog]
    simp only [Real.negMulLog]
    ring
  have hrhs : ∑ i : Fin R, (1 - (R : ℝ) * p i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, hp.2, mul_one, sub_self]
  rw [hlhs, hrhs] at hsum
  nlinarith

/-- **Strict uniqueness of the maximum-diversity (uniform) population**: for `R > 0`,
$E(p) = \log R$ iff $p$ is the uniform distribution $p_i = 1 / R$. -/
theorem shannonWienerEntropy_eq_log_iff_uniform {R : ℕ} (hR : 0 < R) {p : Fin R → ℝ}
    (hp : IsProbDist p) :
    shannonWienerEntropy p = Real.log (R : ℝ) ↔ ∀ i : Fin R, p i = 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
  constructor
  · intro hE i
    by_contra hne
    have hRpi_ne : (R : ℝ) * p i ≠ 1 := by
      intro heq
      apply hne
      field_simp
      linarith
    have hlt_i : Real.negMulLog ((R : ℝ) * p i) < 1 - (R : ℝ) * p i :=
      Real.negMulLog_lt_one_sub_self (mul_nonneg (le_of_lt hRpos) (hp.1 i)) hRpi_ne
    have hsum_lt : ∑ k : Fin R, Real.negMulLog ((R : ℝ) * p k) <
        ∑ k : Fin R, (1 - (R : ℝ) * p k) :=
      Finset.sum_lt_sum (fun k _ =>
        Real.negMulLog_le_one_sub_self (mul_nonneg (le_of_lt hRpos) (hp.1 k)))
        ⟨i, Finset.mem_univ i, hlt_i⟩
    have hlhs : ∑ k : Fin R, Real.negMulLog ((R : ℝ) * p k) =
        (R : ℝ) * shannonWienerEntropy p - (R : ℝ) * Real.log (R : ℝ) := by
      simp_rw [Real.negMulLog_mul]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2, one_mul,
        ← shannonWienerEntropy_eq_sum_negMulLog]
      simp only [Real.negMulLog]
      ring
    have hrhs : ∑ k : Fin R, (1 - (R : ℝ) * p k) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hp.2, mul_one, sub_self]
    rw [hlhs, hrhs, hE, sub_self] at hsum_lt
    exact lt_irrefl 0 hsum_lt
  · intro hunif
    have hfun : p = fun _ => (1 : ℝ) / (R : ℝ) := funext hunif
    rw [hfun]
    exact shannonWienerEntropy_uniform hR

/-- **Zero-entropy stagnation characterization** (§4.3.3, `main.tex:579`): $E(p) = 0$ iff the
population has collapsed onto a single category ($p_k = 1$ for some $k$, and $p_i = 0$ for
$i \ne k$). -/
theorem shannonWienerEntropy_eq_zero_iff_pointMass {R : ℕ} {p : Fin R → ℝ}
    (hp : IsProbDist p) :
    shannonWienerEntropy p = 0 ↔ ∃ k : Fin R, p k = 1 ∧ ∀ i : Fin R, i ≠ k → p i = 0 := by
  have hle1 : ∀ i : Fin R, p i ≤ 1 := fun i =>
    calc
      p i ≤ ∑ j : Fin R, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ = 1 := hp.2
  rw [shannonWienerEntropy_eq_sum_negMulLog]
  constructor
  · intro h0
    have hall : ∀ i : Fin R, p i = 0 ∨ p i = 1 := by
      intro i
      have hi0 : Real.negMulLog (p i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.negMulLog_nonneg (hp.1 j) (hle1 j))).mp
          h0 i (Finset.mem_univ i)
      by_contra hneither
      push Not at hneither
      have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hneither.1)
      have hlt1 : p i < 1 := lt_of_le_of_ne (hle1 i) hneither.2
      have hneg : p i * Real.log (p i) < 0 := Real.mul_log_neg hpos hlt1
      have hpos_nml : 0 < Real.negMulLog (p i) := by
        rw [Real.negMulLog_eq_neg]
        linarith
      linarith
    have hex : ∃ k : Fin R, p k = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : Fin R, p i = 0 := fun i => (hall i).resolve_right (hno i)
      have hsum0 : ∑ i : Fin R, p i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      linarith [hp.2]
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, hk, fun i hik => ?_⟩
    rcases hall i with hi0 | hi1
    · exact hi0
    · have hsum2 : p k + p i ≤ ∑ j : Fin R, p j :=
        Finset.add_le_sum (fun j _ => hp.1 j) (Finset.mem_univ k) (Finset.mem_univ i) (Ne.symm hik)
      linarith [hp.2]
  · rintro ⟨k, hk, hrest⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      rw [hk, Real.negMulLog_one]
    · rw [hrest i hik, Real.negMulLog_zero]

/-! ## Eq. (12): Spread Factor (§4.3.3, L585–590) -/

/-- Population centroid $\bar{x}^j = \frac{1}{N} \sum_{i=1}^N x_i^j$ in coordinate `j`. -/
@[expose] noncomputable def coordCentroid {N d : ℕ} (x : Fin N → Fin d → ℝ) (j : Fin d) : ℝ :=
  (∑ i : Fin N, x i j) / (N : ℝ)

/-- **Eq. (12)** (§4.3.3, `main.tex:585-588`): coordinate spread factor
$SF = \frac{1}{N} \sum_{i=1}^N \sqrt{(x_i^j - \bar{x}^j)^2}$. -/
@[expose] noncomputable def spreadFactor {N d : ℕ} (x : Fin N → Fin d → ℝ) (j : Fin d) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, Real.sqrt ((x i j - coordCentroid x j) ^ 2)

/-- `spreadFactor` equals the coordinate mean absolute deviation from the population centroid. -/
theorem spreadFactor_eq_meanAbsDev {N d : ℕ} (x : Fin N → Fin d → ℝ) (j : Fin d) :
    spreadFactor x j = (1 / (N : ℝ)) * ∑ i : Fin N, |x i j - coordCentroid x j| := by
  unfold spreadFactor
  congr 1
  refine Finset.sum_congr rfl fun i _ => Real.sqrt_sq_eq_abs _

theorem coordCentroid_eq_iff {N d : ℕ} (hN : 0 < N) {x : Fin N → Fin d → ℝ} {j : Fin d} {c : ℝ} :
    coordCentroid x j = c ↔ ∑ i : Fin N, x i j = (N : ℝ) * c := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold coordCentroid
  rw [div_eq_iff hNne, mul_comm]

theorem spreadFactor_nonneg {N d : ℕ} (x : Fin N → Fin d → ℝ) (j : Fin d) :
    0 ≤ spreadFactor x j := by
  rw [spreadFactor_eq_meanAbsDev]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- For `N > 0`, `spreadFactor x j = 0` iff all individuals share the same coordinate `j`. -/
theorem spreadFactor_eq_zero_iff {N d : ℕ} (hN : 0 < N) (x : Fin N → Fin d → ℝ) (j : Fin d) :
    spreadFactor x j = 0 ↔ ∀ i : Fin N, x i j = coordCentroid x j := by
  have hinv_pos : (0 : ℝ) < 1 / (N : ℝ) := by
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  rw [spreadFactor_eq_meanAbsDev]
  constructor
  · intro h i
    have hsum : ∑ k : Fin N, |x k j - coordCentroid x j| = 0 :=
      (mul_eq_zero.mp h).resolve_left (ne_of_gt hinv_pos)
    have habs : |x i j - coordCentroid x j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [abs_eq_zero.mp habs]
  · intro hall
    have hsum : ∑ k : Fin N, |x k j - coordCentroid x j| = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hall k, sub_self, abs_zero]
    rw [hsum, mul_zero]

/-- Translation invariance: shifting the population by a constant vector leaves `spreadFactor`
unchanged. -/
theorem spreadFactor_translate {N d : ℕ} (hN : 0 < N) (x : Fin N → Fin d → ℝ) (c : Fin d → ℝ)
    (j : Fin d) :
    spreadFactor (fun i k => x i k + c k) j = spreadFactor x j := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hcent : coordCentroid (fun i k => x i k + c k) j = coordCentroid x j + c j := by
    unfold coordCentroid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hNne]
  rw [spreadFactor_eq_meanAbsDev, spreadFactor_eq_meanAbsDev, hcent]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring_nf

/-- Positive homogeneity: scaling coordinates by `c` scales `spreadFactor` by `|c|`. -/
theorem spreadFactor_scale {N d : ℕ} (c : ℝ) (x : Fin N → Fin d → ℝ) (j : Fin d) :
    spreadFactor (fun i k => c * x i k) j = |c| * spreadFactor x j := by
  have hcent : coordCentroid (fun i k => c * x i k) j = c * coordCentroid x j := by
    simp only [coordCentroid, ← Finset.mul_sum, mul_div_assoc]
  rw [spreadFactor_eq_meanAbsDev, spreadFactor_eq_meanAbsDev, hcent]
  have hterm : ∀ i : Fin N, |c * x i j - c * coordCentroid x j| =
      |c| * |x i j - coordCentroid x j| := fun i => by rw [← mul_sub, abs_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Cauchy–Schwarz inequality: coordinate spread factor is bounded above by the coordinate
empirical standard deviation. -/
theorem spreadFactor_le_stdDev {N d : ℕ} (hN : 0 < N) (x : Fin N → Fin d → ℝ) (j : Fin d) :
    spreadFactor x j ≤
      Real.sqrt ((1 / (N : ℝ)) * ∑ i : Fin N, (x i j - coordCentroid x j) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcs : (∑ i : Fin N, |x i j - coordCentroid x j|) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, (x i j - coordCentroid x j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun i => |x i j - coordCentroid x j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hsq : (spreadFactor x j) ^ 2 ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, (x i j - coordCentroid x j) ^ 2 := by
    rw [spreadFactor_eq_meanAbsDev, mul_pow, one_div, inv_pow]
    have hdiv := div_le_div_of_nonneg_right hcs (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    calc
      ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, |x i j - coordCentroid x j|) ^ 2
        = (∑ i : Fin N, |x i j - coordCentroid x j|) ^ 2 / (N : ℝ) ^ 2 := by rw [div_eq_inv_mul]
      _ ≤ ((N : ℝ) * ∑ i : Fin N, (x i j - coordCentroid x j) ^ 2) / (N : ℝ) ^ 2 := hdiv
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, (x i j - coordCentroid x j) ^ 2 := by
        rw [inv_mul_eq_div]
        field_simp
  exact Real.le_sqrt_of_sq_le hsq

/-! ## Eqs. (13) & (14): Hybrid Metrics (§4.4, L596–636) -/

/-- **Eq. (13)** (§4.4.1, `main.tex:606-609`): Hybrid Integration Ratio
$\mathrm{HIR} = ((Q_{\mathrm{hybrid}} - Q_{\mathrm{best}}) / Q_{\mathrm{best}}) \times 100$. -/
@[expose] noncomputable def hybridIntegrationRatio (Q_hybrid Q_best : ℝ) : ℝ :=
  ((Q_hybrid - Q_best) / Q_best) * 100

/-- Best standalone component quality $\max_{1 \le i \le m} Q_i$ over `m ≥ 1` standalone
algorithms. -/
@[expose] def bestStandaloneQuality {m : ℕ} [NeZero m] (Q_comp : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty Q_comp

/-- Component-coupled Hybrid Integration Ratio comparing `Q_hybrid` against
`bestStandaloneQuality Q_comp`. -/
@[expose] noncomputable def hybridIntegrationRatioOfComponents {m : ℕ} [NeZero m]
    (Q_hybrid : ℝ) (Q_comp : Fin m → ℝ) : ℝ :=
  hybridIntegrationRatio Q_hybrid (bestStandaloneQuality Q_comp)

theorem le_bestStandaloneQuality {m : ℕ} [NeZero m] (Q_comp : Fin m → ℝ) (i : Fin m) :
    Q_comp i ≤ bestStandaloneQuality Q_comp :=
  Finset.le_sup' (f := Q_comp) (Finset.mem_univ i)

theorem bestStandaloneQuality_le_iff {m : ℕ} [NeZero m] {Q_comp : Fin m → ℝ} {b : ℝ} :
    bestStandaloneQuality Q_comp ≤ b ↔ ∀ i : Fin m, Q_comp i ≤ b := by
  unfold bestStandaloneQuality
  rw [Finset.sup'_le_iff]
  simp

theorem hybridIntegrationRatio_pos_iff {Q_hybrid Q_best : ℝ} (hpos : 0 < Q_best) :
    0 < hybridIntegrationRatio Q_hybrid Q_best ↔ Q_best < Q_hybrid := by
  unfold hybridIntegrationRatio
  constructor
  · intro h
    have hdiv : 0 < (Q_hybrid - Q_best) / Q_best := by linarith
    have hsub : 0 < Q_hybrid - Q_best := (div_pos_iff_of_pos_right hpos).mp hdiv
    linarith
  · intro hlt
    have hsub : 0 < Q_hybrid - Q_best := sub_pos.mpr hlt
    positivity

theorem hybridIntegrationRatio_eq_zero_iff {Q_hybrid Q_best : ℝ} (hpos : 0 < Q_best) :
    hybridIntegrationRatio Q_hybrid Q_best = 0 ↔ Q_hybrid = Q_best := by
  have hne : Q_best ≠ 0 := ne_of_gt hpos
  unfold hybridIntegrationRatio
  constructor
  · intro h
    have hdiv : (Q_hybrid - Q_best) / Q_best = 0 := by linarith
    have hsub : Q_hybrid - Q_best = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hne
    linarith
  · intro h
    subst h
    simp

theorem hybridIntegrationRatio_scale {Q_hybrid Q_best c : ℝ} (hc : c ≠ 0) :
    hybridIntegrationRatio (c * Q_hybrid) (c * Q_best) =
      hybridIntegrationRatio Q_hybrid Q_best := by
  unfold hybridIntegrationRatio
  rw [← mul_sub, mul_div_mul_left _ _ hc]

/-- `HIR > 0` iff the hybrid solver strictly outperforms every standalone component. -/
theorem hybridIntegrationRatioOfComponents_pos_iff {m : ℕ} [NeZero m]
    {Q_hybrid : ℝ} {Q_comp : Fin m → ℝ} (hpos : 0 < bestStandaloneQuality Q_comp) :
    0 < hybridIntegrationRatioOfComponents Q_hybrid Q_comp ↔
      ∀ i : Fin m, Q_comp i < Q_hybrid := by
  unfold hybridIntegrationRatioOfComponents
  rw [hybridIntegrationRatio_pos_iff hpos, bestStandaloneQuality, Finset.sup'_lt_iff]
  simp

/-- **Eq. (14)** (§4.4.2, `main.tex:620-623`): Algorithmic Synergy Index
$\mathrm{ASI} = P_{\mathrm{hybrid}} / \sum_{i=1}^m P_{\mathrm{individual}_i}$. -/
@[expose] noncomputable def algorithmicSynergyIndex {m : ℕ}
    (P_hybrid : ℝ) (P_ind : Fin m → ℝ) : ℝ :=
  P_hybrid / ∑ i : Fin m, P_ind i

/-- Synergistic threshold (§4.4.2, `main.tex:628`): $\mathrm{ASI} > 1$ iff hybrid performance
exceeds the sum of its standalone components. -/
theorem algorithmicSynergyIndex_gt_one_iff {m : ℕ} {P_hybrid : ℝ} {P_ind : Fin m → ℝ}
    (hsum : 0 < ∑ i : Fin m, P_ind i) :
    1 < algorithmicSynergyIndex P_hybrid P_ind ↔ ∑ i : Fin m, P_ind i < P_hybrid := by
  unfold algorithmicSynergyIndex
  rw [one_lt_div hsum]

/-- Redundancy threshold (§4.4.2, `main.tex:629`): $\mathrm{ASI} < 1$ iff hybrid performance is
strictly below the sum of its standalone components. -/
theorem algorithmicSynergyIndex_lt_one_iff {m : ℕ} {P_hybrid : ℝ} {P_ind : Fin m → ℝ}
    (hsum : 0 < ∑ i : Fin m, P_ind i) :
    algorithmicSynergyIndex P_hybrid P_ind < 1 ↔ P_hybrid < ∑ i : Fin m, P_ind i := by
  unfold algorithmicSynergyIndex
  rw [div_lt_one hsum]

theorem algorithmicSynergyIndex_scale {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (P_hybrid : ℝ) (P_ind : Fin m → ℝ) :
    algorithmicSynergyIndex (c * P_hybrid) (fun i => c * P_ind i) =
      algorithmicSynergyIndex P_hybrid P_ind := by
  unfold algorithmicSynergyIndex
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- **Quantitative coupling between `ASI` (Eq. 14) and `HIR` (Eq. 13)**: for positive standalone
component performances and nonnegative hybrid performance,
$\mathrm{ASI} \le 1 + \mathrm{HIR} / 100$. -/
theorem asi_le_one_add_hir_div_hundred {m : ℕ} [NeZero m] {P_hybrid : ℝ} {P_ind : Fin m → ℝ}
    (hhyb : 0 ≤ P_hybrid) (hind : ∀ i : Fin m, 0 < P_ind i) :
    algorithmicSynergyIndex P_hybrid P_ind ≤
      1 + hybridIntegrationRatioOfComponents P_hybrid P_ind / 100 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty P_ind
  have hbest_eq : bestStandaloneQuality P_ind = P_ind k := hk
  have hbest_pos : 0 < bestStandaloneQuality P_ind := hbest_eq.symm ▸ hind k
  have hbest_le_sum : bestStandaloneQuality P_ind ≤ ∑ i : Fin m, P_ind i := by
    rw [hbest_eq]
    exact Finset.single_le_sum (fun i _ => le_of_lt (hind i)) (Finset.mem_univ k)
  have hrhs : 1 + hybridIntegrationRatioOfComponents P_hybrid P_ind / 100 =
      P_hybrid / bestStandaloneQuality P_ind := by
    unfold hybridIntegrationRatioOfComponents hybridIntegrationRatio
    have hne : bestStandaloneQuality P_ind ≠ 0 := ne_of_gt hbest_pos
    field_simp
    ring
  rw [hrhs, algorithmicSynergyIndex]
  exact div_le_div_of_nonneg_left hhyb hbest_pos hbest_le_sum

/-- **Synergy implies positive Hybrid Integration Ratio**: whenever all standalone performances
are positive, $\mathrm{ASI} > 1$ strictly implies $\mathrm{HIR} > 0$. -/
theorem hir_pos_of_asi_gt_one {m : ℕ} [NeZero m] {P_hybrid : ℝ} {P_ind : Fin m → ℝ}
    (hind : ∀ i : Fin m, 0 < P_ind i) (hasi : 1 < algorithmicSynergyIndex P_hybrid P_ind) :
    0 < hybridIntegrationRatioOfComponents P_hybrid P_ind := by
  have hsum_pos : 0 < ∑ i : Fin m, P_ind i :=
    Finset.sum_pos (fun i _ => hind i) Finset.univ_nonempty
  have hhyb_gt : ∑ i : Fin m, P_ind i < P_hybrid :=
    (algorithmicSynergyIndex_gt_one_iff hsum_pos).mp hasi
  have hbound := asi_le_one_add_hir_div_hundred (le_of_lt (hsum_pos.trans hhyb_gt)) hind
  linarith

/-- For `m ≥ 2` positive standalone components, matching the best standalone component achieves
`HIR = 0` while remaining strictly sub-synergistic (`ASI < 1`). -/
theorem asi_lt_one_at_best_standalone {m : ℕ} [NeZero m] (hm : 2 ≤ m) {P_ind : Fin m → ℝ}
    (hind : ∀ i : Fin m, 0 < P_ind i) :
    algorithmicSynergyIndex (bestStandaloneQuality P_ind) P_ind < 1 ∧
      hybridIntegrationRatioOfComponents (bestStandaloneQuality P_ind) P_ind = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty P_ind
  have hbest_eq : bestStandaloneQuality P_ind = P_ind k := hk
  have hbest_pos : 0 < bestStandaloneQuality P_ind := hbest_eq.symm ▸ hind k
  have hsum_pos : 0 < ∑ i : Fin m, P_ind i :=
    Finset.sum_pos (fun i _ => hind i) Finset.univ_nonempty
  have hex_other : ∃ j : Fin m, j ≠ k := by
    have hcard : 1 < Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      omega
    exact Fintype.exists_ne_of_one_lt_card hcard k
  obtain ⟨j, hjk⟩ := hex_other
  have hsum_gt : bestStandaloneQuality P_ind < ∑ i : Fin m, P_ind i := by
    rw [hbest_eq]
    have h2 : P_ind k + P_ind j ≤ ∑ i : Fin m, P_ind i :=
      Finset.add_le_sum (fun i _ => le_of_lt (hind i)) (Finset.mem_univ k) (Finset.mem_univ j)
        (Ne.symm hjk)
    linarith [hind j]
  refine ⟨(algorithmicSynergyIndex_lt_one_iff hsum_pos).mpr hsum_gt, ?_⟩
  unfold hybridIntegrationRatioOfComponents
  exact (hybridIntegrationRatio_eq_zero_iff hbest_pos).mpr rfl

end Papers.arxiv_2505_18278

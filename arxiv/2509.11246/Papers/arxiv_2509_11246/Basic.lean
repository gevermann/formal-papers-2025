module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Foundations of Restricted Infinite Products, Kostant Sandwich Bounds, and Quotient Criterion

Foundational definitions, generating-function identities, divisor-sum estimates, Kostant
composition sandwich inequalities, and the leading-product quotient criterion for restricted
infinite products of Eulerian type under standard Lean axioms.

Given an exception set $E \subseteq \mathbb{N}$ with $1 \notin E$ (so that $1$ belongs to the
allowed-part support $S = \mathbb{N}_{\ge 1} \setminus E$) and a normalized arithmetic weight
family $\{f_\ell\}_{\ell \ge 1}$ of positive-integer-valued weights bounded by real power laws
$n^{\Phi(\ell)} \le f_\ell(n) \le n^{\Psi(\ell)}$ with bounded exponent gap
$0 \le \Psi(\ell) - \Phi(\ell) \le B$ and $\lim_{\ell \to \infty} \Phi(\ell) = \infty$, we study
the restricted weighted partition numbers $p_{E, \ell}(n)$ defined by
$$\sum_{n = 0}^{\infty} p_{E, \ell}(n)\, q^n
  = \prod_{n \in S} (1 - q^n)^{-f_\ell(n)}
  = \exp\!\left(\sum_{n = 1}^{\infty} g_{E, \ell}(n)\, \frac{q^n}{n}\right)$$
and their signed discrete log-concavity discriminant
$\Delta_{E, \ell}(n) = p_{E, \ell}(n)^2 - p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)$.

## Main declarations

- `Papers.arxiv_2509_11246.partSupport`, `Papers.arxiv_2509_11246.IsNormalizedWeightFamily`,
  `Papers.arxiv_2509_11246.powerWeightFamily`,
  `Papers.arxiv_2509_11246.isNormalizedWeightFamily_powerWeightFamily`: allowed-part support
  $S = \mathbb{N}_{\ge 1} \setminus E$, normalized weight-family predicate, and inhabitation by
  $f_\ell(n) = n^{\ell - 1}$.
- `Papers.arxiv_2509_11246.restrictedPartitionCount`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_one_eq_restrictedCount`,
  `Papers.arxiv_2509_11246.primePowerExceptions`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_primePowerExceptions_one`,
  `Papers.arxiv_2509_11246.restrictedDiscr`,
  `Papers.arxiv_2509_11246.restrictedGeneratingSeries`,
  `Papers.arxiv_2509_11246.restrictedDivisorSum`,
  `Papers.arxiv_2509_11246.restrictedSigma`: restricted partition counts $p_{E, \ell}(n)$,
  combinatorial specialization at $\ell = 1$ and prime-power exceptions $E_k$, signed
  discriminants $\Delta_{E, \ell}(n)$, formal generating series, and restricted divisor sums
  $g_{E, \ell}(n)$ and $\sigma_{E, \ell}(n)$.
- `Papers.arxiv_2509_11246.hasProd_restrictedGeneratingSeries`,
  `Papers.arxiv_2509_11246.restrictedGeneratingSeries_eq_subst_exp`,
  `Papers.arxiv_2509_11246.tsum_real_restrictedPartitionCount_eq_tprod`,
  `Papers.arxiv_2509_11246.tsum_complex_restrictedPartitionCount_eq_tprod`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_eq_sum_Icc`: formal Euler product, formal
  exponential identity, real and complex analytic unit-disc identities, and Kostant's
  ordered-composition expansion.
- `Papers.arxiv_2509_11246.largestAllowedDivisor`,
  `Papers.arxiv_2509_11246.rpow_largestAllowedDivisor_le_restrictedDivisorSum`,
  `Papers.arxiv_2509_11246.restrictedDivisorSum_le_restrictedSigma_mul_rpow`: largest allowed
  divisor $n_S$ and fundamental divisor-sum sandwich bounds.
- `Papers.arxiv_2509_11246.supportCompositions`, `Papers.arxiv_2509_11246.maxSupportProduct`,
  `Papers.arxiv_2509_11246.maxSupportWeightSum`,
  `Papers.arxiv_2509_11246.restrictedPartitionCount_le_mul_rpow`,
  `Papers.arxiv_2509_11246.mul_rpow_le_restrictedPartitionCount`,
  `Papers.arxiv_2509_11246.exists_ratio_bounds`: maximum support product $M_E(n)$ and ratio
  sandwich estimations for $p_{E, \ell}(n)^2 / (p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1))$.
- `Papers.arxiv_2509_11246.quotientQ`, `Papers.arxiv_2509_11246.thm_basic_logConcave`,
  `Papers.arxiv_2509_11246.thm_basic_logConvex`,
  `Papers.arxiv_2509_11246.eventually_strictLogBehavior_of_prime_dvd_sq_not_dvd_mul`,
  `Papers.arxiv_2509_11246.eventually_strictLogBehavior_of_prime_dvd_mul_not_dvd_sq`: quotient
  $Q_E(n)$, asymptotic strict log-concavity / log-convexity criterion, and prime-divisibility
  dichotomy.

## Source correspondence

Source file: `GHN14092025.tex`:
- Section 1, Definition 1 and lines 202--262: `partSupport`,
  `IsNormalizedWeightFamily`, `powerWeightFamily`, `isNormalizedWeightFamily_powerWeightFamily`,
  `restrictedPartitionCount`, `restrictedPartitionCount_one_eq_restrictedCount`,
  `primePowerExceptions`, `restrictedPartitionCount_primePowerExceptions_one`, `restrictedDiscr`.
- Section 3, Equations (3.1)--(3.2): `restrictedGeneratingSeries`,
  `restrictedDivisorSum`, `restrictedSigma`, `hasProd_restrictedGeneratingSeries`,
  `restrictedGeneratingSeries_eq_tprod`, `restrictedGeneratingSeries_eq_subst_exp`,
  `tsum_real_restrictedPartitionCount_eq_tprod`,
  `tsum_complex_restrictedPartitionCount_eq_tprod`,
  `restrictedPartitionCount_eq_sum_Icc`, `restrictedPartitionCount_eq_sum_posCompositions`.
- Section 3, Lemma 3.1: `largestAllowedDivisor`,
  `rpow_largestAllowedDivisor_le_restrictedDivisorSum`,
  `restrictedDivisorSum_le_restrictedSigma_mul_rpow`, `restrictedDivisorSum_bounds`.
- Section 3, Proposition 3.2, Theorem 3.3,
  and prime-divisibility remark (line 895): `supportCompositions`, `maxSupportProduct`,
  `maxSupportWeightSum`, `restrictedPartitionCount_le_mul_rpow`,
  `mul_rpow_le_restrictedPartitionCount`, `exists_ratio_bounds`, `quotientQ`,
  `thm_basic_logConcave`, `thm_basic_isStrictLogConcaveAt`, `thm_basic_logConvex`,
  `thm_basic_isStrictLogConvexAt`,
  `eventually_strictLogBehavior_of_prime_dvd_sq_not_dvd_mul`,
  `eventually_strictLogBehavior_of_prime_dvd_mul_not_dvd_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped BigOperators Finset Nat PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Support of allowed parts and normalized weight families -/

/-- The support $S = \mathbb{N}_{\ge 1} \setminus E$ of positive integer part sizes outside the
exception set $E \subseteq \mathbb{N}$. -/
def partSupport (E : Set ℕ) : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ∉ E}

/-- Definitional unfolding of `partSupport`. -/
theorem partSupport_def (E : Set ℕ) : partSupport E = {n : ℕ | 1 ≤ n ∧ n ∉ E} := rfl

/-- Membership characterization for `partSupport E`. -/
@[simp, grind =]
theorem mem_partSupport_iff {E : Set ℕ} {n : ℕ} :
    n ∈ partSupport E ↔ 1 ≤ n ∧ n ∉ E := Iff.rfl

/-- Zero never belongs to `partSupport E`. -/
theorem zero_notMem_partSupport (E : Set ℕ) : 0 ∉ partSupport E := by simp

/-- Every element of `partSupport E` is at least `1`. -/
theorem one_le_of_mem_partSupport {E : Set ℕ} {n : ℕ} (hn : n ∈ partSupport E) : 1 ≤ n := hn.1

/-- Every element of `partSupport E` lies outside `E`. -/
theorem notMem_of_mem_partSupport {E : Set ℕ} {n : ℕ} (hn : n ∈ partSupport E) : n ∉ E := hn.2

/-- When `1 ∉ E`, the part size `1` belongs to `partSupport E`. -/
theorem one_mem_partSupport {E : Set ℕ} (h1 : 1 ∉ E) : 1 ∈ partSupport E := ⟨le_rfl, h1⟩

/-- Removing `0` from `Eᶜ` coincides with `partSupport E`. -/
theorem partSupport_eq_compl_diff_zero (E : Set ℕ) : partSupport E = Eᶜ \ {0} := by
  ext n; simp only [mem_partSupport_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, hE⟩ ↦ ⟨hE, by omega⟩, fun ⟨hE, h0⟩ ↦ ⟨by omega, hE⟩⟩

/-- A sequence of arithmetic weight functions $f : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$
together with real growth exponents $\Phi, \Psi : \mathbb{N} \to \mathbb{R}$ forms a **normalized
weight family** if:
1. $f_\ell(n) \ge 1$ for all $\ell \ge 1$ and $n \ge 1$ (encoding $f_\ell : \mathbb{N}_{\ge 1} \to
   \mathbb{N}_{\ge 1}$),
2. $f_1(n) = 1$ for all $n \ge 1$,
3. $n^{\Phi(\ell)} \le f_\ell(n) \le n^{\Psi(\ell)}$ for all $\ell \ge 1$ and $n \ge 1$,
4. there exists $B > 0$ independent of $\ell$ such that $0 \le \Psi(\ell) - \Phi(\ell) \le B$ for
   all $\ell \ge 1$, and
5. $\lim_{\ell \to \infty} \Phi(\ell) = \infty$. -/
def IsNormalizedWeightFamily (f : ℕ → ℕ → ℕ) (Φ Ψ : ℕ → ℝ) : Prop :=
  (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → 1 ≤ f ℓ n) ∧
  (∀ n : ℕ, 1 ≤ n → f 1 n = 1) ∧
  (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) ^ Φ ℓ ≤ (f ℓ n : ℝ) ∧ (f ℓ n : ℝ) ≤ (n : ℝ) ^ Ψ ℓ) ∧
  (∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ Ψ ℓ - Φ ℓ ∧ Ψ ℓ - Φ ℓ ≤ B) ∧
  Tendsto Φ atTop atTop

/-- Definitional equation for `IsNormalizedWeightFamily`. -/
theorem isNormalizedWeightFamily_def (f : ℕ → ℕ → ℕ) (Φ Ψ : ℕ → ℝ) :
    IsNormalizedWeightFamily f Φ Ψ =
      ((∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → 1 ≤ f ℓ n) ∧
        (∀ n : ℕ, 1 ≤ n → f 1 n = 1) ∧
        (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n →
          (n : ℝ) ^ Φ ℓ ≤ (f ℓ n : ℝ) ∧ (f ℓ n : ℝ) ≤ (n : ℝ) ^ Ψ ℓ) ∧
        (∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ Ψ ℓ - Φ ℓ ∧ Ψ ℓ - Φ ℓ ≤ B) ∧
        Tendsto Φ atTop atTop) := rfl

/-- Equivalence characterization for `IsNormalizedWeightFamily`. -/
@[simp, grind =]
theorem isNormalizedWeightFamily_iff {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} :
    IsNormalizedWeightFamily f Φ Ψ ↔
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n → 1 ≤ f ℓ n) ∧
      (∀ n : ℕ, 1 ≤ n → f 1 n = 1) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ Φ ℓ ≤ (f ℓ n : ℝ) ∧ (f ℓ n : ℝ) ≤ (n : ℝ) ^ Ψ ℓ) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ Ψ ℓ - Φ ℓ ∧ Ψ ℓ - Φ ℓ ≤ B) ∧
      Tendsto Φ atTop atTop := Iff.rfl

namespace IsNormalizedWeightFamily

variable {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}

/-- Every weight $f_\ell(n)$ for $\ell \ge 1$ and $n \ge 1$ is at least $1$. -/
theorem one_le (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    1 ≤ f ℓ n := hf.1 ℓ hℓ n hn

/-- Every weight $f_\ell(n)$ for $\ell \ge 1$ and $n \ge 1$ is strictly positive. -/
theorem pos_of_pos (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    0 < f ℓ n := hf.one_le hℓ hn

/-- The initial weight function satisfies $f_1(n) = 1$ for all $n \ge 1$. -/
theorem init_eq_one (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 1 ≤ n) :
    f 1 n = 1 := hf.2.1 n hn

/-- At $n = 1$, $f_\ell(1) = 1$ for every $\ell \ge 1$. -/
theorem apply_one_eq_one (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    f ℓ 1 = 1 := by
  have hle : (f ℓ 1 : ℝ) ≤ 1 := by
    simpa using (hf.2.2.1 ℓ hℓ 1 le_rfl).2
  have hge : 1 ≤ f ℓ 1 := hf.one_le hℓ le_rfl
  have hle' : f ℓ 1 ≤ 1 := by exact_mod_cast hle
  omega

/-- Lower power-growth bound $n^{\Phi(\ell)} \le f_\ell(n)$ for $\ell \ge 1$ and $n \ge 1$. -/
theorem rpow_le (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (n : ℝ) ^ Φ ℓ ≤ (f ℓ n : ℝ) := (hf.2.2.1 ℓ hℓ n hn).1

/-- Upper power-growth bound $f_\ell(n) \le n^{\Psi(\ell)}$ for $\ell \ge 1$ and $n \ge 1$. -/
theorem le_rpow (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (f ℓ n : ℝ) ≤ (n : ℝ) ^ Ψ ℓ := (hf.2.2.1 ℓ hℓ n hn).2

/-- Uniform positive bound $B > 0$ on the exponent gap $\Psi(\ell) - \Phi(\ell)$. -/
theorem exists_gap_bound (hf : IsNormalizedWeightFamily f Φ Ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ℓ, 1 ≤ ℓ → 0 ≤ Ψ ℓ - Φ ℓ ∧ Ψ ℓ - Φ ℓ ≤ B := hf.2.2.2.1

/-- For every $\ell \ge 1$, $\Phi(\ell) \le \Psi(\ell)$. -/
theorem phi_le_psi (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Φ ℓ ≤ Ψ ℓ := by
  obtain ⟨_, _, hB⟩ := hf.exists_gap_bound
  linarith [(hB ℓ hℓ).1]

/-- For every $\ell \ge 1$, $\Psi(\ell) \ge 0$ (evaluating the upper bound at $n = 2$ against
$f_\ell(2) \ge 1$). -/
theorem psi_nonneg (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 ≤ Ψ ℓ := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Ψ ℓ := by
    calc (1 : ℝ) ≤ (f ℓ 2 : ℝ) := by exact_mod_cast hf.one_le hℓ (by decide)
      _ ≤ (2 : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ (by decide)
  by_contra hneg
  push Not at hneg
  have hlt : (2 : ℝ) ^ Ψ ℓ < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
  rw [Real.rpow_zero] at hlt
  linarith

/-- The lower exponent $\Phi(\ell)$ tends to $+\infty$ as $\ell \to \infty$. -/
theorem tendsto_atTop (hf : IsNormalizedWeightFamily f Φ Ψ) :
    Tendsto Φ atTop atTop := hf.2.2.2.2

/-- The upper exponent $\Psi(\ell)$ also tends to $+\infty$ as $\ell \to \infty$. -/
theorem tendsto_psi_atTop (hf : IsNormalizedWeightFamily f Φ Ψ) :
    Tendsto Ψ atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hf.tendsto_atTop
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact hf.phi_le_psi hℓ

/-- Eventually for large $\ell$, $\Phi(\ell) \ge 0$. -/
theorem eventually_phi_nonneg (hf : IsNormalizedWeightFamily f Φ Ψ) :
    ∀ᶠ ℓ in atTop, 0 ≤ Φ ℓ :=
  hf.tendsto_atTop.eventually_ge_atTop 0

/-- Eventually for large $\ell$, $\Psi(\ell) \ge 0$. -/
theorem eventually_psi_nonneg (hf : IsNormalizedWeightFamily f Φ Ψ) :
    ∀ᶠ ℓ in atTop, 0 ≤ Ψ ℓ :=
  (eventually_ge_atTop 1).mono fun _ hℓ ↦ hf.psi_nonneg hℓ

/-- For every $\ell \ge 1$, the weight sequence $f_\ell$ has polynomial weight growth. -/
theorem hasPolyWeightGrowth (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Combinatorics.HasPolyWeightGrowth (f ℓ) := by
  refine ⟨1, ⌈Ψ ℓ⌉₊, fun m hm ↦ ?_⟩
  rw [one_mul]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hceil : Ψ ℓ ≤ (⌈Ψ ℓ⌉₊ : ℝ) := Nat.le_ceil (Ψ ℓ)
  have hrpow : (f ℓ m : ℝ) ≤ ((m ^ ⌈Ψ ℓ⌉₊ : ℕ) : ℝ) := by
    calc (f ℓ m : ℝ) ≤ (m : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ hm
      _ ≤ (m : ℝ) ^ (⌈Ψ ℓ⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hceil
      _ = ((m ^ ⌈Ψ ℓ⌉₊ : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
  exact_mod_cast hrpow

end IsNormalizedWeightFamily

/-- The canonical power-weight family $f_\ell(n) = n^{\ell - 1}$. -/
def powerWeightFamily (ℓ n : ℕ) : ℕ := n ^ (ℓ - 1)

/-- Definitional unfolding of `powerWeightFamily`. -/
theorem powerWeightFamily_def (ℓ n : ℕ) : powerWeightFamily ℓ n = n ^ (ℓ - 1) := rfl

@[simp, grind =]
theorem powerWeightFamily_apply (ℓ n : ℕ) : powerWeightFamily ℓ n = n ^ (ℓ - 1) := rfl

/-- The canonical power-weight family $f_\ell(n) = n^{\ell - 1}$ satisfies
`IsNormalizedWeightFamily` with $\Phi(\ell) = \Psi(\ell) = \ell - 1$. -/
theorem isNormalizedWeightFamily_powerWeightFamily :
    IsNormalizedWeightFamily powerWeightFamily
      (fun ℓ : ℕ ↦ (ℓ : ℝ) - 1) (fun ℓ : ℕ ↦ (ℓ : ℝ) - 1) := by
  refine ⟨?_, ?_, ?_, ⟨1, one_pos, fun _ _ ↦ by simp⟩, ?_⟩
  · intro ℓ _ n hn
    exact Nat.one_le_pow _ _ hn
  · intro n _
    simp [powerWeightFamily]
  · intro ℓ hℓ n _
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
    have heq : (powerWeightFamily ℓ n : ℝ) = (n : ℝ) ^ ((ℓ : ℝ) - 1) := by
      rw [powerWeightFamily_apply, Nat.cast_pow, ← hcast, Real.rpow_natCast]
    exact ⟨heq.symm.le, heq.le⟩
  · exact tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop

/-! ### 2. Partition counts, discriminants, generating series, divisor sums, and Euler product -/

/-- The restricted weighted partition count $p_{E, \ell}(n)$ with allowed part sizes in
$S = \mathbb{N}_{\ge 1} \setminus E$ and color multiplicity $f_\ell$. -/
noncomputable def restrictedPartitionCount (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCountOn (partSupport E) (f ℓ) n

/-- Definitional unfolding of `restrictedPartitionCount`. -/
theorem restrictedPartitionCount_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedPartitionCount E f ℓ n =
      Combinatorics.weightedPartitionCountOn (partSupport E) (f ℓ) n := rfl

/-- At $n = 0$, $p_{E, \ell}(0) = 1$. -/
@[simp, grind =]
theorem restrictedPartitionCount_zero (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedPartitionCount E f ℓ 0 = 1 :=
  Combinatorics.weightedPartitionCountOn_zero (partSupport E) (f ℓ)

/-- At $n = 1$, $p_{E, \ell}(1)$ equals $f_\ell(1)$ if $1 \notin E$ and $0$ otherwise. -/
theorem restrictedPartitionCount_one (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedPartitionCount E f ℓ 1 = (partSupport E).indicator (f ℓ) 1 :=
  Combinatorics.weightedPartitionCountOn_one (partSupport E) (f ℓ)

/-- When $1 \notin E$, $p_{E, \ell}(1) = f_\ell(1)$. -/
theorem restrictedPartitionCount_one_of_notMem {E : Set ℕ} (h1 : 1 ∉ E) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedPartitionCount E f ℓ 1 = f ℓ 1 := by
  rw [restrictedPartitionCount_one, Set.indicator_of_mem (one_mem_partSupport h1)]

/-- With an empty exception set $E = \emptyset$, `restrictedPartitionCount` recovers the
unrestricted weighted partition count. -/
@[simp]
theorem restrictedPartitionCount_empty (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedPartitionCount ∅ f ℓ n = Combinatorics.weightedPartitionCount (f ℓ) n := by
  rw [restrictedPartitionCount_def, ← Combinatorics.weightedPartitionCountOn_univ]
  exact Combinatorics.weightedPartitionCountOn_congr
    (fun m hm _ ↦ by simp [hm]) (fun _ _ _ _ ↦ rfl)

/-- Whenever $1 \notin E$ and $1 \le f_\ell(1)$, every partition count $p_{E, \ell}(n)$ is
strictly positive. -/
theorem restrictedPartitionCount_pos {E : Set ℕ} {f : ℕ → ℕ → ℕ} {ℓ : ℕ}
    (h1 : 1 ∉ E) (hf1 : 1 ≤ f ℓ 1) (n : ℕ) :
    0 < restrictedPartitionCount E f ℓ n := by
  rw [restrictedPartitionCount_def, Combinatorics.weightedPartitionCountOn_def]
  refine Combinatorics.weightedPartitionCount_pos ?_ n
  rwa [Set.indicator_of_mem (one_mem_partSupport h1)]

/-- Under `IsNormalizedWeightFamily f Φ Ψ`, $1 \notin E$, and $1 \le \ell$, every restricted
partition count $p_{E, \ell}(n)$ is strictly positive. -/
theorem IsNormalizedWeightFamily.restrictedPartitionCount_pos {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (n : ℕ) : 0 < restrictedPartitionCount E f ℓ n :=
  Papers.arxiv_2509_11246.restrictedPartitionCount_pos h1 (hf.one_le hℓ le_rfl) n

/-- At $\ell = 1$ with $f_1(n) = 1$ for $1 \le n$, `restrictedPartitionCount E f 1 n` equals the
combinatorial restricted partition count `Nat.Partition.restrictedCount (partSupport E) n`. -/
theorem restrictedPartitionCount_one_eq_restrictedCount (E : Set ℕ) {f : ℕ → ℕ → ℕ}
    (hf1 : ∀ m, 1 ≤ m → f 1 m = 1) (n : ℕ) :
    restrictedPartitionCount E f 1 n = Nat.Partition.restrictedCount (partSupport E) n := by
  classical
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have _ : IsTopologicalSemiring ℤ := ⟨⟩
  have hcongr : Combinatorics.weightedPartitionCountOn (partSupport E) (f 1) n =
      Combinatorics.weightedPartitionCount ((partSupport E).indicator (fun _ ↦ 1)) n := by
    rw [Combinatorics.weightedPartitionCountOn_def]
    refine Combinatorics.weightedPartitionCount_congr fun m hm _ ↦ ?_
    by_cases hmS : m ∈ partSupport E
    · rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmS, hf1 m hm]
    · rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem hmS]
  rw [restrictedPartitionCount_def, hcongr, Nat.Partition.restrictedCount_eq_card_restricted]
  refine Nat.cast_injective (R := ℤ) ?_
  have hp1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ)
    ((partSupport E).indicator (fun _ ↦ 1))
  have hp2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (· ∈ partSupport E)
  have hterm :
      (fun i : ℕ ↦
          if i + 1 ∈ partSupport E then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
        fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            ((partSupport E).indicator (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 m
    by_cases hm : m + 1 ∈ partSupport E
    · rw [ite_eq_left hm, Set.indicator_of_mem hm, pow_one]
      have hmul : (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · rw [ite_eq_right hm, Set.indicator_of_notMem hm, pow_zero, Units.val_one]
  rw [hterm] at hp2
  have hser := hp1.unique hp2
  have hc := congrArg (PowerSeries.coeff n) hser
  simpa [PowerSeries.coeff_weightedPartitionSeries] using hc

/-- Specialization of `restrictedPartitionCount_one_eq_restrictedCount` under
`IsNormalizedWeightFamily`. -/
theorem IsNormalizedWeightFamily.restrictedPartitionCount_one_eq_restrictedCount (E : Set ℕ)
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (n : ℕ) :
    restrictedPartitionCount E f 1 n = Nat.Partition.restrictedCount (partSupport E) n :=
  Papers.arxiv_2509_11246.restrictedPartitionCount_one_eq_restrictedCount E
    (fun _ hm ↦ hf.init_eq_one hm) n

/-- The prime-power (or base-$k$ power) exception set $E_k = \{k^m : m \ge 1\}$. -/
def primePowerExceptions (k : ℕ) : Set ℕ := {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ m = k ^ j}

/-- Definitional unfolding of `primePowerExceptions`. -/
theorem primePowerExceptions_def (k : ℕ) :
    primePowerExceptions k = {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ m = k ^ j} := rfl

@[simp, grind =]
theorem mem_primePowerExceptions_iff {k m : ℕ} :
    m ∈ primePowerExceptions k ↔ ∃ j : ℕ, 1 ≤ j ∧ m = k ^ j := Iff.rfl

/-- For every $k > 1$, $1 \notin E_k$ (since $k^j \ge k > 1$ for all $j \ge 1$). -/
theorem one_notMem_primePowerExceptions {k : ℕ} (hk : 1 < k) :
    1 ∉ primePowerExceptions k := by
  rintro ⟨j, hj, h1⟩
  have hge : k ≤ k ^ j := le_self_pow₀ (by omega) (by omega)
  omega

/-- Combinatorial cardinality identity for generalized $k$-regular partitions at $\ell = 1$:
$p_{E_k, 1}(n)$ counts partitions of $n$ having no part of the form $k^m$ ($m \ge 1$). -/
theorem restrictedPartitionCount_primePowerExceptions_one (k : ℕ) {f : ℕ → ℕ → ℕ}
    (hf1 : ∀ m, 1 ≤ m → f 1 m = 1) (n : ℕ) :
    restrictedPartitionCount (primePowerExceptions k) f 1 n =
      {p : Nat.Partition n | ∀ a ∈ p.parts, ∀ m : ℕ, 1 ≤ m → a ≠ k ^ m}.ncard := by
  rw [restrictedPartitionCount_one_eq_restrictedCount (primePowerExceptions k) hf1 n,
    Nat.Partition.restrictedCount_def]
  congr 1; ext p
  simp only [Set.mem_ofPred_eq, mem_partSupport_iff, mem_primePowerExceptions_iff]
  refine ⟨fun h a ha m hm heq ↦ (h a ha).2 ⟨m, hm, heq⟩,
    fun h a ha ↦ ⟨p.parts_pos ha, fun ⟨m, hm, heq⟩ ↦ h a ha m hm heq⟩⟩

/-- The signed discrete log-concavity discriminant
$\Delta_{E, \ell}(n) = p_{E, \ell}(n)^2 - p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)$ (equal to $0$
at $n = 0$). -/
noncomputable def restrictedDiscr (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℤ :=
  natLogConcaveDiscr (restrictedPartitionCount E f ℓ) n

/-- Definitional unfolding of `restrictedDiscr`. -/
theorem restrictedDiscr_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedDiscr E f ℓ n = natLogConcaveDiscr (restrictedPartitionCount E f ℓ) n := rfl

@[simp, grind =]
theorem restrictedDiscr_zero (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedDiscr E f ℓ 0 = 0 := natLogConcaveDiscr_zero _

/-- Evaluation of `restrictedDiscr` at any positive index $n \ge 1$. -/
theorem restrictedDiscr_of_one_le (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    restrictedDiscr E f ℓ n =
      (restrictedPartitionCount E f ℓ n : ℤ) ^ 2 -
        (restrictedPartitionCount E f ℓ (n - 1) : ℤ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℤ) :=
  natLogConcaveDiscr_of_one_le _ hn

/-- Successor evaluation of `restrictedDiscr`. -/
@[simp, grind =]
theorem restrictedDiscr_succ (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedDiscr E f ℓ (n + 1) =
      (restrictedPartitionCount E f ℓ (n + 1) : ℤ) ^ 2 -
        (restrictedPartitionCount E f ℓ n : ℤ) *
          (restrictedPartitionCount E f ℓ (n + 2) : ℤ) :=
  natLogConcaveDiscr_succ _ n

/-- Nonnegativity of $\Delta_{E, \ell}(n)$ at $n \ge 1$ is equivalent to `IsLogConcaveAt`. -/
theorem restrictedDiscr_nonneg_iff {E : Set ℕ} {f : ℕ → ℕ → ℕ} {ℓ n : ℕ} (hn : 1 ≤ n) :
    0 ≤ restrictedDiscr E f ℓ n ↔ IsLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  natLogConcaveDiscr_nonneg_iff hn

/-- Strict positivity of $\Delta_{E, \ell}(n)$ is equivalent to `IsStrictLogConcaveAt`. -/
@[simp]
theorem restrictedDiscr_pos_iff {E : Set ℕ} {f : ℕ → ℕ → ℕ} {ℓ n : ℕ} :
    0 < restrictedDiscr E f ℓ n ↔ IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  natLogConcaveDiscr_pos_iff

/-- Strict negativity of $\Delta_{E, \ell}(n)$ is equivalent to `IsStrictLogConvexAt`. -/
@[simp]
theorem restrictedDiscr_neg_iff {E : Set ℕ} {f : ℕ → ℕ → ℕ} {ℓ n : ℕ} :
    restrictedDiscr E f ℓ n < 0 ↔ IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  natLogConcaveDiscr_neg_iff

/-- Nonpositivity of $\Delta_{E, \ell}(n)$ at $n \ge 1$ is equivalent to `IsLogConvexAt`. -/
theorem restrictedDiscr_nonpos_iff {E : Set ℕ} {f : ℕ → ℕ → ℕ} {ℓ n : ℕ} (hn : 1 ≤ n) :
    restrictedDiscr E f ℓ n ≤ 0 ↔ IsLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  natLogConcaveDiscr_nonpos_iff hn

/-- The formal generating series $\sum_{n = 0}^{\infty} p_{E, \ell}(n)\, X^n \in R\llbracket X
\rrbracket$. -/
noncomputable def restrictedGeneratingSeries (R : Type*) [Semiring R] (E : Set ℕ)
    (f : ℕ → ℕ → ℕ) (ℓ : ℕ) : PowerSeries R :=
  PowerSeries.weightedPartitionSeries R ((partSupport E).indicator (f ℓ))

/-- Definitional unfolding of `restrictedGeneratingSeries`. -/
theorem restrictedGeneratingSeries_def (R : Type*) [Semiring R] (E : Set ℕ) (f : ℕ → ℕ → ℕ)
    (ℓ : ℕ) :
    restrictedGeneratingSeries R E f ℓ =
      PowerSeries.weightedPartitionSeries R ((partSupport E).indicator (f ℓ)) := rfl

/-- The $n$-th coefficient of `restrictedGeneratingSeries R E f ℓ` is `restrictedPartitionCount`. -/
@[simp, grind =]
theorem coeff_restrictedGeneratingSeries (R : Type*) [Semiring R] (E : Set ℕ) (f : ℕ → ℕ → ℕ)
    (ℓ n : ℕ) :
    PowerSeries.coeff n (restrictedGeneratingSeries R E f ℓ) =
      (restrictedPartitionCount E f ℓ n : R) := by
  rw [restrictedGeneratingSeries_def, PowerSeries.coeff_weightedPartitionSeries,
    restrictedPartitionCount_def, Combinatorics.weightedPartitionCountOn_def]

/-- The constant coefficient of `restrictedGeneratingSeries R E f ℓ` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_restrictedGeneratingSeries (R : Type*) [Semiring R] (E : Set ℕ)
    (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    PowerSeries.constantCoeff (restrictedGeneratingSeries R E f ℓ) = 1 :=
  PowerSeries.constantCoeff_weightedPartitionSeries R _

/-- The restricted weighted divisor sum $g_{E, \ell}(n) = \sum_{d \mid n,\, d \notin E} d\,
f_\ell(d)$. -/
noncomputable def restrictedDivisorSum (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) : ℕ :=
  by classical exact ∑ d ∈ n.divisors.filter (· ∉ E), d * f ℓ d

/-- Definitional unfolding of `restrictedDivisorSum`. -/
theorem restrictedDivisorSum_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedDivisorSum E f ℓ n =
      by classical exact ∑ d ∈ n.divisors.filter (· ∉ E), d * f ℓ d := rfl

/-- Explicit `Finset.filter` formula for `restrictedDivisorSum` under `[DecidablePred (· ∉ E)]`. -/
theorem restrictedDivisorSum_eq_sum_filter (E : Set ℕ) [DecidablePred (· ∉ E)]
    (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    restrictedDivisorSum E f ℓ n = ∑ d ∈ n.divisors.filter (· ∉ E), d * f ℓ d := by
  rw [restrictedDivisorSum_def]
  exact Finset.sum_congr (by ext d; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem restrictedDivisorSum_zero (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedDivisorSum E f ℓ 0 = 0 := by classical simp [restrictedDivisorSum_def]

/-- The restricted power divisor sum
$\sigma_{E, \ell}(n) = \sum_{d \mid n,\, d \notin E} d^\ell$. -/
noncomputable def restrictedSigma (E : Set ℕ) (ℓ n : ℕ) : ℕ :=
  by classical exact ∑ d ∈ n.divisors.filter (· ∉ E), d ^ ℓ

/-- Definitional unfolding of `restrictedSigma`. -/
theorem restrictedSigma_def (E : Set ℕ) (ℓ n : ℕ) :
    restrictedSigma E ℓ n = by classical exact ∑ d ∈ n.divisors.filter (· ∉ E), d ^ ℓ := rfl

/-- Explicit `Finset.filter` formula for `restrictedSigma` under `[DecidablePred (· ∉ E)]`. -/
theorem restrictedSigma_eq_sum_filter (E : Set ℕ) [DecidablePred (· ∉ E)] (ℓ n : ℕ) :
    restrictedSigma E ℓ n = ∑ d ∈ n.divisors.filter (· ∉ E), d ^ ℓ := by
  rw [restrictedSigma_def]
  exact Finset.sum_congr (by ext d; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem restrictedSigma_zero (E : Set ℕ) (ℓ : ℕ) : restrictedSigma E ℓ 0 = 0 := by
  classical simp [restrictedSigma_def]

/-- Identification of `restrictedDivisorSum E f ℓ n` with
`Combinatorics.weightedDivisorSum ((partSupport E).indicator (f ℓ)) n`. -/
theorem restrictedDivisorSum_eq_weightedDivisorSum_indicator (E : Set ℕ) (f : ℕ → ℕ → ℕ)
    (ℓ n : ℕ) :
    Combinatorics.weightedDivisorSum ((partSupport E).indicator (f ℓ)) n =
      restrictedDivisorSum E f ℓ n := by
  classical
  rw [Combinatorics.weightedDivisorSum_def, restrictedDivisorSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  by_cases hdE : d ∉ E
  · have hm : d ∈ partSupport E := ⟨hd1, hdE⟩
    rw [Set.indicator_of_mem hm, ite_eq_left hdE]
  · have hnm : d ∉ partSupport E := fun h ↦ hdE h.2
    rw [Set.indicator_of_notMem hnm, ite_eq_right hdE, mul_zero]

/-- Specializing `restrictedDivisorSum` to `powerWeightFamily` ($f_\ell(d) = d^{\ell - 1}$) for
$\ell \ge 1$ recovers $\sigma_{E, \ell}(n)$. -/
theorem restrictedDivisorSum_powerWeightFamily (E : Set ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    restrictedDivisorSum E powerWeightFamily ℓ n = restrictedSigma E ℓ n := by
  classical
  rw [restrictedDivisorSum_def, restrictedSigma_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [powerWeightFamily_apply, ← pow_succ', Nat.sub_add_cancel hℓ]

/-- At $\ell = 1$ with $f_1(d) = 1$ for $1 \le d$, $g_{E, 1}(n) = \sigma_{E, 1}(n)$. -/
theorem restrictedDivisorSum_one_eq_restrictedSigma (E : Set ℕ) {f : ℕ → ℕ → ℕ}
    (hf1 : ∀ d, 1 ≤ d → f 1 d = 1) (n : ℕ) :
    restrictedDivisorSum E f 1 n = restrictedSigma E 1 n := by
  classical
  rw [restrictedDivisorSum_def, restrictedSigma_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  rw [hf1 d hd1, mul_one, pow_one]

/-- With no exceptions ($E = \emptyset$), $\sigma_{\emptyset, \ell}(n)$ equals the classical
divisor power sum `ArithmeticFunction.sigma ℓ n` for every $\ell$ and $n$. -/
@[simp]
theorem restrictedSigma_empty (ℓ n : ℕ) :
    restrictedSigma ∅ ℓ n = ArithmeticFunction.sigma ℓ n := by
  classical
  rw [restrictedSigma_def, ArithmeticFunction.sigma_apply]
  simp

/-- Formal Euler infinite-product identity (`HasProd` form) for `restrictedGeneratingSeries` in
`PowerSeries.WithPiTopology` over any topological commutative ring $R$. -/
theorem hasProd_restrictedGeneratingSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    HasProd
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
          ((partSupport E).indicator (f ℓ) (m + 1)) : R⟦X⟧ˣ) : R⟦X⟧))
      (restrictedGeneratingSeries R E f ℓ) :=
  PowerSeries.hasProd_weightedPartitionSeries _

/-- Formal Euler infinite-product identity (`tprod` form) for `restrictedGeneratingSeries` over
any Hausdorff topological commutative ring $R$. -/
theorem restrictedGeneratingSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedGeneratingSeries R E f ℓ =
      ∏' m : ℕ,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
          ((partSupport E).indicator (f ℓ) (m + 1)) : R⟦X⟧ˣ) : R⟦X⟧) :=
  PowerSeries.weightedPartitionSeries_eq_tprod _

/-- Formal exponential identity over any commutative $\mathbb{Q}$-algebra $A$:
$$\sum_{n = 0}^{\infty} p_{E, \ell}(n)\, X^n
  = \exp\!\left(\sum_{n = 1}^{\infty} g_{E, \ell}(n)\, \frac{X^n}{n}\right).$$ -/
theorem restrictedGeneratingSeries_eq_subst_exp (A : Type*) [CommRing A] [Algebra ℚ A]
    (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    restrictedGeneratingSeries A E f ℓ =
      (PowerSeries.exp A).subst
        (PowerSeries.mk fun n ↦
          if n = 0 then 0 else algebraMap ℚ A ((restrictedDivisorSum E f ℓ n : ℚ) / (n : ℚ))) := by
  rw [restrictedGeneratingSeries_def, PowerSeries.weightedPartitionSeries_eq_plethysticExp,
    PowerSeries.plethysticExp_def]
  congr 1
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [PowerSeries.coeff_divisorTransform_mk_natCast _ hn, PowerSeries.coeff_mk,
      ite_eq_right hn, restrictedDivisorSum_eq_weightedDivisorSum_indicator]

/-- Real analytic unit-disc Euler infinite-product identity on $|q| < 1$ under
`IsNormalizedWeightFamily` and $1 \le \ell$:
$$\sum_{n = 0}^{\infty} p_{E, \ell}(n)\, q^n
  = \prod_{n \in S} ((1 - q^n)^{f_\ell(n)})^{-1}.$$ -/
theorem tsum_real_restrictedPartitionCount_eq_tprod {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (restrictedPartitionCount E f ℓ n : ℝ) * q ^ n) =
      ∏' n : partSupport E, ((1 - q ^ (n : ℕ)) ^ f ℓ n)⁻¹ := by
  rw [show (fun n : ℕ ↦ (restrictedPartitionCount E f ℓ n : ℝ) * q ^ n) =
      fun n : ℕ ↦ (Combinatorics.weightedPartitionCountOn (partSupport E) (f ℓ) n : ℝ) * q ^ n
      from rfl]
  exact Combinatorics.tsum_real_weightedPartitionCountOn_eq_tprod
    (S := partSupport E) (fun _ hk ↦ hk.1) (hf.hasPolyWeightGrowth hℓ) hq

/-- Complex analytic unit-disc Euler infinite-product identity on $\lVert q \rVert < 1$ under
`IsNormalizedWeightFamily` and $1 \le \ell$:
$$\sum_{n = 0}^{\infty} p_{E, \ell}(n)\, q^n
  = \prod_{n \in S} ((1 - q^n)^{f_\ell(n)})^{-1}.$$ -/
theorem tsum_complex_restrictedPartitionCount_eq_tprod {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (restrictedPartitionCount E f ℓ n : ℂ) * q ^ n) =
      ∏' n : partSupport E, ((1 - q ^ (n : ℕ)) ^ f ℓ n)⁻¹ := by
  rw [show (fun n : ℕ ↦ (restrictedPartitionCount E f ℓ n : ℂ) * q ^ n) =
      fun n : ℕ ↦ (Combinatorics.weightedPartitionCountOn (partSupport E) (f ℓ) n : ℂ) * q ^ n
      from rfl]
  exact Combinatorics.tsum_complex_weightedPartitionCountOn_eq_tprod
    (S := partSupport E) (fun _ hk ↦ hk.1) (hf.hasPolyWeightGrowth hℓ) hq

/-- Kostant's ordered-composition expansion for $p_{E, \ell}(n)$ ($1 \le n$) stratified by
composition length $1 \le k \le n$:
$$p_{E, \ell}(n) = \sum_{k = 1}^{n} \frac{1}{k!}
  \sum_{K \in \mathcal{C}_+(k, n)} \prod_{m \in K} \frac{g_{E, \ell}(m)}{m}.$$ -/
theorem restrictedPartitionCount_eq_sum_Icc (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    (restrictedPartitionCount E f ℓ n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℝ)) *
        ∑ K ∈ Combinatorics.posCompositionsOfLength k n,
          (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  rw [restrictedPartitionCount_def, Combinatorics.weightedPartitionCountOn_def,
    Combinatorics.weightedPartitionCount_eq_sum_Icc (K := ℝ) _ hn]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun K _ ↦
    congrArg List.prod (List.map_congr_left fun m _ ↦ ?_))
  rw [restrictedDivisorSum_eq_weightedDivisorSum_indicator]

/-- Unstratified Kostant ordered-composition expansion for $p_{E, \ell}(n)$ over all positive
compositions of $n$ (valid for all $n \in \mathbb{N}$, including $n = 0$). -/
theorem restrictedPartitionCount_eq_sum_posCompositions (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ n : ℕ) :
    (restrictedPartitionCount E f ℓ n : ℝ) =
      ∑ K ∈ Combinatorics.posCompositions n,
        (1 / (K.length.factorial : ℝ)) *
          (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  rw [restrictedPartitionCount_def, Combinatorics.weightedPartitionCountOn_def,
    Combinatorics.natCast_weightedPartitionCount_eq_sum_posCompositions (A := ℝ)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [map_div₀, map_one, map_natCast]
  congr 2
  exact List.map_congr_left fun m _ ↦ by rw [restrictedDivisorSum_eq_weightedDivisorSum_indicator]

/-! ### 3. Largest allowed divisor and fundamental divisor-sum bounds -/

/-- The largest divisor $n_S$ of $n$ belonging to $S = \mathbb{N}_{\ge 1} \setminus E$
(equal to $0$ at $n = 0$). -/
noncomputable def largestAllowedDivisor (E : Set ℕ) (n : ℕ) : ℕ :=
  by classical exact (n.divisors.filter (· ∈ partSupport E)).sup id

/-- Definitional unfolding of `largestAllowedDivisor`. -/
theorem largestAllowedDivisor_def (E : Set ℕ) (n : ℕ) :
    largestAllowedDivisor E n =
      by classical exact (n.divisors.filter (· ∈ partSupport E)).sup id := rfl

@[simp, grind =]
theorem largestAllowedDivisor_zero (E : Set ℕ) : largestAllowedDivisor E 0 = 0 := by
  classical simp [largestAllowedDivisor_def]

/-- Every allowed divisor $d \mid n$ with $d \in S$ satisfies $d \le n_S$. -/
theorem le_largestAllowedDivisor {E : Set ℕ} {d n : ℕ} (hn : 1 ≤ n) (hd : d ∣ n)
    (hdS : d ∈ partSupport E) : d ≤ largestAllowedDivisor E n := by
  classical
  rw [largestAllowedDivisor_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, hdS⟩)

/-- For $1 \notin E$ and $1 \le n$, $1 \le n_S$. -/
theorem one_le_largestAllowedDivisor {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ largestAllowedDivisor E n :=
  le_largestAllowedDivisor hn (one_dvd n) (one_mem_partSupport h1)

/-- For $1 \notin E$ and $1 \le n$, $0 < n_S$. -/
theorem largestAllowedDivisor_pos {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    0 < largestAllowedDivisor E n :=
  one_le_largestAllowedDivisor h1 hn

private theorem largestAllowedDivisor_mem_filter {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    largestAllowedDivisor E n ∈
      by classical exact n.divisors.filter (· ∈ partSupport E) := by
  classical
  let s := n.divisors.filter (· ∈ partSupport E)
  have hne : s.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, one_mem_partSupport h1⟩⟩
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup s hne id
  change s.sup id ∈ s
  rwa [hsup]

/-- For $1 \notin E$ and $1 \le n$, $n_S$ belongs to `partSupport E`. -/
theorem largestAllowedDivisor_mem_partSupport {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    largestAllowedDivisor E n ∈ partSupport E := by
  classical
  exact (Finset.mem_filter.mp (largestAllowedDivisor_mem_filter h1 hn)).2

/-- For $1 \notin E$ and $1 \le n$, $n_S$ divides $n$. -/
theorem largestAllowedDivisor_dvd {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    largestAllowedDivisor E n ∣ n := by
  classical
  exact Nat.dvd_of_mem_divisors
    (Finset.mem_filter.mp (largestAllowedDivisor_mem_filter h1 hn)).1

/-- For $1 \le n$, $n_S \le n$. -/
theorem largestAllowedDivisor_le_self (E : Set ℕ) (n : ℕ) :
    largestAllowedDivisor E n ≤ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [largestAllowedDivisor_def]
    exact Finset.sup_le fun d hd ↦
      Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)

/-- When $1 \le n$ and $n \notin E$, the largest allowed divisor is $n_S = n$. -/
theorem largestAllowedDivisor_eq_self_of_notMem {E : Set ℕ} {n : ℕ} (hn : 1 ≤ n) (hnE : n ∉ E) :
    largestAllowedDivisor E n = n :=
  le_antisymm (largestAllowedDivisor_le_self E n)
    (le_largestAllowedDivisor hn (dvd_refl n) ⟨hn, hnE⟩)

/-- When $1 \notin E$, $1 \le n$, and $n \in E$, $n_S \le n / 2$. -/
theorem largestAllowedDivisor_le_half_of_mem {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hnE : n ∈ E) : largestAllowedDivisor E n ≤ n / 2 := by
  obtain ⟨q, hq⟩ := largestAllowedDivisor_dvd h1 hn
  have hmem := largestAllowedDivisor_mem_partSupport h1 hn
  have hne_n : largestAllowedDivisor E n ≠ n := fun heq ↦ hmem.2 (heq.symm ▸ hnE)
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q'
    · rw [mul_zero] at hq; omega
    · simp only [zero_add, mul_one] at hq; exact absurd hq.symm hne_n
    · omega
  exact (Nat.le_div_iff_mul_le (by decide)).mpr
    ((Nat.mul_le_mul_left (largestAllowedDivisor E n) hq2).trans hq.symm.le)

/-- When $1 \notin E$, $1 \le n$, and $n \in E$, $n_S < n$. -/
theorem largestAllowedDivisor_lt_self_of_mem {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hnE : n ∈ E) : largestAllowedDivisor E n < n :=
  (largestAllowedDivisor_le_half_of_mem h1 hn hnE).trans_lt (Nat.div_lt_self hn (by decide))

/-- Lower fundamental bound on $g_{E, \ell}(n)$:
$$(n_S)^{\Phi(\ell) + 1} \le g_{E, \ell}(n).$$ -/
theorem rpow_largestAllowedDivisor_le_restrictedDivisorSum {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (largestAllowedDivisor E n : ℝ) ^ (Φ ℓ + 1) ≤ (restrictedDivisorSum E f ℓ n : ℝ) := by
  classical
  set d := largestAllowedDivisor E n
  have hdS : d ∈ partSupport E := largestAllowedDivisor_mem_partSupport h1 hn
  have hd_dvd : d ∣ n := largestAllowedDivisor_dvd h1 hn
  have hd_mem : d ∈ n.divisors.filter (· ∉ E) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hdS.2⟩
  have hterm : d * f ℓ d ≤ restrictedDivisorSum E f ℓ n := by
    rw [restrictedDivisorSum_def]
    exact Finset.single_le_sum (f := fun c ↦ c * f ℓ c) (fun _ _ ↦ Nat.zero_le _) hd_mem
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hdS.1
  calc (d : ℝ) ^ (Φ ℓ + 1)
      = (d : ℝ) * (d : ℝ) ^ Φ ℓ := by rw [Real.rpow_add hd_pos, Real.rpow_one, mul_comm]
    _ ≤ (d : ℝ) * (f ℓ d : ℝ) := mul_le_mul_of_nonneg_left (hf.rpow_le hℓ hdS.1) hd_pos.le
    _ = ((d * f ℓ d : ℕ) : ℝ) := (Nat.cast_mul d (f ℓ d)).symm
    _ ≤ (restrictedDivisorSum E f ℓ n : ℝ) := by exact_mod_cast hterm

/-- Upper fundamental bound on $g_{E, \ell}(n)$:
$$g_{E, \ell}(n) \le \sigma_{E, 1}(n)\, (n_S)^{\Psi(\ell)}.$$ -/
theorem restrictedDivisorSum_le_restrictedSigma_mul_rpow {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (restrictedDivisorSum E f ℓ n : ℝ) ≤
      (restrictedSigma E 1 n : ℝ) * (largestAllowedDivisor E n : ℝ) ^ Ψ ℓ := by
  classical
  rw [restrictedDivisorSum_def, restrictedSigma_def, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd_div, hdE⟩ := Finset.mem_filter.mp hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
  have hd_le : d ≤ largestAllowedDivisor E n :=
    le_largestAllowedDivisor hn (Nat.dvd_of_mem_divisors hd_div) ⟨hd1, hdE⟩
  have hψ : 0 ≤ Ψ ℓ := hf.psi_nonneg hℓ
  rw [Nat.cast_mul, pow_one]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  calc (f ℓ d : ℝ) ≤ (d : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ hd1
    _ ≤ (largestAllowedDivisor E n : ℝ) ^ Ψ ℓ :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le) hψ

/-- Two-sided fundamental divisor-sum inequality:
$$(n_S)^{\Phi(\ell) + 1} \le g_{E, \ell}(n) \le \sigma_{E, 1}(n)\, (n_S)^{\Psi(\ell)}.$$ -/
theorem restrictedDivisorSum_bounds {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (largestAllowedDivisor E n : ℝ) ^ (Φ ℓ + 1) ≤ (restrictedDivisorSum E f ℓ n : ℝ) ∧
      (restrictedDivisorSum E f ℓ n : ℝ) ≤
        (restrictedSigma E 1 n : ℝ) * (largestAllowedDivisor E n : ℝ) ^ Ψ ℓ :=
  ⟨rpow_largestAllowedDivisor_le_restrictedDivisorSum hf h1 hℓ hn,
    restrictedDivisorSum_le_restrictedSigma_mul_rpow hf hℓ hn⟩

/-! ### 4. Maximum support product, Kostant sandwich bounds, and quotient criterion -/

/-- The finite set of all positive compositions of $n$ whose parts all belong to
$S = \mathbb{N}_{\ge 1} \setminus E$. -/
noncomputable def supportCompositions (E : Set ℕ) (n : ℕ) : Finset (List ℕ) :=
  by classical exact (Combinatorics.posCompositions n).filter (fun K ↦ ∀ m ∈ K, m ∈ partSupport E)

/-- Definitional unfolding of `supportCompositions`. -/
theorem supportCompositions_def (E : Set ℕ) (n : ℕ) :
    supportCompositions E n =
      by
        classical
        exact (Combinatorics.posCompositions n).filter (fun K ↦ ∀ m ∈ K, m ∈ partSupport E) :=
  rfl

/-- Membership characterization for `supportCompositions E n`. -/
@[simp, grind =]
theorem mem_supportCompositions_iff {E : Set ℕ} {n : ℕ} {K : List ℕ} :
    K ∈ supportCompositions E n ↔ K.sum = n ∧ ∀ m ∈ K, m ∈ partSupport E := by
  classical
  rw [supportCompositions_def, Finset.mem_filter, Combinatorics.mem_posCompositions_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hS⟩ ↦ ⟨hsum, hS⟩,
    fun ⟨hsum, hS⟩ ↦ ⟨⟨fun m hm ↦ (hS m hm).1, hsum⟩, hS⟩⟩

/-- At $n = 0$, the unique $S$-composition is the empty list `[]`. -/
@[simp]
theorem supportCompositions_zero (E : Set ℕ) : supportCompositions E 0 = {[]} := by
  ext K
  simp only [mem_supportCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, hS⟩ ↦ List.eq_nil_iff_forall_not_mem.mpr fun m hm ↦ ?_,
    fun h ↦ by subst h; simp⟩
  have h1 : 1 ≤ m := (hS m hm).1
  have hle : m ≤ K.sum := List.le_sum_of_mem hm
  omega

/-- When $1 \notin E$, the all-ones composition `List.replicate n 1` belongs to
`supportCompositions E n` for every $n \in \mathbb{N}$. -/
theorem replicate_one_mem_supportCompositions {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    List.replicate n 1 ∈ supportCompositions E n := by
  rw [mem_supportCompositions_iff]
  refine ⟨by simp, fun m hm ↦ ?_⟩
  rw [List.eq_of_mem_replicate hm]
  exact one_mem_partSupport h1

/-- When $1 \notin E$, `supportCompositions E n` is nonempty for every $n \in \mathbb{N}$. -/
theorem supportCompositions_nonempty {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    (supportCompositions E n).Nonempty :=
  ⟨List.replicate n 1, replicate_one_mem_supportCompositions h1 n⟩

/-- The maximum product $M_E(n) = \max_{K \in \mathrm{supportCompositions}(E, n)} \prod_{m \in K} m$
of parts over all $S$-compositions of $n$. -/
noncomputable def maxSupportProduct (E : Set ℕ) (n : ℕ) : ℕ :=
  (supportCompositions E n).sup List.prod

/-- Definitional unfolding of `maxSupportProduct`. -/
theorem maxSupportProduct_def (E : Set ℕ) (n : ℕ) :
    maxSupportProduct E n = (supportCompositions E n).sup List.prod := rfl

/-- At $n = 0$, $M_E(0) = 1$. -/
@[simp, grind =]
theorem maxSupportProduct_zero (E : Set ℕ) : maxSupportProduct E 0 = 1 := by
  rw [maxSupportProduct_def, supportCompositions_zero, Finset.sup_singleton, List.prod_nil]

/-- Every $K \in \mathrm{supportCompositions}(E, n)$ satisfies $\prod K \le M_E(n)$. -/
theorem prod_le_maxSupportProduct {E : Set ℕ} {n : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) : K.prod ≤ maxSupportProduct E n :=
  Finset.le_sup (f := List.prod) hK

/-- When $1 \notin E$, $1 \le M_E(n)$ for all $n \in \mathbb{N}$. -/
theorem one_le_maxSupportProduct {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    1 ≤ maxSupportProduct E n := by
  simpa using prod_le_maxSupportProduct (replicate_one_mem_supportCompositions h1 n)

/-- When $1 \notin E$, $0 < M_E(n)$ for all $n \in \mathbb{N}$. -/
theorem maxSupportProduct_pos {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    0 < maxSupportProduct E n :=
  one_le_maxSupportProduct h1 n

/-- At $n = 1$ with $1 \notin E$, $M_E(1) = 1$. -/
@[simp]
theorem maxSupportProduct_one {E : Set ℕ} (h1 : 1 ∉ E) : maxSupportProduct E 1 = 1 := by
  refine le_antisymm (Finset.sup_le fun K hK ↦ ?_) (one_le_maxSupportProduct h1 1)
  have hmem : K ∈ Combinatorics.posCompositions 1 := by
    rcases mem_supportCompositions_iff.mp hK with ⟨hsum, hS⟩
    exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
  rw [Combinatorics.posCompositions_one, Finset.mem_singleton] at hmem
  subst hmem; simp

/-- When $1 \notin E$, there exists a maximizing composition $K \in \mathrm{supportCompositions}(E,
n)$ with $\prod K = M_E(n)$. -/
theorem exists_mem_supportCompositions_prod_eq {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    ∃ K ∈ supportCompositions E n, K.prod = maxSupportProduct E n := by
  obtain ⟨K, hK, hsup⟩ :=
    Finset.exists_mem_eq_sup (supportCompositions E n) (supportCompositions_nonempty h1 n)
      List.prod
  exact ⟨K, hK, hsup.symm⟩

/-- Supermultiplicativity of $M_E$: for $1 \notin E$, $M_E(a)\, M_E(b) \le M_E(a + b)$. -/
theorem maxSupportProduct_mul_le_add {E : Set ℕ} (h1 : 1 ∉ E) (a b : ℕ) :
    maxSupportProduct E a * maxSupportProduct E b ≤ maxSupportProduct E (a + b) := by
  obtain ⟨Ka, hKa, hpa⟩ := exists_mem_supportCompositions_prod_eq h1 a
  obtain ⟨Kb, hKb, hpb⟩ := exists_mem_supportCompositions_prod_eq h1 b
  rw [mem_supportCompositions_iff] at hKa hKb
  have hab : Ka ++ Kb ∈ supportCompositions E (a + b) := by
    rw [mem_supportCompositions_iff]
    refine ⟨by rw [List.sum_append, hKa.1, hKb.1], fun m hm ↦ ?_⟩
    exact (List.mem_append.mp hm).elim (hKa.2 m) (hKb.2 m)
  rw [← hpa, ← hpb, ← List.prod_append]
  exact prod_le_maxSupportProduct hab

/-- Monotonicity of $M_E$: when $1 \notin E$ and $m \le n$, $M_E(m) \le M_E(n)$. -/
theorem maxSupportProduct_mono {E : Set ℕ} (h1 : 1 ∉ E) {m n : ℕ} (hmn : m ≤ n) :
    maxSupportProduct E m ≤ maxSupportProduct E n := by
  calc maxSupportProduct E m
      ≤ maxSupportProduct E m * maxSupportProduct E (n - m) :=
        Nat.le_mul_of_pos_right _ (maxSupportProduct_pos h1 (n - m))
    _ ≤ maxSupportProduct E (m + (n - m)) := maxSupportProduct_mul_le_add h1 m (n - m)
    _ = maxSupportProduct E n := by rw [Nat.add_sub_of_le hmn]

/-- Any list $L$ of allowed parts with $\sum L \le n$ has product $\prod L \le M_E(n)$ (assuming
$1 \notin E$, by padding with $n - \sum L$ ones). -/
theorem prod_le_maxSupportProduct_of_sum_le {E : Set ℕ} (h1 : 1 ∉ E) {L : List ℕ} {n : ℕ}
    (hS : ∀ m ∈ L, m ∈ partSupport E) (hsum : L.sum ≤ n) :
    L.prod ≤ maxSupportProduct E n := by
  have hmem : L ++ List.replicate (n - L.sum) 1 ∈ supportCompositions E n := by
    rw [mem_supportCompositions_iff]
    refine ⟨by simp; omega, fun m hm ↦ ?_⟩
    rcases List.mem_append.mp hm with hmL | hm1
    · exact hS m hmL
    · rw [List.eq_of_mem_replicate hm1]; exact one_mem_partSupport h1
  simpa using prod_le_maxSupportProduct hmem

private lemma sum_map_largestAllowedDivisor_le (E : Set ℕ) :
    ∀ L : List ℕ, (L.map (largestAllowedDivisor E)).sum ≤ L.sum
  | [] => le_rfl
  | a :: L => Nat.add_le_add (largestAllowedDivisor_le_self E a)
      (sum_map_largestAllowedDivisor_le E L)

/-- For any positive composition $K \in \mathrm{posCompositions}(n)$ and $1 \notin E$, the product
$\prod_{m \in K} m_S$ of largest allowed divisors is at most $M_E(n)$. -/
theorem prod_map_largestAllowedDivisor_le {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ} {K : List ℕ}
    (hK : K ∈ Combinatorics.posCompositions n) :
    (K.map (largestAllowedDivisor E)).prod ≤ maxSupportProduct E n := by
  rcases Combinatorics.mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
  refine prod_le_maxSupportProduct_of_sum_le h1 (fun d hd ↦ ?_)
    (hsum ▸ sum_map_largestAllowedDivisor_le E K)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
  exact largestAllowedDivisor_mem_partSupport h1 (hpos m hm)

/-- If $K \in \mathrm{posCompositions}(n)$ ($1 \notin E$, $1 \le n$) has at least one part in $E$,
then $\prod_{m \in K} m_S \le M_E(n - 1)$. -/
theorem prod_map_largestAllowedDivisor_le_pred_of_exists_mem {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ}
    {K : List ℕ} (hK : K ∈ Combinatorics.posCompositions n) (hex : ∃ m ∈ K, m ∈ E) :
    (K.map (largestAllowedDivisor E)).prod ≤ maxSupportProduct E (n - 1) := by
  rcases Combinatorics.mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
  obtain ⟨m₀, hm₀K, hm₀E⟩ := hex
  have hlt : (K.map (largestAllowedDivisor E)).sum < K.sum := by
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hm₀K
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h1' := sum_map_largestAllowedDivisor_le E L₁
    have h2' := sum_map_largestAllowedDivisor_le E L₂
    have hlt0 := largestAllowedDivisor_lt_self_of_mem h1 (hpos m₀ (by simp)) hm₀E
    omega
  refine prod_le_maxSupportProduct_of_sum_le h1 (fun d hd ↦ ?_) (by omega)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
  exact largestAllowedDivisor_mem_partSupport h1 (hpos m hm)

private lemma list_prod_mul_eq {α : Type*} [CommMonoid α] (L : List ℕ) (u v : ℕ → α) :
    (L.map fun m ↦ u m * v m).prod = (L.map u).prod * (L.map v).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private lemma list_prod_rpow_natCast (L : List ℕ) (x : ℝ) :
    (L.map fun m : ℕ ↦ (m : ℝ) ^ x).prod = ((L.prod : ℕ) : ℝ) ^ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
    exact (Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg L.prod)).symm

private lemma list_prod_map_nonneg (L : List ℕ) (u : ℕ → ℝ) (hu : ∀ m, 0 ≤ u m) :
    0 ≤ (L.map u).prod :=
  List.prod_nonneg fun y hy ↦ by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy; exact hu m

private lemma list_prod_map_le {L : List ℕ} {u v : ℕ → ℝ} (hpos : ∀ m ∈ L, 1 ≤ m)
    (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) (hle : ∀ m, 1 ≤ m → u m ≤ v m) :
    (L.map u).prod ≤ (L.map v).prod := by
  induction L with
  | nil => simp
  | cons m L' ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hle m (hpos m List.mem_cons_self))
      (ih fun x hx ↦ hpos x (List.mem_cons_of_mem m hx))
      (list_prod_map_nonneg L' u hu) (hv m)

/-- Kostant upper bound on $p_{E, \ell}(n)$:
$$p_{E, \ell}(n) \le p_{E, 1}(n)\, M_E(n)^{\Psi(\ell)}.$$ -/
theorem restrictedPartitionCount_le_mul_rpow {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (restrictedPartitionCount E f ℓ n : ℝ) ≤
      (restrictedPartitionCount E f 1 n : ℝ) * (maxSupportProduct E n : ℝ) ^ Ψ ℓ := by
  rw [restrictedPartitionCount_eq_sum_posCompositions E f ℓ n,
    restrictedPartitionCount_eq_sum_posCompositions E f 1 n, Finset.sum_mul]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hpos : ∀ m ∈ K, 1 ≤ m := (Combinatorics.mem_posCompositions_iff.mp hK).1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1_term :
      (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod ≤
        (K.map fun m ↦ ((restrictedSigma E 1 m : ℝ) / (m : ℝ)) *
          (largestAllowedDivisor E m : ℝ) ^ Ψ ℓ).prod :=
    list_prod_map_le hpos (fun _ ↦ by positivity)
      (fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      fun m hm1 ↦ by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (restrictedDivisorSum_le_restrictedSigma_mul_rpow hf hℓ hm1) (Nat.cast_nonneg m)
  refine h1_term.trans ?_
  rw [list_prod_mul_eq]
  have hsig : (K.map fun m ↦ (restrictedSigma E 1 m : ℝ) / (m : ℝ)).prod =
      (K.map fun m ↦ (restrictedDivisorSum E f 1 m : ℝ) / (m : ℝ)).prod :=
    congrArg List.prod (List.map_congr_left fun m _ ↦ by
      rw [restrictedDivisorSum_one_eq_restrictedSigma E (fun _ hd ↦ hf.init_eq_one hd)])
  rw [hsig]
  refine mul_le_mul_of_nonneg_left ?_ (list_prod_map_nonneg K _ fun _ ↦ by positivity)
  have hrp : (K.map fun m ↦ (largestAllowedDivisor E m : ℝ) ^ Ψ ℓ).prod =
      (((K.map (largestAllowedDivisor E)).prod : ℕ) : ℝ) ^ Ψ ℓ := by
    rw [← list_prod_rpow_natCast (K.map (largestAllowedDivisor E)) (Ψ ℓ), List.map_map]; rfl
  rw [hrp]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast prod_map_largestAllowedDivisor_le h1 hK) (hf.psi_nonneg hℓ)

/-- The total factorial-weighted multiplicity
$\sum_{K \in \mathrm{supportCompositions}(E, n),\, \prod K = M_E(n)} \frac{1}{|K|!}$
of compositions achieving $M_E(n)$. -/
noncomputable def maxSupportWeightSum (E : Set ℕ) (n : ℕ) : ℝ :=
  by
    classical
    exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n),
      (1 / (K.length.factorial : ℝ))

/-- Definitional unfolding of `maxSupportWeightSum`. -/
theorem maxSupportWeightSum_def (E : Set ℕ) (n : ℕ) :
    maxSupportWeightSum E n =
      by
        classical
        exact ∑ K ∈ (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n),
          (1 / (K.length.factorial : ℝ)) := rfl

/-- When $1 \notin E$, `maxSupportWeightSum E n` is strictly positive for all $n \in \mathbb{N}$. -/
theorem maxSupportWeightSum_pos {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) :
    0 < maxSupportWeightSum E n := by
  classical
  obtain ⟨K, hK, hprod⟩ := exists_mem_supportCompositions_prod_eq h1 n
  rw [maxSupportWeightSum_def]
  have hmem : K ∈ (supportCompositions E n).filter (fun L ↦ L.prod = maxSupportProduct E n) :=
    Finset.mem_filter.mpr ⟨hK, hprod⟩
  have hpos : (0 : ℝ) < 1 / (K.length.factorial : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun L : List ℕ ↦ 1 / (L.length.factorial : ℝ)) (fun _ _ ↦ by positivity) hmem)

private lemma list_prod_rpow_le_div {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {L : List ℕ} (hS : ∀ m ∈ L, m ∈ partSupport E) :
    (L.map fun m : ℕ ↦ (m : ℝ) ^ Φ ℓ).prod ≤
      (L.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons m L' ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨hm1, hmE⟩ := hS m List.mem_cons_self
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hhead : (m : ℝ) ^ Φ ℓ ≤ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, ← Real.rpow_add_one hm_pos.ne']
      have hbound := rpow_largestAllowedDivisor_le_restrictedDivisorSum hf h1 hℓ hm1
      rwa [largestAllowedDivisor_eq_self_of_notMem hm1 hmE] at hbound
    exact mul_le_mul hhead (ih fun x hx ↦ hS x (List.mem_cons_of_mem m hx))
      (list_prod_map_nonneg L' _ fun z ↦ Real.rpow_nonneg (Nat.cast_nonneg z) _)
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le)

/-- Kostant lower bound on $p_{E, \ell}(n)$:
$$\mathrm{maxSupportWeightSum}(E, n)\, M_E(n)^{\Phi(\ell)} \le p_{E, \ell}(n).$$ -/
theorem mul_rpow_le_restrictedPartitionCount {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    maxSupportWeightSum E n * (maxSupportProduct E n : ℝ) ^ Φ ℓ ≤
      (restrictedPartitionCount E f ℓ n : ℝ) := by
  classical
  let Mset := (supportCompositions E n).filter (fun K ↦ K.prod = maxSupportProduct E n)
  have hsub : Mset ⊆ Combinatorics.posCompositions n := fun K hK ↦ by
    rcases mem_supportCompositions_iff.mp (Finset.mem_filter.mp hK).1 with ⟨hsum, hS⟩
    exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩
  rw [maxSupportWeightSum_def, Finset.sum_mul,
    restrictedPartitionCount_eq_sum_posCompositions E f ℓ n]
  calc ∑ K ∈ Mset, (1 / (K.length.factorial : ℝ)) * (maxSupportProduct E n : ℝ) ^ Φ ℓ
      ≤ ∑ K ∈ Mset, (1 / (K.length.factorial : ℝ)) *
          (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod := by
        refine Finset.sum_le_sum fun K hK ↦ ?_
        obtain ⟨hKS, hKprod⟩ := Finset.mem_filter.mp hK
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hKprod, ← list_prod_rpow_natCast K (Φ ℓ)]
        exact list_prod_rpow_le_div hf h1 hℓ (mem_supportCompositions_iff.mp hKS).2
    _ ≤ ∑ K ∈ Combinatorics.posCompositions n,
          (1 / (K.length.factorial : ℝ)) *
            (K.map fun m ↦ (restrictedDivisorSum E f ℓ m : ℝ) / (m : ℝ)).prod :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun K _ _ ↦
          mul_nonneg (by positivity) (list_prod_map_nonneg K _ fun _ ↦ by positivity)

/-- Ratio sandwich estimations for $p_{E, \ell}(n)^2 / (p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1))$:
for $1 \notin E$ and $1 \le n$, there exist positive constants $C_\downarrow, C_\uparrow > 0$
depending only on $E$ and $n$ such that for every $\ell \ge 1$,
$$\frac{C_\downarrow\, M_E(n)^{2\Phi(\ell)}}{(M_E(n - 1)\, M_E(n + 1))^{\Psi(\ell)}}
  \le \frac{p_{E, \ell}(n)^2}{p_{E, \ell}(n - 1)\, p_{E, \ell}(n + 1)}
  \le \frac{C_\uparrow\, M_E(n)^{2\Psi(\ell)}}{(M_E(n - 1)\, M_E(n + 1))^{\Phi(\ell)}}.$$ -/
theorem exists_ratio_bounds {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_down C_up : ℝ, 0 < C_down ∧ 0 < C_up ∧ ∀ ℓ, 1 ≤ ℓ →
      C_down * (maxSupportProduct E n : ℝ) ^ (2 * Φ ℓ) /
          ((maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) : ℕ) : ℝ) ^ Ψ ℓ ≤
        (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
          ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
            (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) ∧
      (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
          ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
            (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) ≤
        C_up * (maxSupportProduct E n : ℝ) ^ (2 * Ψ ℓ) /
          ((maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) : ℕ) : ℝ) ^ Φ ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set pE : ℕ → ℝ := fun m ↦ (Nat.Partition.restrictedCount (partSupport E) m : ℝ)
  have hpE_eq : ∀ m, (restrictedPartitionCount E f 1 m : ℝ) = pE m := fun m ↦ by
    dsimp only [pE]
    rw [hf.restrictedPartitionCount_one_eq_restrictedCount E m]
  have hp1_prev : 0 < pE k := by
    rw [← hpE_eq]; exact Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 le_rfl k)
  have hp1_next : 0 < pE (k + 2) := by
    rw [← hpE_eq]; exact Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 le_rfl (k + 2))
  have hp1_cur : 0 < pE (k + 1) := by
    rw [← hpE_eq]; exact Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 le_rfl (k + 1))
  have hw_cur : 0 < maxSupportWeightSum E (k + 1) := maxSupportWeightSum_pos h1 (k + 1)
  have hw_prev : 0 < maxSupportWeightSum E k := maxSupportWeightSum_pos h1 k
  have hw_next : 0 < maxSupportWeightSum E (k + 2) := maxSupportWeightSum_pos h1 (k + 2)
  refine ⟨maxSupportWeightSum E (k + 1) ^ 2 / (pE k * pE (k + 2)),
    pE (k + 1) ^ 2 / (maxSupportWeightSum E k * maxSupportWeightSum E (k + 2)),
    by positivity, by positivity, fun ℓ hℓ ↦ ?_⟩
  have hM_cur : 0 < (maxSupportProduct E (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (maxSupportProduct_pos h1 (k + 1))
  have hM_prev : 0 < (maxSupportProduct E k : ℝ) :=
    Nat.cast_pos.mpr (maxSupportProduct_pos h1 k)
  have hM_next : 0 < (maxSupportProduct E (k + 2) : ℝ) :=
    Nat.cast_pos.mpr (maxSupportProduct_pos h1 (k + 2))
  have hp_prev : 0 < (restrictedPartitionCount E f ℓ k : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ k)
  have hp_next : 0 < (restrictedPartitionCount E f ℓ (k + 2) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (k + 2))
  have hlow_cur := mul_rpow_le_restrictedPartitionCount hf h1 hℓ (k + 1)
  have hlow_prev := mul_rpow_le_restrictedPartitionCount hf h1 hℓ k
  have hlow_next := mul_rpow_le_restrictedPartitionCount hf h1 hℓ (k + 2)
  have hup_cur : (restrictedPartitionCount E f ℓ (k + 1) : ℝ) ≤
      pE (k + 1) * (maxSupportProduct E (k + 1) : ℝ) ^ Ψ ℓ := by
    simpa only [hpE_eq] using restrictedPartitionCount_le_mul_rpow hf h1 hℓ (k + 1)
  have hup_prev : (restrictedPartitionCount E f ℓ k : ℝ) ≤
      pE k * (maxSupportProduct E k : ℝ) ^ Ψ ℓ := by
    simpa only [hpE_eq] using restrictedPartitionCount_le_mul_rpow hf h1 hℓ k
  have hup_next : (restrictedPartitionCount E f ℓ (k + 2) : ℝ) ≤
      pE (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Ψ ℓ := by
    simpa only [hpE_eq] using restrictedPartitionCount_le_mul_rpow hf h1 hℓ (k + 2)
  constructor
  · have hnum :
        (maxSupportWeightSum E (k + 1) * (maxSupportProduct E (k + 1) : ℝ) ^ Φ ℓ) ^ 2 ≤
          (restrictedPartitionCount E f ℓ (k + 1) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow_cur 2
    have hden :
        (restrictedPartitionCount E f ℓ k : ℝ) *
            (restrictedPartitionCount E f ℓ (k + 2) : ℝ) ≤
          (pE k * (maxSupportProduct E k : ℝ) ^ Ψ ℓ) *
          (pE (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Ψ ℓ) :=
      mul_le_mul hup_prev hup_next hp_next.le (by positivity)
    calc (maxSupportWeightSum E (k + 1) ^ 2 / (pE k * pE (k + 2))) *
          (maxSupportProduct E (k + 1) : ℝ) ^ (2 * Φ ℓ) /
          ((maxSupportProduct E k * maxSupportProduct E (k + 2) : ℕ) : ℝ) ^ Ψ ℓ
        = (maxSupportWeightSum E (k + 1) * (maxSupportProduct E (k + 1) : ℝ) ^ Φ ℓ) ^ 2 /
            ((pE k * (maxSupportProduct E k : ℝ) ^ Ψ ℓ) *
            (pE (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Ψ ℓ)) := by
          rw [Nat.cast_mul, Real.mul_rpow hM_prev.le hM_next.le, mul_comm 2 (Φ ℓ),
            Real.rpow_mul hM_cur.le, Real.rpow_two]
          ring
      _ ≤ (restrictedPartitionCount E f ℓ (k + 1) : ℝ) ^ 2 /
            ((restrictedPartitionCount E f ℓ k : ℝ) *
              (restrictedPartitionCount E f ℓ (k + 2) : ℝ)) :=
          div_le_div₀ (sq_nonneg _) hnum (mul_pos hp_prev hp_next) hden
  · have hnum :
        (restrictedPartitionCount E f ℓ (k + 1) : ℝ) ^ 2 ≤
          (pE (k + 1) * (maxSupportProduct E (k + 1) : ℝ) ^ Ψ ℓ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hup_cur 2
    have hden :
        (maxSupportWeightSum E k * (maxSupportProduct E k : ℝ) ^ Φ ℓ) *
            (maxSupportWeightSum E (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Φ ℓ) ≤
          (restrictedPartitionCount E f ℓ k : ℝ) *
            (restrictedPartitionCount E f ℓ (k + 2) : ℝ) :=
      mul_le_mul hlow_prev hlow_next (by positivity) hp_prev.le
    have hden_pos :
        0 < (maxSupportWeightSum E k * (maxSupportProduct E k : ℝ) ^ Φ ℓ) *
            (maxSupportWeightSum E (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Φ ℓ) :=
      mul_pos (mul_pos hw_prev (Real.rpow_pos_of_pos hM_prev _))
        (mul_pos hw_next (Real.rpow_pos_of_pos hM_next _))
    calc (restrictedPartitionCount E f ℓ (k + 1) : ℝ) ^ 2 /
            ((restrictedPartitionCount E f ℓ k : ℝ) *
              (restrictedPartitionCount E f ℓ (k + 2) : ℝ))
        ≤ (pE (k + 1) * (maxSupportProduct E (k + 1) : ℝ) ^ Ψ ℓ) ^ 2 /
            ((maxSupportWeightSum E k * (maxSupportProduct E k : ℝ) ^ Φ ℓ) *
              (maxSupportWeightSum E (k + 2) * (maxSupportProduct E (k + 2) : ℝ) ^ Φ ℓ)) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = (pE (k + 1) ^ 2 / (maxSupportWeightSum E k * maxSupportWeightSum E (k + 2))) *
          (maxSupportProduct E (k + 1) : ℝ) ^ (2 * Ψ ℓ) /
          ((maxSupportProduct E k * maxSupportProduct E (k + 2) : ℕ) : ℝ) ^ Φ ℓ := by
          rw [Nat.cast_mul, Real.mul_rpow hM_prev.le hM_next.le, mul_comm 2 (Ψ ℓ),
            Real.rpow_mul hM_cur.le, Real.rpow_two]
          ring

/-- The leading-product quotient
$$Q_E(n) = \frac{M_E(n)^2}{M_E(n - 1)\, M_E(n + 1)}.$$ -/
noncomputable def quotientQ (E : Set ℕ) (n : ℕ) : ℝ :=
  (maxSupportProduct E n : ℝ) ^ 2 /
    ((maxSupportProduct E (n - 1) : ℝ) * (maxSupportProduct E (n + 1) : ℝ))

/-- Definitional unfolding of `quotientQ`. -/
theorem quotientQ_def (E : Set ℕ) (n : ℕ) :
    quotientQ E n =
      (maxSupportProduct E n : ℝ) ^ 2 /
        ((maxSupportProduct E (n - 1) : ℝ) * (maxSupportProduct E (n + 1) : ℝ)) := rfl

/-- When $1 \notin E$, $Q_E(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem quotientQ_pos {E : Set ℕ} (h1 : 1 ∉ E) (n : ℕ) : 0 < quotientQ E n := by
  rw [quotientQ_def]
  have h0 : 0 < (maxSupportProduct E n : ℝ) := Nat.cast_pos.mpr (maxSupportProduct_pos h1 n)
  have h1' : 0 < (maxSupportProduct E (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (maxSupportProduct_pos h1 (n - 1))
  have h2 : 0 < (maxSupportProduct E (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (maxSupportProduct_pos h1 (n + 1))
  positivity

/-- Quotient criterion for strict log-concavity (`restrictedDiscr` form): if $Q_E(n) > 1$ ($n \ge
1$, $1 \notin E$), then $\Delta_{E, \ell}(n) > 0$ for all sufficiently large $\ell$. -/
theorem thm_basic_logConcave {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hQ : 1 < quotientQ E n) :
    ∀ᶠ ℓ in atTop, 0 < restrictedDiscr E f ℓ n := by
  obtain ⟨C_down, _, hC_down, _, hbounds⟩ := exists_ratio_bounds hf h1 hn
  obtain ⟨B, hB_pos, hB⟩ := hf.exists_gap_bound
  have hM_cur : 0 < (maxSupportProduct E n : ℝ) := Nat.cast_pos.mpr (maxSupportProduct_pos h1 n)
  set D : ℝ := ((maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) : ℕ) : ℝ)
  have hD_one : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (maxSupportProduct_pos h1 (n - 1)) (maxSupportProduct_pos h1 (n + 1))
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD_one
  have hc_pos : 0 < C_down / D ^ B := div_pos hC_down (Real.rpow_pos_of_pos hD_pos B)
  have htend : Tendsto (fun ℓ : ℕ ↦ (C_down / D ^ B) * quotientQ E n ^ Φ ℓ) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_atTop_of_base_gt_one (quotientQ E n) hQ).comp hf.tendsto_atTop)
  filter_upwards [eventually_ge_atTop 1, htend.eventually_gt_atTop 1] with ℓ hℓ hgt
  have hp_prev : 0 < (restrictedPartitionCount E f ℓ (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n - 1))
  have hp_next : 0 < (restrictedPartitionCount E f ℓ (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n + 1))
  have hpsi_le : D ^ Ψ ℓ ≤ D ^ (Φ ℓ + B) :=
    Real.rpow_le_rpow_of_exponent_le hD_one (by linarith [(hB ℓ hℓ).2])
  have hstep :
      (C_down / D ^ B) * quotientQ E n ^ Φ ℓ ≤
        C_down * (maxSupportProduct E n : ℝ) ^ (2 * Φ ℓ) / D ^ Ψ ℓ := by
    have heq :
        (C_down / D ^ B) * quotientQ E n ^ Φ ℓ =
          C_down * (maxSupportProduct E n : ℝ) ^ (2 * Φ ℓ) / D ^ (Φ ℓ + B) := by
      rw [quotientQ_def, ← Nat.cast_mul, show ((maxSupportProduct E (n - 1) *
        maxSupportProduct E (n + 1) : ℕ) : ℝ) = D from rfl,
        Real.div_rpow (sq_nonneg _) hD_pos.le, ← Real.rpow_two (maxSupportProduct E n : ℝ),
        ← Real.rpow_mul hM_cur.le, Real.rpow_add hD_pos]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hC_down.le (Real.rpow_nonneg hM_cur.le _))
      (Real.rpow_pos_of_pos hD_pos _) hpsi_le
  have h1lt : 1 < (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
      ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
        (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) :=
    lt_of_lt_of_le hgt (hstep.trans (hbounds ℓ hℓ).1)
  have hstrictR : IsStrictLogConcaveAt (fun k ↦ (restrictedPartitionCount E f ℓ k : ℝ)) n :=
    (one_lt_div_iff_isStrictLogConcaveAt hn (mul_pos hp_prev hp_next)).mp h1lt
  exact restrictedDiscr_pos_iff.mpr ((isStrictLogConcaveAt_natCast_iff _ n).mp hstrictR)

/-- Quotient criterion for strict log-concavity (`IsStrictLogConcaveAt` form). -/
theorem thm_basic_isStrictLogConcaveAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hQ : 1 < quotientQ E n) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n :=
  (thm_basic_logConcave hf h1 hn hQ).mono fun _ h ↦ restrictedDiscr_pos_iff.mp h

/-- Quotient criterion for strict log-convexity (`restrictedDiscr` form): if $Q_E(n) < 1$ ($n \ge
1$, $1 \notin E$), then $\Delta_{E, \ell}(n) < 0$ for all sufficiently large $\ell$. -/
theorem thm_basic_logConvex {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hQ : quotientQ E n < 1) :
    ∀ᶠ ℓ in atTop, restrictedDiscr E f ℓ n < 0 := by
  obtain ⟨_, C_up, _, hC_up, hbounds⟩ := exists_ratio_bounds hf h1 hn
  obtain ⟨B, _, hB⟩ := hf.exists_gap_bound
  have hQ_pos : 0 < quotientQ E n := quotientQ_pos h1 n
  have hM_cur_one : 1 ≤ (maxSupportProduct E n : ℝ) := by
    exact_mod_cast one_le_maxSupportProduct h1 n
  have hM_cur : 0 < (maxSupportProduct E n : ℝ) := lt_of_lt_of_le one_pos hM_cur_one
  set D : ℝ := ((maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) : ℕ) : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (maxSupportProduct_pos h1 (n - 1)) (maxSupportProduct_pos h1 (n + 1))
  have htend0 : Tendsto
      (fun ℓ : ℕ ↦ (C_up * (maxSupportProduct E n : ℝ) ^ (2 * B)) * quotientQ E n ^ Φ ℓ)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_atTop_of_base_lt_one (quotientQ E n) (by linarith) hQ).comp
        hf.tendsto_atTop).const_mul (C_up * (maxSupportProduct E n : ℝ) ^ (2 * B))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp htend0).2 1 one_pos] with ℓ hℓ hlt1
  have hp_prev : 0 < (restrictedPartitionCount E f ℓ (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n - 1))
  have hp_next : 0 < (restrictedPartitionCount E f ℓ (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (hf.restrictedPartitionCount_pos h1 hℓ (n + 1))
  have hpsi_le : (maxSupportProduct E n : ℝ) ^ (2 * Ψ ℓ) ≤
      (maxSupportProduct E n : ℝ) ^ (2 * Φ ℓ + 2 * B) :=
    Real.rpow_le_rpow_of_exponent_le hM_cur_one (by linarith [(hB ℓ hℓ).2])
  have hstep :
      C_up * (maxSupportProduct E n : ℝ) ^ (2 * Ψ ℓ) / D ^ Φ ℓ ≤
        (C_up * (maxSupportProduct E n : ℝ) ^ (2 * B)) * quotientQ E n ^ Φ ℓ := by
    have heq :
        (C_up * (maxSupportProduct E n : ℝ) ^ (2 * B)) * quotientQ E n ^ Φ ℓ =
          C_up * (maxSupportProduct E n : ℝ) ^ (2 * Φ ℓ + 2 * B) / D ^ Φ ℓ := by
      rw [quotientQ_def, ← Nat.cast_mul, show ((maxSupportProduct E (n - 1) *
        maxSupportProduct E (n + 1) : ℕ) : ℝ) = D from rfl,
        Real.div_rpow (sq_nonneg _) hD_pos.le, ← Real.rpow_two (maxSupportProduct E n : ℝ),
        ← Real.rpow_mul hM_cur.le, Real.rpow_add hM_cur]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi_le hC_up.le)
      (Real.rpow_nonneg hD_pos.le _)
  have hlt : (restrictedPartitionCount E f ℓ n : ℝ) ^ 2 /
      ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
        (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) < 1 :=
    lt_of_le_of_lt ((hbounds ℓ hℓ).2.trans hstep) hlt1
  have hstrictR : IsStrictLogConvexAt (fun k ↦ (restrictedPartitionCount E f ℓ k : ℝ)) n :=
    (div_lt_one_iff_isStrictLogConvexAt hn (mul_pos hp_prev hp_next)).mp hlt
  exact restrictedDiscr_neg_iff.mpr ((isStrictLogConvexAt_natCast_iff _ n).mp hstrictR)

/-- Quotient criterion for strict log-convexity (`IsStrictLogConvexAt` form). -/
theorem thm_basic_isStrictLogConvexAt {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hQ : quotientQ E n < 1) :
    ∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n :=
  (thm_basic_logConvex hf h1 hn hQ).mono fun _ h ↦ restrictedDiscr_neg_iff.mp h

/-- Whenever $Q_E(n) \neq 1$ ($n \ge 1$, $1 \notin E$), $p_{E, \ell}$ is either eventually
strictly log-concave at $n$ or eventually strictly log-convex at $n$. -/
theorem eventually_strictLogBehavior_of_quotientQ_ne_one {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n : ℕ} (hn : 1 ≤ n)
    (hne : quotientQ E n ≠ 1) :
    (∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∨
      (∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (thm_basic_isStrictLogConvexAt hf h1 hn hlt)
  · exact Or.inl (thm_basic_isStrictLogConcaveAt hf h1 hn hgt)

private lemma quotientQ_ne_one_of_sq_ne_mul {E : Set ℕ} (h1 : 1 ∉ E) {n : ℕ}
    (hne : maxSupportProduct E n ^ 2 ≠ maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1)) :
    quotientQ E n ≠ 1 := by
  intro hQ
  have hden : (maxSupportProduct E (n - 1) : ℝ) * (maxSupportProduct E (n + 1) : ℝ) ≠ 0 := by
    have hprev : 0 < (maxSupportProduct E (n - 1) : ℝ) :=
      Nat.cast_pos.mpr (maxSupportProduct_pos h1 (n - 1))
    have hnext : 0 < (maxSupportProduct E (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (maxSupportProduct_pos h1 (n + 1))
    positivity
  rw [quotientQ_def, div_eq_one_iff_eq hden] at hQ
  exact hne (by exact_mod_cast hQ)

/-- Prime-divisibility dichotomy (first direction): if a prime $p$ divides $M_E(n)^2$ and does not
divide $M_E(n - 1)\, M_E(n + 1)$, then $p_{E, \ell}$ is either eventually strictly log-concave or
eventually strictly log-convex at $n$. -/
theorem eventually_strictLogBehavior_of_prime_dvd_sq_not_dvd_mul {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hdvd : p ∣ maxSupportProduct E n ^ 2)
    (hndvd : ¬ p ∣ maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1)) :
    (∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∨
      (∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  have hdvd_cur : p ∣ maxSupportProduct E n := hp.dvd_of_dvd_pow hdvd
  have hne : maxSupportProduct E n ^ 2 ≠
      maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) :=
    fun heq ↦ hndvd (heq ▸ dvd_pow hdvd_cur (by decide))
  exact eventually_strictLogBehavior_of_quotientQ_ne_one hf h1 hn
    (quotientQ_ne_one_of_sq_ne_mul h1 hne)

/-- Prime-divisibility dichotomy (converse direction): if a prime $p$ divides
$M_E(n - 1)\, M_E(n + 1)$ and does not divide $M_E(n)^2$, then $p_{E, \ell}$ is either eventually
strictly log-concave or eventually strictly log-convex at $n$. -/
theorem eventually_strictLogBehavior_of_prime_dvd_mul_not_dvd_sq {E : Set ℕ} {f : ℕ → ℕ → ℕ}
    {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ) (h1 : 1 ∉ E) {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hdvd : p ∣ maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1))
    (hndvd : ¬ p ∣ maxSupportProduct E n ^ 2) :
    (∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount E f ℓ) n) ∨
      (∀ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount E f ℓ) n) := by
  have hdvd' : p ∣ maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) :=
    (hp.dvd_mul.mp hdvd).elim (fun h ↦ dvd_mul_of_dvd_left h _) (fun h ↦ dvd_mul_of_dvd_right h _)
  have hne : maxSupportProduct E n ^ 2 ≠
      maxSupportProduct E (n - 1) * maxSupportProduct E (n + 1) :=
    fun heq ↦ hndvd (heq.symm ▸ hdvd')
  exact eventually_strictLogBehavior_of_quotientQ_ne_one hf h1 hn
    (quotientQ_ne_one_of_sq_ne_mul h1 hne)

end Papers.arxiv_2509_11246

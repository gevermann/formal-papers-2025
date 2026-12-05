module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15869.BellAndUchimura
public import Papers.arxiv_2501_15869.RandomAcyclicDigraph
public import Papers.arxiv_2501_15869.UchimuraAndDilcher

/-!
# SCC Moment Recurrences, Four-Way Limit Identities, and Low-Order Cumulants

Formalization of the Simon--Crippa--Collenberg moment recurrences, limiting Bell-polynomial forms,
and low-order cumulant limits ($\kappa_1$ through $\kappa_5$) for $\gamma_n^*(1)$ in
$G_{n,p}$ (`ABEMW1.tex`, `arXiv:2501.15869`):

1. **Real difference sequence and SCC moment sequence $a_{n,k}(q)$**: `Digraph.powerDiffReal` and
   `Digraph.sccMomentSeq` together with evaluation, telescoping, recurrence, and complex
   `QSeries.acsSeq` compatibility lemmas.
2. **SCC moment recurrence and binomial relation**: the step recurrence for
   $e_{n+1,k} = \mathbb{E}[(\gamma_{n+1}^*(1))^k]$, the general binomial formula expressing
   $e_{n,k}$ in terms of $a_{n,\ell}$ ($1 \le \ell \le k$), and the $k = 1, 2$ specializations.
3. **Shifted moment identity**: $\mathbb{E}[(n - \gamma_n^*(1))^k] = n^k - a_{n,k}(q)$ for all
   $k \in \mathbb{N}$ and $n \ge 1$.
4. **Limiting identities and low-order cumulants ($\kappa_1, \kappa_2$)**: convergence of
   $n^k - a_{n,k}(q)$ to $M_k(q) = Y_k(K_1(q), \dots, K_k(q))$, the four-way complex limit identity
   for $M_k(q)$, and the $\kappa_1$ (with the four-term Uchimura bridge) and $\kappa_2$ / variance
   limits for $\gamma_{n+1}^*(1)$.
5. **Cumulants $\kappa_3, \kappa_4, \kappa_5$**: limiting formulas $\kappa_3 \to -K_3(q)$,
   $\kappa_4 \to K_4(q)$, and $\kappa_5 \to -K_5(q)$ proved via shift-reflection and complete Bell
   polynomial inversion, plus a concrete non-vacuity witness at $p = 1 / 2$.

## Main declarations

* `Digraph.powerDiffReal`, `Digraph.powerDiffReal_def`, `Digraph.powerDiffReal_zero`,
  `Digraph.powerDiffReal_eval`, `Digraph.ofReal_powerDiffReal`, `Digraph.sum_Icc_powerDiffReal`.
* `Digraph.sccMomentSeq`, `Digraph.sccMomentSeq_def`, `Digraph.sccMomentSeq_zero_left`,
  `Digraph.sccMomentSeq_zero_right`, `Digraph.sccMomentSeq_one_right`,
  `Digraph.sccMomentSeq_succ`, `Digraph.ofReal_sccMomentSeq`.
* `Digraph.moment_gammaStar_succ_eq_sum`, `Digraph.moment_gammaStar_eq_sum_sccMomentSeq`,
  `Digraph.moment_gammaStar_one_eq_sccMomentSeq`, `Digraph.moment_gammaStar_succ_one`,
  `Digraph.moment_gammaStar_two_eq_sub_sccMomentSeq`.
* `Digraph.moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq`.
* `Digraph.tendsto_pow_sub_sccMomentSeq`,
  `Digraph.tendsto_pow_sub_sccMomentSeq_eq_completeBellPoly`,
  `Digraph.uchimura_bell_four_way_limit`, `Digraph.tendsto_cumulant_gammaStar_one`,
  `Digraph.tendsto_moment_gammaStar_one`, `Digraph.scc_uchimura_four_way_identity`,
  `Digraph.tendsto_cumulant_gammaStar_two`, `Digraph.tendsto_variance_gammaStar`.
* `Digraph.tendsto_cumulant_gammaStar_three`, `Digraph.tendsto_cumulant_gammaStar_four`,
  `Digraph.tendsto_cumulant_gammaStar_five`, `Digraph.tendsto_cumulant_gammaStar_three_four_five`,
  `Digraph.lowOrderCumulants_one_half_witness`.

## Source correspondence

* `ABEMW1.tex`:
  - `\eqref{expectation formula given by Simon, Crippa, and Collenberg}` (line 205),
    `\eqref{variance by andrews crippa simon}` (line 209), `\eqref{kappa_1}`, `\eqref{kappa_2}`
    (lines 327--328), and `\eqref{4-term of Uchimura}` (line 736):
    `Digraph.tendsto_cumulant_gammaStar_one`, `Digraph.tendsto_moment_gammaStar_one`,
    `Digraph.scc_uchimura_four_way_identity`, `Digraph.tendsto_cumulant_gammaStar_two`,
    `Digraph.tendsto_variance_gammaStar`.
  - `\eqref{first}`, `\eqref{second}`, `\eqref{general recurrence for e_{n,k}}`,
    `\eqref{defn of a_{n,k}}`, `\eqref{defn of f_k}` (lines 509--528):
    `Digraph.powerDiffReal`, `Digraph.sccMomentSeq`, `Digraph.moment_gammaStar_succ_eq_sum`,
    `Digraph.moment_gammaStar_eq_sum_sccMomentSeq`, `Digraph.moment_gammaStar_one_eq_sccMomentSeq`,
    `Digraph.moment_gammaStar_succ_one`, `Digraph.moment_gammaStar_two_eq_sub_sccMomentSeq`.
  - `\eqref{Limit form of Bell polynomials}` (line 575) and `\eqref{limit of Uchimura}` (line 748):
    `Digraph.tendsto_pow_sub_sccMomentSeq`,
    `Digraph.tendsto_pow_sub_sccMomentSeq_eq_completeBellPoly`,
    `Digraph.uchimura_bell_four_way_limit`.
  - Theorem `\ref{theorem for kappa_3, kappa_4 and kappa_5}` (`\eqref{kappa_3}`--`\eqref{kappa_5}`,
    lines 332--339, 579--617):
    `Digraph.tendsto_cumulant_gammaStar_three`, `Digraph.tendsto_cumulant_gammaStar_four`,
    `Digraph.tendsto_cumulant_gammaStar_five`, `Digraph.tendsto_cumulant_gammaStar_three_four_five`.
  - Lemma `\ref{lem1}` (lines 648--670):
    `Digraph.moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

open Combinatorics Filter MeasureTheory
open _root_.Papers.arxiv_2501_15869.ProbabilityTheory _root_.ProbabilityTheory QSeries
open scoped unitInterval

namespace Digraph

/-! ### Part 1: Real difference sequence and SCC moment sequence $a_{n,k}(q)$ -/

section RealSequences

/-- Real forward-difference polynomial sequence
$f_k(i) = \sum_{j=1}^k \binom{k}{j} (-1)^{j-1} i^{k-j}$. -/
noncomputable def powerDiffReal (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (-1 : ℝ) ^ (j - 1) * (i : ℝ) ^ (k - j)

/-- Explicit defining formula for `Digraph.powerDiffReal`. -/
theorem powerDiffReal_def (k i : ℕ) :
    powerDiffReal k i =
      ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (-1 : ℝ) ^ (j - 1) * (i : ℝ) ^ (k - j) := rfl

/-- Boundary value `powerDiffReal 0 i = 0`. -/
@[simp, grind =]
theorem powerDiffReal_zero (i : ℕ) : powerDiffReal 0 i = 0 := by
  simp [powerDiffReal_def]

/-- Real-to-complex compatibility relating `Digraph.powerDiffReal` and `QSeries.powerDiffPoly`. -/
theorem ofReal_powerDiffReal (k i : ℕ) :
    ((powerDiffReal k i : ℝ) : ℂ) = (powerDiffPoly k).eval (i : ℂ) := by
  rw [powerDiffReal_def, powerDiffPoly_def, Polynomial.eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Closed-form difference evaluation `powerDiffReal k i = (i : ℝ) ^ k - ((i : ℝ) - 1) ^ k`. -/
theorem powerDiffReal_eval (k i : ℕ) :
    powerDiffReal k i = (i : ℝ) ^ k - ((i : ℝ) - 1) ^ k := by
  apply Complex.ofReal_injective
  rw [ofReal_powerDiffReal, powerDiffPoly_eval]
  push_cast
  rfl

/-- Telescoping sum $\sum_{i=1}^n f_k(i) = n^k$ for $k \ge 1$. -/
theorem sum_Icc_powerDiffReal {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, powerDiffReal k i = (n : ℝ) ^ k := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_powerDiffReal]
  exact sum_Icc_powerDiffPoly hk n

private lemma powerDiffReal_one_right {k : ℕ} (hk : 1 ≤ k) : powerDiffReal k 1 = 1 := by
  rw [powerDiffReal_eval, Nat.cast_one, one_pow, sub_self, zero_pow (Nat.ne_of_gt hk), sub_zero]

/-- Simon--Crippa--Collenberg auxiliary sequence
$a_{n,k}(q) = \sum_{i=1}^n f_k(i) \prod_{j=i}^{n-1} (1 - q^j)$. -/
noncomputable def sccMomentSeq (k : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, powerDiffReal k i * ∏ j ∈ Finset.Ico i n, (1 - q ^ j)

/-- Explicit defining formula for `Digraph.sccMomentSeq`. -/
theorem sccMomentSeq_def (k : ℕ) (q : ℝ) (n : ℕ) :
    sccMomentSeq k q n =
      ∑ i ∈ Finset.Icc 1 n, powerDiffReal k i * ∏ j ∈ Finset.Ico i n, (1 - q ^ j) := rfl

/-- Boundary value `sccMomentSeq 0 q n = 0`. -/
@[simp, grind =]
theorem sccMomentSeq_zero_left (q : ℝ) (n : ℕ) : sccMomentSeq 0 q n = 0 := by
  simp [sccMomentSeq_def]

/-- Boundary value `sccMomentSeq k q 0 = 0`. -/
@[simp, grind =]
theorem sccMomentSeq_zero_right (k : ℕ) (q : ℝ) : sccMomentSeq k q 0 = 0 := by
  simp [sccMomentSeq_def]

/-- First-step evaluation `sccMomentSeq k q 1 = powerDiffReal k 1`. -/
@[simp, grind =]
theorem sccMomentSeq_one_right (k : ℕ) (q : ℝ) : sccMomentSeq k q 1 = powerDiffReal k 1 := by
  simp [sccMomentSeq_def]

/-- One-step recurrence for `Digraph.sccMomentSeq`:
$a_{n+1,k}(q) = f_k(n + 1) + (1 - q^n) a_{n,k}(q)$. -/
theorem sccMomentSeq_succ (k : ℕ) (q : ℝ) (n : ℕ) :
    sccMomentSeq k q (n + 1) = powerDiffReal k (n + 1) + (1 - q ^ n) * sccMomentSeq k q n := by
  rw [sccMomentSeq_def, sccMomentSeq_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  simp only [Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
  rw [add_comm (powerDiffReal k (n + 1))]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_left_comm, mul_comm (1 - q ^ n), ← Finset.prod_Ico_succ_top (Finset.mem_Icc.mp hi).2]

/-- Real-to-complex compatibility relating `Digraph.sccMomentSeq` and `QSeries.acsSeq` for
$n \ge 1$. -/
theorem ofReal_sccMomentSeq (k : ℕ) (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((sccMomentSeq k q n : ℝ) : ℂ) =
      acsSeq 1 (fun i ↦ (powerDiffPoly k).eval (i : ℂ)) (q : ℂ) n := by
  rw [sccMomentSeq_def, acsSeq_eq_sum _ _ _ hn]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofReal_powerDiffReal]

end RealSequences

/-! ### Part 2: SCC moment recurrences and binomial relations -/

section MomentRecurrences

private lemma sccProb_succ_succ (n : ℕ) (q : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    sccProb (n + 1) q (m + 1) = (1 - q ^ n) * sccProb n q m := by
  simp only [sccProb_def, hm1, hmn, show 1 ≤ m + 1 by omega, show m + 1 ≤ n + 1 by omega,
    and_self, ↓reduceIte, Nat.add_sub_cancel, show n + 1 - (m + 1) = n - m by omega]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Nat.add_sub_cancel]
  have hprod : ∏ j ∈ Finset.Icc 2 m, (1 - q ^ (n + 1 - j)) =
      ∏ j ∈ Finset.Icc 1 (m - 1), (1 - q ^ (n - j)) :=
    Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show n + 1 - j = n - (j - 1) by omega])
  rw [hprod]; ring

private lemma sum_Icc_sccProb_eq_one (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    ∑ m ∈ Finset.Icc 1 n, sccProb n (1 - (p : ℝ)) m = 1 := by
  have hm0 := moment_gammaStar_eq_sum n hn p 0
  have h1 : moment (gammaStar n hn) 0 (acyclicBinomialDigraph n p) = 1 := by
    simp [moment_def]
  rw [h1] at hm0
  simpa using hm0.symm

/-- One-step moment recurrence for $\gamma_n^*(1)$:
$\mathbb{E}[(\gamma_{n+1}^*(1))^k] =
1 + (1 - q^n) \sum_{j=1}^k \binom{k}{j} \mathbb{E}[(\gamma_n^*(1))^j]$. -/
theorem moment_gammaStar_succ_eq_sum (n : ℕ) (hn : 0 < n) (p : unitInterval) (k : ℕ) :
    moment (gammaStar (n + 1) (Nat.succ_pos n)) k (acyclicBinomialDigraph (n + 1) p) =
      1 + (1 - (1 - (p : ℝ)) ^ n) *
        ∑ j ∈ Finset.Icc 1 k,
          (k.choose j : ℝ) * moment (gammaStar n hn) j (acyclicBinomialDigraph n p) := by
  set q : ℝ := 1 - (p : ℝ)
  rw [moment_gammaStar_eq_sum (n + 1) (Nat.succ_pos n) p k]
  have hsplit : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hhead : (1 : ℝ) ^ k * sccProb (n + 1) (1 - (p : ℝ)) 1 = q ^ n := by
    simp [q, sccProb_def]
  have htail : (∑ h ∈ Finset.Icc 2 (n + 1), (h : ℝ) ^ k * sccProb (n + 1) (1 - (p : ℝ)) h) =
      (1 - q ^ n) * ∑ m ∈ Finset.Icc 1 n, ((m + 1 : ℕ) : ℝ) ^ k * sccProb n (1 - (p : ℝ)) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun h _ ↦ h - 1)
      (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega)
      (fun h₁ hh₁ h₂ hh₂ _ ↦ by simp only [Finset.mem_Icc] at hh₁ hh₂; omega)
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; exact ⟨m + 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun h hh ↦ by
        simp only [Finset.mem_Icc] at hh
        have hsub : h - 1 + 1 = h := by omega
        conv_lhs => rw [← hsub, sccProb_succ_succ n (1 - (p : ℝ)) (by omega) (by omega)]
        rw [hsub]; simp only [q]; ring)
  have hbin : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k =
      1 + ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (m : ℝ) ^ j := fun m ↦ by
    rw [Nat.cast_add_one, add_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1),
      Finset.Ico_add_one_right_eq_Icc]
    simp only [pow_zero, one_pow, Nat.sub_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : (∑ m ∈ Finset.Icc 1 n, ((m + 1 : ℕ) : ℝ) ^ k * sccProb n (1 - (p : ℝ)) m) =
      1 + ∑ j ∈ Finset.Icc 1 k,
        (k.choose j : ℝ) * moment (gammaStar n hn) j (acyclicBinomialDigraph n p) := by
    simp_rw [hbin, add_mul, Finset.sum_add_distrib, one_mul]
    rw [sum_Icc_sccProb_eq_one n hn p]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [moment_gammaStar_eq_sum n hn p j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [Nat.cast_one]
  rw [hhead, htail, hsum]
  ring

private lemma choose_mul_choose_eq {k j l : ℕ} (hlj : l ≤ j) :
    (k.choose j : ℝ) * (j.choose l : ℝ) = (k.choose l : ℝ) * ((k - l).choose (j - l) : ℝ) := by
  exact_mod_cast Nat.choose_mul (n := k) (k := j) (s := l) hlj

private lemma sum_Icc_Icc_choose_mul {k : ℕ} (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j,
        (k.choose j : ℝ) * (j.choose l : ℝ) * f j l) =
      ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) *
        ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) * f j l := by
  have h1 : (∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j,
        (k.choose j : ℝ) * (j.choose l : ℝ) * f j l) =
      ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 k,
        if l ≤ j then (k.choose j : ℝ) * (j.choose l : ℝ) * f j l else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := (Finset.mem_Icc.mp hj).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext l; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 := (Finset.mem_Icc.mp hl).1
  rw [← Finset.sum_filter,
    show (Finset.Icc 1 k).filter (fun j ↦ l ≤ j) = Finset.Icc l k by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlj := (Finset.mem_Icc.mp hj).1
  rw [← mul_assoc, ← choose_mul_choose_eq hlj]

private lemma sum_Icc_choose_neg_pow_mul_sub {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑ l ∈ Finset.Icc 1 k,
        (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * x ^ (k - l) * (x ^ l - (x - 1) ^ l) = 1 := by
  have hterm : ∀ l ∈ Finset.Icc 1 k,
      (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * x ^ (k - l) * (x ^ l - (x - 1) ^ l) =
        (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * x ^ k +
          (k.choose l : ℝ) * (1 - x) ^ l * x ^ (k - l) := fun l hl ↦ by
    have hl1 := (Finset.mem_Icc.mp hl).1
    have hlk := (Finset.mem_Icc.mp hl).2
    have hxpow : x ^ (k - l) * x ^ l = x ^ k := by rw [← pow_add, Nat.sub_add_cancel hlk]
    have hneg : (-1 : ℝ) ^ (l - 1) * (x - 1) ^ l = -((1 - x) ^ l) := by
      have h1 : (-1 : ℝ) ^ l = -((-1 : ℝ) ^ (l - 1)) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl1
        simp [pow_succ]
      have h2 : (-1 : ℝ) ^ l * (x - 1) ^ l = (1 - x) ^ l := by
        rw [← mul_pow]; congr 1; ring
      rw [h1] at h2
      linear_combination -h2
    calc (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * x ^ (k - l) * (x ^ l - (x - 1) ^ l)
        = (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (x ^ (k - l) * x ^ l) -
            (k.choose l : ℝ) * x ^ (k - l) * ((-1 : ℝ) ^ (l - 1) * (x - 1) ^ l) := by ring
      _ = (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * x ^ k +
            (k.choose l : ℝ) * (1 - x) ^ l * x ^ (k - l) := by rw [hxpow, hneg]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hfirst : ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) = 1 := by
    have h1 := powerDiffReal_one_right hk
    rw [powerDiffReal_def] at h1
    simpa only [Nat.cast_one, one_pow, mul_one] using h1
  have hsecond : ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (1 - x) ^ l * x ^ (k - l) =
      1 - x ^ k := by
    have hbin := add_pow (1 - x) x k
    rw [sub_add_cancel, one_pow, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1),
      Finset.Ico_add_one_right_eq_Icc] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
      one_mul, mul_one] at hbin
    have hrew : (∑ j ∈ Finset.Icc 1 k, (1 - x) ^ j * x ^ (k - j) * (k.choose j : ℝ)) =
        ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (1 - x) ^ l * x ^ (k - l) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hrew] at hbin
    linarith
  rw [hfirst, one_mul, hsecond]
  ring

/-- General binomial representation for the $k$-th raw moment of $\gamma_n^*(1)$: for $k \ge 1$
and $n \ge 1$,
$\mathbb{E}[(\gamma_n^*(1))^k] =
\sum_{\ell=1}^k \binom{k}{\ell} (-1)^{\ell-1} n^{k-\ell} a_{n,\ell}(1 - p)$. -/
theorem moment_gammaStar_eq_sum_sccMomentSeq (n : ℕ) (hn : 0 < n) (p : unitInterval)
    {k : ℕ} (hk : 1 ≤ k) :
    moment (gammaStar n hn) k (acyclicBinomialDigraph n p) =
      ∑ l ∈ Finset.Icc 1 k,
        (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (n : ℝ) ^ (k - l) *
          sccMomentSeq l (1 - (p : ℝ)) n := by
  set q : ℝ := 1 - (p : ℝ)
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ihk =>
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, zero_add]
      have hm1 : moment (gammaStar 1 one_pos) k (acyclicBinomialDigraph 1 p) = 1 := by
        rw [moment_gammaStar_eq_sum 1 one_pos p k]
        simp
      rw [hm1]
      have hterm : ∀ l ∈ Finset.Icc 1 k,
          (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (1 : ℝ) ^ (k - l) * sccMomentSeq l q 1 =
            (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) := fun l hl ↦ by
        rw [sccMomentSeq_one_right, powerDiffReal_one_right (Finset.mem_Icc.mp hl).1, one_pow,
          mul_one, mul_one]
      simp only [Nat.cast_one]
      rw [Finset.sum_congr rfl hterm]
      have h1 := powerDiffReal_one_right hk
      rw [powerDiffReal_def] at h1
      simpa only [Nat.cast_one, one_pow, mul_one] using h1.symm
    | succ m hm ihn =>
      have hall : ∀ j ∈ Finset.Icc 1 k,
          moment (gammaStar m hm) j (acyclicBinomialDigraph m p) =
            ∑ l ∈ Finset.Icc 1 j,
              (j.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (m : ℝ) ^ (j - l) *
                sccMomentSeq l q m := fun j hj ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).2 with rfl | hlt
        · exact ihn
        · exact ihk j hlt m hm (Finset.mem_Icc.mp hj).1
      rw [moment_gammaStar_succ_eq_sum m hm p k]
      have hsub : (∑ j ∈ Finset.Icc 1 k,
            (k.choose j : ℝ) * moment (gammaStar m hm) j (acyclicBinomialDigraph m p)) =
          ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
            ((m + 1 : ℕ) : ℝ) ^ (k - l) * sccMomentSeq l q m := by
        calc (∑ j ∈ Finset.Icc 1 k,
                (k.choose j : ℝ) * moment (gammaStar m hm) j (acyclicBinomialDigraph m p))
            = ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j,
                (k.choose j : ℝ) * (j.choose l : ℝ) *
                  ((-1 : ℝ) ^ (l - 1) * (m : ℝ) ^ (j - l) * sccMomentSeq l q m) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [hall j hj, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) *
                ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) *
                  ((-1 : ℝ) ^ (l - 1) * (m : ℝ) ^ (j - l) * sccMomentSeq l q m) :=
              sum_Icc_Icc_choose_mul _
          _ = ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
                ((m + 1 : ℕ) : ℝ) ^ (k - l) * sccMomentSeq l q m := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlk := (Finset.mem_Icc.mp hl).2
              have hinner : (∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) *
                    ((-1 : ℝ) ^ (l - 1) * (m : ℝ) ^ (j - l) * sccMomentSeq l q m)) =
                  (-1 : ℝ) ^ (l - 1) * sccMomentSeq l q m * ((m + 1 : ℕ) : ℝ) ^ (k - l) := by
                have hbin := add_pow (m : ℝ) (1 : ℝ) (k - l)
                rw [← Nat.cast_add_one] at hbin
                rw [hbin, Finset.mul_sum]
                refine Finset.sum_bij (fun j _ ↦ j - l)
                  (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
                  (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
                  (fun r hr ↦ by
                    simp only [Finset.mem_range] at hr
                    exact ⟨r + l, Finset.mem_Icc.mpr (by omega), by omega⟩)
                  (fun _ _ ↦ by simp only [one_pow, mul_one]; ring)
              rw [hinner]; ring
      rw [hsub, Finset.mul_sum]
      have hsucc : (∑ l ∈ Finset.Icc 1 k, (1 - q ^ m) * ((k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
            ((m + 1 : ℕ) : ℝ) ^ (k - l) * sccMomentSeq l q m)) =
          (∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
            ((m + 1 : ℕ) : ℝ) ^ (k - l) * sccMomentSeq l q (m + 1)) -
          ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
            ((m + 1 : ℕ) : ℝ) ^ (k - l) * powerDiffReal l (m + 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [sccMomentSeq_succ l q m]; ring
      have hcancel : ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) *
            ((m + 1 : ℕ) : ℝ) ^ (k - l) * powerDiffReal l (m + 1) = 1 := by
        simp_rw [powerDiffReal_eval]
        exact sum_Icc_choose_neg_pow_mul_sub hk ((m + 1 : ℕ) : ℝ)
      rw [hsucc, hcancel]; ring

/-- First-moment specialization: $\mathbb{E}[\gamma_n^*(1)] = a_{n,1}(1 - p)$. -/
theorem moment_gammaStar_one_eq_sccMomentSeq (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    moment (gammaStar n hn) 1 (acyclicBinomialDigraph n p) = sccMomentSeq 1 (1 - (p : ℝ)) n := by
  simpa using moment_gammaStar_eq_sum_sccMomentSeq n hn p (k := 1) le_rfl

/-- First-moment recurrence:
$\mathbb{E}[\gamma_{n+1}^*(1)] = 1 + (1 - (1 - p)^n)\,\mathbb{E}[\gamma_n^*(1)]$. -/
theorem moment_gammaStar_succ_one (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    moment (gammaStar (n + 1) (Nat.succ_pos n)) 1 (acyclicBinomialDigraph (n + 1) p) =
      1 + (1 - (1 - (p : ℝ)) ^ n) *
        moment (gammaStar n hn) 1 (acyclicBinomialDigraph n p) := by
  simpa using moment_gammaStar_succ_eq_sum n hn p 1

/-- Second-moment specialization:
$\mathbb{E}[(\gamma_n^*(1))^2] = 2n\,\mathbb{E}[\gamma_n^*(1)] - a_{n,2}(1 - p)$. -/
theorem moment_gammaStar_two_eq_sub_sccMomentSeq (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    moment (gammaStar n hn) 2 (acyclicBinomialDigraph n p) =
      2 * (n : ℝ) * moment (gammaStar n hn) 1 (acyclicBinomialDigraph n p) -
        sccMomentSeq 2 (1 - (p : ℝ)) n := by
  rw [moment_gammaStar_eq_sum_sccMomentSeq n hn p (k := 2) (by decide),
    moment_gammaStar_one_eq_sccMomentSeq n hn p,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from by decide, Finset.sum_pair (by decide)]
  norm_num
  ring

end MomentRecurrences

/-! ### Part 3: Shifted moment identity $\mathbb{E}[Z_n^k] = n^k - a_{n,k}(q)$ -/

section ShiftedMoment

/-- Exact formula for all raw moments of $Z_n = n - \gamma_n^*(1)$: for every $k \in \mathbb{N}$,
$n \ge 1$, and $p \in [0, 1]$,
$\mathbb{E}[(n - \gamma_n^*(1))^k] = n^k - a_{n,k}(1 - p)$. -/
theorem moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq (n : ℕ) (hn : 0 < n) (p : unitInterval)
    (k : ℕ) :
    moment (shiftedGammaStar n hn) k (acyclicBinomialDigraph n p) =
      (n : ℝ) ^ k - sccMomentSeq k (1 - (p : ℝ)) n := by
  cases k with
  | zero => simp [moment_def]
  | succ m =>
    set k : ℕ := m + 1
    set q : ℝ := 1 - (p : ℝ)
    rw [moment_shiftedGammaStar_eq_sum n hn p k]
    have hbin : ∀ h : ℕ, ((n : ℝ) - (h : ℝ)) ^ k =
        (n : ℝ) ^ k + ∑ j ∈ Finset.Icc 1 k,
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (h : ℝ) ^ j * (n : ℝ) ^ (k - j) := fun h ↦ by
      rw [sub_eq_add_neg, add_comm (n : ℝ), add_pow,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1), Finset.Ico_add_one_right_eq_Icc]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one]
      refine congrArg ((n : ℝ) ^ k + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← neg_one_mul (h : ℝ), mul_pow]
      ring
    have hexp : (∑ h ∈ Finset.Icc 1 n, ((n : ℝ) - (h : ℝ)) ^ k * sccProb n (1 - (p : ℝ)) h) =
        (n : ℝ) ^ k + ∑ j ∈ Finset.Icc 1 k,
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) ^ (k - j) *
            moment (gammaStar n hn) j (acyclicBinomialDigraph n p) := by
      simp_rw [hbin, add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, sum_Icc_sccProb_eq_one n hn p, mul_one]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [moment_gammaStar_eq_sum n hn p j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    have hswap : (∑ j ∈ Finset.Icc 1 k,
          (k.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) ^ (k - j) *
            moment (gammaStar n hn) j (acyclicBinomialDigraph n p)) =
        -∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (n : ℝ) ^ (k - l) * sccMomentSeq l q n *
          ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) * (-1 : ℝ) ^ (j - l) := by
      calc (∑ j ∈ Finset.Icc 1 k,
              (k.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) ^ (k - j) *
                moment (gammaStar n hn) j (acyclicBinomialDigraph n p))
          = ∑ j ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 j,
              (k.choose j : ℝ) * (j.choose l : ℝ) *
                ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (l - 1) * (n : ℝ) ^ (k - j) * (n : ℝ) ^ (j - l) *
                  sccMomentSeq l q n) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [moment_gammaStar_eq_sum_sccMomentSeq n hn p (Finset.mem_Icc.mp hj).1,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) *
              ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) *
                ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (l - 1) * (n : ℝ) ^ (k - j) * (n : ℝ) ^ (j - l) *
                  sccMomentSeq l q n) := sum_Icc_Icc_choose_mul _
        _ = -∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (n : ℝ) ^ (k - l) * sccMomentSeq l q n *
              ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) * (-1 : ℝ) ^ (j - l) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl1 := (Finset.mem_Icc.mp hl).1
            have hlk := (Finset.mem_Icc.mp hl).2
            rw [Finset.mul_sum, ← neg_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hlj := (Finset.mem_Icc.mp hj).1
            have hjk := (Finset.mem_Icc.mp hj).2
            have hnpow : (n : ℝ) ^ (k - j) * (n : ℝ) ^ (j - l) = (n : ℝ) ^ (k - l) := by
              rw [← pow_add]; congr 1; omega
            have hsgn : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (l - 1) = -((-1 : ℝ) ^ (j - l)) := by
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl1
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlj
              rw [add_tsub_cancel_left]
              have h1 : (-1 : ℝ) ^ (r + 1 + s) * (-1 : ℝ) ^ (r + 1 - 1) =
                  (-1 : ℝ) ^ (2 * r + 1 + s) := by
                rw [Nat.add_sub_cancel, ← pow_add]; congr 1; omega
              rw [h1, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
            calc (k.choose l : ℝ) * (((k - l).choose (j - l) : ℝ) *
                  ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (l - 1) * (n : ℝ) ^ (k - j) * (n : ℝ) ^ (j - l) *
                    sccMomentSeq l q n))
                = (k.choose l : ℝ) * ((k - l).choose (j - l) : ℝ) *
                    ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (l - 1)) *
                    ((n : ℝ) ^ (k - j) * (n : ℝ) ^ (j - l)) * sccMomentSeq l q n := by ring
              _ = -((k.choose l : ℝ) * (n : ℝ) ^ (k - l) * sccMomentSeq l q n) *
                    (((k - l).choose (j - l) : ℝ) * (-1 : ℝ) ^ (j - l)) := by
                  rw [hnpow, hsgn]; ring
    have hdiag : (∑ l ∈ Finset.Icc 1 k, (k.choose l : ℝ) * (n : ℝ) ^ (k - l) * sccMomentSeq l q n *
          ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) * (-1 : ℝ) ^ (j - l)) =
        sccMomentSeq k q n := by
      rw [Finset.sum_eq_single k (fun l hl hne ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim)]
      · simp
      · have hlk := (Finset.mem_Icc.mp hl).2
        have hadd := add_pow (-1 : ℝ) 1 (k - l)
        simp only [one_pow, mul_one, neg_add_cancel, zero_pow (by omega : k - l ≠ 0)] at hadd
        simp_rw [mul_comm ((-1 : ℝ) ^ _) _] at hadd
        have hzero : ∑ j ∈ Finset.Icc l k, ((k - l).choose (j - l) : ℝ) * (-1 : ℝ) ^ (j - l) =
            0 := by
          rw [hadd]
          refine Finset.sum_bij (fun j _ ↦ j - l)
            (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
            (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
            (fun r hr ↦ by
              simp only [Finset.mem_range] at hr
              exact ⟨r + l, Finset.mem_Icc.mpr (by omega), by omega⟩)
            (fun _ _ ↦ rfl)
        rw [hzero, mul_zero]
    rw [hexp, hswap, hdiag]; ring

end ShiftedMoment

/-! ### Part 4: Limits of $n^k - a_{n,k}(q)$ and low-order cumulants ($\kappa_1, \kappa_2$) -/

section LimitsAndLowCumulants

private lemma norm_one_sub_lt_one {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    ‖1 - (p : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr p.2.2)]
  linarith

/-- Convergence of $n^k - a_{n,k}(q)$ to Uchimura's real moment series $M_k(q)$ for $k \ge 1$
and $\lVert q \rVert < 1$. -/
theorem tendsto_pow_sub_sccMomentSeq {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k - sccMomentSeq k q n) atTop
      (nhds (uchimuraMomentSeriesReal k q)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  have hc := (Complex.continuous_re.tendsto (uchimuraMomentSeries k (q : ℂ))).comp
    (tendsto_pow_sub_acsSeq_uchimura hk hqc)
  rw [uchimuraMomentSeries_ofReal, Complex.ofReal_re] at hc
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, ← ofReal_sccMomentSeq k q hn]
  norm_cast

/-- Limit form of complete exponential Bell polynomials: for $k \ge 1$ and $\lVert q \rVert < 1$,
$\lim_{n \to \infty} (n^k - a_{n,k}(q)) = Y_k(K_1(q), \dots, K_k(q))$. -/
theorem tendsto_pow_sub_sccMomentSeq_eq_completeBellPoly {k : ℕ} (hk : 1 ≤ k) {q : ℝ}
    (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k - sccMomentSeq k q n) atTop
      (nhds (completeBellPoly k (fun j ↦ divisorGenSeriesReal j q))) := by
  rw [← uchimuraMomentSeriesReal_eq_completeBellPoly hq hk]
  exact tendsto_pow_sub_sccMomentSeq hk hq

/-- Four-way limit identity over $\mathbb{C}$ for $k \ge 1$ and $\lVert q \rVert < 1$, equating
$\lim_{n \to \infty} (n^k - a_{n,k}(q))$, Uchimura's moment series $M_k(q)$, Ramanujan's Eulerian
$q$-series, and $Y_k(K_1(q), \dots, K_k(q))$. -/
theorem uchimura_bell_four_way_limit {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) ^ k - acsSeq 1 (fun i ↦ (powerDiffPoly k).eval (i : ℂ)) q n)
        atTop (nhds (uchimuraMomentSeries k q)) ∧
      uchimuraMomentSeries k q =
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) *
          Equiv.Perm.eulerianPoly (q ^ (n + 1)) 1 k /
            ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
      uchimuraMomentSeries k q =
        completeBellPoly k (fun j ↦ divisorGenSeries j q) :=
  ⟨tendsto_pow_sub_acsSeq_uchimura hk hq, uchimuraMomentSeries_eq_tsum_ramanujan k hq,
    uchimuraMomentSeries_eq_completeBellPoly hq hk⟩

private lemma tendsto_moment_shiftedGammaStar_succ (p : unitInterval) (hp0 : 0 < (p : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦
        moment (shiftedGammaStar (n + 1) (Nat.succ_pos n)) k (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (completeBellPoly k (fun j ↦ divisorGenSeriesReal j (1 - (p : ℝ))))) := by
  have ht := (tendsto_pow_sub_sccMomentSeq_eq_completeBellPoly hk
    (norm_one_sub_lt_one hp0)).comp (Filter.tendsto_add_atTop_nat 1)
  refine ht.congr fun n ↦ ?_
  rw [Function.comp_apply, moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq (n + 1) (Nat.succ_pos n)]

/-- First-moment limit of Simon, Crippa, and Collenberg: for $p \in (0, 1]$,
$\lim_{n \to \infty} (n + 1 - \mathbb{E}[\gamma_{n+1}^*(1)]) = K_1(1 - p)$. -/
theorem tendsto_moment_gammaStar_one (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ) - moment (gammaStar (n + 1) (Nat.succ_pos n)) 1
          (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (divisorGenSeriesReal 1 (1 - (p : ℝ)))) := by
  have ht := tendsto_moment_shiftedGammaStar_succ p hp0 (k := 1) le_rfl
  rw [completeBellPoly_one] at ht
  refine ht.congr fun n ↦ ?_
  rw [moment_shiftedGammaStar_eq_pow_sub_sccMomentSeq, Nat.cast_add_one, pow_one,
    moment_gammaStar_one_eq_sccMomentSeq]

/-- First-cumulant limit: for $p \in (0, 1]$,
$\lim_{n \to \infty} (n + 1 - \kappa_1(\gamma_{n+1}^*(1))) = K_1(1 - p)$. -/
theorem tendsto_cumulant_gammaStar_one (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ) - cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 1
          (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (divisorGenSeriesReal 1 (1 - (p : ℝ)))) := by
  refine (tendsto_moment_gammaStar_one p hp0).congr fun n ↦ ?_
  rw [cumulant_one_eq_moment
    (zero_mem_interior_integrableExpSet_gammaStar (n + 1) (Nat.succ_pos n) _)]

/-- Four-way Uchimura identity with the Simon--Crippa--Collenberg expectation limit over
$\mathbb{C}$: for $p \in (0, 1]$ and $q = 1 - p$,
$\lim_{n \to \infty} (n + 1 - \mathbb{E}[\gamma_{n+1}^*(1)]) = M_1(q) =
\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}}}{(1 - q^n)(q; q)_n} = K_1(q)$. -/
theorem scc_uchimura_four_way_identity (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    let q : ℂ := ((1 - (p : ℝ) : ℝ) : ℂ)
    Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ) - moment (gammaStar (n + 1) (Nat.succ_pos n)) 1
          (acyclicBinomialDigraph (n + 1) p) : ℝ) : ℂ))
        atTop (nhds (uchimuraMomentSeries 1 q)) ∧
      uchimuraMomentSeries 1 q =
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
        divisorGenSeries 1 q := by
  intro q
  have hqc : ‖q‖ < 1 := by simpa only [q, Complex.norm_real] using norm_one_sub_lt_one hp0
  have hu := uchimura_identity hqc
  have ht := (Complex.continuous_ofReal.tendsto (divisorGenSeriesReal 1 (1 - (p : ℝ)))).comp
    (tendsto_moment_gammaStar_one p hp0)
  rw [← divisorGenSeries_ofReal 1 (1 - (p : ℝ)), ← hu.2.2, ← hu.2.1, ← hu.1] at ht
  exact ⟨ht, hu.1, hu.2.1.trans hu.2.2⟩

private lemma tendsto_cumulant_gammaStar_of_bellInv {t : ℕ} (ht2 : 2 ≤ t)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (P : (ℕ → ℝ) → ℝ)
    (hP_bell : ∀ f : ℕ → ℝ, f t = P (fun k ↦ completeBellPoly k f))
    (hP_tend : ∀ (m : ℕ → ℕ → ℝ) (y : ℕ → ℝ),
      (∀ k, 1 ≤ k → k ≤ t → Tendsto (fun n ↦ m n k) atTop (nhds (y k))) →
      Tendsto (fun n ↦ P (m n)) atTop (nhds (P y))) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) t (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds ((-1 : ℝ) ^ t * divisorGenSeriesReal t (1 - (p : ℝ)))) := by
  let u : ℕ → ℝ := fun j ↦ divisorGenSeriesReal j (1 - (p : ℝ))
  let m : ℕ → ℕ → ℝ := fun n j ↦
    moment (shiftedGammaStar (n + 1) (Nat.succ_pos n)) j (acyclicBinomialDigraph (n + 1) p)
  have ht := (hP_tend m (fun k ↦ completeBellPoly k u) fun k hk1 _ ↦
    tendsto_moment_shiftedGammaStar_succ p hp0 hk1).const_mul ((-1 : ℝ) ^ t)
  rw [← hP_bell u] at ht
  refine ht.congr fun n ↦ ?_
  have hZ := zero_mem_interior_integrableExpSet_shiftedGammaStar (n + 1) (Nat.succ_pos n)
    (acyclicBinomialDigraph (n + 1) p)
  have hinv := hP_bell (fun j ↦ cumulant (shiftedGammaStar (n + 1) (Nat.succ_pos n)) j
    (acyclicBinomialDigraph (n + 1) p))
  have hm_eq : P (m n) = P (fun k ↦ completeBellPoly k (fun j ↦
      cumulant (shiftedGammaStar (n + 1) (Nat.succ_pos n)) j
        (acyclicBinomialDigraph (n + 1) p))) := by
    congr 1; ext k; exact moment_eq_completeBellPoly_cumulant hZ k
  rw [hm_eq, ← hinv, cumulant_shiftedGammaStar_of_two_le (n + 1) (Nat.succ_pos n) _ ht2,
    ← mul_assoc, ← mul_pow]
  norm_num

/-- Second-cumulant limit of Andrews, Crippa, and Simon: for $p \in (0, 1]$,
$\lim_{n \to \infty} \kappa_2(\gamma_{n+1}^*(1)) = K_2(1 - p)$. -/
theorem tendsto_cumulant_gammaStar_two (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 2 (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (divisorGenSeriesReal 2 (1 - (p : ℝ)))) := by
  have h := tendsto_cumulant_gammaStar_of_bellInv (t := 2) (by decide) p hp0
    (fun g ↦ g 2 - g 1 ^ 2) completeBellPoly_inv_two fun m y hy ↦
    (hy 2 (by decide) (by decide)).sub ((hy 1 le_rfl (by decide)).pow 2)
  simpa using h

/-- Variance limit of Andrews, Crippa, and Simon: for $p \in (0, 1]$,
$\lim_{n \to \infty} \mathrm{Var}(\gamma_{n+1}^*(1)) = K_2(1 - p)$. -/
theorem tendsto_variance_gammaStar (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        variance (gammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (divisorGenSeriesReal 2 (1 - (p : ℝ)))) := by
  refine (tendsto_cumulant_gammaStar_two p hp0).congr fun n ↦ ?_
  exact cumulant_two_eq_variance
    (zero_mem_interior_integrableExpSet_gammaStar (n + 1) (Nat.succ_pos n) _)

end LimitsAndLowCumulants

/-! ### Part 5: Third, fourth, and fifth cumulants -/

section HigherLowCumulants

/-- Third-cumulant limit: for $p \in (0, 1]$,
$\lim_{n \to \infty} \kappa_3(\gamma_{n+1}^*(1)) = -K_3(1 - p)$. -/
theorem tendsto_cumulant_gammaStar_three (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 3 (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (-divisorGenSeriesReal 3 (1 - (p : ℝ)))) := by
  have h := tendsto_cumulant_gammaStar_of_bellInv (t := 3) (by decide) p hp0
    (fun g ↦ g 3 - 3 * g 2 * g 1 + 2 * g 1 ^ 3) completeBellPoly_inv_three fun m y hy ↦
    ((hy 3 (by decide) (by decide)).sub (((hy 2 (by decide) (by decide)).const_mul 3).mul
      (hy 1 le_rfl (by decide)))).add (((hy 1 le_rfl (by decide)).pow 3).const_mul 2)
  rwa [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul] at h

/-- Fourth-cumulant limit: for $p \in (0, 1]$,
$\lim_{n \to \infty} \kappa_4(\gamma_{n+1}^*(1)) = K_4(1 - p)$. -/
theorem tendsto_cumulant_gammaStar_four (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 4 (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (divisorGenSeriesReal 4 (1 - (p : ℝ)))) := by
  have h := tendsto_cumulant_gammaStar_of_bellInv (t := 4) (by decide) p hp0
    (fun g ↦ g 4 - 4 * g 3 * g 1 - 3 * g 2 ^ 2 + 12 * g 2 * g 1 ^ 2 - 6 * g 1 ^ 4)
    completeBellPoly_inv_four fun m y hy ↦ by
      have h1 := hy 1 le_rfl (by decide)
      have h2 := hy 2 (by decide) (by decide)
      have h3 := hy 3 (by decide) (by decide)
      have h4 := hy 4 (by decide) (by decide)
      exact (((h4.sub ((h3.const_mul 4).mul h1)).sub ((h2.pow 2).const_mul 3)).add
        ((h2.const_mul 12).mul (h1.pow 2))).sub ((h1.pow 4).const_mul 6)
  rwa [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul] at h

/-- Fifth-cumulant limit: for $p \in (0, 1]$,
$\lim_{n \to \infty} \kappa_5(\gamma_{n+1}^*(1)) = -K_5(1 - p)$. -/
theorem tendsto_cumulant_gammaStar_five (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 5 (acyclicBinomialDigraph (n + 1) p))
      atTop (nhds (-divisorGenSeriesReal 5 (1 - (p : ℝ)))) := by
  have h := tendsto_cumulant_gammaStar_of_bellInv (t := 5) (by decide) p hp0
    (fun g ↦ g 5 - 5 * g 4 * g 1 - 10 * g 3 * g 2 + 20 * g 3 * g 1 ^ 2 +
      30 * g 2 ^ 2 * g 1 - 60 * g 2 * g 1 ^ 3 + 24 * g 1 ^ 5)
    completeBellPoly_inv_five fun m y hy ↦ by
      have h1 := hy 1 le_rfl (by decide)
      have h2 := hy 2 (by decide) (by decide)
      have h3 := hy 3 (by decide) (by decide)
      have h4 := hy 4 (by decide) (by decide)
      have h5 := hy 5 (by decide) (by decide)
      exact (((((h5.sub ((h4.const_mul 5).mul h1)).sub ((h3.const_mul 10).mul h2)).add
        ((h3.const_mul 20).mul (h1.pow 2))).add (((h2.pow 2).const_mul 30).mul h1)).sub
        ((h2.const_mul 60).mul (h1.pow 3))).add ((h1.pow 5).const_mul 24)
  rwa [show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul] at h

/-- Combined low-order cumulant limits for orders $3$, $4$, and $5$ ($p \in (0, 1]$). -/
theorem tendsto_cumulant_gammaStar_three_four_five (p : unitInterval) (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 3 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (-divisorGenSeriesReal 3 (1 - (p : ℝ)))) ∧
      Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 4 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (divisorGenSeriesReal 4 (1 - (p : ℝ)))) ∧
      Tendsto (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 5 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (-divisorGenSeriesReal 5 (1 - (p : ℝ)))) :=
  ⟨tendsto_cumulant_gammaStar_three p hp0, tendsto_cumulant_gammaStar_four p hp0,
    tendsto_cumulant_gammaStar_five p hp0⟩

/-- Concrete non-vacuity witness at $p = 1 / 2$ for the limiting cumulants $\kappa_1$ through
$\kappa_5$ and the variance of $\gamma_{n+1}^*(1)$. -/
theorem lowOrderCumulants_one_half_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ) - cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 1
          (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (divisorGenSeriesReal 1 (1 / 2))) ∧
      Tendsto (fun n : ℕ ↦
          variance (gammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (divisorGenSeriesReal 2 (1 / 2))) ∧
      Tendsto (fun n : ℕ ↦
          cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 3 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (-divisorGenSeriesReal 3 (1 / 2))) ∧
      Tendsto (fun n : ℕ ↦
          cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 4 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (divisorGenSeriesReal 4 (1 / 2))) ∧
      Tendsto (fun n : ℕ ↦
          cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 5 (acyclicBinomialDigraph (n + 1) p))
        atTop (nhds (-divisorGenSeriesReal 5 (1 / 2))) := by
  intro p
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hq : 1 - (p : ℝ) = 1 / 2 := by norm_num [p]
  have h1 := tendsto_cumulant_gammaStar_one p hp0
  have h2 := tendsto_variance_gammaStar p hp0
  have h345 := tendsto_cumulant_gammaStar_three_four_five p hp0
  rw [hq] at h1 h2 h345
  exact ⟨h1, h2, h345.1, h345.2.1, h345.2.2⟩

end HigherLowCumulants

end Digraph

end Papers.arxiv_2501_15869

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import PaperLib.Probability.Distributions.PoissonGaussianLimit
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.RestrictedStirling
import PaperLib.Probability.Moments.Central
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Touchard Polynomials, Associated Stirling Chains, and Poisson Central Moments

This module formalizes the combinatorial identities for $2$-associated Stirling numbers of the
second kind $S_2(s, k)$, ordinary Stirling upper bounds, Touchard polynomial representations, and
closed-form expansions of the centered moments $m_s(x) = \mathbb{E}[(P - x)^s]$ of a Poisson law
$P \sim \mathrm{Po}(x)$ used in the proof of moment convergence for mixed Poisson distributions.

## Main declarations

- `Papers.arxiv_2502_08274.stirlingSecondAssoc2_add_two_succ_eq_sum_choose`,
  `Papers.arxiv_2502_08274.stirlingSecondAssoc2_eq_sum_choose_sub`: vertical binomial recurrence
  $S_2(s + 2, k + 1) = \sum_{j=0}^{s} \binom{s + 1}{j} S_2(j, k)$.
- `Papers.arxiv_2502_08274.stirlingSecondAssoc2_eq_card_finpartition`: enumeration of finite set
  partitions into $k$ blocks each of cardinality at least $2$.
- `Papers.arxiv_2502_08274.stirlingSecondAssoc2_two_mul_eq_doubleFactorial`: central closed form
  $S_2(2 m, m) = (2 m - 1)!!$.
- `Papers.arxiv_2502_08274.strictGapChains`,
  `Papers.arxiv_2502_08274.strictGapChains_def`,
  `Papers.arxiv_2502_08274.mem_strictGapChains_iff`,
  `Papers.arxiv_2502_08274.stirlingSecondAssoc2_eq_sum_strictGapChains`,
  `Papers.arxiv_2502_08274.strictGapChains_two_mul_self`: strict-gap chain-product formula
  $S_2(s, k) = \sum_{0 = j_0 \ll \dots \ll j_k = s}
  \prod_{\ell=0}^{k-1} \binom{j_{\ell+1}-1}{j_\ell}$
  and uniqueness of the central chain $j_i = 2 i$ at $s = 2 m$, $k = m$.
- `Papers.arxiv_2502_08274.stirlingSecond_le_choose_mul_pow`,
  `Papers.arxiv_2502_08274.stirlingSecond_two_mul_le`: elementary upper bounds on ordinary
  Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n}{j}$ and $\genfrac{\{}{\}}{0pt}{}{2 s}{j}$.
- `Papers.arxiv_2502_08274.touchardPoly`, `Papers.arxiv_2502_08274.touchardPoly_def`,
  `Papers.arxiv_2502_08274.eval_touchardPoly`,
  `Papers.arxiv_2502_08274.touchardPoly_zero`, `Papers.arxiv_2502_08274.touchardPoly_one`,
  `Papers.arxiv_2502_08274.integral_pow_poissonMeasure_eq_eval_touchardPoly`: Touchard polynomials
  $T_s(x) = \sum_{\ell=0}^{s} \genfrac{\{}{\}}{0pt}{}{s}{\ell} x^{\ell}$ and raw Poisson moments.
- `Papers.arxiv_2502_08274.poissonCentralMoment_eq_mul_sum_choose`,
  `Papers.arxiv_2502_08274.poissonCentralMoment_eq_sum_touchardPoly`,
  `Papers.arxiv_2502_08274.poissonCentralMoment_eq_sum_stirlingSecondAssoc2`,
  `Papers.arxiv_2502_08274.poissonCentralMoment_eq_sum_range_half`,
  `Papers.arxiv_2502_08274.poissonCentralMoment_two_mul`: recurrence, Touchard expansion,
  Privault's $2$-associated Stirling expansion, degree-$\lfloor s / 2 \rfloor$ truncation, and
  even-order double-factorial leading term for Poisson central moments.

## Source correspondence

Formalizes the Poisson central-moment and $2$-associated Stirling machinery in Markus Kuba,
*A note on mixed Poisson distributions*, `arXiv:2502.08274v1` (`MomSeqLimit.tex`):

- Theorem 2 (`\label{the2}`, line 236) and line 357 (definition of $S_2(s, k)$ via partitions into
  subsets of size at least $2$): `stirlingSecondAssoc2_eq_card_finpartition`.
- Equation `(1)` (`\label{recCentPoisson}`, lines 318–335):
  `poissonCentralMoment_eq_mul_sum_choose`.
- Touchard polynomial formula for $m_s(x)$ (lines 336–339): `touchardPoly`,
  `integral_pow_poissonMeasure_eq_eval_touchardPoly`, `poissonCentralMoment_eq_sum_touchardPoly`.
- Degree bound and even-order leading coefficient $(2 m - 1)!!$ (lines 228, 340–341, 362):
  `stirlingSecondAssoc2_two_mul_eq_doubleFactorial`, `poissonCentralMoment_eq_sum_range_half`,
  `poissonCentralMoment_two_mul`.
- Privault's closed-form representation $\mu_s(x) = \sum_{k=0}^{s} x^k S_2(s, k)$ (lines 352–356):
  `stirlingSecondAssoc2_add_two_succ_eq_sum_choose`, `stirlingSecondAssoc2_eq_sum_choose_sub`,
  `poissonCentralMoment_eq_sum_stirlingSecondAssoc2`.
- Strict-gap binomial product representation of $S_2(s, k)$ and single-summand specialization at
  $s = 2 m, k = m$ (lines 358–362): `strictGapChains`,
  `stirlingSecondAssoc2_eq_sum_strictGapChains`, `strictGapChains_two_mul_self`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Nat ProbabilityTheory

namespace Papers.arxiv_2502_08274

/-! ### Combinatorics of $2$-associated and ordinary Stirling numbers -/

/-- Vertical binomial recurrence for $2$-associated Stirling numbers of the second kind:
$S_2(s + 2, k + 1) = \sum_{j=0}^{s} \binom{s + 1}{j} S_2(j, k)$ for all $s, k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc2_add_two_succ_eq_sum_choose (s k : ℕ) :
    Nat.stirlingSecondAssoc2 (s + 2) (k + 1) =
      ∑ j ∈ Finset.range (s + 1), (s + 1).choose j * Nat.stirlingSecondAssoc2 j k := by
  induction s using Nat.strong_induction_on generalizing k with
  | _ s ih =>
    rcases s with _ | _ | t
    · simp
    · cases k with
      | zero => simp [Finset.sum_range_succ]
      | succ m =>
        rw [Nat.stirlingSecondAssoc2_add_two_succ,
          Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : 2 < 2 * (m + 2))]
        simp [Finset.sum_range_succ]
    · cases k with
      | zero =>
        change Nat.stirlingSecondAssoc2 (t + 4) 1 =
          ∑ j ∈ Finset.range (t + 3), (t + 3).choose j * Nat.stirlingSecondAssoc2 j 0
        rw [show t + 4 = (t + 2) + 2 by ring, Nat.stirlingSecondAssoc2_add_two_succ (t + 2) 0,
          Nat.stirlingSecondAssoc2_succ_zero, mul_zero, add_zero, zero_add, one_mul,
          ih (t + 1) (by omega) 0, Finset.sum_range_succ' _ (t + 1),
          Finset.sum_range_succ' _ (t + 2)]
        simp
      | succ m =>
        change Nat.stirlingSecondAssoc2 (t + 4) (m + 2) =
          ∑ j ∈ Finset.range (t + 3), (t + 3).choose j * Nat.stirlingSecondAssoc2 j (m + 1)
        have hdrop0 : ∀ n : ℕ,
            ∑ j ∈ Finset.range (n + 1), (n + 1).choose j * Nat.stirlingSecondAssoc2 j (m + 1) =
              ∑ r ∈ Finset.range n,
                (n + 1).choose (r + 1) * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) := by
          intro n
          rw [Finset.sum_range_succ']
          simp
        have hih1 :
            ∑ r ∈ Finset.range (t + 1),
                (t + 2).choose (r + 1) * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) =
              Nat.stirlingSecondAssoc2 (t + 3) (m + 2) := by
          rw [← hdrop0 (t + 1), ← ih (t + 1) (by omega) (m + 1)]
        have hsum1 :
            ∑ r ∈ Finset.range (t + 2),
                (t + 2).choose (r + 1) * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) =
              Nat.stirlingSecondAssoc2 (t + 3) (m + 2) +
                Nat.stirlingSecondAssoc2 (t + 2) (m + 1) := by
          rw [Finset.sum_range_succ, hih1, Nat.choose_self, one_mul]
        have hsum2 :
            ∑ r ∈ Finset.range (t + 2),
                (t + 2).choose r * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) =
              (m + 1) * Nat.stirlingSecondAssoc2 (t + 3) (m + 2) +
                (t + 2) * Nat.stirlingSecondAssoc2 (t + 2) (m + 1) := by
          rw [Finset.sum_range_succ' _ (t + 1), Nat.choose_zero_right, zero_add,
            Nat.stirlingSecondAssoc2_one_succ, mul_zero, add_zero]
          have hstep :
              ∑ u ∈ Finset.range (t + 1),
                  (t + 2).choose (u + 1) * Nat.stirlingSecondAssoc2 (u + 2) (m + 1) =
                (∑ u ∈ Finset.range (t + 1),
                    (t + 2).choose (u + 1) *
                      ((m + 1) * Nat.stirlingSecondAssoc2 (u + 1) (m + 1))) +
                  ∑ u ∈ Finset.range (t + 1),
                    (t + 2).choose (u + 1) * ((u + 1) * Nat.stirlingSecondAssoc2 u m) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Nat.stirlingSecondAssoc2_add_two_succ, mul_add]
          have h1 :
              ∑ u ∈ Finset.range (t + 1),
                  (t + 2).choose (u + 1) *
                    ((m + 1) * Nat.stirlingSecondAssoc2 (u + 1) (m + 1)) =
                (m + 1) *
                  ∑ u ∈ Finset.range (t + 1),
                    (t + 2).choose (u + 1) * Nat.stirlingSecondAssoc2 (u + 1) (m + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
          have h2 :
              ∑ u ∈ Finset.range (t + 1),
                  (t + 2).choose (u + 1) * ((u + 1) * Nat.stirlingSecondAssoc2 u m) =
                (t + 2) *
                  ∑ u ∈ Finset.range (t + 1),
                    (t + 1).choose u * Nat.stirlingSecondAssoc2 u m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hch := Nat.add_one_mul_choose_eq (t + 1) u
            calc
              (t + 2).choose (u + 1) * ((u + 1) * Nat.stirlingSecondAssoc2 u m)
                  = ((t + 2).choose (u + 1) * (u + 1)) * Nat.stirlingSecondAssoc2 u m := by ring
              _ = ((t + 2) * (t + 1).choose u) * Nat.stirlingSecondAssoc2 u m := by rw [← hch]
              _ = (t + 2) * ((t + 1).choose u * Nat.stirlingSecondAssoc2 u m) := by ring
          rw [hstep, h1, hih1, h2, ← ih t (by omega) m]
        have hpascal :
            ∑ r ∈ Finset.range (t + 2),
                (t + 3).choose (r + 1) * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) =
              (∑ r ∈ Finset.range (t + 2),
                  (t + 2).choose r * Nat.stirlingSecondAssoc2 (r + 1) (m + 1)) +
                ∑ r ∈ Finset.range (t + 2),
                  (t + 2).choose (r + 1) * Nat.stirlingSecondAssoc2 (r + 1) (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show t + 3 = (t + 2) + 1 by ring, Nat.choose_succ_succ' (t + 2) r, add_mul]
        rw [hdrop0 (t + 2), hpascal, hsum2, hsum1,
          show t + 4 = (t + 2) + 2 by ring, Nat.stirlingSecondAssoc2_add_two_succ (t + 2) (m + 1)]
        ring

/-- Shifted vertical binomial recurrence: for $s \ge 2$ and $k \ge 1$,
$S_2(s, k) = \sum_{j=0}^{s - 2} \binom{s - 1}{j} S_2(j, k - 1)$. -/
theorem stirlingSecondAssoc2_eq_sum_choose_sub {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) :
    Nat.stirlingSecondAssoc2 s k =
      ∑ j ∈ Finset.range (s - 1), (s - 1).choose j * Nat.stirlingSecondAssoc2 j (k - 1) := by
  have hs_eq : s - 2 + 2 = s := Nat.sub_add_cancel hs
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hs1 : s - 2 + 1 = s - 1 := by omega
  conv_lhs => rw [← hs_eq, ← hk_eq]
  rw [stirlingSecondAssoc2_add_two_succ_eq_sum_choose, hs1]

/-- Combinatorial characterization of `Nat.stirlingSecondAssoc2`: for any finite set `A`, the
number of partitions of `A` into `k` subsets each of cardinality at least `2` equals
`Nat.stirlingSecondAssoc2 #A k`. -/
theorem stirlingSecondAssoc2_eq_card_finpartition {α : Type*} [DecidableEq α]
    (A : Finset α) (k : ℕ) :
    #((Finset.univ : Finset (Finpartition A)).filter
      (fun P ↦ #P.parts = k ∧ ∀ B ∈ P.parts, 2 ≤ #B)) =
      Nat.stirlingSecondAssoc2 #A k := by
  rw [← Nat.stirlingSecondAssoc_two_left]
  exact Finpartition.card_filter_card_parts_eq_all_ge A (by decide) k

/-- Central double-factorial closed form $S_2(2 m, m) = (2 m - 1)!!$ for all $m \in \mathbb{N}$
(including $m = 0$, where both sides equal $1$). -/
theorem stirlingSecondAssoc2_two_mul_eq_doubleFactorial :
    ∀ m : ℕ, Nat.stirlingSecondAssoc2 (2 * m) m = (2 * m - 1)‼
  | 0 => rfl
  | m + 1 => by
    rw [Nat.stirlingSecondAssoc2_two_mul_succ, stirlingSecondAssoc2_two_mul_eq_doubleFactorial m,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]

/-- The finite set of strict-gap chains $0 = j_0 \ll j_1 \ll \dots \ll j_k = s$ of length $k$
ending at $s$, where $a \ll b$ means $a + 2 \le b$. -/
def strictGapChains (k s : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (s + 1)).filter fun j ↦
    j 0 = 0 ∧ j (Fin.last k) = s ∧ ∀ ℓ : Fin k, j ℓ.castSucc + 2 ≤ j ℓ.succ

/-- Unfolding identity for `Papers.arxiv_2502_08274.strictGapChains`. -/
theorem strictGapChains_def (k s : ℕ) :
    strictGapChains k s =
      (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (s + 1)).filter fun j ↦
        j 0 = 0 ∧ j (Fin.last k) = s ∧ ∀ ℓ : Fin k, j ℓ.castSucc + 2 ≤ j ℓ.succ := by
  rfl

private lemma strictGap_bounds {k s : ℕ} {j : Fin (k + 1) → ℕ}
    (h0 : j 0 = 0) (hlast : j (Fin.last k) = s)
    (hgap : ∀ ℓ : Fin k, j ℓ.castSucc + 2 ≤ j ℓ.succ) :
    (∀ i : Fin (k + 1), 2 * (i : ℕ) ≤ j i) ∧
      (∀ i : Fin (k + 1), j i + 2 * (k - (i : ℕ)) ≤ s) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.induction (by simp [h0]) (fun ℓ ih ↦ ?_) i
    have hstep := hgap ℓ
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega
  · suffices h : ∀ d : ℕ, ∀ i : Fin (k + 1), k - (i : ℕ) = d → j i + 2 * d ≤ s from
      h (k - (i : ℕ)) i rfl
    intro d
    induction d with
    | zero =>
      intro i hi
      have hilast : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      rw [hilast, hlast]
      omega
    | succ d ih =>
      intro i hi
      have hilt : (i : ℕ) < k := by omega
      let ℓ : Fin k := ⟨i, hilt⟩
      have hcast : ℓ.castSucc = i := rfl
      have hstep := hgap ℓ
      have hsucc := ih ℓ.succ (by simp [ℓ]; omega)
      rw [hcast] at hstep
      omega

@[simp, grind =]
theorem mem_strictGapChains_iff {k s : ℕ} {j : Fin (k + 1) → ℕ} :
    j ∈ strictGapChains k s ↔
      j 0 = 0 ∧ j (Fin.last k) = s ∧ ∀ ℓ : Fin k, j ℓ.castSucc + 2 ≤ j ℓ.succ := by
  rw [strictGapChains_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨h0, hlast, hgap⟩ ↦ ⟨fun i ↦ ?_, h0, hlast, hgap⟩⟩
  have hle := (strictGap_bounds h0 hlast hgap).2 i
  rw [Finset.mem_range]
  omega

/-- Strict-gap binomial chain-product formula for $2$-associated Stirling numbers of the second
kind: $S_2(s, k) = \sum_{j \in \mathrm{strictGapChains}(k, s)}
\prod_{\ell=0}^{k-1} \binom{j_{\ell+1}-1}{j_\ell}$. -/
theorem stirlingSecondAssoc2_eq_sum_strictGapChains (s k : ℕ) :
    Nat.stirlingSecondAssoc2 s k =
      ∑ j ∈ strictGapChains k s, ∏ ℓ : Fin k, (j ℓ.succ - 1).choose (j ℓ.castSucc) := by
  induction k generalizing s with
  | zero =>
    cases s with
    | zero =>
      have huniq : strictGapChains 0 0 = {fun _ : Fin 1 ↦ 0} := by
        ext j
        simp only [mem_strictGapChains_iff, Fin.last_zero, and_self, IsEmpty.forall_iff, and_true,
          Finset.mem_singleton]
        exact ⟨fun h0 ↦ funext fun i ↦ by rw [Fin.eq_zero i, h0], fun hj ↦ by rw [hj]⟩
      rw [huniq]
      simp
    | succ n =>
      have hemp : strictGapChains 0 (n + 1) = ∅ := by
        ext j
        simp only [mem_strictGapChains_iff, Fin.last_zero, IsEmpty.forall_iff, and_true,
          Finset.notMem_empty, iff_false]
        omega
      rw [hemp]
      simp
  | succ k ih =>
    rcases s with _ | _ | n
    · have hemp : strictGapChains (k + 1) 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [mem_strictGapChains_iff] at hj
        have hb := (strictGap_bounds hj.1 hj.2.1 hj.2.2).1 (Fin.last (k + 1))
        rw [hj.2.1, Fin.val_last] at hb
        omega
      rw [hemp, Nat.stirlingSecondAssoc2_zero_succ, Finset.sum_empty]
    · have hemp : strictGapChains (k + 1) 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [mem_strictGapChains_iff] at hj
        have hb := (strictGap_bounds hj.1 hj.2.1 hj.2.2).1 (Fin.last (k + 1))
        rw [hj.2.1, Fin.val_last] at hb
        omega
      rw [hemp, Nat.stirlingSecondAssoc2_one_succ, Finset.sum_empty]
    · rw [stirlingSecondAssoc2_add_two_succ_eq_sum_choose]
      simp_rw [ih, Finset.mul_sum]
      refine (Finset.sum_sigma' (Finset.range (n + 1)) (fun x ↦ strictGapChains k x)
        (fun t j' ↦ (n + 1).choose t *
          ∏ ℓ : Fin k, (j' ℓ.succ - 1).choose (j' ℓ.castSucc))).trans ?_
      refine Finset.sum_nbij'
        (fun p : Σ t : ℕ, Fin (k + 1) → ℕ ↦ Fin.snoc p.2 (n + 2))
        (fun j : Fin (k + 2) → ℕ ↦ ⟨j (Fin.last k).castSucc, Fin.init j⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨t, j'⟩ hp
        dsimp only
        simp only [Finset.mem_sigma, Finset.mem_range, mem_strictGapChains_iff] at hp
        obtain ⟨ht, hj0, hjlast, hjgap⟩ := hp
        rw [mem_strictGapChains_iff]
        refine ⟨?_, by simp, ?_⟩
        · simpa [Fin.snoc] using hj0
        · intro ℓ
          refine Fin.lastCases ?_ (fun m ↦ ?_) ℓ
          · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hjlast]
            omega
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hjgap m
      · intro j hj
        rw [mem_strictGapChains_iff] at hj
        obtain ⟨hj0, hjlast, hjgap⟩ := hj
        simp only [Finset.mem_sigma, Finset.mem_range, mem_strictGapChains_iff]
        have hlast_step := hjgap (Fin.last k)
        rw [Fin.succ_last, hjlast] at hlast_step
        refine ⟨by omega, hj0, rfl, fun m ↦ ?_⟩
        simpa only [Fin.init, Fin.succ_castSucc] using hjgap m.castSucc
      · rintro ⟨t, j'⟩ hp
        simp only [Finset.mem_sigma, mem_strictGapChains_iff] at hp
        exact Sigma.ext (by simp [hp.2.2.1]) (heq_of_eq (by simp))
      · intro j hj
        rw [mem_strictGapChains_iff] at hj
        dsimp only
        rw [← hj.2.1]
        exact Fin.snoc_init_self j
      · rintro ⟨t, j'⟩ hp
        dsimp only
        simp only [Finset.mem_sigma, mem_strictGapChains_iff] at hp
        rw [Fin.prod_univ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hp.2.2.1,
          show n + 2 - 1 = n + 1 by omega, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- On the central line $s = 2 m$, $k = m$, there is a unique strict-gap chain, given by the even
multiples $i \mapsto 2 i$. -/
theorem strictGapChains_two_mul_self (m : ℕ) :
    strictGapChains m (2 * m) = {fun i : Fin (m + 1) ↦ 2 * (i : ℕ)} := by
  ext j
  rw [mem_strictGapChains_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, hlast, hgap⟩
    have hb := strictGap_bounds h0 hlast hgap
    ext i
    have hlo := hb.1 i
    have hhi := hb.2 i
    have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
    omega
  · rintro rfl
    refine ⟨by simp, by simp, fun ℓ ↦ ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-- Elementary upper bound $\genfrac{\{}{\}}{0pt}{}{n}{j} \le \binom{n}{j} j^{n - j}$ for ordinary
Stirling numbers of the second kind for all $n, j \in \mathbb{N}$. -/
theorem stirlingSecond_le_choose_mul_pow (n j : ℕ) :
    Nat.stirlingSecond n j ≤ n.choose j * j ^ (n - j) := by
  induction n generalizing j with
  | zero => cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + 1 < k + 1)]
        exact Nat.zero_le _
      · simp [Nat.stirlingSecond_self]
      · rw [Nat.stirlingSecond_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ', add_mul]
        have h1 : (k + 1) * Nat.stirlingSecond n (k + 1) ≤
            n.choose (k + 1) * (k + 1) ^ (n - k) := by
          calc
            (k + 1) * Nat.stirlingSecond n (k + 1)
                ≤ (k + 1) * (n.choose (k + 1) * (k + 1) ^ (n - (k + 1))) :=
                  Nat.mul_le_mul_left (k + 1) (ih (k + 1))
            _ = n.choose (k + 1) * ((k + 1) ^ (n - (k + 1)) * (k + 1)) := by ring
            _ = n.choose (k + 1) * (k + 1) ^ (n - k) := by
                  rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
        have h2 : Nat.stirlingSecond n k ≤ n.choose k * (k + 1) ^ (n - k) :=
          (ih k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) (n - k)))
        linarith

private lemma two_mul_pow_mul_pow_sub_le {s j : ℕ} (hjs : j ≤ 2 * s) :
    (2 * s) ^ j * j ^ (2 * s - j) ≤ 2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) := by
  have h2pow : 2 ^ j ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) hjs
  rcases le_or_gt j s with hle | hgt
  · have hsub : 2 * s - j = j + (2 * s - 2 * j) := by omega
    have hprod : s ^ j * j ^ (2 * s - 2 * j) ≤ (2 * s) ^ (2 * s - j) := by
      calc
        s ^ j * j ^ (2 * s - 2 * j)
            ≤ (2 * s) ^ j * (2 * s) ^ (2 * s - 2 * j) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) j)
                (Nat.pow_le_pow_left hjs (2 * s - 2 * j))
        _ = (2 * s) ^ (2 * s - j) := by rw [← pow_add, ← hsub]
    calc
      (2 * s) ^ j * j ^ (2 * s - j)
          = 2 ^ j * j ^ j * (s ^ j * j ^ (2 * s - 2 * j)) := by
              rw [mul_pow, hsub, pow_add]; ring
      _ ≤ 2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right (j ^ j) h2pow) hprod
  · calc
      (2 * s) ^ j * j ^ (2 * s - j)
          = 2 ^ j * s ^ j * j ^ (2 * s - j) := by rw [mul_pow]
      _ ≤ 2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul h2pow (Nat.pow_le_pow_left (by omega : s ≤ j) j))
              (Nat.pow_le_pow_left hjs (2 * s - j))

/-- Upper bound on even-row Stirling numbers of the second kind over $\mathbb{R}$: for $1 \le s$
and $1 \le j \le 2 s$,
$\genfrac{\{}{\}}{0pt}{}{2 s}{j} \le 2^{2 s} (2 s)^{2 s - j} e^j$. -/
theorem stirlingSecond_two_mul_le {s j : ℕ} (hs : 1 ≤ s) (hj : 1 ≤ j) (hjs : j ≤ 2 * s) :
    (Nat.stirlingSecond (2 * s) j : ℝ) ≤
      (2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j) * (Real.exp 1) ^ j := by
  have hnat :
      Nat.stirlingSecond (2 * s) j * j ! ≤ 2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) := by
    calc
      Nat.stirlingSecond (2 * s) j * j !
          ≤ ((2 * s).choose j * j ^ (2 * s - j)) * j ! :=
            Nat.mul_le_mul_right (j !) (stirlingSecond_le_choose_mul_pow (2 * s) j)
      _ = (j ! * (2 * s).choose j) * j ^ (2 * s - j) := by ring
      _ = (2 * s).descFactorial j * j ^ (2 * s - j) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (2 * s) ^ j * j ^ (2 * s - j) :=
            Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow (2 * s) j)
      _ ≤ 2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) := two_mul_pow_mul_pow_sub_le hjs
  have hcast :
      (Nat.stirlingSecond (2 * s) j : ℝ) * (j ! : ℝ) ≤
        ((2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j)) * (j : ℝ) ^ j := by
    have hcast' :
        ((Nat.stirlingSecond (2 * s) j * j ! : ℕ) : ℝ) ≤
          ((2 ^ (2 * s) * j ^ j * (2 * s) ^ (2 * s - j) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast' ⊢
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hfac_pos : (0 : ℝ) < (j ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hexp : (j : ℝ) ^ j ≤ (Real.exp 1) ^ j * (j ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (j : ℝ) hj_pos.le j
    rw [div_le_iff₀ hfac_pos] at h
    have hexp_pow : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [hexp_pow] at h
  have h2s_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) hs)
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j) :=
    mul_nonneg (by positivity) (pow_nonneg h2s_pos.le _)
  have hprod :
      (Nat.stirlingSecond (2 * s) j : ℝ) * (j ! : ℝ) ≤
        ((2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j) * (Real.exp 1) ^ j) * (j ! : ℝ) := by
    calc
      (Nat.stirlingSecond (2 * s) j : ℝ) * (j ! : ℝ)
          ≤ ((2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j)) * (j : ℝ) ^ j := hcast
      _ ≤ ((2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j)) *
            ((Real.exp 1) ^ j * (j ! : ℝ)) := mul_le_mul_of_nonneg_left hexp hbase_nn
      _ = ((2 : ℝ) ^ (2 * s) * ((2 * s : ℕ) : ℝ) ^ (2 * s - j) * (Real.exp 1) ^ j) *
            (j ! : ℝ) := by ring
  exact le_of_mul_le_mul_right hprod hfac_pos

/-! ### Touchard polynomials and Poisson central moments -/

/-- The $s$-th Touchard (exponential) polynomial
$T_s(X) = \sum_{\ell=0}^{s} \genfrac{\{}{\}}{0pt}{}{s}{\ell} X^{\ell}$ over $\mathbb{R}$. -/
noncomputable def touchardPoly (s : ℕ) : Polynomial ℝ :=
  ∑ ℓ ∈ Finset.range (s + 1), Polynomial.C (Nat.stirlingSecond s ℓ : ℝ) * Polynomial.X ^ ℓ

/-- Unfolding identity for `Papers.arxiv_2502_08274.touchardPoly`. -/
theorem touchardPoly_def (s : ℕ) :
    touchardPoly s =
      ∑ ℓ ∈ Finset.range (s + 1), Polynomial.C (Nat.stirlingSecond s ℓ : ℝ) * Polynomial.X ^ ℓ := by
  rfl

@[simp, grind =]
theorem eval_touchardPoly (s : ℕ) (x : ℝ) :
    (touchardPoly s).eval x =
      ∑ ℓ ∈ Finset.range (s + 1), (Nat.stirlingSecond s ℓ : ℝ) * x ^ ℓ := by
  rw [touchardPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

@[simp]
theorem touchardPoly_zero : touchardPoly 0 = 1 := by
  simp [touchardPoly_def]

@[simp]
theorem touchardPoly_one : touchardPoly 1 = Polynomial.X := by
  simp [touchardPoly_def, Finset.sum_range_succ, Nat.stirlingSecond_self]

/-- The $s$-th raw moment $\mathbb{E}[P^s]$ of $P \sim \mathrm{Po}(x)$ equals the Touchard
polynomial $T_s(x)$ evaluated at $x$. -/
theorem integral_pow_poissonMeasure_eq_eval_touchardPoly (x : ℝ≥0) (s : ℕ) :
    ∫ ℓ : ℕ, (ℓ : ℝ) ^ s ∂poissonMeasure x = (touchardPoly s).eval (x : ℝ) := by
  have hm := moment_id_map_cast_poissonMeasure x s
  rw [moment_def] at hm
  simp only [Pi.pow_apply, id_eq] at hm
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at hm
  rw [hm, eval_touchardPoly]

/-- Binomial recurrence for the $s$-th central moment of $\mathrm{Po}(x)$ ($s \ge 2$):
$m_s(x) = x \sum_{k=0}^{s-2} \binom{s - 1}{k} m_k(x)$. -/
theorem poissonCentralMoment_eq_mul_sum_choose {s : ℕ} (hs : 2 ≤ s) (x : ℝ≥0) :
    poissonCentralMoment s x =
      (x : ℝ) * ∑ k ∈ Finset.range (s - 1), ((s - 1).choose k : ℝ) * poissonCentralMoment k x := by
  have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel (Nat.le_of_succ_le hs)
  conv_lhs => rw [← hs_eq]
  rw [poissonCentralMoment_succ]

/-- Alternating binomial expansion of Poisson central moments in terms of Touchard polynomials:
$m_s(x) = \sum_{k=0}^{s} \binom{s}{k} (-1)^{s - k} T_k(x) x^{s - k}$. -/
theorem poissonCentralMoment_eq_sum_touchardPoly (s : ℕ) (x : ℝ≥0) :
    poissonCentralMoment s x =
      ∑ k ∈ Finset.range (s + 1),
        (s.choose k : ℝ) * (-1 : ℝ) ^ (s - k) *
          (touchardPoly k).eval (x : ℝ) * (x : ℝ) ^ (s - k) := by
  have hpow_int (k : ℕ) : Integrable (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ k) (poissonMeasure x) := by
    simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure x (Nat.cast_nonneg k)
  have hexp (ℓ : ℕ) :
      ((ℓ : ℝ) - (x : ℝ)) ^ s =
        ∑ k ∈ Finset.range (s + 1),
          ((s.choose k : ℝ) * (-1 : ℝ) ^ (s - k) * (x : ℝ) ^ (s - k)) * (ℓ : ℝ) ^ k := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-(x : ℝ)) = (-1 : ℝ) * (x : ℝ) by ring, mul_pow]
    ring
  rw [poissonCentralMoment_def]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ (hpow_int k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_pow_poissonMeasure_eq_eval_touchardPoly]
  ring

/-- Privault's closed-form representation of Poisson central moments in terms of $2$-associated
Stirling numbers of the second kind: $m_s(x) = \sum_{k=0}^{s} x^k S_2(s, k)$ for all
$s \in \mathbb{N}$ and $x \in \mathbb{R}_{\ge 0}$. -/
theorem poissonCentralMoment_eq_sum_stirlingSecondAssoc2 (s : ℕ) (x : ℝ≥0) :
    poissonCentralMoment s x =
      ∑ k ∈ Finset.range (s + 1), (x : ℝ) ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | _ | n
    · simp
    · simp [Finset.sum_range_succ]
    · rw [poissonCentralMoment_succ (n + 1) x]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (((n + 1).choose j : ℝ) * poissonCentralMoment j x) =
            ∑ k ∈ Finset.range (n + 2),
              ((n + 1).choose j : ℝ) * ((x : ℝ) ^ k * (Nat.stirlingSecondAssoc2 j k : ℝ)) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih j (by omega), Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
        simp only [Finset.mem_range, not_lt] at hk
        rw [Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : j < 2 * k)]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum,
        Finset.sum_range_succ' _ (n + 2)]
      simp only [Nat.stirlingSecondAssoc2_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hst :
          (Nat.stirlingSecondAssoc2 (n + 2) (k + 1) : ℝ) =
            ∑ j ∈ Finset.range (n + 1),
              ((n + 1).choose j : ℝ) * (Nat.stirlingSecondAssoc2 j k : ℝ) := by
        exact_mod_cast stirlingSecondAssoc2_add_two_succ_eq_sum_choose n k
      rw [hst, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring

/-- Degree-$\lfloor s / 2 \rfloor$ truncated representation of Poisson central moments:
$m_s(x) = \sum_{k=0}^{\lfloor s / 2 \rfloor} x^k S_2(s, k)$. -/
theorem poissonCentralMoment_eq_sum_range_half (s : ℕ) (x : ℝ≥0) :
    poissonCentralMoment s x =
      ∑ k ∈ Finset.range (s / 2 + 1), (x : ℝ) ^ k * (Nat.stirlingSecondAssoc2 s k : ℝ) := by
  rw [poissonCentralMoment_eq_sum_stirlingSecondAssoc2]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_range, not_lt] at hk
  rw [Nat.stirlingSecondAssoc2_eq_zero_of_lt_two_mul (by omega : s < 2 * k)]
  simp

/-- Explicit leading-term decomposition of even-order Poisson central moments:
$m_{2 m}(x) = (2 m - 1)!!\, x^m + \sum_{k=0}^{m-1} x^k S_2(2 m, k)$ for all $m \in \mathbb{N}$. -/
theorem poissonCentralMoment_two_mul (m : ℕ) (x : ℝ≥0) :
    poissonCentralMoment (2 * m) x =
      ((2 * m - 1)‼ : ℝ) * (x : ℝ) ^ m +
        ∑ k ∈ Finset.range m, (x : ℝ) ^ k * (Nat.stirlingSecondAssoc2 (2 * m) k : ℝ) := by
  rw [poissonCentralMoment_eq_sum_range_half, show 2 * m / 2 = m by omega, Finset.sum_range_succ,
    stirlingSecondAssoc2_two_mul_eq_doubleFactorial]
  ring

end Papers.arxiv_2502_08274

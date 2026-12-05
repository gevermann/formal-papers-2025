module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.LogAsymptotic
public import Papers.arxiv_2504_11943.CycleSemiring

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-!
# Irreducible and Prime Sums of Cycles, and Product-Sequence Upper Bounds

Formalization of Appendix A and Appendix C of
`2026-01-07_div_R1.tex`, covering the asymptotic density of
irreducible sums of cycles, the nonexistence of prime elements in $\mathbb{S}$, the Dodd–Mattics
bound on multiplicative integer partitions, and the sub-exponential upper bound on product cycle
sequences and irreducible factorizations.

## Main declarations

- **Appendix A — Irreducible density (`CycleSum`)**: `CycleSum.irredCycles`,
  `CycleSum.irredCount`, `CycleSum.redCycles`, `CycleSum.redCount`,
  `CycleSum.irredCount_add_redCount`, `CycleSum.redCount_eq_card_redCycles`,
  `CycleSum.tendsto_irredCount_div_card_partition`.
- **Appendix A — Nonexistence of primes (`CycleSum`)**: `CycleSum.not_prime`,
  `CycleSum.IsInlineSemiringPrime`, `CycleSum.isInlineSemiringPrime_zero`,
  `CycleSum.not_forall_not_isInlineSemiringPrime`, `CycleSum.not_isInlineSemiringPrime_of_ne_zero`.
- **Appendix C — Multiplicative partitions**: `mulPartitions`, `mem_mulPartitions_iff`,
  `mulPartitionCount`, `mulPartitionCount_def`, `mulPartitionCount_le`.
- **Appendix C — Product cycle sequences and factorizations (`CycleSum`)**:
  `CycleSum.prodCycleSequences`, `CycleSum.mem_prodCycleSequences_iff`,
  `CycleSum.prodCycleSeqCount`, `CycleSum.prodCycleSeqCount_le`,
  `CycleSum.factCount_le_prodCycleSeqCount`, `CycleSum.factCount_le_mul_exp`.

## Source correspondence

- Appendix A (`lines 1142-1207`):
  - `irredCycles`, `irredCount` ($\mathrm{irred}(n)$), `redCycles`, `redCount` ($\mathrm{red}(n)$),
    `tendsto_irredCount_div_card_partition` (`lines 1147-1171`).
  - `not_prime` (`Prime` requires `X ≠ 0`) and `not_isInlineSemiringPrime_of_ne_zero` (together
    with the clarification `isInlineSemiringPrime_zero` when `X ≠ 0` is omitted, `lines 1175-1206`).
- Appendix C (`lines 1297-1350`):
  - `mulPartitions` ($P^*(n)$), `mulPartitionCount` ($p^*(n)$),
    `mulPartitionCount_le` (`\label{eq:p*n}`, Dodd–Mattics bound, `lines 1300-1303`).
  - `prodCycleSequences` ($P^\times(n)$), `prodCycleSeqCount` ($p^\times(n)$),
    `prodCycleSeqCount_le` (`lines 1306-1341`).
  - `factCount_le_prodCycleSeqCount`, `factCount_le_mul_exp` (`lines 1344-1348`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11943

open Filter Topology
open scoped BigOperators

namespace CycleSum

/-! ### Appendix A: Irreducible and Reducible Sums of Cycles -/

/-- Finite set of irreducible sums of cycles with `n` vertices. -/
@[expose] noncomputable def irredCycles (n : ℕ) : Finset CycleSum :=
  @Finset.filter _ Irreducible (Classical.decPred Irreducible) (cyclesOfSize n)

/-- Membership in `irredCycles n`. -/
@[simp]
theorem mem_irredCycles {n : ℕ} {X : CycleSum} :
    X ∈ irredCycles n ↔ X.size = n ∧ Irreducible X := by
  simp [irredCycles]

/-- Number $\mathrm{irred}(n)$ of irreducible sums of cycles with `n` vertices. -/
@[expose] noncomputable def irredCount (n : ℕ) : ℕ :=
  (irredCycles n).card

/-- Explicit definition of `irredCount n`. -/
theorem irredCount_def (n : ℕ) : irredCount n = (irredCycles n).card := rfl

/-- Finite set of reducible (i.e. non-irreducible) sums of cycles with `n` vertices. -/
@[expose] noncomputable def redCycles (n : ℕ) : Finset CycleSum :=
  @Finset.filter _ (fun X ↦ ¬ Irreducible X) (Classical.decPred _) (cyclesOfSize n)

/-- Membership in `redCycles n`. -/
@[simp]
theorem mem_redCycles {n : ℕ} {X : CycleSum} :
    X ∈ redCycles n ↔ X.size = n ∧ ¬ Irreducible X := by
  simp [redCycles]

/-- Number $\mathrm{red}(n) = p(n) - \mathrm{irred}(n)$ of reducible sums of cycles with `n`
vertices. -/
@[expose] noncomputable def redCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n) - irredCount n

/-- Explicit definition of `redCount n`. -/
theorem redCount_def (n : ℕ) :
    redCount n = Fintype.card (Nat.Partition n) - irredCount n := rfl

/-- The cardinality of `cyclesOfSize n` equals the partition number $p(n)$. -/
theorem card_cyclesOfSize (n : ℕ) :
    (cyclesOfSize n).card = Fintype.card (Nat.Partition n) := by
  classical
  rw [← Fintype.card_coe (cyclesOfSize n), ← card_of_size_eq n]
  exact Fintype.card_congr
    ⟨fun X ↦ ⟨X.1, mem_cyclesOfSize.mp X.2⟩,
     fun X ↦ ⟨X.1, mem_cyclesOfSize.mpr X.2⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma card_irredCycles_add_card_redCycles (n : ℕ) :
    (irredCycles n).card + (redCycles n).card = Fintype.card (Nat.Partition n) := by
  have hunion : irredCycles n ∪ redCycles n = cyclesOfSize n := by
    ext X
    simp only [Finset.mem_union, mem_irredCycles, mem_redCycles, mem_cyclesOfSize]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by tauto⟩
  have hdisj : Disjoint (irredCycles n) (redCycles n) := by
    rw [Finset.disjoint_left]
    intro X h1 h2
    exact (mem_redCycles.mp h2).2 (mem_irredCycles.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_cyclesOfSize]

/-- Partition count identity $\mathrm{irred}(n) + \mathrm{red}(n) = p(n)$. -/
theorem irredCount_add_redCount (n : ℕ) :
    irredCount n + redCount n = Fintype.card (Nat.Partition n) := by
  have hsum := card_irredCycles_add_card_redCycles n
  rw [redCount_def, irredCount_def]
  omega

/-- The complement count `redCount n` equals the cardinality of `redCycles n`. -/
theorem redCount_eq_card_redCycles (n : ℕ) :
    redCount n = (redCycles n).card := by
  have hsum := card_irredCycles_add_card_redCycles n
  rw [redCount_def, irredCount_def]
  omega

private lemma redCount_le_bound {n : ℕ} (hn : 2 ≤ n) :
    redCount n ≤ Nat.sqrt n * Fintype.card (Nat.Partition (Nat.sqrt n)) *
      Fintype.card (Nat.Partition (n / 2)) := by
  rw [redCount_eq_card_redCycles]
  let D : Finset ℕ := (Finset.Icc 2 (Nat.sqrt n)).filter (· ∣ n)
  let cover : Finset CycleSum :=
    D.biUnion fun d ↦ (cyclesOfSize d ×ˢ cyclesOfSize (n / d)).image fun p ↦ p.1 * p.2
  have hsub : redCycles n ⊆ cover := by
    intro X hX
    obtain ⟨hXsz, hXnot⟩ := mem_redCycles.mp hX
    rw [irreducible_iff_of_size_ge_two (hXsz ▸ hn), not_not] at hXnot
    obtain ⟨A, B, hAB, hA, hB⟩ := hXnot
    have hprod_sz : A.size * B.size = n := by rw [← size.map_mul, ← hAB, hXsz]
    have hexists : ∃ P Q : CycleSum,
        X = P * Q ∧ 2 ≤ P.size ∧ P.size ≤ Q.size ∧ P.size * Q.size = n := by
      rcases le_total A.size B.size with hle | hle
      · exact ⟨A, B, hAB, hA, hle, hprod_sz⟩
      · exact ⟨B, A, hAB.trans (mul_comm A B), hB, hle, (mul_comm B.size A.size).trans hprod_sz⟩
    obtain ⟨P, Q, hPQ, hP2, hPQle, hPQprod⟩ := hexists
    have hPsqrt : P.size ≤ Nat.sqrt n :=
      Nat.le_sqrt.mpr ((Nat.mul_le_mul_left P.size hPQle).trans hPQprod.le)
    have hQsz : Q.size = n / P.size := by rw [← hPQprod, Nat.mul_div_cancel_left _ (by omega)]
    refine Finset.mem_biUnion.mpr ⟨P.size, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hP2, hPsqrt⟩, ⟨Q.size, hPQprod.symm⟩⟩, Finset.mem_image.mpr ?_⟩
    exact ⟨(P, Q), Finset.mem_product.mpr ⟨mem_cyclesOfSize.mpr rfl, mem_cyclesOfSize.mpr hQsz⟩,
      hPQ.symm⟩
  have hterm : ∀ d ∈ D, (cyclesOfSize d ×ˢ cyclesOfSize (n / d)).card ≤
      Fintype.card (Nat.Partition (Nat.sqrt n)) * Fintype.card (Nat.Partition (n / 2)) := by
    intro d hd
    have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    rw [Finset.card_product, card_cyclesOfSize, card_cyclesOfSize]
    exact Nat.mul_le_mul (Nat.Partition.card_partition_mono hdIcc.2)
      (Nat.Partition.card_partition_mono (Nat.div_le_div_left hdIcc.1 (by decide)))
  have hDcard : D.card ≤ Nat.sqrt n := by
    calc D.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card fun d hd ↦
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2⟩
      _ = Nat.sqrt n := by rw [Nat.card_Icc]; omega
  calc (redCycles n).card ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (cyclesOfSize d ×ˢ cyclesOfSize (n / d)).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    _ ≤ ∑ _d ∈ D, Fintype.card (Nat.Partition (Nat.sqrt n)) *
          Fintype.card (Nat.Partition (n / 2)) := Finset.sum_le_sum hterm
    _ = D.card * (Fintype.card (Nat.Partition (Nat.sqrt n)) *
          Fintype.card (Nat.Partition (n / 2))) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Nat.sqrt n * Fintype.card (Nat.Partition (Nat.sqrt n)) *
          Fintype.card (Nat.Partition (n / 2)) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right _ hDcard

private lemma tendsto_sqrt_mul_exp_neg_mul_sqrt {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * Real.exp (-δ * Real.sqrt n)) atTop (𝓝 0) := by
  have hneg_bot : Tendsto (fun n : ℕ ↦ -(δ / 2) * Real.sqrt n) atTop atBot :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
  have hexp_zero : Tendsto (fun n : ℕ ↦ (2 / δ) * Real.exp (-(δ / 2) * Real.sqrt n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg_bot).const_mul (2 / δ)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hexp_zero
  have hexp_le : (δ / 2) * Real.sqrt n ≤ Real.exp ((δ / 2) * Real.sqrt n) := by
    linarith [Real.add_one_le_exp ((δ / 2) * Real.sqrt n)]
  have hmul : Real.sqrt n ≤ (2 / δ) * Real.exp ((δ / 2) * Real.sqrt n) := by
    calc Real.sqrt n = (2 / δ) * ((δ / 2) * Real.sqrt n) := by field_simp
      _ ≤ (2 / δ) * Real.exp ((δ / 2) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
  calc
    Real.sqrt n * Real.exp (-δ * Real.sqrt n)
        ≤ (2 / δ) * Real.exp ((δ / 2) * Real.sqrt n) * Real.exp (-δ * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = (2 / δ) * Real.exp (-(δ / 2) * Real.sqrt n) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma card_partition_pos (n : ℕ) : 0 < Fintype.card (Nat.Partition n) :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩

private lemma two_lt_erdosConst : (2 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (4 / 5 : ℝ) < Real.sqrt (2 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma card_partition_le_exp_const (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) := by
  have h := Nat.Partition.card_partition_le_exp n
  refine h.trans_eq ?_
  congr 1
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
  congr 2
  ring

private lemma eventually_exp_le_card_partition {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((Real.pi * Real.sqrt (2 / 3) - ε) * Real.sqrt n) ≤
        (Fintype.card (Nat.Partition n) : ℝ) := by
  have hlim := Nat.Partition.tendsto_log_card_partition_div_sqrt
  have hmem := hlim.eventually (Ioi_mem_nhds (sub_lt_self (Real.pi * Real.sqrt (2 / 3)) hε))
  filter_upwards [hmem, eventually_ge_atTop 1] with n hn h1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h1)
  have hlog : (Real.pi * Real.sqrt (2 / 3) - ε) * Real.sqrt n ≤
      Real.log (Fintype.card (Nat.Partition n) : ℝ) :=
    (le_div_iff₀ hsqrt_pos).mp hn.le
  have hpos : (0 : ℝ) < Fintype.card (Nat.Partition n) :=
    Nat.cast_pos.mpr (card_partition_pos n)
  calc Real.exp ((Real.pi * Real.sqrt (2 / 3) - ε) * Real.sqrt n)
      ≤ Real.exp (Real.log (Fintype.card (Nat.Partition n) : ℝ)) := Real.exp_le_exp.mpr hlog
    _ = (Fintype.card (Nat.Partition n) : ℝ) := Real.exp_log hpos

private lemma tendsto_redCount_div_card_partition :
    Tendsto (fun n : ℕ ↦ (redCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
      atTop (𝓝 0) := by
  let c₀ : ℝ := Real.pi * Real.sqrt (2 / 3)
  have hc₀ : 0 < c₀ := by linarith [two_lt_erdosConst]
  have hev_p := eventually_exp_le_card_partition (show 0 < c₀ / 10 by positivity)
  have hlim := tendsto_sqrt_mul_exp_neg_mul_sqrt (show 0 < c₀ / 20 by positivity)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hlim
  filter_upwards [hev_p, eventually_ge_atTop 10000] with n hpn hn10000
  have hred : (redCount n : ℝ) ≤
      (Nat.sqrt n : ℝ) * (Fintype.card (Nat.Partition (Nat.sqrt n)) : ℝ) *
        (Fintype.card (Nat.Partition (n / 2)) : ℝ) := by
    exact_mod_cast redCount_le_bound (by omega)
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
  have hsqrt_sqrt_le : Real.sqrt (Nat.sqrt n : ℝ) ≤ Real.sqrt n / 10 := by
    have h100 : (100 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 100 ^ 2 ≤ n))
    exact (Real.sqrt_le_sqrt hsqrt_le).trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hsqrt_half_le : Real.sqrt ((n / 2 : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt n := by
    have hmul : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    have h1 : Real.sqrt ((n / 2 : ℕ) : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h2 : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg n))
  have hnum : (redCount n : ℝ) ≤ Real.sqrt n *
      (Real.exp (c₀ * Real.sqrt (Nat.sqrt n)) * Real.exp (c₀ * Real.sqrt (n / 2 : ℕ))) := by
    refine hred.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hsqrt_le (mul_le_mul (card_partition_le_exp_const (Nat.sqrt n))
      (card_partition_le_exp_const (n / 2)) (by positivity) (by positivity))
      (by positivity) (Real.sqrt_nonneg n)
  have hexp_num : Real.exp (c₀ * Real.sqrt (Nat.sqrt n)) *
      Real.exp (c₀ * Real.sqrt (n / 2 : ℕ)) ≤ Real.exp ((17 / 20 : ℝ) * c₀ * Real.sqrt n) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have hdiv : (redCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ) ≤ Real.sqrt n *
      Real.exp ((17 / 20 : ℝ) * c₀ * Real.sqrt n) / Real.exp ((c₀ - c₀ / 10) * Real.sqrt n) :=
    div_le_div₀ (by positivity)
      (hnum.trans (mul_le_mul_of_nonneg_left hexp_num (Real.sqrt_nonneg n))) (Real.exp_pos _) hpn
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

/-- Almost all sums of cycles are irreducible: $\mathrm{irred}(n) / p(n) \to 1$ as
$n \to \infty$. -/
theorem tendsto_irredCount_div_card_partition :
    Tendsto (fun n : ℕ ↦ (irredCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
      atTop (𝓝 1) := by
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_redCount_div_card_partition
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  have hp_pos : (0 : ℝ) < Fintype.card (Nat.Partition n) :=
    Nat.cast_pos.mpr (card_partition_pos n)
  have hadd : (irredCount n : ℝ) + (redCount n : ℝ) = (Fintype.card (Nat.Partition n) : ℝ) := by
    exact_mod_cast irredCount_add_redCount n
  field_simp; linarith

/-! ### Appendix A: Nonexistence of Prime Elements in `CycleSum` -/

/-- Literal inline semiring prime condition ($X \neq C_1$ and
$X \mid A B \implies X \mid A \lor X \mid B$ for all $A, B \in \mathbb{S}$); standard prime
elements also satisfy $X \neq 0$ (cf. `Prime`). -/
@[expose] def IsInlineSemiringPrime (X : CycleSum) : Prop :=
  X ≠ 1 ∧ ∀ A B : CycleSum, X ∣ A * B → X ∣ A ∨ X ∣ B

/-- Characterization of `IsInlineSemiringPrime`. -/
@[simp]
theorem isInlineSemiringPrime_iff {X : CycleSum} :
    IsInlineSemiringPrime X ↔ X ≠ 1 ∧ ∀ A B : CycleSum, X ∣ A * B → X ∣ A ∨ X ∣ B :=
  Iff.rfl

/-- Without excluding `0`, `0 : CycleSum` satisfies `IsInlineSemiringPrime` because `0 ≠ 1` and
`CycleSum` has no zero divisors. -/
theorem isInlineSemiringPrime_zero : IsInlineSemiringPrime (0 : CycleSum) := by
  refine ⟨fun h ↦ by have hsz := congrArg size h; simp at hsz, fun A B hAB ↦ ?_⟩
  rcases hAB with ⟨C, hC⟩
  rw [zero_mul] at hC
  rcases mul_eq_zero.mp hC with rfl | rfl <;> [exact Or.inl dvd_rfl; exact Or.inr dvd_rfl]

/-- Witness showing that `X ≠ 0` is required for the nonexistence of elements satisfying
`IsInlineSemiringPrime`: `X = 0` satisfies the literal unguarded condition. -/
theorem not_forall_not_isInlineSemiringPrime :
    ¬ ∀ X : CycleSum, ¬ IsInlineSemiringPrime X :=
  fun h ↦ h 0 isInlineSemiringPrime_zero

private lemma mul_cycle_of_finsetLcm_dvd {X : CycleSum} {m : ℕ} (hm : 0 < m)
    (hdvd : finsetLcm X.support ∣ m) :
    X * cycle m = X.size • cycle m := by
  apply ext_coeff
  intro k hk
  have hkpos := Nat.pos_of_ne_zero hk
  have hmul : k * (X * cycle m).coeff k = k * (X.size • cycle m).coeff k := by
    rw [mul_coeff_mul, support_cycle, ite_eq_right hm.ne', coeff_nsmul, coeff_cycle]
    simp only [hm.ne', ne_eq, not_false_eq_true, true_and]
    have hlcm_eq : ∀ a ∈ X.support, Nat.lcm a m = m := fun a ha ↦
      Nat.lcm_eq_right ((dvd_finsetLcm ha).trans hdvd)
    by_cases hkm : k = m
    · rw [hkm]
      simp only [Finset.sum_singleton, coeff_cycle_self hm, mul_one, ↓reduceIte]
      have hsum : ∑ a ∈ X.support, (if Nat.lcm a m = m then a * X.coeff a * m else 0) =
          ∑ a ∈ X.support, a * X.coeff a * m :=
        Finset.sum_congr rfl fun a ha ↦ ite_eq_left (hlcm_eq a ha)
      rw [hsum, ← Finset.sum_mul, ← size_def, mul_comm]
    · simp only [Finset.sum_singleton, coeff_cycle_self hm, mul_one, hkm, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right (by rw [hlcm_eq a ha]; exact Ne.symm hkm)
  exact Nat.eq_of_mul_eq_mul_left hkpos hmul

private lemma eq_nsmul_cycle_one_of_finsetLcm_eq_one {X : CycleSum}
    (hl : finsetLcm X.support = 1) :
    X = X.size • cycle 1 := by
  apply ext_coeff
  intro k _
  have hsupp_dvd : ∀ m ∈ X.support, m = 1 := fun m hm ↦
    Nat.dvd_one.mp (hl ▸ dvd_finsetLcm hm)
  rw [coeff_nsmul, coeff_cycle]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte, mul_one]
    by_cases hX0 : X = 0
    · subst hX0; simp
    · obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hX0)
      have hsub : X.support = {1} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hsupp_dvd m hm ▸ hm, hsupp_dvd⟩
      rw [size_def, hsub, Finset.sum_singleton, one_mul]
  · simp only [hk1, and_false, ↓reduceIte, mul_zero]
    by_contra hc
    exact hk1 (hsupp_dvd k (mem_support_iff.mpr (Nat.pos_of_ne_zero hc)))

private lemma finsetLcm_dvd_of_dvd_nsmul_cycle {X : CycleSum} {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hdvd : X ∣ k • cycle m) :
    finsetLcm X.support ∣ m := by
  obtain ⟨C, hC⟩ := hdvd
  have hC0 : C ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hC
    have hsz := congrArg size hC
    rw [map_nsmul, size_cycle, smul_eq_mul, map_zero] at hsz
    nlinarith
  have hsub : X.support ⊆ divisorsFinset (k • cycle m).support := by
    rw [hC, mul_comm]
    exact support_subset_divisorsFinset_mul hC0
  rw [support_nsmul, ite_eq_right hk.ne', support_cycle, ite_eq_right hm.ne'] at hsub
  refine finsetLcm_dvd_iff.mpr fun a ha ↦ ?_
  obtain ⟨i, hi, _, hai⟩ := mem_divisorsFinset.mp (hsub ha)
  rw [Finset.mem_singleton] at hi
  exact hi ▸ hai

private lemma prime_pow_lt_size_of_ne_cycle {X : CycleSum} {p α : ℕ}
    (hp : p.Prime) (hα : 1 ≤ α) (hl : finsetLcm X.support = p ^ α) (hne : X ≠ cycle (p ^ α)) :
    p ^ α < X.size := by
  have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
  have hmem : p ^ α ∈ X.support := by
    by_contra hnot
    have hdvd_pred : finsetLcm X.support ∣ p ^ (α - 1) := by
      rw [finsetLcm_dvd_iff]
      intro m hm
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hl ▸ dvd_finsetLcm hm)
      have hk_ne : k ≠ α := fun h ↦ hnot (h ▸ hm)
      exact pow_dvd_pow p (by omega)
    rw [hl] at hdvd_pred
    have hle : p ^ α ≤ p ^ (α - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd_pred
    have hlt : p ^ (α - 1) < p ^ α := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hc_pos : 1 ≤ X.coeff (p ^ α) := mem_support_iff.mp hmem
  have hterm_le : p ^ α * X.coeff (p ^ α) ≤ X.size := by
    rw [size_def]
    exact Finset.single_le_sum (f := fun k ↦ k * X.coeff k) (fun _ _ ↦ Nat.zero_le _) hmem
  have hle_sz : p ^ α ≤ X.size := le_trans (Nat.le_mul_of_pos_right _ hc_pos) hterm_le
  by_contra hnot_lt
  have hsz_eq : X.size = p ^ α := by omega
  have hc1 : X.coeff (p ^ α) = 1 := by nlinarith
  have hsupp : X.support = {p ^ α} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun m hm ↦ ?_⟩
    by_contra hm_ne
    have hle2 : ∑ k ∈ ({p ^ α, m} : Finset ℕ), k * X.coeff k ≤ X.size := by
      rw [size_def]
      refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem
      · exact (Finset.mem_singleton.mp hx') ▸ hm
    rw [Finset.sum_pair (Ne.symm hm_ne), hc1, hsz_eq] at hle2
    have := pos_of_mem_support hm
    have := mem_support_iff.mp hm
    nlinarith
  refine hne (ext_coeff fun k _ ↦ ?_)
  by_cases hk : k = p ^ α
  · subst hk; rw [hc1, coeff_cycle_self hpα_pos]
  · have hc0 : X.coeff k = 0 := by
      by_contra h0; exact absurd (mem_support_iff.mpr (Nat.pos_of_ne_zero h0)) (by simp [hsupp, hk])
    rw [hc0, coeff_cycle]; simp [hk]

private lemma not_isInlineSemiringPrime_of_finsetLcm_eq_one {X : CycleSum}
    (hXge2 : 2 ≤ X.size) (hl1 : finsetLcm X.support = 1) :
    ¬ IsInlineSemiringPrime X := by
  intro ⟨_, hdiv⟩
  have hXeq : X = (X.size : CycleSum) := by
    nth_rw 1 [eq_nsmul_cycle_one_of_finsetLcm_eq_one hl1]
    rw [← one_eq_cycle_one, nsmul_eq_mul, mul_one]
  by_cases hp : X.size.Prime
  · have hprod : X * cycle X.size = cycle X.size * cycle X.size := by
      nth_rw 1 [hXeq]
      rw [cycle_mul_cycle hp.pos hp.pos, Nat.gcd_self, Nat.lcm_self, nsmul_eq_mul]
    rcases hdiv (cycle X.size) (cycle X.size) ⟨cycle X.size, hprod.symm⟩ with hA | hA <;>
    · obtain ⟨C, hC⟩ := hA
      have hsz : X.size = X.size * C.size := by
        have := congrArg size hC; simpa [size_cycle] using this
      rw [size_eq_one_iff.mp (by nlinarith : C.size = 1), mul_one] at hC
      have hsupp : (cycle X.size).support = X.support := congrArg support hC
      conv_rhs at hsupp => rw [eq_nsmul_cycle_one_of_finsetLcm_eq_one hl1]
      rw [support_cycle, ite_eq_right (by omega), support_nsmul, ite_eq_right (by omega),
        support_cycle, ite_eq_right one_ne_zero] at hsupp
      have hmem : X.size ∈ ({1} : Finset ℕ) := hsupp ▸ Finset.mem_singleton_self X.size
      rw [Finset.mem_singleton] at hmem
      omega
  · obtain ⟨a, ⟨b, hab⟩, ha2, halt⟩ := (Nat.not_prime_iff_exists_dvd_lt hXge2).mp hp
    have hbpos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 ↦ by rw [hb0, mul_zero] at hab; omega
    have hdvd : X ∣ (a : CycleSum) * (b : CycleSum) :=
      ⟨1, by rw [mul_one, hXeq, hab, Nat.cast_mul]⟩
    rcases hdiv (a : CycleSum) (b : CycleSum) hdvd with hA | hB
    · obtain ⟨C, hC⟩ := hA
      have hsz : a = X.size * C.size := by have := congrArg size hC; simpa using this
      have hC1 : 1 ≤ C.size := Nat.pos_of_ne_zero fun hc ↦ by rw [hc, mul_zero] at hsz; omega
      nlinarith
    · obtain ⟨C, hC⟩ := hB
      have hsz : b = X.size * C.size := by have := congrArg size hC; simpa using this
      have hC1 : 1 ≤ C.size := Nat.pos_of_ne_zero fun hc ↦ by rw [hc, mul_zero] at hsz; omega
      nlinarith

private lemma not_isInlineSemiringPrime_of_isPrimePow {X : CycleSum}
    (hpp : IsPrimePow (finsetLcm X.support)) :
    ¬ IsInlineSemiringPrime X := by
  intro ⟨hX1, hdiv⟩
  obtain ⟨p, α, hp, hα, hl_eq⟩ := (isPrimePow_nat_iff (finsetLcm X.support)).mp hpp
  have hl_eq' : finsetLcm X.support = p ^ α := hl_eq.symm
  have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
  by_cases hXc : X = cycle (p ^ α)
  · have hpα1_pos : 0 < p ^ (α + 1) := pow_pos hp.pos (α + 1)
    have hdvd_pow : p ^ α ∣ p ^ (α + 1) := pow_dvd_pow p (Nat.le_succ α)
    have hmul_eq : X * (p • cycle (p ^ (α + 1))) =
        cycle (p ^ (α + 1)) * cycle (p ^ (α + 1)) := by
      rw [hXc, mul_smul_comm, cycle_mul_cycle hpα_pos hpα1_pos,
        Nat.gcd_eq_left hdvd_pow, Nat.lcm_eq_right hdvd_pow, smul_smul,
        cycle_mul_cycle hpα1_pos hpα1_pos, Nat.gcd_self, Nat.lcm_self, pow_succ']
    rcases hdiv (cycle (p ^ (α + 1))) (cycle (p ^ (α + 1)))
        ⟨p • cycle (p ^ (α + 1)), hmul_eq.symm⟩ with hA | hA <;>
    · obtain ⟨C, hC⟩ := hA
      have hirr : Irreducible (cycle (p ^ (α + 1))) :=
        irreducible_cycle_iff.mpr (hp.isPrimePow.pow (by omega))
      rcases hirr.isUnit_or_isUnit hC with hXu | hCu
      · exact hX1 (isUnit_iff.mp hXu)
      · rw [isUnit_iff.mp hCu, mul_one, hXc] at hC
        have heq := cycle_injective hC
        have hlt : p ^ α < p ^ (α + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self α)
        omega
  · have hlt_sz : p ^ α < X.size := prime_pow_lt_size_of_ne_cycle hp hα hl_eq' hXc
    have hmul_eq : X * cycle (p ^ α) = cycle (p ^ α) * (X.size • cycle 1) := by
      rw [mul_cycle_of_finsetLcm_dvd hpα_pos hl_eq'.dvd, mul_smul_comm, ← one_eq_cycle_one, mul_one]
    rcases hdiv (cycle (p ^ α)) (X.size • cycle 1) ⟨cycle (p ^ α), hmul_eq.symm⟩ with hA | hB
    · obtain ⟨C, hC⟩ := hA
      have hC0 : C ≠ 0 := by rintro rfl; rw [mul_zero] at hC; exact cycle_ne_zero hpα_pos hC
      have hCsz : 1 ≤ C.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hC0)
      have hsz : p ^ α = X.size * C.size := by
        have := congrArg size hC; simpa [size_cycle] using this
      nlinarith
    · have hl1 := finsetLcm_dvd_of_dvd_nsmul_cycle (by omega) one_pos hB
      have h1 := Nat.dvd_one.mp hl1
      rw [hl_eq'] at h1
      have hpow2 : 2 ≤ p ^ α := calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα
      omega

/-- Sharp repaired primality theorem: no nonzero sum of cycles satisfies `IsInlineSemiringPrime`. -/
theorem not_isInlineSemiringPrime_of_ne_zero {X : CycleSum} (hX0 : X ≠ 0) :
    ¬ IsInlineSemiringPrime X := by
  intro hP
  have hXsz0 : X.size ≠ 0 := mt size_eq_zero_iff.mp hX0
  have hXsz1 : X.size ≠ 1 := mt size_eq_one_iff.mp hP.1
  have hXge2 : 2 ≤ X.size := by omega
  let l : ℕ := finsetLcm X.support
  have hl_pos : 0 < l := finsetLcm_pos fun m hm ↦ pos_of_mem_support hm
  rcases eq_or_ne l 1 with hl1 | hl_ne1
  · exact not_isInlineSemiringPrime_of_finsetLcm_eq_one hXge2 hl1 hP
  · by_cases hpp : IsPrimePow l
    · exact not_isInlineSemiringPrime_of_isPrimePow hpp hP
    · obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd hl_ne1
      let q : ℕ := p ^ l.factorization p
      let r : ℕ := l / q
      have hk_pos : 0 < l.factorization p := hp.factorization_pos_of_dvd hl_pos.ne' hpl
      have hq_gt1 : 1 < q := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hqr : q * r = l := Nat.ordProj_mul_ordCompl_eq_self l p
      have hr_ne1 : r ≠ 1 := fun hr1 ↦ hpp (by
        rw [← hqr, hr1, mul_one]; exact hp.isPrimePow.pow hk_pos.ne')
      have hr_pos : 0 < r := by
        by_contra hr0; rw [Nat.eq_zero_of_not_pos hr0, mul_zero] at hqr; omega
      have hcop : q.Coprime r := by
        simpa [q, r] using (Nat.coprime_ordCompl hp hl_pos.ne').pow (l.factorization p) 1
      have hcycle_l : cycle q * cycle r = cycle l := by
        rw [cycle_mul_cycle (by omega) hr_pos, hcop.gcd_eq_one, one_smul, hcop.lcm_eq_mul, hqr]
      have hmul_eq : X * cycle l = (X.size • cycle q) * cycle r := by
        rw [mul_cycle_of_finsetLcm_dvd hl_pos dvd_rfl, smul_mul_assoc, hcycle_l]
      rcases hP.2 (X.size • cycle q) (cycle r) ⟨cycle l, hmul_eq.symm⟩ with hA | hB
      · have hlq := finsetLcm_dvd_of_dvd_nsmul_cycle (by omega) (by omega) hA
        have : l ≤ q := Nat.le_of_dvd (by omega) hlq
        have : q * 2 ≤ q * r := Nat.mul_le_mul_left q (by omega)
        omega
      · have hlr := finsetLcm_dvd_of_dvd_nsmul_cycle one_pos hr_pos (by simpa using hB)
        have : l ≤ r := Nat.le_of_dvd hr_pos hlr
        have : 2 * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
        omega

/-- Standard commutative-semiring primality holds for no element of `CycleSum`. -/
theorem not_prime (X : CycleSum) : ¬ Prime X := by
  intro hX
  apply not_isInlineSemiringPrime_of_ne_zero hX.ne_zero
  refine ⟨fun h1 ↦ hX.not_isUnit (isUnit_iff.mpr h1), fun A B hAB ↦ hX.dvd_or_dvd hAB⟩

end CycleSum

/-! ### Appendix C: Multiplicative Integer Partitions and Dodd–Mattics Bound -/

private def mulPartitionsFrom (n m : ℕ) : Finset (List ℕ) :=
  if 2 ≤ m ∧ m ≤ n then
    insert [n] (((Finset.Icc m (Nat.sqrt n)).filter (· ∣ n)).biUnion fun d ↦
      if 2 ≤ d then
        (mulPartitionsFrom (n / d) d).map ⟨List.cons d, List.cons_injective⟩
      else ∅)
  else ∅
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by assumption)

private lemma mem_mulPartitionsFrom {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {L : List ℕ} :
    L ∈ mulPartitionsFrom n m ↔ (∀ a ∈ L, m ≤ a) ∧ L.IsChain (· ≤ ·) ∧ L.prod = n := by
  induction n using Nat.strong_induction_on generalizing m L with
  | ind n ih =>
    conv_lhs => rw [mulPartitionsFrom, ite_eq_left ⟨hm, hmn⟩]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨d, ⟨⟨hmd, hdsqrt⟩, hdvd⟩, hL⟩)
      · exact ⟨fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hmn,
          List.isChain_singleton n, List.prod_singleton⟩
      · have hd2 : 2 ≤ d := hm.trans hmd
        rw [ite_eq_left hd2, Finset.mem_map] at hL
        obtain ⟨L', hL', rfl⟩ := hL
        obtain ⟨hL'a, hL'c, hL'p⟩ := (ih (n / d) (Nat.div_lt_self (by omega) hd2) hd2
          ((Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_sqrt.mp hdsqrt))).mp hL'
        refine ⟨fun a ha' ↦ ?_,
          List.isChain_cons.mpr ⟨fun y hy ↦ hL'a y (List.mem_of_mem_head? hy), hL'c⟩, ?_⟩
        · rcases List.mem_cons.mp ha' with rfl | ha
          · exact hmd
          · exact hmd.trans (hL'a a ha)
        · change d * L'.prod = n; rw [hL'p, Nat.mul_div_cancel' hdvd]
    · rintro ⟨ha, hc, hp⟩
      rcases L with _ | ⟨d, L'⟩
      · simp at hp; omega
      rcases L' with _ | ⟨b, L''⟩
      · left; simp only [List.prod_cons, List.prod_nil, mul_one] at hp; rw [hp]
      · right
        have hmd : m ≤ d := ha d List.mem_cons_self
        have hd2 : 2 ≤ d := hm.trans hmd
        have hL'a : ∀ x ∈ b :: L'', d ≤ x := (List.pairwise_cons.mp hc.pairwise).1
        have hL''pos : 1 ≤ L''.prod := List.prod_pos fun x hx ↦ Nat.lt_of_lt_of_le (by decide)
          (hm.trans (ha x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
        have hL'ge : d ≤ (b :: L'').prod := by
          rw [List.prod_cons]
          exact hc.rel.trans (Nat.le_mul_of_pos_right b hL''pos)
        have hmul_eq : d * (b :: L'').prod = n := by simpa [List.prod_cons] using hp
        have hL'p : (b :: L'').prod = n / d := by
          rw [← hmul_eq, Nat.mul_div_cancel_left _ (by omega)]
        refine ⟨d, ⟨⟨hmd, Nat.le_sqrt.mpr (hmul_eq ▸ Nat.mul_le_mul_left d hL'ge)⟩,
          ⟨(b :: L'').prod, hmul_eq.symm⟩⟩, ?_⟩
        rw [ite_eq_left hd2, Finset.mem_map]
        exact ⟨b :: L'', (ih (n / d) (Nat.div_lt_self (by omega) hd2) hd2
          (hL'p ▸ hL'ge)).mpr ⟨hL'a, hc.of_cons, hL'p⟩, rfl⟩

/-- Finite set $P^*(n)$ of multiplicative integer partitions of `n`, represented as
nondecreasing lists `(a_1, ..., a_k)` with `2 ≤ a_i` and `a_1 * ... * a_k = n`. -/
def mulPartitions (n : ℕ) : Finset (List ℕ) :=
  mulPartitionsFrom n 2

/-- Exact characterization of `mulPartitions n` for `2 ≤ n`. -/
@[simp]
theorem mem_mulPartitions_iff {n : ℕ} (hn : 2 ≤ n) {L : List ℕ} :
    L ∈ mulPartitions n ↔ (∀ a ∈ L, 2 ≤ a) ∧ L.IsChain (· ≤ ·) ∧ L.prod = n :=
  mem_mulPartitionsFrom (le_refl 2) hn

/-- Number $p^*(n) = |P^*(n)|$ of multiplicative integer partitions of `n`. -/
@[expose] def mulPartitionCount (n : ℕ) : ℕ :=
  (mulPartitions n).card

/-- Explicit definition of `mulPartitionCount`. -/
theorem mulPartitionCount_def (n : ℕ) :
    mulPartitionCount n = (mulPartitions n).card := rfl

private lemma sum_Icc_inv_sub {m k : ℕ} (_hm : 2 ≤ m) (hmk : m ≤ k) :
    ∑ d ∈ Finset.Icc m k, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
      1 / ((m : ℝ) - 1) - 1 / (k : ℝ) := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private lemma card_mulPartitionsFrom_le :
    ∀ n m : ℕ, 2 ≤ m → m ≤ n →
      ((mulPartitionsFrom n m).card : ℝ) ≤ (n : ℝ) / ((m : ℝ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm hmn
    conv_lhs => rw [mulPartitionsFrom, ite_eq_left ⟨hm, hmn⟩]
    let D : Finset ℕ := (Finset.Icc m (Nat.sqrt n)).filter (· ∣ n)
    let f : ℕ → Finset (List ℕ) := fun d ↦
      if 2 ≤ d then (mulPartitionsFrom (n / d) d).map ⟨List.cons d, List.cons_injective⟩ else ∅
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    by_cases hsqrt : Nat.sqrt n < m
    · have hD : D = ∅ := by simp [D, Finset.Icc_eq_empty_of_lt hsqrt]
      rw [show insert [n] (D.biUnion f) = {[n]} by simp [hD], Finset.card_singleton, Nat.cast_one]
      exact (le_div_iff₀ hm1_pos).mpr (by linarith)
    · have hm_sqrt : m ≤ Nat.sqrt n := Nat.le_of_not_lt hsqrt
      have hcard_real : ((insert [n] (D.biUnion f)).card : ℝ) ≤
          1 + ∑ d ∈ D, ((f d).card : ℝ) := by
        exact_mod_cast (Finset.card_insert_le [n] (D.biUnion f)).trans
          (by rw [Nat.add_comm]; exact Nat.add_le_add_left Finset.card_biUnion_le 1)
      have hterm : ∀ d ∈ D, ((f d).card : ℝ) ≤
          (n : ℝ) * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
        intro d hd
        have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd2 : 2 ≤ d := hm.trans hdIcc.1
        have hih := ih (n / d) (Nat.div_lt_self (by omega) hd2) d hd2
          ((Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_sqrt.mp hdIcc.2))
        rw [show (f d).card = (mulPartitionsFrom (n / d) d).card by simp [f, hd2]]
        refine hih.trans_eq ?_
        have hd_pos_r : (0 : ℝ) < d := by positivity
        have hd1_pos_r : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          linarith
        rw [Nat.cast_div (Finset.mem_filter.mp hd).2 hd_pos_r.ne']
        field_simp; ring
      have hsum_D : ∑ d ∈ D, ((f d).card : ℝ) ≤
          ∑ d ∈ Finset.Icc m (Nat.sqrt n), (n : ℝ) * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
        refine (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ ↦ ?_)
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm.trans (Finset.mem_Icc.mp hd).1
        exact mul_nonneg (Nat.cast_nonneg n)
          (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))
      rw [← Finset.mul_sum, sum_Icc_inv_sub hm hm_sqrt] at hsum_D
      have hdist : (n : ℝ) * (1 / ((m : ℝ) - 1) - 1 / (Nat.sqrt n : ℝ)) =
          (n : ℝ) / ((m : ℝ) - 1) - (n : ℝ) / (Nat.sqrt n : ℝ) := by ring
      rw [hdist] at hsum_D
      have hsqrt_pos : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (by omega : 0 < Nat.sqrt n)
      have hsqrt_le_n : (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_trans (Nat.le_mul_self (Nat.sqrt n)) (Nat.sqrt_le n)
      have hone_le : 1 ≤ (n : ℝ) / (Nat.sqrt n : ℝ) := (one_le_div hsqrt_pos).mpr hsqrt_le_n
      linarith

/-- Dodd–Mattics bound: $p^*(n) \le n$ for every $n \ge 2$. -/
theorem mulPartitionCount_le {n : ℕ} (hn : 2 ≤ n) : mulPartitionCount n ≤ n := by
  have h := card_mulPartitionsFrom_le n 2 (le_refl 2) hn
  norm_num at h
  exact h

/-! ### Appendix C: Product Cycle Sequences and Factorization Bound -/

namespace CycleSum

private noncomputable def cycleSeqsOfProfile : List ℕ → Finset (List CycleSum)
  | [] => {[]}
  | s :: rest => (cyclesOfSize s ×ˢ cycleSeqsOfProfile rest).image fun p ↦ p.1 :: p.2

private lemma cycleSeqsOfProfile_eq_foldr (a : List ℕ) :
    cycleSeqsOfProfile a =
      a.foldr (fun s acc ↦ (cyclesOfSize s ×ˢ acc).image fun p ↦ p.1 :: p.2) {[]} := by
  induction a with
  | nil => rfl
  | cons s rest ih => simp [cycleSeqsOfProfile, ih]

private lemma mem_cycleSeqsOfProfile {a : List ℕ} {L : List CycleSum} :
    L ∈ cycleSeqsOfProfile a ↔ L.map size = a := by
  induction a generalizing L with
  | nil => simp [cycleSeqsOfProfile]
  | cons s rest ih =>
    rw [cycleSeqsOfProfile, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, L'⟩, hmem, rfl⟩
      rw [Finset.mem_product, mem_cyclesOfSize, ih] at hmem
      simp [hmem.1, hmem.2]
    · intro hmap
      rcases L with _ | ⟨A, L'⟩
      · simp at hmap
      · simp only [List.map_cons, List.cons.injEq] at hmap
        exact ⟨(A, L'), Finset.mem_product.mpr ⟨mem_cyclesOfSize.mpr hmap.1, ih.mpr hmap.2⟩, rfl⟩

private lemma card_cycleSeqsOfProfile (a : List ℕ) :
    (cycleSeqsOfProfile a).card = (a.map fun s ↦ Fintype.card (Nat.Partition s)).prod := by
  induction a with
  | nil => simp [cycleSeqsOfProfile]
  | cons s rest ih =>
    rw [cycleSeqsOfProfile, Finset.card_image_of_injective _ (fun p q h ↦
      by simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.card_product,
      card_cyclesOfSize, ih, List.map_cons, List.prod_cons]

/-- Finite set $P^\times(n)$ of sequences `(A_1, ..., A_k)` of sums of cycles with `2 ≤ |A_i|`,
`|A_1| ≤ ... ≤ |A_k|`, and `|A_1 * ... * A_k| = n`. -/
@[expose] noncomputable def prodCycleSequences (n : ℕ) : Finset (List CycleSum) :=
  (mulPartitions n).biUnion fun a ↦
    a.foldr (fun s acc ↦ (cyclesOfSize s ×ˢ acc).image fun p ↦ p.1 :: p.2) {[]}

/-- Exact characterization of `prodCycleSequences n` for `2 ≤ n`. -/
@[simp]
theorem mem_prodCycleSequences_iff {n : ℕ} (hn : 2 ≤ n) {L : List CycleSum} :
    L ∈ prodCycleSequences n ↔
      (∀ A ∈ L, 2 ≤ A.size) ∧ L.IsChain (fun A B ↦ A.size ≤ B.size) ∧ L.prod.size = n := by
  rw [prodCycleSequences, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hL⟩
    rw [← cycleSeqsOfProfile_eq_foldr] at hL
    obtain ⟨ha2, hachain, haprod⟩ := (mem_mulPartitions_iff hn).mp ha
    have hmap := mem_cycleSeqsOfProfile.mp hL
    refine ⟨fun A hA ↦ ha2 A.size (hmap ▸ List.mem_map_of_mem hA), ?_, ?_⟩
    · rw [← List.isChain_map size, hmap]; exact hachain
    · rw [map_list_prod size L, hmap, haprod]
  · rintro ⟨hL2, hLchain, hLprod⟩
    refine ⟨L.map size, (mem_mulPartitions_iff hn).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hL2 A hA
    · rw [List.isChain_map]; exact hLchain
    · rw [← map_list_prod size L, hLprod]
    · rw [← cycleSeqsOfProfile_eq_foldr]; exact mem_cycleSeqsOfProfile.mpr rfl

/-- Number $p^\times(n) = |P^\times(n)|$ of product cycle sequences of total vertex size `n`. -/
@[expose] noncomputable def prodCycleSeqCount (n : ℕ) : ℕ :=
  (prodCycleSequences n).card

/-- Explicit definition of `prodCycleSeqCount`. -/
theorem prodCycleSeqCount_def (n : ℕ) :
    prodCycleSeqCount n = (prodCycleSequences n).card := rfl

private lemma real_sqrt_add_sqrt_le_sqrt_mul {u v : ℝ} (hu : 4 ≤ u) (hv : 4 ≤ v) :
    Real.sqrt u + Real.sqrt v ≤ Real.sqrt (u * v) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hs_ge : 4 ≤ Real.sqrt (u * v) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
  have hsqv : Real.sqrt v ^ 2 = v := Real.sq_sqrt (by linarith)
  have hsq_uv : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (by nlinarith)
  have hmul_sqrt : Real.sqrt u * Real.sqrt v = Real.sqrt (u * v) :=
    (Real.sqrt_mul (by linarith) v).symm
  nlinarith

private lemma prod_ge_four_of_cons {y : ℕ} {ys : List ℕ} (hl : ∀ z ∈ y :: ys, 4 ≤ z) :
    4 ≤ (y :: ys).prod := by
  have hys : 1 ≤ ys.prod := List.prod_pos fun z hz ↦
    Nat.lt_of_lt_of_le (by decide) (hl z (List.mem_cons_of_mem _ hz))
  rw [List.prod_cons]
  exact Nat.le_trans (hl y List.mem_cons_self) (Nat.le_mul_of_pos_right y hys)

private lemma sum_sqrt_le_sqrt_prod_of_four_le (l : List ℕ) (hl : ∀ x ∈ l, 4 ≤ x) :
    (l.map fun x : ℕ ↦ Real.sqrt x).sum ≤ Real.sqrt (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · simp
    · have hxs4 : ∀ z ∈ y :: ys, 4 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
      have hx_r : (4 : ℝ) ≤ x := by exact_mod_cast hl x List.mem_cons_self
      have hxs_r : (4 : ℝ) ≤ ((y :: ys).prod : ℕ) := by
        exact_mod_cast prod_ge_four_of_cons hxs4
      rw [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul]
      exact (add_le_add le_rfl (ih hxs4)).trans (real_sqrt_add_sqrt_le_sqrt_mul hx_r hxs_r)

private lemma real_le_exp_sqrt {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.sqrt x) := by
  let t : ℝ := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg x
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  have hexpand : ∑ i ∈ Finset.range 4, t ^ i / (Nat.factorial i : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  rw [hexpand] at hsum
  have hquad : t ^ 2 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    have hnonneg : 0 ≤ t * (t - 3 / 2) ^ 2 := mul_nonneg ht (sq_nonneg _)
    linarith
  calc x = t ^ 2 := (Real.sq_sqrt hx).symm
    _ ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := hquad
    _ ≤ Real.exp t := hsum

private lemma list_filter_map_prod_split {M : Type*} [CommMonoid M] (a : List ℕ) (f : ℕ → M) :
    (a.map f).prod =
      ((a.filter (fun x ↦ decide (x < 4))).map f).prod *
        ((a.filter (fun x ↦ decide (4 ≤ x))).map f).prod := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x < 4
    · have hnx : ¬ (4 ≤ x) := by omega
      simp [hx, hnx, ih, mul_assoc]
    · have h4 : 4 ≤ x := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hx, ↓reduceIte, List.map_cons,
        List.prod_cons, h4]
      rw [ih]; exact mul_left_comm _ _ _

private lemma natCast_list_prod (l : List ℕ) :
    ((l.prod : ℕ) : ℝ) = (l.map (Nat.cast : ℕ → ℝ)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma prod_card_partition_eq_prod_of_two_three (l : List ℕ)
    (hl : ∀ x ∈ l, 2 ≤ x ∧ x < 4) :
    (l.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod = (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    have hx_eq : (Fintype.card (Nat.Partition x) : ℝ) = (x : ℝ) := by
      rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl
      · norm_num [Nat.Partition.card_partition_two]
      · norm_num [Nat.Partition.card_partition_three]
    rw [List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul, hx_eq, hxs]

private lemma prod_card_partition_le_exp_sum_sqrt (l : List ℕ) :
    (l.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * (l.map fun s : ℕ ↦ Real.sqrt s).sum) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
    have hnonneg : 0 ≤ (xs.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod :=
      List.prod_nonneg fun y hy ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy; positivity
    exact mul_le_mul (card_partition_le_exp_const x) ih hnonneg (by positivity)

private lemma small_mul_exp_le {k n₂ : ℕ} (hk_pos : 0 ≤ (k : ℝ))
    (hk_bound : (k : ℝ) ≤ 1 + Real.pi * Real.sqrt (2 / 3) * (Real.sqrt k - 1) * Real.sqrt n₂) :
    (k : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n₂) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt ((k : ℝ) * n₂)) := by
  have hexp := Real.add_one_le_exp (Real.pi * Real.sqrt (2 / 3) * (Real.sqrt k - 1) * Real.sqrt n₂)
  have hk_le :
      (k : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * (Real.sqrt k - 1) * Real.sqrt n₂) :=
    hk_bound.trans (by linarith)
  calc
    (k : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n₂)
        ≤ Real.exp (Real.pi * Real.sqrt (2 / 3) * (Real.sqrt k - 1) * Real.sqrt n₂) *
            Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n₂) :=
      mul_le_mul_of_nonneg_right hk_le (Real.exp_nonneg _)
    _ = Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt ((k : ℝ) * n₂)) := by
      rw [← Real.exp_add, Real.sqrt_mul hk_pos]; congr 1; ring

private lemma fiber_prod_le_exp {a : List ℕ} {n : ℕ} (ha2 : ∀ x ∈ a, 2 ≤ x)
    (haprod : a.prod = n) :
    ((a.map fun s ↦ Fintype.card (Nat.Partition s)).prod : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) := by
  let a₁ := a.filter (fun x ↦ decide (x < 4))
  let a₂ := a.filter (fun x ↦ decide (4 ≤ x))
  let n₁ := a₁.prod
  let n₂ := a₂.prod
  let c₀ := Real.pi * Real.sqrt (2 / 3)
  have hc₀_gt2 : 2 < c₀ := two_lt_erdosConst
  have hc₀_gt1 : 1 < c₀ := by linarith
  have hc₀_pos : 0 < c₀ := by linarith
  have hcast_eq :
      ((a.map fun s ↦ Fintype.card (Nat.Partition s)).prod : ℝ) =
        (a.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod := by
    rw [natCast_list_prod, List.map_map]; rfl
  rw [hcast_eq, list_filter_map_prod_split]
  have ha₁_bounds : ∀ x ∈ a₁, 2 ≤ x ∧ x < 4 := fun x hx ↦
    ⟨ha2 x (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
  have ha₂_bounds : ∀ x ∈ a₂, 4 ≤ x := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  rw [prod_card_partition_eq_prod_of_two_three a₁ ha₁_bounds]
  have hn_eq : n₁ * n₂ = n := by
    have hsp := list_filter_map_prod_split a id
    simp only [List.map_id] at hsp
    dsimp only [n₁, n₂, a₁, a₂]; rw [← hsp, haprod]
  have hn₁_pos : 1 ≤ n₁ := List.prod_pos fun x hx ↦
    Nat.lt_of_lt_of_le (by decide) (ha₁_bounds x hx).1
  rcases eq_or_ne a₂ [] with ha₂_nil | ha₂_ne
  · have ha₂_prod1 : (a₂.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod = 1 := by
      simp [ha₂_nil]
    have hn₂_1 : n₂ = 1 := by simp [n₂, ha₂_nil]
    have hn₁_n : n₁ = n := by rw [← hn_eq, hn₂_1, mul_one]
    change (n₁ : ℝ) * (a₂.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod ≤ _
    rw [ha₂_prod1, mul_one, hn₁_n]
    exact (real_le_exp_sqrt (Nat.cast_nonneg n)).trans (Real.exp_le_exp.mpr
      (le_mul_of_one_le_left (Real.sqrt_nonneg n) hc₀_gt1.le))
  · obtain ⟨y, ys, ha₂_cons⟩ := List.exists_cons_of_ne_nil ha₂_ne
    have hn₂_ge4 : 4 ≤ n₂ := by
      dsimp only [n₂]; rw [ha₂_cons]
      exact prod_ge_four_of_cons fun z hz ↦ ha₂_bounds z (ha₂_cons ▸ hz)
    have ha₂_le : (a₂.map fun s ↦ (Fintype.card (Nat.Partition s) : ℝ)).prod ≤
        Real.exp (c₀ * Real.sqrt n₂) :=
      (prod_card_partition_le_exp_sum_sqrt a₂).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sum_sqrt_le_sqrt_prod_of_four_le a₂ ha₂_bounds) hc₀_pos.le))
    refine (mul_le_mul_of_nonneg_left ha₂_le (Nat.cast_nonneg n₁)).trans ?_
    rw [← hn_eq, Nat.cast_mul]
    have hsqrt_n2 : (2 : ℝ) ≤ Real.sqrt n₂ :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 2 ^ 2 ≤ n₂))
    by_cases hn₁_lt4 : n₁ < 4
    · rcases (by omega : n₁ = 1 ∨ n₁ = 2 ∨ n₁ = 3) with h1 | h2 | h3
      · rw [h1]; dsimp only [c₀]; simp
      · rw [h2, Nat.cast_ofNat]
        have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have hdiff : (8 / 5 : ℝ) ≤
            Real.pi * Real.sqrt (2 / 3) * (Real.sqrt 2 - 1) * Real.sqrt n₂ := by
          have : (4 / 5 : ℝ) ≤ c₀ * (Real.sqrt 2 - 1) := by nlinarith
          dsimp only [c₀] at this; nlinarith
        exact small_mul_exp_le (k := 2) (by norm_num) (by push_cast; linarith)
      · rw [h3, Nat.cast_ofNat]
        have hsqrt3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        have hdiff : (12 / 5 : ℝ) ≤
            Real.pi * Real.sqrt (2 / 3) * (Real.sqrt 3 - 1) * Real.sqrt n₂ := by
          have : (6 / 5 : ℝ) ≤ c₀ * (Real.sqrt 3 - 1) := by nlinarith
          dsimp only [c₀] at this; nlinarith
        exact small_mul_exp_le (k := 3) (by norm_num) (by push_cast; linarith)
    · have hn₁_ge4 : (4 : ℝ) ≤ n₁ := by exact_mod_cast (by omega : 4 ≤ n₁)
      have hn₂_ge4_r : (4 : ℝ) ≤ n₂ := by exact_mod_cast hn₂_ge4
      have hn₁_le : (n₁ : ℝ) ≤ Real.exp (c₀ * Real.sqrt n₁) :=
        (real_le_exp_sqrt (Nat.cast_nonneg n₁)).trans
          (Real.exp_le_exp.mpr (le_mul_of_one_le_left (Real.sqrt_nonneg n₁) hc₀_gt1.le))
      calc (n₁ : ℝ) * Real.exp (c₀ * Real.sqrt n₂)
          ≤ Real.exp (c₀ * Real.sqrt n₁) * Real.exp (c₀ * Real.sqrt n₂) :=
        mul_le_mul_of_nonneg_right hn₁_le (Real.exp_nonneg _)
        _ = Real.exp (c₀ * (Real.sqrt n₁ + Real.sqrt n₂)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (c₀ * Real.sqrt ((n₁ : ℝ) * n₂)) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (real_sqrt_add_sqrt_le_sqrt_mul hn₁_ge4 hn₂_ge4_r) hc₀_pos.le)

/-- Product-sequence upper bound (Appendix C):
$p^\times(n) \le n \exp(c_0 \sqrt{n})$ for all $n \ge 2$, where $c_0 = \pi \sqrt{2/3}$. -/
theorem prodCycleSeqCount_le {n : ℕ} (hn : 2 ≤ n) :
    (prodCycleSeqCount n : ℝ) ≤
      (n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) := by
  have hcard : prodCycleSeqCount n ≤
      ∑ a ∈ mulPartitions n, (a.map fun s ↦ Fintype.card (Nat.Partition s)).prod := by
    rw [prodCycleSeqCount_def]
    refine Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← cycleSeqsOfProfile_eq_foldr, card_cycleSeqsOfProfile]
  have hreal : (prodCycleSeqCount n : ℝ) ≤
      ∑ a ∈ mulPartitions n, ((a.map fun s ↦ Fintype.card (Nat.Partition s)).prod : ℝ) := by
    exact_mod_cast hcard
  refine hreal.trans ?_
  calc ∑ a ∈ mulPartitions n, ((a.map fun s ↦ Fintype.card (Nat.Partition s)).prod : ℝ)
      ≤ ∑ _a ∈ mulPartitions n, Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        exact fiber_prod_le_exp ((mem_mulPartitions_iff hn).mp ha).1
          ((mem_mulPartitions_iff hn).mp ha).2.2
    _ = (mulPartitionCount n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) := by
      rw [Finset.sum_const, nsmul_eq_mul, mulPartitionCount_def]
    _ ≤ (n : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mulPartitionCount_le hn) (Real.exp_nonneg _)

private instance instIsTransSizeLexLe : IsTrans CycleSum sizeLexLe := ⟨fun _ _ _ ↦ sizeLexLe_trans⟩
private instance instAntisymmSizeLexLe : Std.Antisymm sizeLexLe := ⟨fun _ _ ↦ sizeLexLe_antisymm⟩
private instance instTotalSizeLexLe : Std.Total sizeLexLe := ⟨sizeLexLe_total⟩

/-- Every irreducible factorization of `X` (`|X| ≥ 2`) maps injectively into
`prodCycleSequences X.size`, giving `#fact(X) ≤ p^×(|X|)`. -/
theorem factCount_le_prodCycleSeqCount {X : CycleSum} (hX : 2 ≤ X.size) :
    factCount X ≤ prodCycleSeqCount X.size := by
  have hX0 : X ≠ 0 := by intro h; rw [h, size.map_zero] at hX; omega
  change (irreducibleFactorizations X).card ≤ (prodCycleSequences X.size).card
  refine Finset.card_le_card_of_injOn (fun M : Multiset CycleSum ↦ M.sort sizeLexLe) ?_ ?_
  · intro M hM
    obtain ⟨hMirr, hMprod⟩ := (mem_irreducibleFactorizations hX0).mp hM
    refine (mem_prodCycleSequences_iff hX).mpr ⟨fun A hA ↦ ?_,
      (Multiset.pairwise_sort M sizeLexLe).isChain.imp fun _ _ h ↦ size_le_of_sizeLexLe h, ?_⟩
    · have hAirr := hMirr A ((Multiset.mem_sort sizeLexLe).mp hA)
      have hA0 : A.size ≠ 0 := mt size_eq_zero_iff.mp hAirr.ne_zero
      have hA1 : A.size ≠ 1 := mt size_eq_one_iff.mp (fun h1 ↦ hAirr.not_isUnit (isUnit_iff.mpr h1))
      omega
    · rw [← Multiset.prod_coe, Multiset.sort_eq, hMprod]
  · intro M₁ _ M₂ _ hEq
    dsimp only at hEq
    rw [← Multiset.sort_eq M₁ sizeLexLe, ← Multiset.sort_eq M₂ sizeLexLe, hEq]

/-- Sub-exponential upper bound on irreducible factorizations:
`#fact(X) ≤ |X| * exp(c_0 * √|X|)` whenever `|X| ≥ 2`, where `c_0 = π * √(2 / 3)`. -/
theorem factCount_le_mul_exp {X : CycleSum} (hX : 2 ≤ X.size) :
    (factCount X : ℝ) ≤
      (X.size : ℝ) * Real.exp (Real.pi * Real.sqrt (2 / 3) * Real.sqrt X.size) :=
  (Nat.cast_le.mpr (factCount_le_prodCycleSeqCount hX)).trans (prodCycleSeqCount_le hX)

end CycleSum

end Papers.arxiv_2504_11943

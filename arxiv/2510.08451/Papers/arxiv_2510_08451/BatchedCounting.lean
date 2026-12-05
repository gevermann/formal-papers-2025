module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_08451.SurvivalProbability

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Batched Counting Argument (Lemma 3.4)

This file formalizes Section 3.3 of Nelson–Rajakumar–Gullans, *Non-Clifford Gates are Required for
Long-Term Memory* (`arXiv:2510.08451`).

## Main definitions

* `Papers.arxiv_2510_08451.batchWeight`: geometric weight schedule $w_0 = n$,
  $w_{j+1} = \lceil w_j / 4 \rceil$.
* `Papers.arxiv_2510_08451.batchImageF` and `batchImageG`: single-batch true and
  low-average-weight surviving Pauli sets.
* `Papers.arxiv_2510_08451.runBatchesF` and `runBatchesG`: iterated multi-batch sequences
  $(F_j)$ and $(G_j)$ across $k$ batches of $d'$ layers.

## Main results

* `Papers.arxiv_2510_08451.card_batchImageG_le`: deterministic double-counting bound
  $|G_j| \le (9 n^2)^{w_j}$ (eliminating any $\log(1/\gamma)$ dependence uniformly in
  $\gamma \in (0, 1]$).
* `Papers.arxiv_2510_08451.batched_counting_bound_explicit` and `batched_counting_bound`:
  **Lemma 3.4** (`lemma:counting`, `main.tex:444-484`) for all $n \ge 2$, $\gamma \in (0, 1]$,
  and $\epsilon > 0$.
* `Papers.arxiv_2510_08451.batched_counting_bound_one_qubit` and
  `batched_counting_bound_zero_qubits`: companion bounds for $n = 1$ and $n = 0$.
-/

public section

namespace Papers.arxiv_2510_08451

open Finset Cslib.Probability.PMF

/-! ### Geometric weight schedule `batchWeight` -/

/-- Geometric weight threshold sequence $w_0 = n$, $w_{j+1} = \lceil w_j / 4 \rceil$
(`main.tex:453`). -/
def batchWeight (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => (batchWeight n j + 3) / 4

/-- `batchWeight n j ≥ 1` whenever `n ≥ 1`. -/
theorem batchWeight_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ batchWeight n j := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    simp only [batchWeight]
    omega

/-- `batchWeight n j ≤ 4 * batchWeight n (j + 1)` for all `n` and `j`. -/
theorem batchWeight_le_four_mul (n j : ℕ) : batchWeight n j ≤ 4 * batchWeight n (j + 1) := by
  simp only [batchWeight]
  omega

/-- Closed form `batchWeight n j - 1 = (n - 1) / 4 ^ j` for `1 ≤ n`. -/
theorem batchWeight_sub_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    batchWeight n j - 1 = (n - 1) / 4 ^ j := by
  induction j with
  | zero => simp [batchWeight]
  | succ j ih =>
    have hpos : 1 ≤ batchWeight n j := batchWeight_pos hn j
    have hstep : (batchWeight n j + 3) / 4 - 1 = (batchWeight n j - 1) / 4 := by omega
    rw [batchWeight, hstep, ih, Nat.div_div_eq_div_mul, pow_succ]

/-- Once `n ≤ 4 ^ K` (with `1 ≤ n`), `batchWeight n K = 1`. -/
theorem batchWeight_eq_one_of_le_four_pow {n K : ℕ} (hn : 1 ≤ n) (hK : n ≤ 4 ^ K) :
    batchWeight n K = 1 := by
  have hpos := batchWeight_pos hn K
  have hsub := batchWeight_sub_one hn K
  have hdiv : (n - 1) / 4 ^ K = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-! ### Helper lemmas for PMFs and Pauli weights -/

private theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := toOuterMeasure_apply_toReal p Set.univ
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simpa [Set.indicator_univ] using p.tsum_coe
  simpa [huniv] using h.symm

private theorem pmf_toOuterMeasure_toReal_le_one {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p s)).trans (by simp)

private theorem toOuterMeasure_ofPred_toReal {α : Type*} [Fintype α] (p : PMF α)
    (P : α → Prop) [DecidablePred P] :
    (p.toOuterMeasure { a | P a }).toReal = ∑ a : α, if P a then (p a).toReal else 0 := by
  rw [toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show a ∈ { a | P a } from h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : a ∉ { a | P a } := h
    rw [ite_eq_right (fun hc ↦ absurd hc h'), ite_eq_right (fun hc ↦ absurd hc h)]

private theorem eq_one_of_weight_eq_zero {n : ℕ} {p : PhaselessPauli n} (hp : p.weight = 0) :
    p = 1 := by
  have hsupp : p.support = ∅ := by
    rw [PhaselessPauli.weight_eq_card_support, Finset.card_eq_zero] at hp
    exact hp
  ext q
  · have hq : q ∉ p.support := by rw [hsupp]; exact Finset.notMem_empty q
    rw [PhaselessPauli.mem_support_iff, not_or] at hq
    exact Bool.eq_false_iff.mpr hq.1
  · have hq : q ∉ p.support := by rw [hsupp]; exact Finset.notMem_empty q
    rw [PhaselessPauli.mem_support_iff, not_or] at hq
    exact Bool.eq_false_iff.mpr hq.2

/-! ### Single-batch Pauli images `F` and `G` -/

/-- Exact set of surviving phaseless Paulis after one sampled batch `B.sampledPauliAdjoint b`
starting from `F`. -/
noncomputable def batchImageF {n d' : ℕ} (B : NoisyCliffordResetCircuit n d')
    (b : Fin d' → Fin n → Bool) (F : Finset (PhaselessPauli n)) :
    Finset (PhaselessPauli n) :=
  F.biUnion fun s ↦ (B.sampledPauliAdjoint b s).toFinset

/-- Filtered set of surviving phaseless Paulis after one sampled batch `B.sampledPauliAdjoint b`
from inputs `s ∈ G` whose total noiseless adjoint weight is strictly below `w * d'`. -/
noncomputable def batchImageG {n d' : ℕ} (B : NoisyCliffordResetCircuit n d')
    (b : Fin d' → Fin n → Bool) (w : ℕ) (G : Finset (PhaselessPauli n)) :
    Finset (PhaselessPauli n) :=
  (G.filter fun s ↦ B.totalAdjointWeight s < w * d').biUnion
    fun s ↦ (B.sampledPauliAdjoint b s).toFinset

/-- Deterministic cardinality bound for `batchImageG`: for every error configuration `b`,
`|(batchImageG B b w G)| ≤ (9 * n ^ 2) ^ w` whenever `1 ≤ n` and `1 ≤ d'`.

Using total (average) weight `< w * d'` and double-counting over intermediate steps where the
Pauli weight is `< 2 * w` avoids any factor of `d'` in the bound. -/
theorem card_batchImageG_le {n d' w : ℕ} (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (B : NoisyCliffordResetCircuit n d') (b : Fin d' → Fin n → Bool)
    (G : Finset (PhaselessPauli n)) :
    (batchImageG B b w G).card ≤ (9 * n ^ 2) ^ w := by
  classical
  let H := batchImageG B b w G
  have hpre_ex : ∀ y : H, ∃ s : PhaselessPauli n,
      B.totalAdjointWeight s < w * d' ∧ B.sampledPauliAdjoint b s = some y.1 := by
    intro y
    have hy : y.1 ∈ batchImageG B b w G := y.2
    simp only [batchImageG, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset] at hy
    rcases hy with ⟨s, ⟨_, hwt⟩, hs⟩
    exact ⟨s, hwt, hs⟩
  let pre : H → PhaselessPauli n := fun y ↦ (hpre_ex y).choose
  have hpre_wt : ∀ y : H, B.totalAdjointWeight (pre y) < w * d' :=
    fun y ↦ (hpre_ex y).choose_spec.1
  have hpre_img : ∀ y : H, B.sampledPauliAdjoint b (pre y) = some y.1 :=
    fun y ↦ (hpre_ex y).choose_spec.2
  have hpre_fin : ∀ y : H, B.noiselessAdjointFinal (pre y) = some y.1 := by
    intro y
    have h := hpre_img y
    rw [B.sampledPauliAdjoint_eq_ite b (pre y)] at h
    split_ifs at h
    exact h
  have hst_ex : ∀ (y : H) (i : Fin d'),
      ∃ p : PhaselessPauli n, B.noiselessAdjointState i (pre y) = some p :=
    fun y i ↦ B.exists_noiselessAdjointState_of_final_eq_some (hpre_fin y) i
  let state : H → Fin d' → PhaselessPauli n := fun y i ↦ (hst_ex y i).choose
  have hstate : ∀ (y : H) (i : Fin d'),
      B.noiselessAdjointState i (pre y) = some (state y i) :=
    fun y i ↦ (hst_ex y i).choose_spec
  have hstate_inj : ∀ i : Fin d', Function.Injective (fun y : H ↦ state y i) := by
    intro i y₁ y₂ heq
    dsimp only at heq
    have h1 := B.noiselessAdjointSuffix_of_state i (hstate y₁ i)
    have h2 := B.noiselessAdjointSuffix_of_state i (hstate y₂ i)
    rw [hpre_fin y₁] at h1
    rw [hpre_fin y₂] at h2
    rw [heq] at h1
    have hval : y₁.1 = y₂.1 := Option.some.inj (h1.symm.trans h2)
    exact Subtype.ext hval
  let good : H → Finset (Fin d') := fun y ↦
    Finset.univ.filter fun i : Fin d' ↦ (state y i).weight < 2 * w
  have hgood : ∀ y : H, d' ≤ 2 * (good y).card := by
    intro y
    let bad : Finset (Fin d') :=
      Finset.univ.filter fun i : Fin d' ↦ ¬ ((state y i).weight < 2 * w)
    have hcard_add : (good y).card + bad.card = d' := by
      simp only [good, bad, Finset.card_filter, ← Finset.sum_add_distrib]
      trans (∑ _i : Fin d', 1)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> omega
      · simp
    have hbad_sum : bad.card * (2 * w) ≤ B.totalAdjointWeight (pre y) := by
      calc bad.card * (2 * w)
          = ∑ _i ∈ bad, 2 * w := by simp
        _ ≤ ∑ i ∈ bad, B.adjointStepWeight i (pre y) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hge : 2 * w ≤ (state y i).weight := by
              have hnot := (Finset.mem_filter.mp hi).2
              omega
            rwa [B.adjointStepWeight_of_some i (hstate y i)]
        _ ≤ ∑ i : Fin d', B.adjointStepWeight i (pre y) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ = B.totalAdjointWeight (pre y) := (B.totalAdjointWeight_eq_sum (pre y)).symm
    have hbad_lt : (2 * bad.card) * w < d' * w := by
      have h1 : bad.card * (2 * w) < w * d' := lt_of_le_of_lt hbad_sum (hpre_wt y)
      linarith
    have h2bad : 2 * bad.card < d' := Nat.lt_of_mul_lt_mul_right hbad_lt
    omega
  have hdouble : d' * H.card ≤ 2 * ∑ y : H, (good y).card := by
    calc d' * H.card
        = ∑ _y : H, d' := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      _ ≤ ∑ y : H, 2 * (good y).card := Finset.sum_le_sum fun y _ ↦ hgood y
      _ = 2 * ∑ y : H, (good y).card := (Finset.mul_sum _ _ _).symm
  have hswap : (∑ y : H, (good y).card) =
      ∑ i : Fin d', (Finset.univ.filter fun y : H ↦ (state y i).weight < 2 * w).card := by
    simp_rw [good, Finset.card_filter]
    exact Finset.sum_comm
  have hstep_le : ∀ i : Fin d',
      (Finset.univ.filter fun y : H ↦ (state y i).weight < 2 * w).card ≤
        (Finset.univ.filter fun p : PhaselessPauli n ↦ p.weight < 2 * w).card := by
    intro i
    refine Finset.card_le_card_of_injOn (fun y : H ↦ state y i) ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ heq
      exact hstate_inj i heq
  have htot : d' * H.card ≤ d' * (9 * n ^ 2) ^ w := by
    calc d' * H.card
        ≤ 2 * ∑ y : H, (good y).card := hdouble
      _ = 2 * ∑ i : Fin d',
            (Finset.univ.filter fun y : H ↦ (state y i).weight < 2 * w).card := by rw [hswap]
      _ ≤ 2 * ∑ _i : Fin d',
            (Finset.univ.filter fun p : PhaselessPauli n ↦ p.weight < 2 * w).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ ↦ hstep_le i)
      _ = d' * (2 * (Finset.univ.filter fun p : PhaselessPauli n ↦ p.weight < 2 * w).card) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ d' * (9 * n ^ 2) ^ w :=
            Nat.mul_le_mul_left d' (two_mul_card_filter_weight_lt_two_mul_le hn)
  exact Nat.le_of_mul_le_mul_left htot (Nat.lt_of_lt_of_le Nat.zero_lt_one hd')

/-- When the weight threshold reaches `w = 1`, every element of `batchImageG B b 1 G` must be the
identity Pauli `1`. -/
theorem batchImageG_one_subset {n d' : ℕ} (B : NoisyCliffordResetCircuit n d')
    (b : Fin d' → Fin n → Bool) (G : Finset (PhaselessPauli n)) :
    batchImageG B b 1 G ⊆ {1} := by
  intro y hy
  simp only [batchImageG, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset,
    one_mul] at hy
  rcases hy with ⟨s, ⟨_, hwt⟩, hs⟩
  have hfin : B.noiselessAdjointFinal s = some y := by
    rw [B.sampledPauliAdjoint_eq_ite b s] at hs
    split_ifs at hs
    · exact hs
    · simp at hs
  have hex0 : ∃ i : Fin d', B.adjointStepWeight i s = 0 := by
    by_contra hall
    push Not at hall
    have hge : d' ≤ B.totalAdjointWeight s := by
      calc d' = ∑ _i : Fin d', 1 := by simp
        _ ≤ ∑ i : Fin d', B.adjointStepWeight i s :=
            Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hall i)
        _ = B.totalAdjointWeight s := (B.totalAdjointWeight_eq_sum s).symm
    omega
  rcases hex0 with ⟨i₀, hi₀⟩
  obtain ⟨p, hp⟩ := B.exists_noiselessAdjointState_of_final_eq_some hfin i₀
  have hp0 : p.weight = 0 := by
    rw [← B.adjointStepWeight_of_some i₀ hp]
    exact hi₀
  have hp1 : p = 1 := eq_one_of_weight_eq_zero hp0
  rw [hp1] at hp
  have hfin1 := B.noiselessAdjointFinal_eq_one_of_state_eq_one i₀ hp
  have hy1 : y = 1 := Option.some.inj (hfin.symm.trans hfin1)
  simp [hy1]

/-- Single-batch union bound: for any fixed input set `G`,
$\Pr_b(F_{\mathrm{batch}}(G) \neq G_{\mathrm{batch}}(G)) \le |G| (1 - \gamma)^{w d'}$. -/
theorem prob_batchImageF_ne_batchImageG_le {n d' w : ℕ}
    (B : NoisyCliffordResetCircuit n d') (γ : Set.Icc (0 : ℝ) 1)
    (G : Finset (PhaselessPauli n)) :
    ((circuitNoisePMF n d' γ).toOuterMeasure
      { b | batchImageF B b G ≠ batchImageG B b w G }).toReal ≤
      (G.card : ℝ) * (1 - (γ : ℝ)) ^ (w * d') := by
  classical
  let Ghigh := G.filter fun s ↦ w * d' ≤ B.totalAdjointWeight s
  have hcover : ∀ b : Fin d' → Fin n → Bool,
      batchImageF B b G ≠ batchImageG B b w G →
        ∃ s ∈ Ghigh, B.sampledPauliAdjoint b s ≠ none := by
    intro b hne
    by_contra hall
    push Not at hall
    apply hne
    ext y
    simp only [batchImageF, batchImageG, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset]
    constructor
    · rintro ⟨s, hsG, hsy⟩
      refine ⟨s, ⟨hsG, ?_⟩, hsy⟩
      by_contra hlt
      have hge : w * d' ≤ B.totalAdjointWeight s := Nat.le_of_not_lt hlt
      have hnone := hall s (Finset.mem_filter.mpr ⟨hsG, hge⟩)
      rw [hnone] at hsy
      simp at hsy
    · rintro ⟨s, ⟨hsG, _⟩, hsy⟩
      exact ⟨s, hsG, hsy⟩
  rw [toOuterMeasure_ofPred_toReal]
  have hsum_le :
      (∑ b : Fin d' → Fin n → Bool,
        if batchImageF B b G ≠ batchImageG B b w G then
          (circuitNoisePMF n d' γ b).toReal
        else 0) ≤
      ∑ b : Fin d' → Fin n → Bool,
        ∑ s ∈ Ghigh,
          if B.sampledPauliAdjoint b s ≠ none then (circuitNoisePMF n d' γ b).toReal else 0 := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hne : batchImageF B b G ≠ batchImageG B b w G
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
      rcases hcover b hne with ⟨s₀, hs₀, hsurv⟩
      have hsingle := Finset.single_le_sum (f := fun s ↦
        if B.sampledPauliAdjoint b s ≠ none then (circuitNoisePMF n d' γ b).toReal else 0)
        (fun s _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hs₀
      simpa [hsurv] using hsingle
    · rw [ite_eq_right (fun hc ↦ absurd hc hne)]
      exact Finset.sum_nonneg fun s _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc (∑ b : Fin d' → Fin n → Bool,
          if batchImageF B b G ≠ batchImageG B b w G then
            (circuitNoisePMF n d' γ b).toReal
          else 0)
      ≤ ∑ b : Fin d' → Fin n → Bool, ∑ s ∈ Ghigh,
          if B.sampledPauliAdjoint b s ≠ none then (circuitNoisePMF n d' γ b).toReal else 0 :=
        hsum_le
    _ = ∑ s ∈ Ghigh, ∑ b : Fin d' → Fin n → Bool,
          if B.sampledPauliAdjoint b s ≠ none then (circuitNoisePMF n d' γ b).toReal else 0 :=
        Finset.sum_comm
    _ ≤ ∑ s ∈ Ghigh, (1 - (γ : ℝ)) ^ (w * d') := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hprob := prob_sampledPauliAdjoint_ne_none_le B γ s
        rw [toOuterMeasure_ofPred_toReal] at hprob
        have hge : w * d' ≤ B.totalAdjointWeight s := (Finset.mem_filter.mp hs).2
        have hpow : (1 - (γ : ℝ)) ^ B.totalAdjointWeight s ≤ (1 - (γ : ℝ)) ^ (w * d') :=
          pow_le_pow_of_le_one (sub_nonneg.mpr γ.2.2) (by linarith [γ.2.1]) hge
        exact hprob.trans hpow
    _ = (Ghigh.card : ℝ) * (1 - (γ : ℝ)) ^ (w * d') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G.card : ℝ) * (1 - (γ : ℝ)) ^ (w * d') := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr γ.2.2) _)
        exact_mod_cast Finset.card_filter_le G _

/-! ### Multi-batch iteration and inductive failure bound -/

/-- Exact surviving Pauli set after running `k` adjoint batches of depth `d'` starting from `F`. -/
noncomputable def runBatchesF {n d' : ℕ} :
    ∀ {k : ℕ}, NoisyCliffordResetCircuit n (d' * k) →
      (Fin (d' * k) → Fin n → Bool) → Finset (PhaselessPauli n) → Finset (PhaselessPauli n)
  | 0, _, _, F => F
  | k + 1, C, b, F =>
      let b₁ : Fin (d' * k) → Fin n → Bool := fun i ↦ b (Fin.castAdd d' i)
      let b₂ : Fin d' → Fin n → Bool := fun i ↦ b (Fin.natAdd (d' * k) i)
      runBatchesF C.takePrefix b₁ (batchImageF C.dropPrefix b₂ F)

/-- Low-average-weight tracked Pauli set after running `k` adjoint batches of depth `d'` starting
at schedule step `j` and set `G`. -/
noncomputable def runBatchesG {n d' : ℕ} :
    ∀ {k : ℕ}, NoisyCliffordResetCircuit n (d' * k) →
      (Fin (d' * k) → Fin n → Bool) → ℕ → Finset (PhaselessPauli n) → Finset (PhaselessPauli n)
  | 0, _, _, _, G => G
  | k + 1, C, b, j, G =>
      let b₁ : Fin (d' * k) → Fin n → Bool := fun i ↦ b (Fin.castAdd d' i)
      let b₂ : Fin d' → Fin n → Bool := fun i ↦ b (Fin.natAdd (d' * k) i)
      runBatchesG C.takePrefix b₁ (j + 1)
        (batchImageG C.dropPrefix b₂ (batchWeight n (j + 1)) G)

/-- `runBatchesF C b F` equals the exact image of `F` under `C.sampledPauliAdjoint b`. -/
theorem runBatchesF_eq_biUnion {n d' : ℕ} :
    ∀ {k : ℕ} (C : NoisyCliffordResetCircuit n (d' * k))
      (b : Fin (d' * k) → Fin n → Bool) (F : Finset (PhaselessPauli n)),
      runBatchesF C b F = F.biUnion fun s ↦ (C.sampledPauliAdjoint b s).toFinset
  | 0, C, b, F => by
    ext y
    simp [runBatchesF, NoisyCliffordResetCircuit.sampledPauliAdjoint_zero]
  | k + 1, C, b, F => by
    rw [runBatchesF]
    rw [runBatchesF_eq_biUnion C.takePrefix]
    ext y
    simp only [batchImageF, Finset.mem_biUnion, Option.mem_toFinset]
    have hadd : ∀ s : PhaselessPauli n,
        C.sampledPauliAdjoint b s =
          (C.dropPrefix.sampledPauliAdjoint (fun j ↦ b (Fin.natAdd (d' * k) j)) s).bind
            (C.takePrefix.sampledPauliAdjoint (fun i ↦ b (Fin.castAdd d' i))) :=
      fun s ↦ C.sampledPauliAdjoint_add (d₁ := d' * k) (d₂ := d') b s
    constructor
    · rintro ⟨t, ⟨s, hsF, hst⟩, hty⟩
      refine ⟨s, hsF, ?_⟩
      rw [hadd s, hst, Option.bind_some]
      exact hty
    · rintro ⟨s, hsF, hsy⟩
      rw [hadd s] at hsy
      cases hd : C.dropPrefix.sampledPauliAdjoint (fun j ↦ b (Fin.natAdd (d' * k) j)) s with
      | none => simp [hd] at hsy
      | some t =>
        rw [hd, Option.bind_some] at hsy
        exact ⟨t, ⟨s, hsF, hd⟩, hsy⟩

/-- If `1 ≤ k` and `batchWeight n (j + k) = 1`, then `runBatchesG C b j G ⊆ {1}`. -/
theorem runBatchesG_subset_one {n d' : ℕ} :
    ∀ {k : ℕ} (C : NoisyCliffordResetCircuit n (d' * k))
      (b : Fin (d' * k) → Fin n → Bool) (j : ℕ) (G : Finset (PhaselessPauli n)),
      1 ≤ k → batchWeight n (j + k) = 1 → runBatchesG C b j G ⊆ {1}
  | 0, _, _, _, _, hk, _ => by omega
  | 1, C, b, j, G, _, hw => by
    rw [runBatchesG, runBatchesG, hw]
    exact batchImageG_one_subset C.dropPrefix _ G
  | k + 2, C, b, j, G, _, hw => by
    rw [runBatchesG]
    exact runBatchesG_subset_one C.takePrefix _ (j + 1) _ (by omega) (by rwa [Nat.add_right_comm])

/-- Multi-batch inductive failure bound: if `1 ≤ n`, `1 ≤ d'`, `4 * m ≤ d'`, `ε' ∈ [0, 1]`,
`(9 * n ^ 2) * (1 - γ) ^ m ≤ ε'`, and `|G| ≤ (9 * n ^ 2) ^ (batchWeight n j)`, then
$\Pr_b(\mathrm{runBatchesF}(C, b, G) \neq \mathrm{runBatchesG}(C, b, j, G)) \le k \epsilon'$. -/
theorem prob_runBatchesF_ne_runBatchesG_le {n d' m : ℕ} (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (hm : 4 * m ≤ d') (γ : Set.Icc (0 : ℝ) 1) {ε' : ℝ}
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hstep : (9 * (n : ℝ) ^ 2) * (1 - (γ : ℝ)) ^ m ≤ ε') :
    ∀ {k : ℕ} (j : ℕ) (C : NoisyCliffordResetCircuit n (d' * k))
      (G : Finset (PhaselessPauli n)),
      G.card ≤ (9 * n ^ 2) ^ (batchWeight n j) →
      ((circuitNoisePMF n (d' * k) γ).toOuterMeasure
        { b | runBatchesF C b G ≠ runBatchesG C b j G }).toReal ≤ (k : ℝ) * ε'
  | 0, j, C, G, _ => by
    simp [runBatchesF, runBatchesG]
  | k + 1, j, C, G, hGcard => by
    classical
    let F₁ : (Fin d' → Fin n → Bool) → Finset (PhaselessPauli n) :=
      fun b₂ ↦ batchImageF C.dropPrefix b₂ G
    let G₁ : (Fin d' → Fin n → Bool) → Finset (PhaselessPauli n) :=
      fun b₂ ↦ batchImageG C.dropPrefix b₂ (batchWeight n (j + 1)) G
    rw [toOuterMeasure_ofPred_toReal]
    have hsplit :
        (∑ b : Fin (d' * (k + 1)) → Fin n → Bool,
          if runBatchesF C b G ≠ runBatchesG C b j G then
            (circuitNoisePMF n (d' * (k + 1)) γ b).toReal
          else 0) =
        ∑ p : (Fin (d' * k) → Fin n → Bool) × (Fin d' → Fin n → Bool),
          if runBatchesF C.takePrefix p.1 (F₁ p.2) ≠
              runBatchesG C.takePrefix p.1 (j + 1) (G₁ p.2) then
            (circuitNoisePMF n (d' * k) γ p.1).toReal * (circuitNoisePMF n d' γ p.2).toReal
          else 0 := by
      refine Fintype.sum_equiv (finAddEquiv (d' * k) d') _ _ fun b ↦ ?_
      have hprob : (circuitNoisePMF n (d' * (k + 1)) γ b).toReal =
          (circuitNoisePMF n (d' * k) γ (fun i ↦ b (Fin.castAdd d' i))).toReal *
            (circuitNoisePMF n d' γ (fun j ↦ b (Fin.natAdd (d' * k) j))).toReal :=
        circuitNoisePMF_add_toReal (n := n) (d₁ := d' * k) (d₂ := d') γ b
      simp only [finAddEquiv_apply]
      rw [hprob]
      rfl
    rw [hsplit, Fintype.sum_prod_type_right]
    have hterm_le : ∀ b₂ : Fin d' → Fin n → Bool,
        (∑ b₁ : Fin (d' * k) → Fin n → Bool,
          if runBatchesF C.takePrefix b₁ (F₁ b₂) ≠
              runBatchesG C.takePrefix b₁ (j + 1) (G₁ b₂) then
            (circuitNoisePMF n (d' * k) γ b₁).toReal * (circuitNoisePMF n d' γ b₂).toReal
          else 0) ≤
        (if F₁ b₂ ≠ G₁ b₂ then (circuitNoisePMF n d' γ b₂).toReal else 0) +
          (circuitNoisePMF n d' γ b₂).toReal * ((k : ℝ) * ε') := by
      intro b₂
      by_cases hFG : F₁ b₂ ≠ G₁ b₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hFG)]
        have h1 : (∑ b₁ : Fin (d' * k) → Fin n → Bool,
            if runBatchesF C.takePrefix b₁ (F₁ b₂) ≠
                runBatchesG C.takePrefix b₁ (j + 1) (G₁ b₂) then
              (circuitNoisePMF n (d' * k) γ b₁).toReal * (circuitNoisePMF n d' γ b₂).toReal
            else 0) ≤ (circuitNoisePMF n d' γ b₂).toReal := by
          calc _ ≤ ∑ b₁ : Fin (d' * k) → Fin n → Bool,
                (circuitNoisePMF n (d' * k) γ b₁).toReal * (circuitNoisePMF n d' γ b₂).toReal := by
                refine Finset.sum_le_sum fun b₁ _ ↦ ?_
                split_ifs
                · exact le_rfl
                · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            _ = (∑ b₁ : Fin (d' * k) → Fin n → Bool,
                  (circuitNoisePMF n (d' * k) γ b₁).toReal) * (circuitNoisePMF n d' γ b₂).toReal :=
                (Finset.sum_mul _ _ _).symm
            _ = (circuitNoisePMF n d' γ b₂).toReal := by rw [sum_pmf_toReal, one_mul]
        have h2 : 0 ≤ (circuitNoisePMF n d' γ b₂).toReal * ((k : ℝ) * ε') :=
          mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg k) hε'0)
        linarith
      · push Not at hFG
        rw [ite_eq_right (fun hc ↦ absurd hFG hc), zero_add, hFG]
        have hG₁card : (G₁ b₂).card ≤ (9 * n ^ 2) ^ (batchWeight n (j + 1)) :=
          card_batchImageG_le hn hd' C.dropPrefix b₂ G
        have hih := prob_runBatchesF_ne_runBatchesG_le hn hd' hm γ hε'0 hε'1 hstep
          (j + 1) C.takePrefix (G₁ b₂) hG₁card
        rw [toOuterMeasure_ofPred_toReal] at hih
        have hfactor :
            (∑ b₁ : Fin (d' * k) → Fin n → Bool,
              if runBatchesF C.takePrefix b₁ (G₁ b₂) ≠
                  runBatchesG C.takePrefix b₁ (j + 1) (G₁ b₂) then
                (circuitNoisePMF n (d' * k) γ b₁).toReal * (circuitNoisePMF n d' γ b₂).toReal
              else 0) =
            (circuitNoisePMF n d' γ b₂).toReal *
              (∑ b₁ : Fin (d' * k) → Fin n → Bool,
                if runBatchesF C.takePrefix b₁ (G₁ b₂) ≠
                    runBatchesG C.takePrefix b₁ (j + 1) (G₁ b₂) then
                  (circuitNoisePMF n (d' * k) γ b₁).toReal
                else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          split_ifs <;> ring
        rw [hfactor]
        exact mul_le_mul_of_nonneg_left hih ENNReal.toReal_nonneg
    have hsum1 :
        (∑ b₂ : Fin d' → Fin n → Bool,
          if F₁ b₂ ≠ G₁ b₂ then (circuitNoisePMF n d' γ b₂).toReal else 0) ≤ ε' := by
      have hprob := prob_batchImageF_ne_batchImageG_le (w := batchWeight n (j + 1)) C.dropPrefix γ G
      rw [toOuterMeasure_ofPred_toReal] at hprob
      have hexp_le : batchWeight n j * m ≤ batchWeight n (j + 1) * d' := by
        calc batchWeight n j * m
            ≤ (4 * batchWeight n (j + 1)) * m :=
              Nat.mul_le_mul_right m (batchWeight_le_four_mul n j)
          _ = batchWeight n (j + 1) * (4 * m) := by ring
          _ ≤ batchWeight n (j + 1) * d' := Nat.mul_le_mul_left _ hm
      have hpow_le : (1 - (γ : ℝ)) ^ (batchWeight n (j + 1) * d') ≤
          ((1 - (γ : ℝ)) ^ m) ^ (batchWeight n j) := by
        rw [← pow_mul, mul_comm m]
        exact pow_le_pow_of_le_one (sub_nonneg.mpr γ.2.2) (by linarith [γ.2.1]) hexp_le
      have hcardR : (G.card : ℝ) ≤ (9 * (n : ℝ) ^ 2) ^ (batchWeight n j) := by
        exact_mod_cast hGcard
      have hprod_le : (G.card : ℝ) * (1 - (γ : ℝ)) ^ (batchWeight n (j + 1) * d') ≤
          ε' ^ (batchWeight n j) := by
        calc (G.card : ℝ) * (1 - (γ : ℝ)) ^ (batchWeight n (j + 1) * d')
            ≤ (9 * (n : ℝ) ^ 2) ^ (batchWeight n j) *
                ((1 - (γ : ℝ)) ^ m) ^ (batchWeight n j) :=
              mul_le_mul hcardR hpow_le (pow_nonneg (sub_nonneg.mpr γ.2.2) _) (by positivity)
          _ = ((9 * (n : ℝ) ^ 2) * (1 - (γ : ℝ)) ^ m) ^ (batchWeight n j) :=
              (mul_pow _ _ _).symm
          _ ≤ ε' ^ (batchWeight n j) :=
              pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr γ.2.2) _))
                hstep _
      have hε'_pow : ε' ^ (batchWeight n j) ≤ ε' := by
        have h1 := pow_le_pow_of_le_one hε'0 hε'1 (batchWeight_pos hn j)
        simpa using h1
      exact hprob.trans (hprod_le.trans hε'_pow)
    calc (∑ b₂ : Fin d' → Fin n → Bool,
            ∑ b₁ : Fin (d' * k) → Fin n → Bool,
              if runBatchesF C.takePrefix b₁ (F₁ b₂) ≠
                  runBatchesG C.takePrefix b₁ (j + 1) (G₁ b₂) then
                (circuitNoisePMF n (d' * k) γ b₁).toReal * (circuitNoisePMF n d' γ b₂).toReal
              else 0)
        ≤ ∑ b₂ : Fin d' → Fin n → Bool,
            ((if F₁ b₂ ≠ G₁ b₂ then (circuitNoisePMF n d' γ b₂).toReal else 0) +
              (circuitNoisePMF n d' γ b₂).toReal * ((k : ℝ) * ε')) :=
          Finset.sum_le_sum fun b₂ _ ↦ hterm_le b₂
      _ = (∑ b₂ : Fin d' → Fin n → Bool,
            if F₁ b₂ ≠ G₁ b₂ then (circuitNoisePMF n d' γ b₂).toReal else 0) +
          (∑ b₂ : Fin d' → Fin n → Bool, (circuitNoisePMF n d' γ b₂).toReal) * ((k : ℝ) * ε') := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ε' + 1 * ((k : ℝ) * ε') := by
          rw [sum_pmf_toReal]
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * ε' := by
          push_cast
          ring

/-! ### Extending from exact batch depth `d' * K` to arbitrary `d ≥ d' * K` -/

private theorem prob_survive_le_of_batches {n d' m K r : ℕ} (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (hm : 4 * m ≤ d') (hK1 : 1 ≤ K) (hKpow : n ≤ 4 ^ K)
    (C : NoisyCliffordResetCircuit n (r + d' * K)) (γ : Set.Icc (0 : ℝ) 1)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hstep : (9 * (n : ℝ) ^ 2) * (1 - (γ : ℝ)) ^ m ≤ ε') :
    ((circuitNoisePMF n (r + d' * K) γ).toOuterMeasure
      { b | ∃ s : PhaselessPauli n, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal ≤
      (K : ℝ) * ε' := by
  classical
  have huniv_card : (Finset.univ : Finset (PhaselessPauli n)).card ≤
      (9 * n ^ 2) ^ (batchWeight n 0) := by
    rw [Finset.card_univ, PhaselessPauli.card, batchWeight]
    exact Nat.pow_le_pow_left (by nlinarith) n
  have hbatch := prob_runBatchesF_ne_runBatchesG_le hn hd' hm γ hε'0 hε'1 hstep
    0 C.dropPrefix Finset.univ huniv_card
  have hsub : ∀ (b₁ : Fin r → Fin n → Bool) (b₂ : Fin (d' * K) → Fin n → Bool),
      (∃ s : PhaselessPauli n, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint (Fin.append b₁ b₂) s.toMatrix)) →
      runBatchesF C.dropPrefix b₂ Finset.univ ≠ runBatchesG C.dropPrefix b₂ 0 Finset.univ := by
    rintro b₁ b₂ ⟨s, _, hmul⟩ heq
    rw [C.isNonIdentityPauliMultiple_sampledAdjoint_iff] at hmul
    rcases hmul with ⟨s', hs'1, hsp⟩
    rw [C.sampledPauliAdjoint_add] at hsp
    have hb₁ : (fun i : Fin r ↦ Fin.append b₁ b₂ (Fin.castAdd (d' * K) i)) = b₁ := by
      funext i; simp [Fin.append_left]
    have hb₂ : (fun j : Fin (d' * K) ↦ Fin.append b₁ b₂ (Fin.natAdd r j)) = b₂ := by
      funext j; simp [Fin.append_right]
    rw [hb₁, hb₂] at hsp
    cases hdrop : C.dropPrefix.sampledPauliAdjoint b₂ s with
    | none => simp [hdrop] at hsp
    | some t =>
      rw [hdrop, Option.bind_some] at hsp
      have htF : t ∈ runBatchesF C.dropPrefix b₂ Finset.univ := by
        rw [runBatchesF_eq_biUnion]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Option.mem_toFinset.mpr hdrop⟩
      rw [heq] at htF
      have hwK : batchWeight n (0 + K) = 1 := by
        simpa using batchWeight_eq_one_of_le_four_pow hn hKpow
      have ht1 : t = 1 := Finset.mem_singleton.mp
        (runBatchesG_subset_one C.dropPrefix b₂ 0 Finset.univ hK1 hwK htF)
      rw [ht1, C.takePrefix.sampledPauliAdjoint_one b₁] at hsp
      exact hs'1 (Option.some.inj hsp).symm
  rw [toOuterMeasure_ofPred_toReal] at hbatch ⊢
  have hrewrite :
      (∑ b : Fin (r + d' * K) → Fin n → Bool,
        if ∃ s : PhaselessPauli n, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) then
          (circuitNoisePMF n (r + d' * K) γ b).toReal
        else 0) =
      ∑ p : (Fin r → Fin n → Bool) × (Fin (d' * K) → Fin n → Bool),
        if ∃ s : PhaselessPauli n, s ≠ 1 ∧
            IsNonIdentityPauliMultiple (C.sampledAdjoint (Fin.append p.1 p.2) s.toMatrix) then
          (circuitNoisePMF n r γ p.1).toReal * (circuitNoisePMF n (d' * K) γ p.2).toReal
        else 0 := by
    refine Fintype.sum_equiv (finAddEquiv r (d' * K)) _ _ fun b ↦ ?_
    have hinv : Fin.append (finAddEquiv r (d' * K) b).1 (finAddEquiv r (d' * K) b).2 = b := by
      rw [← finAddEquiv_symm_apply]
      exact (finAddEquiv r (d' * K)).symm_apply_apply b
    have hprob := circuitNoisePMF_add_toReal (n := n) (d₁ := r) (d₂ := d' * K) γ b
    rw [hinv, hprob]
    simp only [finAddEquiv_apply]
  rw [hrewrite, Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum fun b₂ _ ↦ ?_).trans hbatch
  by_cases hne : runBatchesF C.dropPrefix b₂ Finset.univ ≠
      runBatchesG C.dropPrefix b₂ 0 Finset.univ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
    calc _ ≤ ∑ b₁ : Fin r → Fin n → Bool,
          (circuitNoisePMF n r γ b₁).toReal * (circuitNoisePMF n (d' * K) γ b₂).toReal := by
          refine Finset.sum_le_sum fun b₁ _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      _ = (∑ b₁ : Fin r → Fin n → Bool, (circuitNoisePMF n r γ b₁).toReal) *
            (circuitNoisePMF n (d' * K) γ b₂).toReal := (Finset.sum_mul _ _ _).symm
      _ = (circuitNoisePMF n (d' * K) γ b₂).toReal := by rw [sum_pmf_toReal, one_mul]
  · rw [ite_eq_right (fun hc ↦ absurd hc hne)]
    have hzero : ∀ b₁ : Fin r → Fin n → Bool,
        ¬ ∃ s : PhaselessPauli n, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint (Fin.append b₁ b₂) s.toMatrix) :=
      fun b₁ hex ↦ hne (hsub b₁ b₂ hex)
    simp [hzero]

/-! ### Elementary logarithmic parameter estimates -/

private theorem one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private theorem nat_succ_le_four_pow (k : ℕ) : k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem clog_four_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.clog 4 n ∧ Nat.clog 4 n ≤ n ∧ n ≤ 4 ^ (Nat.clog 4 n) ∧
      ((Nat.clog 4 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : n ≤ 4 ^ (Nat.clog 4 n) := Nat.le_pow_clog (by norm_num) n
  have hge1 : 1 ≤ Nat.clog 4 n := by
    by_contra h0
    have hz : Nat.clog 4 n = 0 := by omega
    rw [hz, pow_zero] at hpow
    omega
  have hlt_pred : 4 ^ (Nat.clog 4 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (b := 4) (show 1 < n by omega)
  have hle_n : Nat.clog 4 n ≤ n := by
    have h1 := nat_succ_le_four_pow (Nat.clog 4 n - 1)
    omega
  have hlog : ((Nat.clog 4 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    by_cases h1 : Nat.clog 4 n = 1
    · rw [h1]
      have h2le : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have := one_lt_two_mul_log_two
      norm_num
      linarith
    · have hge2 : 2 ≤ Nat.clog 4 n := by omega
      have hltR : ((4 : ℝ) ^ (Nat.clog 4 n - 1)) < (n : ℝ) := by exact_mod_cast hlt_pred
      have hlog_lt : (((Nat.clog 4 n - 1 : ℕ) : ℝ)) * Real.log 4 < Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_lt_log (by positivity) hltR
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [one_lt_two_mul_log_two]
      have hpred_pos : (0 : ℝ) < ((Nat.clog 4 n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < Nat.clog 4 n - 1 by omega)
      have hpred_lt : ((Nat.clog 4 n - 1 : ℕ) : ℝ) < Real.log (n : ℝ) := by
        nlinarith
      have hK_le : Nat.clog 4 n ≤ 2 * (Nat.clog 4 n - 1) := by omega
      have hK_leR : ((Nat.clog 4 n : ℕ) : ℝ) ≤ 2 * ((Nat.clog 4 n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hK_le
      linarith
  exact ⟨hge1, hle_n, hpow, hlog⟩

/-! ### Main Theorem of Section 3.3: Lemma 3.4 -/

/-- **Lemma 3.4** (`lemma:counting`, `main.tex:444-484`), explicit constant form:
for any $n \ge 2$ qubits, depolarizing noise rate $\gamma \in (0, 1]$, tolerance $\epsilon > 0$,
and any $d$-layer noisy Clifford-reset circuit $C$ with
$d \ge 72\,\gamma^{-1} \log(n) \log(n / \epsilon)$,
$$\Pr_b\bigl(\exists s \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\} :
  \Phi_b^\dagger(s) \propto s' \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}\bigr)
  \le \epsilon.$$ -/
theorem batched_counting_bound_explicit {n d : ℕ} (hn : 2 ≤ n)
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1) (hγ : 0 < (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (hd : 72 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) ≤ (d : ℝ)) :
    ((circuitNoisePMF n d γ).toOuterMeasure
      { b | ∃ s : PhaselessPauli n, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal ≤ ε := by
  by_cases hε1 : 1 ≤ ε
  · exact (pmf_toOuterMeasure_toReal_le_one _ _).trans hε1
  push Not at hε1
  have hε1_le : ε ≤ 1 := le_of_lt hε1
  obtain ⟨hK1, hKle_n, hKpow, hKlog⟩ := clog_four_bounds hn
  set K := Nat.clog 4 n
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hγ1 : (γ : ℝ) ≤ 1 := γ.2.2
  have hγinv_ge1 : (1 : ℝ) ≤ (γ : ℝ)⁻¹ := one_le_inv₀ hγ |>.mpr hγ1
  set ε' := ε / (K : ℝ)
  have hε'0 : 0 ≤ ε' := div_nonneg (le_of_lt hε) (le_of_lt hKposR)
  have hε'1 : ε' ≤ 1 := by
    rw [div_le_one hKposR]
    have hKge1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  set arg := 9 * (n : ℝ) ^ 2 * (K : ℝ) / ε
  have harg_gt1 : 1 < arg := by
    have hKge1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hnum : (36 : ℝ) ≤ 9 * (n : ℝ) ^ 2 * (K : ℝ) := by nlinarith
    rw [one_lt_div hε]
    linarith
  have hlog_arg_pos : 0 < Real.log arg := Real.log_pos harg_gt1
  set m := Nat.ceil ((γ : ℝ)⁻¹ * Real.log arg)
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos (inv_pos.mpr hγ) hlog_arg_pos)
  set d' := 4 * m
  have hd'_pos : 1 ≤ d' := by omega
  have harg_le : arg ≤ ((n : ℝ) / ε) ^ 7 := by
    have hK_leR : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKle_n
    have h9le : (9 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnR 4
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1_le
    have hinv_pow : ε⁻¹ ≤ ε⁻¹ ^ 7 := by
      simpa using pow_le_pow_right₀ hinv_ge1 (show 1 ≤ 7 by norm_num)
    calc arg = (9 * (n : ℝ) ^ 2 * (K : ℝ)) * ε⁻¹ := by simp only [arg, div_eq_mul_inv]
      _ ≤ ((n : ℝ) ^ 4 * (n : ℝ) ^ 2 * (n : ℝ)) * ε⁻¹ ^ 7 := by
          refine mul_le_mul ?_ hinv_pow (inv_nonneg.mpr (le_of_lt hε)) (by positivity)
          have h1 : 9 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul h1 hK_leR (le_of_lt hKposR) (by positivity)
      _ = ((n : ℝ) / ε) ^ 7 := by
          rw [div_eq_mul_inv, mul_pow]
          ring
  have hlog_arg_le : Real.log arg ≤ 7 * Real.log ((n : ℝ) / ε) := by
    have h := Real.log_le_log (by linarith) harg_le
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hne_ge2 : (2 : ℝ) ≤ (n : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hlog_ne_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ε) :=
    Real.log_le_log (by norm_num) hne_ge2
  have h1_lt : (1 : ℝ) < 2 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε) := by
    have h2l : (1 : ℝ) < 2 * Real.log ((n : ℝ) / ε) := by linarith [one_lt_two_mul_log_two]
    nlinarith
  have hm_lt : (m : ℝ) < 9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε) := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg (inv_nonneg.mpr (le_of_lt hγ))
      (le_of_lt hlog_arg_pos))
    have hmul : (γ : ℝ)⁻¹ * Real.log arg ≤ 7 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε) := by
      have h := mul_le_mul_of_nonneg_left hlog_arg_le (inv_nonneg.mpr (le_of_lt hγ))
      linarith
    linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_ne_pos : 0 < Real.log ((n : ℝ) / ε) := Real.log_pos (by linarith)
  have hd'_K_lt : ((d' * K : ℕ) : ℝ) < (d : ℝ) := by
    have h1 : ((d' * K : ℕ) : ℝ) = (K : ℝ) * (4 * (m : ℝ)) := by
      simp only [d', Nat.cast_mul, Nat.cast_ofNat]
      ring
    have h2 : (K : ℝ) * (4 * (m : ℝ)) <
        (2 * Real.log (n : ℝ)) * (4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε))) := by
      have h4m : 4 * (m : ℝ) < 4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε)) := by linarith
      have hmul1 : (K : ℝ) * (4 * (m : ℝ)) <
          (K : ℝ) * (4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε))) :=
        mul_lt_mul_of_pos_left h4m hKposR
      have hmul2 : (K : ℝ) * (4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε))) ≤
          (2 * Real.log (n : ℝ)) * (4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε))) :=
        mul_le_mul_of_nonneg_right hKlog (by positivity)
      exact lt_of_lt_of_le hmul1 hmul2
    have h3 : (2 * Real.log (n : ℝ)) * (4 * (9 * (γ : ℝ)⁻¹ * Real.log ((n : ℝ) / ε))) =
        72 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) := by ring
    linarith
  have hle_d : d' * K ≤ d := by
    have hlt : d' * K < d := by exact_mod_cast hd'_K_lt
    omega
  have hstep : (9 * (n : ℝ) ^ 2) * (1 - (γ : ℝ)) ^ m ≤ ε' := by
    have hexp1 : (1 - (γ : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * (γ : ℝ)) := by
      have h1 : 1 - (γ : ℝ) ≤ Real.exp (-(γ : ℝ)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(γ : ℝ))
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hγ1) h1 m
      rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at h2
    have hmγ : Real.log arg ≤ (m : ℝ) * (γ : ℝ) := by
      have hceil : (γ : ℝ)⁻¹ * Real.log arg ≤ (m : ℝ) := Nat.le_ceil _
      calc Real.log arg = (γ : ℝ)⁻¹ * Real.log arg * (γ : ℝ) := by
            field_simp [ne_of_gt hγ]
        _ ≤ (m : ℝ) * (γ : ℝ) := mul_le_mul_of_nonneg_right hceil (le_of_lt hγ)
    have hexp2 : Real.exp (-(m : ℝ) * (γ : ℝ)) ≤ arg⁻¹ := by
      rw [neg_mul, Real.exp_neg, ← Real.exp_log (by linarith : 0 < arg)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hmγ)
    calc (9 * (n : ℝ) ^ 2) * (1 - (γ : ℝ)) ^ m
        ≤ (9 * (n : ℝ) ^ 2) * arg⁻¹ :=
          mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
      _ = ε' := by
          simp only [arg, ε']
          field_simp [ne_of_gt hε, ne_of_gt hKposR, ne_of_gt hn_pos]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hle_d
  have hres := prob_survive_le_of_batches (hn := by omega) hd'_pos (le_refl d') hK1 hKpow
    C γ hε'0 hε'1 hstep
  have hKε' : (K : ℝ) * ε' = ε := mul_div_cancel₀ ε (ne_of_gt hKposR)
  rwa [hKε'] at hres

/-- **Lemma 3.4** (`lemma:counting`, `main.tex:444-449`), existential $O(\cdot)$ form:
there exists a universal constant $C > 0$ such that for all $n \ge 2$, $\gamma \in (0, 1]$,
$\epsilon > 0$, and every $d$-layer noisy Clifford-reset circuit with
$d > C \gamma^{-1} \log(n) \log(n / \epsilon)$, the non-identity Pauli survival probability is at
most $\epsilon$. -/
theorem batched_counting_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n d : ℕ}, 2 ≤ n →
        ∀ (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1), 0 < (γ : ℝ) →
        ∀ {ε : ℝ}, 0 < ε →
        c * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) < (d : ℝ) →
        ((circuitNoisePMF n d γ).toOuterMeasure
          { b | ∃ s : PhaselessPauli n, s ≠ 1 ∧
            IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal ≤ ε :=
  ⟨72, by norm_num, fun hn C γ hγ _ hε hd ↦
    batched_counting_bound_explicit hn C γ hγ hε (le_of_lt hd)⟩

/-! ### Edge cases `n = 1` and `n = 0` -/

/-- Companion survival probability bound for `n = 1` qubit (where `Real.log 1 = 0`):
$\Pr_b(\exists s \neq \mathbb{I} : \Phi_b^\dagger(s) \propto s' \neq \mathbb{I}) \le
3 (1 - \gamma)^d \le \epsilon$ whenever $d \ge \gamma^{-1} \log(3 / \epsilon)$. -/
theorem batched_counting_bound_one_qubit {d : ℕ}
    (C : NoisyCliffordResetCircuit 1 d) (γ : Set.Icc (0 : ℝ) 1) (hγ : 0 < (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hd : (γ : ℝ)⁻¹ * Real.log (3 / ε) ≤ (d : ℝ)) :
    ((circuitNoisePMF 1 d γ).toOuterMeasure
      { b | ∃ s : PhaselessPauli 1, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal ≤ ε := by
  classical
  let nonId : Finset (PhaselessPauli 1) := Finset.univ.erase 1
  have hcard : nonId.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, PhaselessPauli.card]
    norm_num
  have hwt_ge : ∀ s : PhaselessPauli 1,
      (∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.noiselessAdjointFinal s = some s') →
      d ≤ C.totalAdjointWeight s := by
    rintro s ⟨s', hs'1, hfin⟩
    rw [C.totalAdjointWeight_eq_sum]
    calc d = ∑ _i : Fin d, 1 := by simp
      _ ≤ ∑ i : Fin d, C.adjointStepWeight i s := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨p, hp⟩ := C.exists_noiselessAdjointState_of_final_eq_some hfin i
          rw [C.adjointStepWeight_of_some i hp]
          have hp1 : p ≠ 1 := by
            rintro rfl
            have h1 := C.noiselessAdjointFinal_eq_one_of_state_eq_one i hp
            exact hs'1 (Option.some.inj (hfin.symm.trans h1))
          by_contra h0
          have hz : p.weight = 0 := by omega
          exact hp1 (eq_one_of_weight_eq_zero hz)
  rw [toOuterMeasure_ofPred_toReal]
  have hsum_le :
      (∑ b : Fin d → Fin 1 → Bool,
        if ∃ s : PhaselessPauli 1, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) then
          (circuitNoisePMF 1 d γ b).toReal
        else 0) ≤
      ∑ b : Fin d → Fin 1 → Bool,
        ∑ s ∈ nonId,
          if ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' then
            (circuitNoisePMF 1 d γ b).toReal
          else 0 := by
    refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hex : ∃ s : PhaselessPauli 1, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
      rcases hex with ⟨s, hs1, hmul⟩
      rw [C.isNonIdentityPauliMultiple_sampledAdjoint_iff] at hmul
      have hs_mem : s ∈ nonId := Finset.mem_erase.mpr ⟨hs1, Finset.mem_univ s⟩
      have hsingle := Finset.single_le_sum (f := fun s ↦
        if ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' then
          (circuitNoisePMF 1 d γ b).toReal
        else 0)
        (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hs_mem
      simpa [hmul] using hsingle
    · rw [ite_eq_right (fun hc ↦ absurd hc hex)]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have h3pow :
      (∑ b : Fin d → Fin 1 → Bool,
        if ∃ s : PhaselessPauli 1, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) then
          (circuitNoisePMF 1 d γ b).toReal
        else 0) ≤ 3 * (1 - (γ : ℝ)) ^ d := by
    refine hsum_le.trans ?_
    rw [Finset.sum_comm]
    calc (∑ s ∈ nonId, ∑ b : Fin d → Fin 1 → Bool,
            if ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' then
              (circuitNoisePMF 1 d γ b).toReal
            else 0)
        ≤ ∑ _s ∈ nonId, (1 - (γ : ℝ)) ^ d := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hfin : ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.noiselessAdjointFinal s = some s'
          · have hprob := prob_sampledPauliAdjoint_ne_none_le C γ s
            rw [toOuterMeasure_ofPred_toReal] at hprob
            have hle1 : (∑ b : Fin d → Fin 1 → Bool,
                if ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' then
                  (circuitNoisePMF 1 d γ b).toReal
                else 0) ≤
                ∑ b : Fin d → Fin 1 → Bool,
                  if C.sampledPauliAdjoint b s ≠ none then
                    (circuitNoisePMF 1 d γ b).toReal
                  else 0 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              by_cases h : ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s'
              · rcases h with ⟨s', hs'1, hsp⟩
                have hne : C.sampledPauliAdjoint b s ≠ none := by simp [hsp]
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨s', hs'1, hsp⟩),
                  ite_eq_left_of_eq_true _ _ (eq_true hne)]
              · rw [ite_eq_right (fun hc ↦ absurd hc h)]
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
            have hpow := pow_le_pow_of_le_one (sub_nonneg.mpr γ.2.2) (by linarith [γ.2.1])
              (hwt_ge s hfin)
            exact (hle1.trans hprob).trans hpow
          · have hzero : ∀ b : Fin d → Fin 1 → Bool,
                ¬ ∃ s' : PhaselessPauli 1, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' := by
              rintro b ⟨s', hs'1, hsp⟩
              rw [C.sampledPauliAdjoint_eq_ite b s] at hsp
              split_ifs at hsp
              exact hfin ⟨s', hs'1, hsp⟩
            simp only [hzero, ite_false, Finset.sum_const_zero]
            exact pow_nonneg (sub_nonneg.mpr γ.2.2) d
      _ = 3 * (1 - (γ : ℝ)) ^ d := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          norm_num
  have hexp : (1 - (γ : ℝ)) ^ d ≤ Real.exp (-(d : ℝ) * (γ : ℝ)) := by
    have h1 : 1 - (γ : ℝ) ≤ Real.exp (-(γ : ℝ)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(γ : ℝ))
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr γ.2.2) h1 d
    rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at h2
  have hdγ : Real.log (3 / ε) ≤ (d : ℝ) * (γ : ℝ) := by
    calc Real.log (3 / ε) = (γ : ℝ)⁻¹ * Real.log (3 / ε) * (γ : ℝ) := by
          field_simp [ne_of_gt hγ]
      _ ≤ (d : ℝ) * (γ : ℝ) := mul_le_mul_of_nonneg_right hd (le_of_lt hγ)
  have hexp2 : Real.exp (-(d : ℝ) * (γ : ℝ)) ≤ ε / 3 := by
    have h3ε : 0 < 3 / ε := by positivity
    rw [neg_mul, Real.exp_neg, ← inv_div 3 ε, ← Real.exp_log h3ε]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hdγ)
  calc _ ≤ 3 * (1 - (γ : ℝ)) ^ d := h3pow
    _ ≤ 3 * Real.exp (-(d : ℝ) * (γ : ℝ)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 3 * (ε / 3) := mul_le_mul_of_nonneg_left hexp2 (by norm_num)
    _ = ε := by ring

/-- Companion survival probability identity for `n = 0` qubits: no non-identity Pauli exists, so
the survival probability is `0`. -/
theorem batched_counting_bound_zero_qubits {d : ℕ}
    (C : NoisyCliffordResetCircuit 0 d) (γ : Set.Icc (0 : ℝ) 1) :
    ((circuitNoisePMF 0 d γ).toOuterMeasure
      { b | ∃ s : PhaselessPauli 0, s ≠ 1 ∧
        IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal = 0 := by
  have hempty : { b : Fin d → Fin 0 → Bool | ∃ s : PhaselessPauli 0, s ≠ 1 ∧
      IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) } = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs1, _⟩
    apply hs1
    ext q
    · exact q.elim0
    · exact q.elim0
  rw [hempty]
  simp

end Papers.arxiv_2510_08451

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.ThreePartitionReduction
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Optimization.Scheduling.StepEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Hardness of Total End-to-End Latency Minimization

Formalization of Theorem `\ref{thm:latencynp}` of Wang, Ye, and Zhou (`arXiv:2508.06133v5`):
minimizing total end-to-end latency (TEL) under heterogeneous prefill sizes $s_i \in [1, M]$,
decode lengths $o_i \in [1, M]$, and $s_i + o_i \le M$ is $\mathrm{NP}$-hard.

Complementing the paper's restricted 3-Partition reduction in `ThreePartitionReduction.lean`, this
module proves an unconditional `Computability.IsNPHard` theorem (`thm_latencynp`) for the TEL
decision problem `llmTelDecisionLanguage` under the canonical binary list encoding
`encodeLLMDecisionInstance`, via an explicit deterministic polynomial-time Karp reduction from
`Computability.posPartitionLanguage`.

## Main declarations

- `LLMDecisionInstance`, `LLMDecisionInstance.toInstance`, `llmTelDecisionLanguage`,
  `encodeLLMDecisionInstance`, `encodeLLMDecisionInstance_injective`: decision problem and
  injective binary encoding on genuine `Instance` objects.
- `posPartitionToLLM`, `posPartitionToLLM_mem_iff`, `computableInPolyTime_posPartitionToLLM`,
  `polyTimeManyOneReducible_posPartition_llmTel`, `thm_latencynp`,
  `llmTelDecisionLanguage_witness_separation`: polynomial-time Karp reduction from positive
  `Partition`, unconditional $\mathrm{NP}$-hardness, and nontrivial YES/NO witness separation.

## Source correspondence

- `model.tex` (`\label{thm:latencynp}`): `thm_latencynp`,
  `llmTelDecisionLanguage`.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Decision Language, Binary Encoding, and `posPartition` Reduction -/

/-- A decision instance of the offline LLM serving TEL minimization problem: a list of requests
`reqs`, KV-cache capacity `M`, and latency threshold `K`. -/
@[ext]
structure LLMDecisionInstance where
  /-- List of LLM inference requests $(s_i, o_i)$. -/
  reqs : List Request
  /-- KV-cache memory capacity $M$. -/
  M : ℕ
  /-- Target total end-to-end latency bound $K$. -/
  K : ℕ
  deriving DecidableEq, Repr

/-- Underlying `Instance` associated with an `LLMDecisionInstance`. -/
def LLMDecisionInstance.toInstance (D : LLMDecisionInstance) : Instance :=
  ⟨D.reqs.length, fun i ↦ D.reqs[i.1]'i.2, D.M⟩

/-- Definitional unfolding of `LLMDecisionInstance.toInstance`. -/
lemma LLMDecisionInstance.toInstance_def (D : LLMDecisionInstance) :
    D.toInstance = ⟨D.reqs.length, fun i ↦ D.reqs[i.1]'i.2, D.M⟩ := by
  rfl

/-- Decision language for minimizing total end-to-end latency: valid instances admitting a
feasible schedule with `sched.tel ≤ D.K`. -/
def llmTelDecisionLanguage : Set LLMDecisionInstance :=
  {D | D.toInstance.IsValid ∧ ∃ sched : Schedule D.toInstance, sched.IsFeasible ∧ sched.tel ≤ D.K}

/-- Definitional unfolding of `llmTelDecisionLanguage`. -/
lemma llmTelDecisionLanguage_def :
    llmTelDecisionLanguage =
      {D | D.toInstance.IsValid ∧
        ∃ sched : Schedule D.toInstance, sched.IsFeasible ∧ sched.tel ≤ D.K} := by
  rfl

/-- Membership characterization of `llmTelDecisionLanguage`. -/
@[grind =]
lemma mem_llmTelDecisionLanguage_iff (D : LLMDecisionInstance) :
    D ∈ llmTelDecisionLanguage ↔
      D.toInstance.IsValid ∧
        ∃ sched : Schedule D.toInstance, sched.IsFeasible ∧ sched.tel ≤ D.K := by
  rfl

/-- Canonical binary encoding of `LLMDecisionInstance` into `List Bool` via
`Computability.encodeBinaryNatList`. -/
def encodeLLMDecisionInstance (D : LLMDecisionInstance) : List Bool :=
  Computability.encodeBinaryNatList ([D.M, D.K] ++ D.reqs.flatMap fun r ↦ [r.s, r.o])

/-- Definitional unfolding of `encodeLLMDecisionInstance`. -/
lemma encodeLLMDecisionInstance_def (D : LLMDecisionInstance) :
    encodeLLMDecisionInstance D =
      Computability.encodeBinaryNatList ([D.M, D.K] ++ D.reqs.flatMap fun r ↦ [r.s, r.o]) := by
  rfl

/-- The binary encoding `encodeLLMDecisionInstance` is injective. -/
theorem encodeLLMDecisionInstance_injective : Function.Injective encodeLLMDecisionInstance := by
  intro D₁ D₂ h
  have hlist := Computability.encodeBinaryNatList_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
  obtain ⟨hM, hK, hreqs⟩ := hlist
  have hreq_eq : ∀ {l₁ l₂ : List Request},
      (l₁.flatMap fun r ↦ [r.s, r.o]) = (l₂.flatMap fun r ↦ [r.s, r.o]) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons r₁ t₁ ih =>
      intro l₂ hl
      cases l₂ with
      | nil => simp at hl
      | cons r₂ t₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨hs, ho, ht⟩ := hl
        rw [Request.ext hs ho, ih ht]
  exact LLMDecisionInstance.ext (hreq_eq hreqs) hM hK

/-- Polynomial-time Karp reduction from `Computability.posPartitionLanguage` to
`llmTelDecisionLanguage`. For a valid positive even-sum list `ds` of length `n` with sum `S`,
target `T = S / 2`, and base offset `B = S + 1`, emits `2 n` unit-decode requests `(B + d_i, 1)`
and `n` dummy requests `(B, 1)` with capacity `M = n * B + T + n` and latency bound `K = 3 * n`.
Otherwise emits the fixed valid NO-instance `⟨[⟨1, 1⟩], 2, 0⟩`. -/
def posPartitionToLLM (ds : List ℕ) : LLMDecisionInstance :=
  if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
    let n := ds.length
    let S := ds.sum
    let T := S / 2
    let B := S + 1
    ⟨ds.map (fun d ↦ ⟨B + d, 1⟩) ++ List.replicate n ⟨B, 1⟩, n * B + T + n, 3 * n⟩
  else
    ⟨[⟨1, 1⟩], 2, 0⟩

/-- Definitional unfolding of `posPartitionToLLM`. -/
lemma posPartitionToLLM_def (ds : List ℕ) :
    posPartitionToLLM ds =
      if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
        let n := ds.length
        let S := ds.sum
        let T := S / 2
        let B := S + 1
        ⟨ds.map (fun d ↦ ⟨B + d, 1⟩) ++ List.replicate n ⟨B, 1⟩, n * B + T + n, 3 * n⟩
      else
        ⟨[⟨1, 1⟩], 2, 0⟩ := by
  rfl

private lemma maskedSum_eq_fin_sum (ds : List ℕ) (mask : List Bool) (side : Bool)
    (hlen : mask.length = ds.length) :
    Computability.maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.1 false = side then ds[i.1]'i.2 else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      rw [Computability.maskedSum_cons]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getD_cons_succ, List.getElem_cons_succ]
      rw [ih bs (by simpa using hlen)]

private lemma getElem_le_sum (ds : List ℕ) {i : ℕ} (hi : i < ds.length) :
    ds[i]'hi ≤ ds.sum := by
  have h := Finset.single_le_sum (f := fun j : Fin ds.length ↦ ds[j.1]'j.2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin ds.length))
  rwa [Fin.sum_univ_getElem] at h

/-- Correctness of the Karp reduction `posPartitionToLLM`: `posPartitionToLLM ds` belongs to
`llmTelDecisionLanguage` if and only if `ds` belongs to `Computability.posPartitionLanguage`. -/
theorem posPartitionToLLM_mem_iff (ds : List ℕ) :
    posPartitionToLLM ds ∈ llmTelDecisionLanguage ↔ ds ∈ Computability.posPartitionLanguage := by
  rw [posPartitionToLLM_def]
  by_cases hcond : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    obtain ⟨hn2, hpos, heven⟩ := hcond
    let n := ds.length
    let S := ds.sum
    let T := S / 2
    let B := S + 1
    let reqs : List Request := ds.map (fun d ↦ ⟨B + d, 1⟩) ++ List.replicate n ⟨B, 1⟩
    let D : LLMDecisionInstance := ⟨reqs, n * B + T + n, 3 * n⟩
    have hreqs_len : reqs.length = n * 2 := by
      simp [reqs, n]; omega
    have h2T : 2 * T = S := by omega
    have hreq_eq : ∀ i : Fin D.toInstance.n,
        D.toInstance.req i =
          if h : i.1 < n then ⟨B + ds[i.1]'h, 1⟩ else ⟨B, 1⟩ := by
      intro i
      have hi_len :
          i.1 < (ds.map (fun d ↦ (⟨B + d, 1⟩ : Request)) ++
            List.replicate n (⟨B, 1⟩ : Request)).length := i.2
      change (ds.map (fun d ↦ (⟨B + d, 1⟩ : Request)) ++
        List.replicate n (⟨B, 1⟩ : Request))[i.1]'hi_len = _
      by_cases hi : i.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hi),
          List.getElem_append_left (by rw [List.length_map]; exact hi), List.getElem_map]
      · rw [dite_eq_right_of_eq_false (eq_false hi),
          List.getElem_append_right (by rw [List.length_map]; exact not_lt.mp hi),
          List.getElem_replicate]
    have ho1 : ∀ i : Fin D.toInstance.n, (D.toInstance.req i).o = 1 := by
      intro i; rw [hreq_eq i]; split_ifs <;> rfl
    have hvalid : D.toInstance.IsValid := by
      rw [Instance.isValid_iff]
      have hDM : D.toInstance.M = n * B + T + n := rfl
      refine ⟨by rw [hDM]; have : 0 < n * B := Nat.mul_pos (by omega) (by omega); omega, fun i ↦ ?_⟩
      rw [hreq_eq i, hDM]
      split_ifs with hi
      · have hle : ds[i.1]'hi ≤ S := getElem_le_sum ds hi
        have h2B : 2 * B ≤ n * B := Nat.mul_le_mul_right B hn2
        dsimp only
        exact ⟨by omega, le_rfl, by omega⟩
      · have h2B : 2 * B ≤ n * B := Nat.mul_le_mul_right B hn2
        dsimp only
        exact ⟨by omega, le_rfl, by omega⟩
    let e : Fin (n * 2) ≃ Fin D.toInstance.n := finCongr hreqs_len.symm
    have hsplit_sum : ∀ f : Fin D.toInstance.n → ℕ,
        ∑ i : Fin D.toInstance.n, f i =
          (∑ j : Fin n, f ⟨j.1, by change j.1 < reqs.length; omega⟩) +
            ∑ j : Fin n, f ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ := by
      intro f
      let e' : Fin (n + n) ≃ Fin D.toInstance.n :=
        finCongr (by change n + n = reqs.length; omega)
      rw [← Equiv.sum_comp e', Fin.sum_univ_add]
      rfl
    rw [mem_llmTelDecisionLanguage_iff, Computability.mem_posPartitionLanguage_iff,
      Computability.mem_partitionLanguage_iff]
    refine ⟨fun ⟨_, sched, hfeas, htel⟩ ↦ ⟨hn2, hpos, ?_⟩, fun ⟨_, _, hpart⟩ ↦ ⟨hvalid, ?_⟩⟩
    · have hcard_le : ∀ k : ℕ,
          (Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = k).card ≤ n := by
        intro k
        let Sk := Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = k
        have hmem := (Schedule.isFeasible_iff.mp hfeas) (k + 1)
        rw [memAt_succ_of_unit_o ho1 sched k] at hmem
        have hlb : Sk.card * (B + 1) ≤ ∑ i ∈ Sk, ((D.toInstance.req i).s + 1) := by
          calc Sk.card * (B + 1)
              = ∑ _i ∈ Sk, (B + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ i ∈ Sk, ((D.toInstance.req i).s + 1) := Finset.sum_le_sum fun i _ ↦ by
                rw [hreq_eq i]; split_ifs <;> simp
        have hM_eq : D.toInstance.M = n * (B + 1) + T := by
          change n * B + T + n = n * (B + 1) + T; ring
        have hmem' : ∑ i ∈ Sk, ((D.toInstance.req i).s + 1) ≤ n * (B + 1) + T := by
          rw [← hM_eq]; exact hmem
        by_contra hgt
        have hgt' : n + 1 ≤ Sk.card := by change ¬ Sk.card ≤ n at hgt; omega
        have h1 : (n + 1) * (B + 1) ≤ Sk.card * (B + 1) := Nat.mul_le_mul_right _ hgt'
        rw [Nat.add_one_mul] at h1
        omega
      let st : Fin (n * 2) → ℕ := fun j ↦ sched.start (e j)
      have hcard_st : ∀ k : ℕ,
          (Finset.univ.filter fun j : Fin (n * 2) ↦ st j = k).card ≤ n := by
        intro k
        have hbij :
            (Finset.univ.filter fun j : Fin (n * 2) ↦ st j = k).card =
              (Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = k).card := by
          refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, st] at hj ⊢; exact hj
          · intro j₁ _ j₂ _ h; exact e.injective h
          · intro i hi
            refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, st] at hi ⊢
            rwa [e.apply_symm_apply]
        rw [hbij]
        exact hcard_le k
      have htel_st : ∑ j : Fin (n * 2), (st j + 1) ≤ n * 2 * (2 + 1) / 2 := by
        rw [Equiv.sum_comp e (fun i ↦ sched.start i + 1), ← tel_of_unit_o ho1 sched]
        have h3n : n * 2 * (2 + 1) / 2 = 3 * n := by omega
        rw [h3n]; exact htel
      obtain ⟨hlt_st, hcard_eq_st⟩ := tight_batches_of_sum_start_le n 2 st hcard_st htel_st
      have hlt : ∀ i : Fin D.toInstance.n, sched.start i < 2 := fun i ↦ by
        simpa [st, e.apply_symm_apply] using hlt_st (e.symm i)
      let S0 := Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = 0
      let S1 := Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = 1
      have hS0_card : S0.card = n := by
        have hbij : (Finset.univ.filter fun j : Fin (n * 2) ↦ st j = 0).card = S0.card := by
          refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
          · intro j hj; simpa [S0, st] using hj
          · intro j₁ _ j₂ _ h; exact e.injective h
          · intro i hi; exact ⟨e.symm i, by simpa [S0, st, e.apply_symm_apply] using hi,
              e.apply_symm_apply i⟩
        rw [← hbij]
        exact hcard_eq_st 0 (by decide)
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hunion : S0 ∪ S1 = Finset.univ := by
        ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (by have hi2 := hlt i; omega)
      have htot_mem : ∑ i : Fin D.toInstance.n, ((D.toInstance.req i).s + 1) =
          2 * D.toInstance.M := by
        rw [hsplit_sum]
        have h1 : (∑ j : Fin n,
            ((D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1)) =
            n * (B + 1) + S := by
          calc ∑ j : Fin n, ((D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1)
              = ∑ j : Fin n, ((B + 1) + ds[j.1]'j.2) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hreq_eq, dite_eq_left_of_eq_true (eq_true j.2)]; dsimp only; omega
            _ = n * (B + 1) + S := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, Fin.sum_univ_getElem]
        have h2 : (∑ j : Fin n,
            ((D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1)) =
            n * (B + 1) := by
          calc ∑ j : Fin n,
                ((D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1)
              = ∑ _j : Fin n, (B + 1) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hnj : ¬ (n + j.1 < n) := by omega
                rw [hreq_eq, dite_eq_right_of_eq_false (eq_false hnj)]
            _ = n * (B + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [h1, h2]
        have hDM : D.toInstance.M = n * B + T + n := rfl
        rw [hDM]
        have hmul : n * (B + 1) = n * B + n := by ring
        omega
      have hmem0 : ∑ i ∈ S0, ((D.toInstance.req i).s + 1) ≤ D.toInstance.M := by
        have h := (Schedule.isFeasible_iff.mp hfeas) 1
        rwa [memAt_succ_of_unit_o ho1 sched 0] at h
      have hmem1 : ∑ i ∈ S1, ((D.toInstance.req i).s + 1) ≤ D.toInstance.M := by
        have h := (Schedule.isFeasible_iff.mp hfeas) 2
        rwa [memAt_succ_of_unit_o ho1 sched 1] at h
      have hS0_mem : ∑ i ∈ S0, ((D.toInstance.req i).s + 1) = D.toInstance.M := by
        have hsp : (∑ i ∈ S0, ((D.toInstance.req i).s + 1)) +
            ∑ i ∈ S1, ((D.toInstance.req i).s + 1) = 2 * D.toInstance.M := by
          rw [← Finset.sum_union hdisj, hunion, htot_mem]
        omega
      let mask : List Bool :=
        (List.finRange n).map fun j ↦
          decide (sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0)
      have hmask_len : mask.length = ds.length := by simp [mask, n]
      have hmask_get : ∀ j : Fin n,
          mask.getD j.1 false =
            decide (sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0) := by
        intro j
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]
        simp [mask]
      have hsum_true : Computability.maskedSum ds mask true = T := by
        rw [maskedSum_eq_fin_sum ds mask true hmask_len]
        have hextra :
            ∑ i ∈ S0, ((D.toInstance.req i).s + 1) =
              n * (B + 1) +
                ∑ j : Fin n, if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0
                  then ds[j.1]'j.2 else 0 := by
          let extra : Fin D.toInstance.n → ℕ :=
            fun i ↦ if h : i.1 < n then ds[i.1]'h else 0
          have hreq_decomp : ∀ i : Fin D.toInstance.n,
              (D.toInstance.req i).s + 1 = (B + 1) + extra i := by
            intro i; rw [hreq_eq i]; dsimp only [extra]
            by_cases hi : i.1 < n
            · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
              dsimp only; omega
            · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]
          have hS0_decomp :
              ∑ i ∈ S0, ((D.toInstance.req i).s + 1) = n * (B + 1) + ∑ i ∈ S0, extra i := by
            calc ∑ i ∈ S0, ((D.toInstance.req i).s + 1)
                = ∑ i ∈ S0, ((B + 1) + extra i) := Finset.sum_congr rfl fun i _ ↦ hreq_decomp i
              _ = n * (B + 1) + ∑ i ∈ S0, extra i := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hS0_card]
          rw [hS0_decomp]
          congr 1
          rw [Finset.sum_filter, hsplit_sum]
          have hright0 :
              ∑ j : Fin n, (if sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ = 0
                then extra ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : ¬ (n + j.1 < n) := by omega
            simp [extra, hnot]
          rw [hright0, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [extra, j.2]
        have heq_m : ∑ j : Fin n, (if mask.getD j.1 false = true then ds[j.1]'j.2 else 0) =
            ∑ j : Fin n, if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0
              then ds[j.1]'j.2 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmask_get j]
          by_cases hst0 : sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0 <;>
            simp [hst0]
        rw [heq_m]
        rw [hextra] at hS0_mem
        have hDM : D.toInstance.M = n * B + T + n := rfl
        rw [hDM] at hS0_mem
        have : n * (B + 1) = n * B + n := by ring
        omega
      have hcomp := Computability.maskedSum_true_add_false ds mask hmask_len
      exact ⟨mask, hmask_len, by omega⟩
    · rcases hpart with ⟨mask, hmask_len, hmask_eq⟩
      have hcomp := Computability.maskedSum_true_add_false ds mask hmask_len
      have htrue_T : Computability.maskedSum ds mask true = T := by omega
      have hfalse_T : Computability.maskedSum ds mask false = T := by omega
      let E : Finset (Fin n) := Finset.univ.filter fun j ↦ mask.getD j.1 false = true
      let k := E.card
      have hk_le : k ≤ n := (Finset.card_le_univ E).trans (by simp)
      let sched : Schedule D.toInstance :=
        ⟨fun i ↦
          if i.1 < n then
            if mask.getD i.1 false = true then 0 else 1
          else
            if i.1 - n < n - k then 0 else 1⟩
      have hdummy0 :
          (Finset.univ.filter fun j : Fin n ↦ j.1 < n - k).card = n - k := by
        have hbij :
            (Finset.univ.filter fun j : Fin n ↦ j.1 < n - k).card =
              (Finset.range (n - k)).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro r hr
            have hr' : r < n - k := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hdummy1 :
          (Finset.univ.filter fun j : Fin n ↦ ¬ (j.1 < n - k)).card = k := by
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < n - k)
            (Finset.univ.filter fun j : Fin n ↦ ¬ (j.1 < n - k)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hun : (Finset.univ.filter fun j : Fin n ↦ j.1 < n - k) ∪
            (Finset.univ.filter fun j : Fin n ↦ ¬ (j.1 < n - k)) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have htot : (Finset.univ.filter fun j : Fin n ↦ j.1 < n - k).card +
            (Finset.univ.filter fun j : Fin n ↦ ¬ (j.1 < n - k)).card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        omega
      have hEc_card : (Finset.univ.filter fun j : Fin n ↦ ¬ mask.getD j.1 false = true).card =
          n - k := by
        have hdisj : Disjoint E (Finset.univ.filter fun j : Fin n ↦ ¬ mask.getD j.1 false = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hun : E ∪ (Finset.univ.filter fun j : Fin n ↦ ¬ mask.getD j.1 false = true) =
            Finset.univ := by
          ext j
          simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have htot : E.card +
            (Finset.univ.filter fun j : Fin n ↦ ¬ mask.getD j.1 false = true).card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        omega
      refine ⟨sched, ?_, ?_⟩
      · rw [Schedule.isFeasible_iff]
        intro t
        rcases t with _ | _ | _ | t'
        · simp
        · rw [memAt_succ_of_unit_o ho1 sched 0, Finset.sum_filter, hsplit_sum]
          have hL :
              (∑ j : Fin n,
                if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0 then
                  (D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1
                else 0) = k * (B + 1) + T := by
            have heq :
                (∑ j : Fin n,
                  if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 0 then
                    (D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1
                  else 0) =
                  ∑ j : Fin n, if mask.getD j.1 false = true then (B + 1) + ds[j.1]'j.2 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hreq_eq, dite_eq_left_of_eq_true (eq_true j.2)]
              dsimp only [sched]; simp only [j.2, ↓reduceIte]
              split_ifs <;> omega
            rw [heq]
            have hsp :
                (∑ j : Fin n, if mask.getD j.1 false = true then (B + 1) + ds[j.1]'j.2 else 0) =
                  (∑ j : Fin n, if mask.getD j.1 false = true then B + 1 else 0) +
                    ∑ j : Fin n, if mask.getD j.1 false = true then ds[j.1]'j.2 else 0 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
            rw [hsp, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
              ← maskedSum_eq_fin_sum ds mask true hmask_len, htrue_T]
          have hR :
              (∑ j : Fin n,
                if sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ = 0 then
                  (D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1
                else 0) = (n - k) * (B + 1) := by
            have heq :
                (∑ j : Fin n,
                  if sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ = 0 then
                    (D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1
                  else 0) =
                  ∑ j : Fin n, if j.1 < n - k then B + 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hnj : ¬ (n + j.1 < n) := by omega
              rw [hreq_eq, dite_eq_right_of_eq_false (eq_false hnj)]
              dsimp only [sched]
              simp only [hnj, ↓reduceIte, show n + j.1 - n = j.1 by omega]
              by_cases hlt : j.1 < n - k <;> simp [hlt]
            rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hdummy0]
          rw [hL, hR]
          change k * (B + 1) + T + (n - k) * (B + 1) ≤ n * B + T + n
          have hkn : k * (B + 1) + (n - k) * (B + 1) = n * (B + 1) := by
            rw [← add_mul, Nat.add_sub_of_le hk_le]
          have hmul : n * (B + 1) = n * B + n := by ring
          omega
        · rw [memAt_succ_of_unit_o ho1 sched 1, Finset.sum_filter, hsplit_sum]
          have hL :
              (∑ j : Fin n,
                if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 1 then
                  (D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1
                else 0) = (n - k) * (B + 1) + T := by
            have heq :
                (∑ j : Fin n,
                  if sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ = 1 then
                    (D.toInstance.req ⟨j.1, by change j.1 < reqs.length; omega⟩).s + 1
                  else 0) =
                  ∑ j : Fin n,
                    if ¬ mask.getD j.1 false = true then (B + 1) + ds[j.1]'j.2 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hreq_eq, dite_eq_left_of_eq_true (eq_true j.2)]
              dsimp only [sched]; simp only [j.2, ↓reduceIte]
              split_ifs <;> omega
            rw [heq]
            have hsp :
                (∑ j : Fin n,
                  if ¬ mask.getD j.1 false = true then (B + 1) + ds[j.1]'j.2 else 0) =
                  (∑ j : Fin n, if ¬ mask.getD j.1 false = true then B + 1 else 0) +
                    ∑ j : Fin n, if mask.getD j.1 false = false then ds[j.1]'j.2 else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              cases mask.getD j.1 false <;> simp
            rw [hsp, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hEc_card,
              ← maskedSum_eq_fin_sum ds mask false hmask_len, hfalse_T]
          have hR :
              (∑ j : Fin n,
                if sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ = 1 then
                  (D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1
                else 0) = k * (B + 1) := by
            have heq :
                (∑ j : Fin n,
                  if sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ = 1 then
                    (D.toInstance.req ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩).s + 1
                  else 0) =
                  ∑ j : Fin n, if ¬ (j.1 < n - k) then B + 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hnj : ¬ (n + j.1 < n) := by omega
              rw [hreq_eq, dite_eq_right_of_eq_false (eq_false hnj)]
              dsimp only [sched]
              simp only [hnj, ↓reduceIte, show n + j.1 - n = j.1 by omega]
              by_cases hlt : j.1 < n - k <;> simp [hlt]
            rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hdummy1]
          rw [hL, hR]
          change (n - k) * (B + 1) + T + k * (B + 1) ≤ n * B + T + n
          have hkn : (n - k) * (B + 1) + k * (B + 1) = n * (B + 1) := by
            rw [← add_mul, Nat.sub_add_cancel hk_le]
          have hmul : n * (B + 1) = n * B + n := by ring
          omega
        · rw [memAt_succ_of_unit_o ho1 sched (t' + 2)]
          have hemp :
              (Finset.univ.filter fun i : Fin D.toInstance.n ↦ sched.start i = t' + 2) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h
            dsimp only [sched] at h
            split_ifs at h <;> omega
          rw [hemp, Finset.sum_empty]
          exact Nat.zero_le _
      · rw [tel_of_unit_o ho1 sched, hsplit_sum]
        have hL :
            (∑ j : Fin n, (sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ + 1)) =
              k + 2 * (n - k) := by
          have heq :
              (∑ j : Fin n, (sched.start ⟨j.1, by change j.1 < reqs.length; omega⟩ + 1)) =
                (∑ j : Fin n, if mask.getD j.1 false = true then 1 else 0) +
                  ∑ j : Fin n, if ¬ mask.getD j.1 false = true then 2 else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [sched]; simp only [j.2, ↓reduceIte]
            split_ifs <;> omega
          rw [heq, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, hEc_card]
          change k * 1 + (n - k) * 2 = k + 2 * (n - k)
          omega
        have hR :
            (∑ j : Fin n, (sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ + 1)) =
              (n - k) + 2 * k := by
          have heq :
              (∑ j : Fin n, (sched.start ⟨n + j.1, by change n + j.1 < reqs.length; omega⟩ + 1)) =
                (∑ j : Fin n, if j.1 < n - k then 1 else 0) +
                  ∑ j : Fin n, if ¬ (j.1 < n - k) then 2 else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnj : ¬ (n + j.1 < n) := by omega
            dsimp only [sched]
            simp only [hnj, ↓reduceIte, show n + j.1 - n = j.1 by omega]
            split_ifs <;> omega
          rw [heq, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul, hdummy0, hdummy1]
          omega
        rw [hL, hR]
        change k + 2 * (n - k) + (n - k + 2 * k) ≤ 3 * n
        omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mem_llmTelDecisionLanguage_iff,
      Computability.mem_posPartitionLanguage_iff]
    constructor
    · rintro ⟨_, sched, _, htel⟩
      have hge := sched.sum_o_le_tel
      have h1 : 1 ≤ ∑ i : Fin (LLMDecisionInstance.toInstance ⟨[⟨1, 1⟩], 2, 0⟩).n,
          ((LLMDecisionInstance.toInstance ⟨[⟨1, 1⟩], 2, 0⟩).req i).o :=
        Finset.single_le_sum
          (f := fun i : Fin (LLMDecisionInstance.toInstance ⟨[⟨1, 1⟩], 2, 0⟩).n ↦
            ((LLMDecisionInstance.toInstance ⟨[⟨1, 1⟩], 2, 0⟩).req i).o)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by decide⟩ :
            Fin (LLMDecisionInstance.toInstance ⟨[⟨1, 1⟩], 2, 0⟩).n))
      have hK0 : (⟨[⟨1, 1⟩], 2, 0⟩ : LLMDecisionInstance).K = 0 := rfl
      omega
    · rintro ⟨hn2, hpos, hpart⟩
      obtain ⟨mask, hlen, heq⟩ := (Computability.mem_partitionLanguage_iff ds).mp hpart
      have hcomp := Computability.maskedSum_true_add_false ds mask hlen
      exact absurd ⟨hn2, hpos, by omega⟩ hcond

/-! ### Part 3: Polynomial-Time Realization and Unconditional $\mathrm{NP}$-Hardness -/

section PolyTimeReduction

open Computability Scheduling

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma plen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idB)

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binMul (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinOfU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ binOfUnary (f x)) :=
  hf.comp computableInPolyTime_binOfUnary

private def binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) : List Bool :=
  iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x (bound x)

@[simp]
private lemma binVal_binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) :
    binVal (binSumLt bound f x) = ((List.range (bound x)).map fun i ↦ binVal (f (x, i))).sum := by
  dsimp only [binSumLt]
  have haux : ∀ k, binVal (iterUnary (fun p : (α × ℕ) × List Bool ↦ binAdd p.2 (f p.1))
      (fun _ ↦ []) x k) = ((List.range k).map fun i ↦ binVal (f (x, i))).sum := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, ih]
  exact haux (bound x)

private lemma pbinSumLt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) idB f) :
    ComputableInPolyTime ea idB (binSumLt bound f) := by
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) idB) idB
      (fun p ↦ binAdd p.2 (f p.1)) :=
    pbinAdd psnd (pfst.comp hf)
  have hlen : ∀ x j, j ≤ bound x →
      (iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x j).length ≤
        C.eval (ea x).length + j := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [iterUnary_succ]; dsimp only; rw [length_binAdd]
      have h1 := ih (by omega)
      have hbf := hBf (x, j)
      simp only [idB, id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbj : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      omega
  exact (hbound.iterate_unary (pconst []) hstep (C + Bb) fun x j hj ↦ by
    rw [Polynomial.eval_add]
    have h1 := hlen x j hj
    have h2 : j ≤ Bb.eval (ea x).length := hj.trans (by simpa [length_unaryUnit] using hBb x)
    omega).of_eq fun _ ↦ rfl

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma binVal_encodeBinaryNat (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, binVal_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

private lemma digits2_map_eq_encodeBinaryNat (m : ℕ) :
    (Nat.digits 2 m).map (fun d ↦ decide (d = 1)) = encodeBinaryNat m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) hm, List.map_cons,
        encodeBinaryNat_eq_cons m hm,
        ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide))]

private lemma binVal_tail_and_even (bs : List Bool) :
    binVal bs.tail = binVal bs / 2 ∧
      Bool.not (bs.headD false) = decide (binVal bs % 2 = 0) := by
  cases bs with
  | nil => simp
  | cons b rest =>
    cases b
    · simp only [List.tail_cons, List.headD_cons, Bool.not_false, binVal_cons, Bool.toNat_false,
        zero_add]
      exact ⟨by omega, (decide_eq_true (by omega)).symm⟩
    · simp only [List.tail_cons, List.headD_cons, Bool.not_true, binVal_cons, Bool.toNat_true]
      exact ⟨by omega, (decide_eq_false (by omega)).symm⟩

private def halfLen (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun k ↦ decide (2 * k + 1 < L.length)).length

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma halfLen_eq (L : List Bool) : halfLen L = L.length / 2 := by
  dsimp only [halfLen]
  have haux : ∀ n m, 2 * m ≤ n →
      ((List.range m).filter fun k ↦ decide (2 * k + 1 < n)).length = min m (n / 2) := by
    intro n m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
        List.filter_singleton]
      by_cases hlt : 2 * m + 1 < n <;> simp [hlt] <;> omega
  by_cases h0 : L.length = 0
  · simp [h0]
  · have hsplit : List.range L.length =
        List.range (L.length / 2) ++
          (List.range (L.length - L.length / 2)).map (L.length / 2 + ·) := by
      simpa [show L.length / 2 + (L.length - L.length / 2) = L.length by omega] using
        list_range_add (L.length / 2) (L.length - L.length / 2)
    rw [hsplit, List.filter_append, List.length_append, haux L.length (L.length / 2) (by omega),
      min_self]
    have hrem : (((List.range (L.length - L.length / 2)).map (L.length / 2 + ·)).filter
        fun k ↦ decide (2 * k + 1 < L.length)) = [] :=
      List.filter_eq_nil_iff.mpr fun k hk ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
        simp; omega
    simp [hrem]

private def delimBeforeBin (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def numItems (L : List Bool) : ℕ := delimBeforeBin L (halfLen L)

private def dBits (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (halfLen L)).flatMap fun p ↦
    if decide (delimBeforeBin L p = i) && L.getD (2 * p) false then
      [L.getD (2 * p + 1) false]
    else []

private lemma enc_pair_props (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    L.length / 2 = u + 1 + L'.length / 2 ∧
    (∀ p < u, L.getD (2 * p) false = true ∧
      L.getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    L.getD (2 * u) false = false ∧
    (∀ q, L.getD (2 * (u + 1 + q)) false = L'.getD (2 * q) false ∧
      L.getD (2 * (u + 1 + q) + 1) false = L'.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ _ => simp; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using
              (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  dsimp only
  refine ⟨?_, fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    have h2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 3)).2
    exact ⟨by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
      2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using h1,
      by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) by omega] using h2⟩

private lemma delimBeforeBin_cons (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    (∀ p ≤ u, delimBeforeBin L p = 0) ∧
    (∀ q, delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q) := by
  obtain ⟨_, hbit, hsep, hrest⟩ := enc_pair_props d ds
  let u := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  let L' := encodeBinaryNatList ds
  have h0 : ∀ p ≤ u, delimBeforeBin L p = 0 := fun p hp ↦ by
    dsimp only [delimBeforeBin]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr
    rw [(hbit r (lt_of_lt_of_le (List.mem_range.mp hr) hp)).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  change delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q
  dsimp only [delimBeforeBin]
  rw [list_range_add (u + 1) q, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append]
  have hpre : ((List.range u).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 := h0 u le_rfl
  have hmid : (([u]).filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
    rw [List.filter_singleton, hsep]; rfl
  have hpost : (((List.range q).map (u + 1 + ·)).filter
      fun r ↦ !(L.getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦ !(L'.getD (2 * r) false)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_apply]; rw [(hrest r).1]
  rw [hpre, hmid, hpost]

private lemma numItems_encodeBinaryNatList (ds : List ℕ) :
    numItems (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numItems, halfLen, delimBeforeBin]
  | cons d ds ih =>
    dsimp only [numItems] at ih ⊢
    rw [halfLen_eq, (enc_pair_props d ds).1, (delimBeforeBin_cons d ds).2, ← halfLen_eq, ih]
    simp; omega

private lemma dBits_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    binVal (dBits (encodeBinaryNatList ds) i) = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [dBits, halfLen]
  | cons d ds ih =>
    obtain ⟨hlen, hbit, hsep, hrest⟩ := enc_pair_props d ds
    obtain ⟨hdb0, hdbs⟩ := delimBeforeBin_cons d ds
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    change binVal (dBits L i) = (d :: ds).getD i 0
    dsimp only [dBits]
    rw [halfLen_eq, hlen, list_range_add (u + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
    have hmid : (if decide (delimBeforeBin L u = i) && L.getD (2 * u) false then
        [L.getD (2 * u + 1) false] else []) = [] := by rw [hsep]; simp
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rw [hdbs q]; simp
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNat d := by
        have hcongr : ((List.range u).flatMap fun p ↦
            if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
              [L.getD (2 * p + 1) false] else []) =
            (List.range u).map fun p ↦ (encodeBinaryNat d).getD p false := by
          rw [← List.flatMap_pure_eq_map]
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpu := List.mem_range.mp hp
          rw [hdb0 p (by omega), (hbit p hpu).1, (hbit p hpu).2]; rfl
        rw [hcongr]
        refine List.ext_getElem (by simp [u]) fun p hp1 hp2 ↦ ?_
        simp only [List.length_map, List.length_range] at hp1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, hpost, List.append_nil, List.getD_cons_zero, binVal_encodeBinaryNat]
    | succ i' =>
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdb0 p (by have := List.mem_range.mp hp; omega)]; simp
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = dBits L' i' := by
        rw [List.flatMap_map, dBits, halfLen_eq]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdbs q, (hrest q).1, (hrest q).2]
        have hdec : decide (1 + delimBeforeBin L' q = i' + 1) =
            decide (delimBeforeBin L' q = i') :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hdec]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, List.nil_append, hpost, List.getD_cons_succ, ih i']

private def sBits (L : List Bool) : List Bool :=
  binSumLt numItems (fun q ↦ dBits q.1 q.2) L

private def validBits (L : List Bool) : Bool :=
  decide (2 ≤ numItems L) &&
    (List.range (numItems L)).all (fun i ↦ binLe [true] (dBits L i)) &&
    Bool.not ((sBits L).headD false)

private def nBits (L : List Bool) : List Bool := binOfUnary (numItems L)

private def tBits (L : List Bool) : List Bool := (sBits L).tail

private def bBits (L : List Bool) : List Bool := binAdd (sBits L) [true]

private def mBits (L : List Bool) : List Bool :=
  binAdd (binAdd (binMul (nBits L) (bBits L)) (tBits L)) (nBits L)

private def kBits (L : List Bool) : List Bool := binMul [true, true] (nBits L)

private def encBinItem (bs : List Bool) : List Bool :=
  let t := binTrim bs
  ((List.range t.length).flatMap fun i ↦ [true, t.getD i false]) ++ [false, false]

private def activeWord (L : List Bool) : List Bool :=
  encBinItem (mBits L) ++ encBinItem (kBits L) ++
    ((List.range (numItems L)).flatMap fun i ↦
      encBinItem (binAdd (bBits L) (dBits L i)) ++ encBinItem [true]) ++
    ((List.range (numItems L)).flatMap fun _ ↦
      encBinItem (bBits L) ++ encBinItem [true])

private lemma list_flatMap_eq_range_getD {α β : Type*} (L : List α) (d : α) (g : α → List β) :
    L.flatMap g = (List.range L.length).flatMap fun p ↦ g (L.getD p d) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.getD_cons_zero, List.flatMap_map, ih]
    rfl

private lemma encBinItem_eq (bs : List Bool) :
    encBinItem bs = encodeBinaryNatList [binVal bs] := by
  dsimp only [encBinItem]
  rw [← list_flatMap_eq_range_getD (binTrim bs) false (fun b ↦ [true, b]),
    binTrim_eq_digits, digits2_map_eq_encodeBinaryNat, encodeBinaryNatList_cons,
    encodeBinaryNatList_nil, List.append_nil]

private lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  simp [encodeBinaryNatList_def]

private lemma sum_range_getD_eq_sum (ds : List ℕ) :
    ((List.range ds.length).map fun i ↦ ds.getD i 0).sum = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
      List.map_map, List.sum_cons, List.sum_cons]
    congr 1

private lemma eval_word_reduction (ds : List ℕ) :
    encodeLLMDecisionInstance (posPartitionToLLM ds) =
      if validBits (encodeBinaryNatList ds) then
        activeWord (encodeBinaryNatList ds)
      else
        encodeLLMDecisionInstance ⟨[⟨1, 1⟩], 2, 0⟩ := by
  let L := encodeBinaryNatList ds
  have hm : numItems L = ds.length := numItems_encodeBinaryNatList ds
  have hd : ∀ i, binVal (dBits L i) = ds.getD i 0 := dBits_encodeBinaryNatList ds
  have hs : binVal (sBits L) = ds.sum := by
    rw [sBits, binVal_binSumLt]
    simp only [hm, hd]
    exact sum_range_getD_eq_sum ds
  have hv : validBits L = decide (2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [validBits]
    rw [hm, (binVal_tail_and_even (sBits L)).2, hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      binLe_eq_decide, binVal_cons, Bool.toNat_true, binVal_nil, mul_zero, add_zero, hd]
    have hall : (∀ i < ds.length, 1 ≤ ds.getD i 0) ↔ ∀ d ∈ ds, 1 ≤ d := by
      constructor
      · intro h d hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h i hi
      · intro h i hi
        have hmem : ds[i]'hi ∈ ds := List.getElem_mem hi
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h _ hmem
    tauto
  rw [posPartitionToLLM_def]
  change encodeLLMDecisionInstance (if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then _
    else _) = if validBits L then activeWord L else _
  rw [hv]
  by_cases hcond : 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, decide_eq_true hcond,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hn : binVal (nBits L) = ds.length := by simp [nBits, hm]
    have ht : binVal (tBits L) = ds.sum / 2 := by
      dsimp only [tBits]; rw [(binVal_tail_and_even (sBits L)).1, hs]
    have hb : binVal (bBits L) = ds.sum + 1 := by simp [bBits, hs]
    have hM : binVal (mBits L) = ds.length * (ds.sum + 1) + ds.sum / 2 + ds.length := by
      simp [mBits, hn, hb, ht]
    have hK : binVal (kBits L) = 3 * ds.length := by
      simp [kBits, hn]
    rw [encodeLLMDecisionInstance_def]
    dsimp only [activeWord]
    rw [hm, encBinItem_eq, encBinItem_eq, hM, hK,
      List.flatMap_append,
      show [ds.length * (ds.sum + 1) + ds.sum / 2 + ds.length, 3 * ds.length] ++
          ((ds.map fun d ↦ Request.mk (ds.sum + 1 + d) 1).flatMap (fun r ↦ [r.s, r.o]) ++
            (List.replicate ds.length (Request.mk (ds.sum + 1) 1)).flatMap fun r ↦ [r.s, r.o]) =
        [ds.length * (ds.sum + 1) + ds.sum / 2 + ds.length] ++ [3 * ds.length] ++
          (ds.map fun d ↦ Request.mk (ds.sum + 1 + d) 1).flatMap (fun r ↦ [r.s, r.o]) ++
          (List.replicate ds.length (Request.mk (ds.sum + 1) 1)).flatMap (fun r ↦ [r.s, r.o])
        by simp,
      encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append]
    congr 1
    · congr 1
      rw [List.flatMap_map, list_flatMap_eq_range_getD ds 0 (fun d ↦ [ds.sum + 1 + d, 1]),
        encodeBinaryNatList_def, List.flatMap_assoc]
      refine List.flatMap_congr fun i _ ↦ ?_
      rw [encBinItem_eq, encBinItem_eq, binVal_binAdd, hb, hd i,
        show binVal [true] = 1 by simp, ← encodeBinaryNatList_append]
      simp [encodeBinaryNatList_def]
    · have hrep :
          encodeBinaryNatList
            ((List.replicate ds.length (Request.mk (ds.sum + 1) 1)).flatMap fun r ↦ [r.s, r.o]) =
            (List.range ds.length).flatMap fun _ ↦ encodeBinaryNatList [ds.sum + 1, 1] := by
        induction ds.length with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, List.flatMap_cons, encodeBinaryNatList_append, ih,
            List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      rw [hrep]
      refine List.flatMap_congr fun _ _ ↦ ?_
      rw [encBinItem_eq, encBinItem_eq, hb, show binVal [true] = 1 by simp,
        ← encodeBinaryNatList_append]
      rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, decide_eq_false hcond]
    rfl

/-- `posPartitionToLLM` is computable in deterministic polynomial time from
`Computability.encodeBinaryNatList` to `encodeLLMDecisionInstance`. -/
theorem computableInPolyTime_posPartitionToLLM :
    ComputableInPolyTime encodeBinaryNatList encodeLLMDecisionInstance posPartitionToLLM := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlenB : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhalf : ComputableInPolyTime idB unaryUnit halfLen := by
    have hk : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2k1 := padd (padd hk hk) (pconst 1)
    exact (hlenB.count_lt (plt h2k1 (pfst.comp hlenB))).of_eq fun L ↦ by
      simp [halfLen, two_mul]
  have hdelim1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ delimBeforeBin q.1 q.2) := by
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := (pfst (eb := unaryUnit)).comp pfst
    have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
      simp [delimBeforeBin, two_mul]
  have hnum : ComputableInPolyTime idB unaryUnit numItems :=
    ((computableInPolyTime_id idB).prodMk hhalf).comp hdelim1
  have hdBits : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1 q.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := hp1.comp pfst
    have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
    have hp2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    have hdb := (hL2.prodMk hp2).comp hdelim1
    have hcond := (peq hdb hi2).and (pgetD hL2 (padd hp2 hp2))
    have hbit := (pgetD hL2 (padd (padd hp2 hp2) (pconst 1))).comp
      computableInPolyTime_list_encodeBool_to_list
    exact ((pfst.comp hhalf).build_flatMap_bool
      (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun q ↦ by
        simp [dBits, two_mul]
  have hsB : ComputableInPolyTime idB idB sBits := pbinSumLt hnum hdBits
  have hvalid : ComputableInPolyTime idB encodeBool validBits := by
    have h2le := ple (pconst 2) hnum
    have hall := hnum.forall_lt (pbinLe (pconst [true]) hdBits)
    have hev := (hsB.comp computableInPolyTime_list_headD).not
    exact ((h2le.and hall).and hev).of_eq fun _ ↦ rfl
  have hnB : ComputableInPolyTime idB idB nBits := pbinOfU hnum
  have htB : ComputableInPolyTime idB idB tBits := hsB.comp computableInPolyTime_list_tail
  have hbB : ComputableInPolyTime idB idB bBits := pbinAdd hsB (pconst [true])
  have hmB : ComputableInPolyTime idB idB mBits := pbinAdd (pbinAdd (pbinMul hnB hbB) htB) hnB
  have hkB : ComputableInPolyTime idB idB kBits := pbinMul (pconst [true, true]) hnB
  have hencItem : ComputableInPolyTime idB idB encBinItem := by
    have ht1 : ComputableInPolyTime enc1 idB (fun q ↦ binTrim q.1) :=
      (pfst (ea := idB) (eb := unaryUnit)).comp computableInPolyTime_binTrim
    have hpair : ComputableInPolyTime enc1 idB
        (fun q ↦ [true, (binTrim q.1).getD q.2 false]) :=
      pcons (pconst true) (pcons (pgetD ht1 psnd) (pconst []))
    exact (pappend ((plen computableInPolyTime_binTrim).build_flatMap_bool hpair)
      (pconst [false, false])).of_eq fun _ ↦ rfl
  have hchunk1 : ComputableInPolyTime enc1 idB
      (fun q ↦ encBinItem (binAdd (bBits q.1) (dBits q.1 q.2)) ++ encBinItem [true]) :=
    pappend ((pbinAdd (pfst.comp hbB) hdBits).comp hencItem) (pconst (encBinItem [true]))
  have hchunk2 : ComputableInPolyTime enc1 idB
      (fun q ↦ encBinItem (bBits q.1) ++ encBinItem [true]) :=
    pappend ((pfst.comp hbB).comp hencItem) (pconst (encBinItem [true]))
  have hact : ComputableInPolyTime idB idB activeWord :=
    (pappend (pappend (pappend (hmB.comp hencItem) (hkB.comp hencItem))
      (hnum.build_flatMap_bool hchunk1)) (hnum.build_flatMap_bool hchunk2)).of_eq fun _ ↦ rfl
  have hfull : ComputableInPolyTime idB idB
      (fun L ↦ if validBits L then activeWord L
        else encodeLLMDecisionInstance ⟨[⟨1, 1⟩], 2, 0⟩) :=
    ComputableInPolyTime.ite hvalid hact (pconst (encodeLLMDecisionInstance ⟨[⟨1, 1⟩], 2, 0⟩))
  exact hfull.reencode eval_word_reduction

end PolyTimeReduction

/-- Polynomial-time many-one (Karp) reduction from `Computability.posPartitionLanguage`
(`Computability.encodeBinaryNatList`) to `llmTelDecisionLanguage`
(`encodeLLMDecisionInstance`). -/
theorem polyTimeManyOneReducible_posPartition_llmTel :
    Computability.PolyTimeManyOneReducible Computability.encodeBinaryNatList
      encodeLLMDecisionInstance Computability.posPartitionLanguage llmTelDecisionLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨posPartitionToLLM, computableInPolyTime_posPartitionToLLM,
      fun ds ↦ (posPartitionToLLM_mem_iff ds).symm⟩

/-- Minimizing total end-to-end latency in the heterogeneous-prefill KV-cache LLM serving model
(`llmTelDecisionLanguage`) is unconditionally $\mathrm{NP}$-hard under the canonical binary
encoding `encodeLLMDecisionInstance`. -/
theorem thm_latencynp :
    Computability.IsNPHard encodeLLMDecisionInstance llmTelDecisionLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_llmTel)

/-- Non-vacuity YES/NO separation witness for `llmTelDecisionLanguage`: `posPartitionToLLM`
maps `[5, 5, 2, 2]` to a valid 8-request YES-instance and `[4, 3, 3]` to a valid 6-request
NO-instance. -/
theorem llmTelDecisionLanguage_witness_separation :
    posPartitionToLLM [5, 5, 2, 2] ∈ llmTelDecisionLanguage ∧
      (posPartitionToLLM [4, 3, 3]).toInstance.IsValid ∧
      posPartitionToLLM [4, 3, 3] ∉ llmTelDecisionLanguage := by
  have hyes : posPartitionToLLM [5, 5, 2, 2] ∈ llmTelDecisionLanguage :=
    (posPartitionToLLM_mem_iff [5, 5, 2, 2]).mpr Computability.partition_witness_5522.2.2.1
  have hno : posPartitionToLLM [4, 3, 3] ∉ llmTelDecisionLanguage := by
    intro h
    have hp := (Computability.mem_posPartitionLanguage_iff [4, 3, 3]).mp
      ((posPartitionToLLM_mem_iff [4, 3, 3]).mp h)
    exact Computability.partition_witness_433.2.2.1 hp.2.2
  have hval : (posPartitionToLLM [4, 3, 3]).toInstance.IsValid := by
    rw [Instance.isValid_iff, LLMDecisionInstance.toInstance_def, posPartitionToLLM_def]
    decide
  exact ⟨hyes, hval, hno⟩

end Papers.arxiv_2508_06133

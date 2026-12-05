module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "An optimization-based approach to ranking
   aggregation with weak order outputs", arXiv:2511.19345, https://arxiv.org/abs/2511.19345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2511_19345.DualCertificates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bitmask Subset Decomposition, Submatrix TCU-`k` Bounds, and Two-Bucket Verifier

This module extends `DualCertificates` with bitwise subset encodings (`finsetMask`, `submasks`,
`maskPopcount`, `maskInternal`, `maskCross`, `maskPairLB`), exact prefix-suffix and last-bucket
decompositions (`prefix_suffix_cost_ge`, `subMatrix`), decidable TCU-`k` lower-bound verifiers
(`checkTCUTailsWithDuals`, `checkTCUTails3`), and the exact two-bucket prescribed-size verifier
(`checkTwoBucketSizes`).

## Main declarations

* `Papers.arxiv_2511_19345.maskOfPred`, `Papers.arxiv_2511_19345.finsetMask`,
  `Papers.arxiv_2511_19345.submasks`, `Papers.arxiv_2511_19345.maskPopcount`,
  `Papers.arxiv_2511_19345.maskInternal`, `Papers.arxiv_2511_19345.maskCross`,
  `Papers.arxiv_2511_19345.maskPairLB`.
* `Papers.arxiv_2511_19345.natCostOfIdx_eq_prefix_sum`,
  `Papers.arxiv_2511_19345.prefix_suffix_cost_ge`.
* `Papers.arxiv_2511_19345.subMatrix`,
  `Papers.arxiv_2511_19345.checkTCUTailsWithDuals`,
  `Papers.arxiv_2511_19345.tcu_obopDist_ge_of_checkTCUTailsWithDuals`,
  `Papers.arxiv_2511_19345.allWeakOrders3`,
  `Papers.arxiv_2511_19345.checkTCUTails3`,
  `Papers.arxiv_2511_19345.tcu3_obopDist_ge_of_check`.
* `Papers.arxiv_2511_19345.checkTwoBucketSizes`,
  `Papers.arxiv_2511_19345.twoBucketSizes_obopDist_ge_of_check`.

## Source correspondence

* Supports exact verification of illustrative instances (`ex:ejemplo_1`, `ex:ejemplo_6`,
  `ex:contraejemplo_top-k`) in `arXiv:2511.19345`, `main.tex`.

## Formalization Notes

None in this verification helper module.
-/

namespace Papers.arxiv_2511_19345

open scoped BigOperators Finset

public section

/-! ### Bitmask Encoding and Subset Enumeration -/

/-- Encodes a subset predicate `P : Fin n → Bool` as a bitmask in `ℕ`. -/
@[expose] def maskOfPred (n : ℕ) (P : Fin n → Bool) : ℕ :=
  Fin.foldl n (fun acc i ↦ if P i then acc + 2 ^ i.1 else acc) 0

/-- Bitmask representation of a `Finset (Fin n)`. -/
noncomputable def finsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

theorem finsetMask_def {n : ℕ} (S : Finset (Fin n)) : finsetMask S = ∑ i ∈ S, 2 ^ i.1 := by rfl

private lemma nat_add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · have hmod : (a % 2) + (b % 2) ≤ 1 := by
          have hbit : ((a &&& b).testBit 0) = false := by rw [h]; rfl
          rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
          · simp [ha0, hb0]
          · simp [ha0, hb1]
          · simp [ha1, hb0]
          · simp [ha1, hb1] at hbit
        have hdiv : (a / 2) &&& (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit, Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ,
            ← Nat.testBit_and, h, Nat.zero_testBit]
        have ih_eq := ih ha hdiv
        have heq_or : (a ||| b) = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero =>
            rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            have h2 := Nat.mul_add_mod 2 ((a / 2) ||| (b / 2)) ((a % 2) ||| (b % 2))
            rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
              rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
            · simp [ha0, hb0]
            · simp [ha0, hb1]
            · simp [ha1, hb0]
            · simp [ha1, hb1]
          | succ m =>
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              ← Nat.testBit_or, Nat.mul_add_div (by omega : 0 < 2)]
            have hlt : ((a % 2) ||| (b % 2)) / 2 = 0 := by
              rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
                rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
              · simp [ha0, hb0]
              · simp [ha0, hb1]
              · simp [ha1, hb0]
              · simp [ha1, hb1]
            rw [hlt, Nat.add_zero]
        have hmod_or : (a % 2) + (b % 2) = ((a % 2) ||| (b % 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
          · simp [ha0, hb0]
          · simp [ha0, hb1]
          · simp [ha1, hb0]
          · omega
        rw [heq_or, ← ih_eq, ← hmod_or]
        omega

lemma testBit_sum_pow2 {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i.1).testBit j = decide (∃ i ∈ S, i.1 = j) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have hlt : ∀ x ∈ s, x.1 ≠ a.1 := fun x hx h ↦ has (Fin.ext h ▸ hx)
    have hdisj : ∀ k : ℕ, (2 ^ a.1).testBit k = true → (∑ i ∈ s, 2 ^ i.1).testBit k = false := by
      intro k hk
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
      rw [ih k, decide_eq_false_iff_not]
      rintro ⟨x, hxs, hxa⟩
      exact hlt x hxs (hxa.trans hk.symm)
    have hadd_or : 2 ^ a.1 + ∑ i ∈ s, 2 ^ i.1 = 2 ^ a.1 ||| ∑ i ∈ s, 2 ^ i.1 :=
      nat_add_eq_or_of_and_eq_zero (Nat.zero_of_testBit_eq_false fun k ↦ by
        rw [Nat.testBit_and]
        by_cases h : (2 ^ a.1).testBit k = true
        · simp [h, hdisj k h]
        · simp [Bool.eq_false_iff.2 h])
    rw [hadd_or, Nat.testBit_or, ih j, Nat.testBit_two_pow]
    by_cases hja : j = a.1
    · subst hja
      simp only [Finset.mem_insert, decide_true, Bool.true_or, eq_comm]
      exact (decide_eq_true ⟨a, Or.inl rfl, rfl⟩).symm
    · simp only [Finset.mem_insert, Ne.symm hja, decide_false, Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨x, hxs, rfl⟩; exact ⟨x, Or.inr hxs, rfl⟩
      · rintro ⟨x, rfl | hxs, hx⟩
        · exact absurd hx.symm hja
        · exact ⟨x, hxs, hx⟩

theorem testBit_finsetMask {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (finsetMask S).testBit i.1 = true ↔ i ∈ S := by
  rw [finsetMask, testBit_sum_pow2, decide_eq_true_eq]
  exact ⟨fun ⟨x, hxs, hx⟩ ↦ Fin.ext hx ▸ hxs, fun hi ↦ ⟨i, hi, rfl⟩⟩

theorem finsetMask_disjUnion {n : ℕ} (S T : Finset (Fin n)) (h : Disjoint S T) :
    finsetMask (S ∪ T) = finsetMask S + finsetMask T :=
  Finset.sum_union h

theorem finsetMask_eq_of_eq_testBit {n : ℕ} {S T : Finset (Fin n)}
    (h : finsetMask S = finsetMask T) : S = T := by
  ext i; simp only [← testBit_finsetMask, h]

theorem finsetMask_empty {n : ℕ} : finsetMask (∅ : Finset (Fin n)) = 0 := by simp [finsetMask]

theorem finsetMask_univ {n : ℕ} : finsetMask (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := by
  have hgeom : ∀ m : ℕ, (∑ i : Fin m, 2 ^ i.1) = 2 ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; dsimp [Fin.castSucc]
      rw [ih]; have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  exact hgeom n

theorem finsetMask_filter_lt_of_maskOfPred {n : ℕ} (P : Fin n → Bool) :
    maskOfPred n P = finsetMask (Finset.univ.filter fun i : Fin n ↦ P i = true) := by
  unfold maskOfPred finsetMask
  have hsum : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun acc (i : Fin k) ↦ if P ⟨i.1, lt_of_lt_of_le i.2 hk⟩ then
        acc + 2 ^ i.1 else acc) 0 =
      ∑ i : Fin k, if P ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = true then 2 ^ i.1 else 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp [Fin.castSucc, Fin.last]
      rw [ih (Nat.le_of_succ_le hk)]
      split_ifs <;> simp [Nat.add_comm]
  rw [hsum n le_rfl, Finset.sum_filter]

/-- Subsets of items present in bitmask `rem`, enumerated in `2^|rem|` steps without duplicates. -/
@[expose] def submasksAux : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | k + 1, rem =>
    let rest := submasksAux k rem
    if rem.testBit k then rest ++ rest.map (· + 2 ^ k) else rest

theorem submasksAux_zero_def (rem : ℕ) : submasksAux 0 rem = [0] := by rfl

theorem submasksAux_succ_def (k rem : ℕ) :
    submasksAux (k + 1) rem =
      let rest := submasksAux k rem
      if rem.testBit k then rest ++ rest.map (· + 2 ^ k) else rest := by rfl

/-- All bitmasks `m` whose active bits are contained in `{i : Fin n | rem.testBit i.1}`. -/
@[expose] def submasks (n rem : ℕ) : List ℕ := submasksAux n rem

theorem submasks_def (n rem : ℕ) : submasks n rem = submasksAux n rem := by rfl

private lemma mem_submasksAux_iff {k rem m : ℕ} :
    m ∈ submasksAux k rem ↔ (∀ j : ℕ, m.testBit j = true → j < k ∧ rem.testBit j = true) := by
  induction k generalizing m with
  | zero =>
    simp only [submasksAux, List.mem_singleton]
    constructor
    · rintro rfl j hj; simp at hj
    · intro h; exact Nat.zero_of_testBit_eq_false fun j ↦ by
        by_contra htf
        exact absurd (h j (Bool.eq_true_of_not_eq_false htf)).1 (Nat.not_lt_zero j)
  | succ k ih =>
    simp only [submasksAux]
    by_cases hk : rem.testBit k = true
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hk h), List.mem_append, List.mem_map]
      constructor
      · rintro (hm | ⟨m0, hm0, rfl⟩)
        · have h0 := ih.1 hm
          intro j hj; exact ⟨Nat.lt_succ_of_lt (h0 j hj).1, (h0 j hj).2⟩
        · have h0 := ih.1 hm0
          have hdisj : (m0 &&& 2 ^ k) = 0 := Nat.zero_of_testBit_eq_false fun j ↦ by
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hjk : k = j
            · subst hjk
              have hf : m0.testBit k = false := by
                by_contra htf
                have hk' := (h0 k (Bool.eq_true_of_not_eq_false htf)).1
                omega
              simp [hf]
            · simp [hjk]
          have hor : m0 + 2 ^ k = m0 ||| 2 ^ k := nat_add_eq_or_of_and_eq_zero hdisj
          intro j hj
          rw [hor, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
          rcases hj with hj0 | hkj
          · exact ⟨Nat.lt_succ_of_lt (h0 j hj0).1, (h0 j hj0).2⟩
          · subst hkj; exact ⟨Nat.lt_succ_self k, hk⟩
      · intro hm
        by_cases hmk : m.testBit k = true
        · right
          let m0 := m - 2 ^ k
          have hle : 2 ^ k ≤ m := by
            have h1 : 2 ^ k &&& m = 2 ^ k := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_two_pow]
              by_cases hkj : k = j
              · subst hkj; simp [hmk]
              · simp [hkj]
            calc 2 ^ k = 2 ^ k &&& m := h1.symm
              _ ≤ m := Nat.and_le_right
          have hm_eq : m = m0 + 2 ^ k := (Nat.sub_add_cancel hle).symm
          have hdisj : (m0 &&& 2 ^ k) = 0 := by
            apply Nat.zero_of_testBit_eq_false; intro j
            rw [Nat.testBit_and, Nat.testBit_two_pow]
            by_cases hkj : k = j
            · subst hkj; simp only [decide_true, Bool.and_true]
              by_contra htf
              have ht := Bool.eq_true_of_not_eq_false htf
              have hdiv : (m / 2 ^ k) % 2 = 1 := by
                simpa [Nat.testBit_eq_decide_div_mod_eq] using hmk
              have hdiv0 : (m0 / 2 ^ k) % 2 = 1 := by
                simpa [Nat.testBit_eq_decide_div_mod_eq] using ht
              have heqdiv : m / 2 ^ k = m0 / 2 ^ k + 1 := by
                rw [hm_eq, Nat.add_div_right _ (Nat.two_pow_pos k)]
              omega
            · simp [hkj]
          have hor : m = m0 ||| 2 ^ k := hm_eq.trans (nat_add_eq_or_of_and_eq_zero hdisj)
          refine ⟨m0, ih.2 fun j hj ↦ ?_, hm_eq.symm⟩
          have hj_m : m.testBit j = true := by
            rw [hor, Nat.testBit_or, hj, Bool.true_or]
          have hne_k : j ≠ k := fun hjk ↦ by
            have hf : m0.testBit j = false := by
              have htb := congrArg (fun x ↦ x.testBit j) hdisj
              simpa [Nat.testBit_and, Nat.testBit_two_pow, hjk.symm] using htb
            rw [hf] at hj; cases hj
          have hjm := hm j hj_m
          exact ⟨by omega, hjm.2⟩
        · left
          refine ih.2 fun j hj ↦ ?_
          have hjm := hm j hj
          have hne_k : j ≠ k := fun h ↦ hmk (h ▸ hj)
          exact ⟨by omega, hjm.2⟩
    · have hkf : rem.testBit k = false := Bool.eq_false_iff.2 hk
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk), ih]
      refine ⟨fun hm j hj ↦ ⟨Nat.lt_succ_of_lt (hm j hj).1, (hm j hj).2⟩, fun hm j hj ↦ ?_⟩
      have hjm := hm j hj
      have hne_k : j ≠ k := fun h ↦ by rw [← h, hjm.2] at hkf; cases hkf
      exact ⟨by omega, hjm.2⟩

theorem mem_submasks_of_subset {n : ℕ} {S R : Finset (Fin n)} (hSR : S ⊆ R) :
    finsetMask S ∈ submasks n (finsetMask R) := by
  rw [submasks, mem_submasksAux_iff]
  intro j hj
  rw [finsetMask, testBit_sum_pow2, decide_eq_true_eq] at hj
  rcases hj with ⟨i, hiS, rfl⟩
  exact ⟨i.2, (testBit_finsetMask R i).2 (hSR hiS)⟩

/-- Bitwise cardinality of the active bits `< n` in bitmask `m`. -/
@[expose] def maskPopcount (n m : ℕ) : ℕ :=
  Fin.foldl n (fun acc i ↦ if m.testBit i.1 then acc + 1 else acc) 0

theorem maskPopcount_def (n m : ℕ) :
    maskPopcount n m = Fin.foldl n (fun acc i ↦ if m.testBit i.1 then acc + 1 else acc) 0 := by
  rfl

@[simp] theorem maskPopcount_finsetMask {n : ℕ} (S : Finset (Fin n)) :
    maskPopcount n (finsetMask S) = #S := by
  unfold maskPopcount
  have hsum : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun acc (i : Fin k) ↦ if (finsetMask S).testBit i.1 then acc + 1 else acc) 0 =
      ∑ i : Fin k, if (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n) ∈ S then 1 else 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
      dsimp [Fin.castSucc, Fin.last]
      rw [ih (Nat.le_of_succ_le hk)]
      have hbit : (finsetMask S).testBit m = true ↔ (⟨m, hk⟩ : Fin n) ∈ S :=
        testBit_finsetMask S ⟨m, hk⟩
      by_cases hbm : (finsetMask S).testBit m = true
      · have hmS : (⟨m, hk⟩ : Fin n) ∈ S := hbit.1 hbm
        simp [hbm, hmS]
      · have hmS : (⟨m, hk⟩ : Fin n) ∉ S := fun hm ↦ hbm (hbit.2 hm)
        simp [hbm, hmS]
  rw [hsum n le_rfl]
  simp only [Finset.sum_boole, Nat.cast_id]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Internal tie cost `2 * ∑_{r < s, r ∈ m, s ∈ m} |50 - M r s|` of placing all items of `m` in one
bucket. -/
@[expose] def maskInternal (n : ℕ) (M : Fin n → Fin n → ℕ) (m : ℕ) : ℕ :=
  2 * foldUpperSum n fun r s ↦
    if m.testBit r.1 && m.testBit s.1 then natAbsDiff 50 (M r s) else 0

theorem maskInternal_def (n : ℕ) (M : Fin n → Fin n → ℕ) (m : ℕ) :
    maskInternal n M m = 2 * foldUpperSum n fun r s ↦
      if m.testBit r.1 && m.testBit s.1 then natAbsDiff 50 (M r s) else 0 := by rfl

/-- Cross-precedence cost `2 * ∑_{r ∈ p, s ∈ b} (100 - M r s)` of placing every item in `p`
strictly ahead of every item in `b`. -/
@[expose] def maskCross (n : ℕ) (M : Fin n → Fin n → ℕ) (p b : ℕ) : ℕ :=
  2 * foldSum n fun r ↦ foldSum n fun s ↦
    if p.testBit r.1 && b.testBit s.1 then 100 - M r s else 0

theorem maskCross_def (n : ℕ) (M : Fin n → Fin n → ℕ) (p b : ℕ) :
    maskCross n M p b = 2 * foldSum n fun r ↦ foldSum n fun s ↦
      if p.testBit r.1 && b.testBit s.1 then 100 - M r s else 0 := by rfl

/-- Pairwise lower bound `2 * ∑_{r < s, r, s ∈ m} min(|50 - M r s|, M r s, 100 - M r s)`. -/
@[expose] def maskPairLB (n : ℕ) (M : Fin n → Fin n → ℕ) (m : ℕ) : ℕ :=
  2 * foldUpperSum n fun r s ↦
    if m.testBit r.1 && m.testBit s.1 then
      min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s))
    else 0

theorem maskPairLB_def (n : ℕ) (M : Fin n → Fin n → ℕ) (m : ℕ) :
    maskPairLB n M m = 2 * foldUpperSum n fun r s ↦
      if m.testBit r.1 && m.testBit s.1 then
        min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s))
      else 0 := by rfl

lemma maskInternal_finsetMask {n : ℕ} (M : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    maskInternal n M (finsetMask S) =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if r ∈ S ∧ s ∈ S then natAbsDiff 50 (M r s) else 0 := by
  rw [maskInternal, foldUpperSum_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : r ∈ S ∧ s ∈ S
  · simp [h, testBit_finsetMask]
  · have hf : ((finsetMask S).testBit r.1 && (finsetMask S).testBit s.1) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, testBit_finsetMask, testBit_finsetMask]
      exact h
    simp [h, hf]

lemma maskCross_finsetMask {n : ℕ} (M : Fin n → Fin n → ℕ) (P B : Finset (Fin n)) :
    maskCross n M (finsetMask P) (finsetMask B) =
      2 * ∑ r : Fin n, ∑ s : Fin n, if r ∈ P ∧ s ∈ B then 100 - M r s else 0 := by
  rw [maskCross, foldSum_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [foldSum_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : r ∈ P ∧ s ∈ B
  · simp [h, testBit_finsetMask]
  · have hf : ((finsetMask P).testBit r.1 && (finsetMask B).testBit s.1) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, testBit_finsetMask, testBit_finsetMask]
      exact h
    simp [h, hf]

lemma maskPairLB_finsetMask {n : ℕ} (M : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    maskPairLB n M (finsetMask S) =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if r ∈ S ∧ s ∈ S then min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s)) else 0 := by
  rw [maskPairLB, foldUpperSum_eq]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : r ∈ S ∧ s ∈ S
  · simp [h, testBit_finsetMask]
  · have hf : ((finsetMask S).testBit r.1 && (finsetMask S).testBit s.1) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, testBit_finsetMask, testBit_finsetMask]
      exact h
    simp [h, hf]

/-! ### Prefix-Suffix Cost Decomposition and Pairwise Lower Bounds -/

private def pairCost {n : ℕ} (M : Fin n → Fin n → ℕ) (idx : Fin n → ℕ) (r s : Fin n) : ℕ :=
  if idx r < idx s then 100 - M r s
  else if idx r = idx s then natAbsDiff 50 (M r s)
  else M r s

private lemma pairCost_symm_add {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (idx : Fin n → ℕ) {r s : Fin n} (hrs : r ≠ s) :
    (if idx r < idx s then 100 - M r s else 0) + (if idx s < idx r then 100 - M s r else 0) =
      if idx r < idx s then 100 - M r s
      else if idx r = idx s then 0
      else M r s := by
  have hsum := hM.add_symm hrs
  have hle1 := hM.le_hundred r s
  rcases lt_trichotomy (idx r) (idx s) with hlt | heq | hgt
  · have hn : ¬ idx s < idx r := not_lt.2 hlt.le
    simp [hlt, hn]
  · simp [heq]
  · have hn : ¬ idx r < idx s := not_lt.2 hgt.le
    have hne : idx r ≠ idx s := hgt.ne'
    simp only [hn, ↓reduceIte, hgt, hne, zero_add]
    omega

private lemma pairCost_symm {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (idx : Fin n → ℕ) {r s : Fin n} (hrs : r ≠ s) :
    pairCost M idx r s = pairCost M idx s r := by
  have hsum := hM.add_symm hrs
  have hle1 := hM.le_hundred r s
  have hle2 := hM.le_hundred s r
  have had : natAbsDiff 50 (M r s) = natAbsDiff 50 (M s r) := natAbsDiff_fifty_symm hsum
  unfold pairCost
  rcases lt_trichotomy (idx r) (idx s) with hlt | heq | hgt
  · have hn1 : ¬ idx s < idx r := not_lt.2 hlt.le
    have hn2 : idx s ≠ idx r := hlt.ne'
    simp only [hlt, ↓reduceIte, hn1, hn2]
    omega
  · simp [heq, had]
  · have hn1 : ¬ idx r < idx s := not_lt.2 hgt.le
    have hn2 : idx r ≠ idx s := hgt.ne'
    simp only [hn1, ↓reduceIte, hn2, hgt]
    omega

private lemma pairCost_ge_min {n : ℕ} (M : Fin n → Fin n → ℕ) (idx : Fin n → ℕ) (r s : Fin n) :
    min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s)) ≤ pairCost M idx r s := by
  unfold pairCost
  split_ifs <;> omega

private lemma sum_full_eq_upper_add_lower {m : ℕ} (f : Fin m → Fin m → ℕ) (hf : ∀ r, f r r = 0) :
    (∑ r : Fin m, ∑ s : Fin m, f r s) =
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (r < ·), f r s) +
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (· < r), f r s) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdisj : Disjoint (Finset.univ.filter (r < ·)) (Finset.univ.filter (· < r)) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Finset.univ.filter (r < ·) ∪ Finset.univ.filter (· < r) = Finset.univ.erase r := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, ne_eq]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
  rw [← Finset.sum_union hdisj, hunion, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    hf r, zero_add]

private lemma sum_lower_swap {m : ℕ} (f : Fin m → Fin m → ℕ) :
    (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (· < r), f r s) =
      ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (r < ·), f s r := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin m, Fin m))
    (fun p hp ↦ by simpa using hp)
    (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h ↦ by
      simp only [Sigma.mk.injEq] at h
      have hd : b = d := h.1; subst hd
      have hc : a = c := eq_of_heq h.2; subst hc; rfl)
    (fun q hq ↦ ⟨(⟨q.2, q.1⟩ : Σ _ : Fin m, Fin m), by simpa using hq, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_upper_filter_eq_offDiag {m : ℕ} (g : Fin m → Fin m → ℕ)
    (hsym : ∀ r s : Fin m, r ≠ s → g r s = g s r) :
    2 * (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (r < ·), g r s) =
      ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, g r s := by
  have hsplit : (∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, g r s) =
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (r < ·), g r s) +
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (· < r), g r s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdisj : Disjoint (Finset.univ.filter (r < ·)) (Finset.univ.filter (· < r)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion :
        Finset.univ.filter (r < ·) ∪ Finset.univ.filter (· < r) = Finset.univ.erase r := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true, ne_eq]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun hne ↦ (lt_or_gt_of_ne hne).symm⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hswap : (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (· < r), g r s) =
      ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (r < ·), g r s := by
    rw [sum_lower_swap]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    exact hsym s r (ne_of_lt (Finset.mem_filter.1 hs).2).symm
  rw [hsplit, hswap, Nat.two_mul]

private lemma natCostOfIdx_eq_offDiag {m : ℕ} {M : Fin m → Fin m → ℕ} (hM : IsNatPairOrder M)
    (idx : Fin m → ℕ) :
    natCostOfIdx m M idx = ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, pairCost M idx r s := by
  rw [natCostOfIdx_def, foldUpperSum_eq]
  simpa only [pairCost] using sum_upper_filter_eq_offDiag (pairCost M idx) fun _ _ hrs ↦
    pairCost_symm hM idx hrs

/-- Decomposes `natCostOfIdx` of a bucket order `B` as a sum of per-bucket internal tie costs plus
preceding-to-bucket cross costs. -/
theorem natCostOfIdx_eq_prefix_sum {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) :
    natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
      ∑ u : Fin B.numBuckets,
        (maskInternal n M (finsetMask (B.buckets u)) +
         maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
           (finsetMask (B.buckets u))) := by
  classical
  let idx : Fin n → ℕ := fun r ↦ (B.bucketIdx r : ℕ)
  rw [natCostOfIdx_def, foldUpperSum_eq]
  have hpart_int : (∑ u : Fin B.numBuckets, maskInternal n M (finsetMask (B.buckets u))) =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if idx r = idx s then natAbsDiff 50 (M r s) else 0 := by
    simp_rw [maskInternal_finsetMask, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases heq : B.bucketIdx r = B.bucketIdx s
    · have hidx : idx r = idx s := congrArg Fin.val heq
      rw [ite_eq_left_iff.2 fun h ↦ absurd hidx h]
      rw [Finset.sum_eq_single (B.bucketIdx r)]
      · have hs : s ∈ B.buckets (B.bucketIdx r) :=
          (B.mem_buckets_iff_bucketIdx_eq s (B.bucketIdx r)).2 heq.symm
        simp [B.mem_buckets_bucketIdx r, hs]
      · intro v _ hv
        have hrn : r ∉ B.buckets v := fun hrv ↦ hv ((B.mem_buckets_iff_bucketIdx_eq r v).1 hrv).symm
        simp [hrn]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hidx : idx r ≠ idx s := fun h ↦ heq (Fin.ext h)
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hidx]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hmem
      · have h1 := (B.mem_buckets_iff_bucketIdx_eq r v).1 hmem.1
        have h2 := (B.mem_buckets_iff_bucketIdx_eq s v).1 hmem.2
        exact absurd (h1.trans h2.symm) heq
      · rfl
  have hpart_cross : (∑ u : Fin B.numBuckets,
        maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
          (finsetMask (B.buckets u))) =
      2 * ∑ r : Fin n, ∑ s : Fin n, if idx r < idx s then 100 - M r s else 0 := by
    simp_rw [maskCross_finsetMask, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hlt : idx r < idx s
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hlt h]
      rw [Finset.sum_eq_single (B.bucketIdx s)]
      · have hrs : B.bucketIdx r < B.bucketIdx s := hlt
        simp [hrs, B.mem_buckets_bucketIdx s]
      · intro v _ hv
        have hsn : s ∉ B.buckets v := fun hsv ↦ hv ((B.mem_buckets_iff_bucketIdx_eq s v).1 hsv).symm
        simp [hsn]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hlt]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with hmem
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hvs := (B.mem_buckets_iff_bucketIdx_eq s v).1 hmem.2
        have hlt' : B.bucketIdx r < B.bucketIdx s := hvs.symm ▸ hmem.1
        exact absurd hlt' hlt
      · rfl
  have hsplit_upper : (∑ r : Fin n, ∑ s : Fin n, if idx r < idx s then 100 - M r s else 0) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        ((if idx r < idx s then 100 - M r s else 0) +
         (if idx s < idx r then 100 - M s r else 0)) := by
    rw [sum_full_eq_upper_add_lower _ fun r ↦ by simp, sum_lower_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, hpart_int, hpart_cross, hsplit_upper, ← Nat.mul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r ≠ s := ne_of_lt (Finset.mem_filter.1 hs).2
  dsimp [idx]
  rw [add_comm, pairCost_symm_add hM (fun x ↦ (B.bucketIdx x : ℕ)) hrs]
  rcases lt_trichotomy (B.bucketIdx r : ℕ) (B.bucketIdx s : ℕ) with hlt | heq | hgt
  · have hn1 : ¬ (B.bucketIdx r : ℕ) = (B.bucketIdx s : ℕ) := hlt.ne
    have hn2 :
        (if (B.bucketIdx r : ℕ) = (B.bucketIdx s : ℕ) then natAbsDiff 50 (M r s) else 0) = 0 :=
      ite_eq_right_iff.2 fun h ↦ absurd h hn1
    simp [hlt, hn2]
  · simp [heq]
  · have hlt' : ¬ (B.bucketIdx r : ℕ) < (B.bucketIdx s : ℕ) := not_lt.2 hgt.le
    have hne : (B.bucketIdx r : ℕ) ≠ (B.bucketIdx s : ℕ) := hgt.ne'
    simp [hlt', hne]

private lemma maskPairLB_le_natCostOfIdx {n k : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (R : Finset (Fin n)) (f : Fin k → Fin n) (hf : Function.Injective f)
    (himg : ∀ i : Fin k, f i ∈ R) (hcardR : #R = k) (idx : Fin k → ℕ) :
    maskPairLB n M (finsetMask R) ≤ natCostOfIdx k (fun i j ↦ M (f i) (f j)) idx := by
  classical
  have hbij : Finset.univ.image f = R := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact himg i
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin, hcardR]
  let g : Fin n → Fin n → ℕ := fun r s ↦
    if r ∈ R ∧ s ∈ R then min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s)) else 0
  have hgsym : ∀ r s : Fin n, r ≠ s → g r s = g s r := fun r s hrs ↦ by
    have hsum := hM.add_symm hrs
    dsimp [g]; by_cases hmem : r ∈ R ∧ s ∈ R
    · simp only [hmem, ↓reduceIte, and_self]
      have had : natAbsDiff 50 (M r s) = natAbsDiff 50 (M s r) := natAbsDiff_fifty_symm hsum
      omega
    · have hmem' : ¬(s ∈ R ∧ r ∈ R) := fun h ↦ hmem ⟨h.2, h.1⟩
      simp [hmem, hmem']
  have hpair_n : maskPairLB n M (finsetMask R) =
      ∑ r ∈ R, ∑ s ∈ R.erase r, min (natAbsDiff 50 (M r s)) (min (M r s) (100 - M r s)) := by
    rw [maskPairLB_finsetMask, sum_upper_filter_eq_offDiag g hgsym]
    have hfilt_outer : (∑ r ∈ Finset.univ.filter (· ∈ R), ∑ s ∈ Finset.univ.erase r, g r s) =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, g r s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ R
      · simp [hr]
      · simp only [hr, ↓reduceIte]; exact (Finset.sum_eq_zero fun s _ ↦ by simp [g, hr]).symm
    rw [← hfilt_outer]
    have houter_eq : Finset.univ.filter (· ∈ R) = R := by ext x; simp
    rw [houter_eq]
    refine Finset.sum_congr rfl fun r hrR ↦ ?_
    have hfilt_inner : (∑ s ∈ (Finset.univ.erase r).filter (· ∈ R), g r s) =
        ∑ s ∈ Finset.univ.erase r, g r s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ R <;> simp [g, hs]
    have hinner_eq : (Finset.univ.erase r).filter (· ∈ R) = R.erase r := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]; tauto
    rw [← hfilt_inner, hinner_eq]
    refine Finset.sum_congr rfl fun s hs' ↦ ?_
    simp [g, hrR, Finset.mem_of_mem_erase hs']
  have hsub_po : IsNatPairOrder (fun i j : Fin k ↦ M (f i) (f j)) :=
    isNatPairOrder_iff.2 ⟨fun i ↦ hM.diag (f i), fun i j ↦ hM.le_hundred (f i) (f j),
      fun _ _ hij ↦ hM.add_symm (fun h ↦ hij (hf h))⟩
  rw [hpair_n, natCostOfIdx_eq_offDiag hsub_po idx, ← hbij,
    Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have him_er : (Finset.univ.image f).erase (f i) = (Finset.univ.erase i).image f := by
    ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, j, rfl⟩; exact ⟨j, ⟨fun hji ↦ hne (congrArg f hji), trivial⟩, rfl⟩
    · rintro ⟨j, ⟨hne, _⟩, rfl⟩; exact ⟨fun heq ↦ hne (hf heq), j, rfl⟩
  rw [him_er, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  exact Finset.sum_le_sum fun j _ ↦ pairCost_ge_min (fun x y ↦ M (f x) (f y)) idx i j

/-- Suffix lower bound: after committing the first `k0` buckets `P`, the remaining bucket costs are
bounded below by `maskCross P R + maskPairLB R`. -/
theorem prefix_suffix_cost_ge {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (B : BucketOrder n) (k0 : ℕ) :
    (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
      (maskInternal n M (finsetMask (B.buckets u)) +
       maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
         (finsetMask (B.buckets u)))) ≥
    maskCross n M (finsetMask (Finset.univ.filter fun r ↦ (B.bucketIdx r : ℕ) < k0))
      (finsetMask (Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ))) +
    maskPairLB n M (finsetMask (Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ))) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun r ↦ (B.bucketIdx r : ℕ) < k0
  let R : Finset (Fin n) := Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ)
  let idx : Fin n → ℕ := fun r ↦ (B.bucketIdx r : ℕ)
  have hsplit_u : ∀ u : Fin B.numBuckets, k0 ≤ u.1 →
      maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
        (finsetMask (B.buckets u)) =
      maskCross n M (finsetMask P) (finsetMask (B.buckets u)) +
      maskCross n M (finsetMask (Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ) ∧
        B.bucketIdx r < u)) (finsetMask (B.buckets u)) := by
    intro u hu
    rw [maskCross_finsetMask, maskCross_finsetMask, maskCross_finsetMask, ← Nat.mul_add,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    by_cases hru : B.bucketIdx r < u <;> by_cases hsu : s ∈ B.buckets u <;>
      by_cases hrk : (B.bucketIdx r : ℕ) < k0
    · have hk0 : ¬ k0 ≤ (B.bucketIdx r : ℕ) := by omega
      simp [hru, hsu, hrk, hk0]
    · have hk0 : k0 ≤ (B.bucketIdx r : ℕ) := by omega
      simp [hru, hsu, hrk, hk0]
    · simp [hru, hsu, hrk]
    · simp [hru, hsu, hrk]
    · exact absurd (Nat.lt_of_lt_of_le hrk hu) hru
    · simp [hru, hsu, hrk]
    · simp [hru, hsu, hrk]
    · simp [hru, hsu, hrk]
  have hcross_PR : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        maskCross n M (finsetMask P) (finsetMask (B.buckets u))) =
      maskCross n M (finsetMask P) (finsetMask R) := by
    simp_rw [maskCross_finsetMask, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : r ∈ P ∧ s ∈ R
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hrs h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hrs
      rw [Finset.sum_eq_single (B.bucketIdx s)]
      · simp [hrs.1, B.mem_buckets_bucketIdx s]
      · intro v _ hv; split_ifs with hcond
        · exact absurd hcond.2 (fun hsv ↦ hv ((B.mem_buckets_iff_bucketIdx_eq s v).1 hsv).symm)
        · rfl
      · intro hv; exfalso; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrs.2⟩)
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hrs]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvk := (Finset.mem_filter.1 hv).2
      split_ifs with hcond
      · have hsv : (B.bucketIdx s : ℕ) = v.1 :=
          congrArg Fin.val ((B.mem_buckets_iff_bucketIdx_eq s v).1 hcond.2)
        exact absurd ⟨hcond.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsv ▸ hvk⟩⟩ hrs
      · rfl
  have hrem_int : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        maskInternal n M (finsetMask (B.buckets u))) =
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if r ∈ R ∧ s ∈ R ∧ idx r = idx s then natAbsDiff 50 (M r s) else 0 := by
    simp_rw [maskInternal_finsetMask, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hcond : r ∈ R ∧ s ∈ R ∧ idx r = idx s
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hcond h]
      have hrk : k0 ≤ (B.bucketIdx r : ℕ) := (Finset.mem_filter.1 hcond.1).2
      rw [Finset.sum_eq_single (B.bucketIdx r)]
      · have hs' : s ∈ B.buckets (B.bucketIdx r) :=
          (B.mem_buckets_iff_bucketIdx_eq s (B.bucketIdx r)).2 (Fin.ext hcond.2.2).symm
        simp [B.mem_buckets_bucketIdx r, hs']
      · intro v _ hv; split_ifs with hcond'
        · exact absurd ((B.mem_buckets_iff_bucketIdx_eq r v).1 hcond'.1).symm hv
        · rfl
      · intro hv; exfalso; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrk⟩)
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvk := (Finset.mem_filter.1 hv).2
      split_ifs with hmem
      · have hrv := (B.mem_buckets_iff_bucketIdx_eq r v).1 hmem.1
        have hsv := (B.mem_buckets_iff_bucketIdx_eq s v).1 hmem.2
        have hrR : r ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hrv]; exact hvk⟩
        have hsR : s ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hsv]; exact hvk⟩
        exact absurd ⟨hrR, hsR, congrArg Fin.val (hrv.trans hsv.symm)⟩ hcond
      · rfl
  have hrem_cross : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        maskCross n M (finsetMask (Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ) ∧
          B.bucketIdx r < u)) (finsetMask (B.buckets u))) =
      2 * ∑ r : Fin n, ∑ s : Fin n,
        if r ∈ R ∧ s ∈ R ∧ idx r < idx s then 100 - M r s else 0 := by
    simp_rw [maskCross_finsetMask, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hcond : r ∈ R ∧ s ∈ R ∧ idx r < idx s
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hcond h]
      have hsk : k0 ≤ (B.bucketIdx s : ℕ) := (Finset.mem_filter.1 hcond.2.1).2
      have hrk : k0 ≤ (B.bucketIdx r : ℕ) := (Finset.mem_filter.1 hcond.1).2
      rw [Finset.sum_eq_single (B.bucketIdx s)]
      · have hrs : B.bucketIdx r < B.bucketIdx s := hcond.2.2
        simp [hrk, hrs, B.mem_buckets_bucketIdx s]
      · intro v _ hv; split_ifs with hcond'
        · exact absurd ((B.mem_buckets_iff_bucketIdx_eq s v).1 hcond'.2).symm hv
        · rfl
      · intro hv; exfalso; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsk⟩)
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvk := (Finset.mem_filter.1 hv).2
      split_ifs with hmem
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hsv := (B.mem_buckets_iff_bucketIdx_eq s v).1 hmem.2
        have hrR : r ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem.1.1⟩
        have hsR : s ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hsv]; exact hvk⟩
        have hlt : idx r < idx s := by dsimp [idx]; rw [hsv]; exact hmem.1.2
        exact absurd ⟨hrR, hsR, hlt⟩ hcond
      · rfl
  have hrem_cross_upper :
      (∑ r : Fin n, ∑ s : Fin n, if r ∈ R ∧ s ∈ R ∧ idx r < idx s then 100 - M r s else 0) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if r ∈ R ∧ s ∈ R then
          (if idx r < idx s then 100 - M r s else 0) +
          (if idx s < idx r then 100 - M s r else 0)
        else 0 := by
    rw [sum_full_eq_upper_add_lower _ fun r ↦ by simp, sum_lower_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hr : r ∈ R <;> by_cases hs : s ∈ R <;> simp [hr, hs]
  have hsum_eq : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        (maskInternal n M (finsetMask (B.buckets u)) +
         maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
           (finsetMask (B.buckets u)))) =
      maskCross n M (finsetMask P) (finsetMask R) +
      2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
        if r ∈ R ∧ s ∈ R then pairCost M idx r s else 0 := by
    have h1 : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
        maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
          (finsetMask (B.buckets u))) =
        maskCross n M (finsetMask P) (finsetMask R) +
        2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
          if r ∈ R ∧ s ∈ R then
            (if idx r < idx s then 100 - M r s else 0) +
            (if idx s < idx r then 100 - M s r else 0)
          else 0 := by
      have hrw : (∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
          maskCross n M (finsetMask (Finset.univ.filter fun r ↦ B.bucketIdx r < u))
            (finsetMask (B.buckets u))) =
          ∑ u ∈ Finset.univ.filter fun u : Fin B.numBuckets ↦ k0 ≤ u.1,
            (maskCross n M (finsetMask P) (finsetMask (B.buckets u)) +
             maskCross n M (finsetMask (Finset.univ.filter fun r ↦ k0 ≤ (B.bucketIdx r : ℕ) ∧
               B.bucketIdx r < u)) (finsetMask (B.buckets u))) :=
        Finset.sum_congr rfl fun u hu ↦ hsplit_u u (Finset.mem_filter.1 hu).2
      rw [hrw, Finset.sum_add_distrib, hcross_PR, hrem_cross, hrem_cross_upper]
    rw [Finset.sum_add_distrib, h1, hrem_int, add_left_comm, ← Nat.mul_add,
      ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r ≠ s := ne_of_lt (Finset.mem_filter.1 hs).2
    by_cases hR : r ∈ R ∧ s ∈ R
    · simp only [hR, true_and, ↓reduceIte]
      rw [pairCost_symm_add hM idx hrs]; unfold pairCost
      rcases lt_trichotomy (idx r) (idx s) with hlt | heq | hgt
      · have hn1 : ¬ idx r = idx s := hlt.ne
        have hn2 : (if idx r = idx s then natAbsDiff 50 (M r s) else 0) = 0 :=
          ite_eq_right_iff.2 fun h ↦ absurd h hn1
        simp [hlt, hn2]
      · simp [heq]
      · have hlt' : ¬ idx r < idx s := not_lt.2 hgt.le
        have hne : idx r ≠ idx s := hgt.ne'
        simp [hlt', hne]
    · have hf1 : ¬(r ∈ R ∧ s ∈ R ∧ idx r = idx s) := fun h ↦ hR ⟨h.1, h.2.1⟩
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hf1), ite_eq_right_iff.2 (fun h ↦ absurd h hR),
        ite_eq_right_iff.2 (fun h ↦ absurd h hR)]
  rw [hsum_eq, maskPairLB_finsetMask]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs
  · exact pairCost_ge_min M idx r s
  · exact le_rfl

/-! ### Submatrix Restriction and TCU-`k` Exact Tail-Dual Verifiers -/

/-- Exact submatrix of `M : Fin n → Fin n → ℕ` induced by `f : Fin k → Fin n`. -/
@[expose] def subMatrix {n k : ℕ} (M : Fin n → Fin n → ℕ) (f : Fin k → Fin n) :
    Fin k → Fin k → ℕ :=
  fun i j ↦ M (f i) (f j)

private lemma isNatPairOrder_subMatrix {n k : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    {f : Fin k → Fin n} (hf : Function.Injective f) : IsNatPairOrder (subMatrix M f) :=
  isNatPairOrder_iff.2 ⟨fun i ↦ hM.diag (f i), fun i j ↦ hM.le_hundred (f i) (f j),
    fun _ _ hij ↦ hM.add_symm (fun h ↦ hij (hf h))⟩

private lemma obopDist_bucketOrder_tcu_eq {n k : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {B : BucketOrder n} (htail : B.HasTailSize k) :
    let hpos : 0 < B.numBuckets := (BucketOrder.hasTailSize_iff.1 htail).1
    let T := B.lastBucket hpos
    let R := Finset.univ.filter fun r : Fin n ↦ r ∉ T
    ∀ (f : Fin k → Fin n), Function.Injective f → (∀ i : Fin k, f i ∈ R) →
      natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
        maskInternal n M (finsetMask T) + maskCross n M (finsetMask R) (finsetMask T) +
        natCostOfIdx k (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) := by
  classical
  intro hpos T R f hf himg
  have hcardT : #T = n - k := (BucketOrder.hasTailSize_iff.1 htail).2
  have hkn : k ≤ n := by
    by_contra hlt; have h0 : n - k = 0 := by omega
    rw [h0] at hcardT
    have hne : T.Nonempty := by
      simpa [T, BucketOrder.lastBucket_def] using
        B.nonempty_bucket ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩
    exact absurd hcardT (Finset.card_pos.2 hne).ne'
  have hcardR : #R = k := by
    have hdisj : Disjoint R T :=
      Finset.disjoint_left.2 fun _ hx hxT ↦ (Finset.mem_filter.1 hx).2 hxT
    have hunion : R ∪ T = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R]; tauto
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hcardT] at htot
    omega
  have hbij : Finset.univ.image f = R := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact himg i
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin, hcardR]
  let idx : Fin n → ℕ := fun r ↦ (B.bucketIdx r : ℕ)
  have hR_filt : R = Finset.univ.filter fun r ↦ idx r < B.numBuckets - 1 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, T,
      BucketOrder.mem_lastBucket_iff, idx]
    have hlt := (B.bucketIdx r).2; omega
  rw [natCostOfIdx_eq_offDiag hM idx,
    natCostOfIdx_eq_offDiag (isNatPairOrder_subMatrix hM hf) (fun i ↦ idx (f i))]
  have hk_sum : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairCost (subMatrix M f)
      (fun x ↦ idx (f x)) i j) =
      ∑ r ∈ R, ∑ s ∈ R.erase r, pairCost M idx r s := by
    rw [← hbij, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have him_erase : (Finset.univ.image f).erase (f i) = (Finset.univ.erase i).image f := by
      ext y; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, j, hj⟩; exact ⟨j, ⟨fun hji ↦ hne (hj ▸ congrArg f hji), trivial⟩, hj⟩
      · rintro ⟨j, ⟨hne, _⟩, hj⟩; exact ⟨fun heq ↦ hne (hf (hj.trans heq)), j, hj⟩
    rw [him_erase, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]; rfl
  have hT_int : maskInternal n M (finsetMask T) =
      ∑ r ∈ T, ∑ s ∈ T.erase r, pairCost M idx r s := by
    rw [maskInternal_finsetMask]
    have hpcT : ∀ r ∈ T, ∀ s ∈ T, pairCost M idx r s = natAbsDiff 50 (M r s) := fun r hr s hs ↦ by
      have hr' := (B.mem_lastBucket_iff hpos r).1 hr
      have hs' := (B.mem_lastBucket_iff hpos s).1 hs
      have hidx : idx r = idx s := by dsimp [idx]; omega
      simp [pairCost, hidx]
    let tfn : Fin n → Fin n → ℕ := fun r s ↦ if r ∈ T ∧ s ∈ T then natAbsDiff 50 (M r s) else 0
    have htsym : ∀ r s : Fin n, r ≠ s → tfn r s = tfn s r := fun r s hrs ↦ by
      have hsum := hM.add_symm hrs
      dsimp [tfn]; by_cases hm : r ∈ T ∧ s ∈ T
      · simp only [hm, ↓reduceIte, and_self]; exact natAbsDiff_fifty_symm hsum
      · have hm' : ¬(s ∈ T ∧ r ∈ T) := fun h ↦ hm ⟨h.2, h.1⟩
        simp [hm, hm']
    rw [← (sum_upper_filter_eq_offDiag tfn htsym).symm]
    have hfilt_outer : (∑ r ∈ Finset.univ.filter (· ∈ T), ∑ s ∈ Finset.univ.erase r, tfn r s) =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, tfn r s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ T
      · simp [hr]
      · simp only [hr, ↓reduceIte]; exact (Finset.sum_eq_zero fun s _ ↦ by simp [tfn, hr]).symm
    rw [← hfilt_outer]
    have houter_eq : Finset.univ.filter (· ∈ T) = T := by ext x; simp
    rw [houter_eq]
    refine Finset.sum_congr rfl fun r hrT ↦ ?_
    have hfilt_inner : (∑ s ∈ (Finset.univ.erase r).filter (· ∈ T), tfn r s) =
        ∑ s ∈ Finset.univ.erase r, tfn r s := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs' : s ∈ T <;> simp [tfn, hs']
    have hinner_eq : (Finset.univ.erase r).filter (· ∈ T) = T.erase r := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]; tauto
    rw [← hfilt_inner, hinner_eq]
    refine Finset.sum_congr rfl fun s hs' ↦ ?_
    have hsT : s ∈ T := Finset.mem_of_mem_erase hs'
    simp [tfn, hrT, hsT, hpcT r hrT s hsT]
  have hRT_cross : maskCross n M (finsetMask R) (finsetMask T) =
      (∑ r ∈ R, ∑ s ∈ T, pairCost M idx r s) + (∑ r ∈ T, ∑ s ∈ R, pairCost M idx r s) := by
    rw [maskCross_finsetMask]
    have hpcRT : ∀ r ∈ R, ∀ s ∈ T, pairCost M idx r s = 100 - M r s := fun r hr s hs ↦ by
      have hr' : idx r < B.numBuckets - 1 := by
        rw [hR_filt, Finset.mem_filter] at hr; exact hr.2
      have hs' : idx s + 1 = B.numBuckets := (B.mem_lastBucket_iff hpos s).1 hs
      have hlt : idx r < idx s := by omega
      simp [pairCost, hlt]
    have hpcTR : ∀ r ∈ T, ∀ s ∈ R, pairCost M idx r s = 100 - M s r := fun r hr s hs ↦ by
      have hne : r ≠ s := fun h ↦ (Finset.mem_filter.1 hs).2 (h ▸ hr)
      rw [pairCost_symm hM idx hne, hpcRT s hs r hr]
    have h1 : (∑ r ∈ R, ∑ s ∈ T, pairCost M idx r s) = ∑ r ∈ R, ∑ s ∈ T, (100 - M r s) :=
      Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ hpcRT r hr s hs
    have h2 : (∑ r ∈ T, ∑ s ∈ R, pairCost M idx r s) = ∑ r ∈ T, ∑ s ∈ R, (100 - M s r) :=
      Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ hpcTR r hr s hs
    rw [h1, h2, Finset.sum_comm (s := T) (t := R), ← Nat.two_mul]
    congr 1
    have hfilt_outer : (∑ r ∈ Finset.univ.filter (· ∈ R), ∑ s : Fin n,
          if r ∈ R ∧ s ∈ T then 100 - M r s else 0) =
        ∑ r : Fin n, ∑ s : Fin n, if r ∈ R ∧ s ∈ T then 100 - M r s else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ R
      · simp [hr]
      · simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [← hfilt_outer]
    have houter_eq : Finset.univ.filter (· ∈ R) = R := by ext x; simp
    rw [houter_eq]
    refine Finset.sum_congr rfl fun r hrR ↦ ?_
    have hfilt_inner : (∑ s ∈ Finset.univ.filter (· ∈ T),
          if r ∈ R ∧ s ∈ T then 100 - M r s else 0) =
        ∑ s : Fin n, if r ∈ R ∧ s ∈ T then 100 - M r s else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ T <;> simp [hs]
    have hinner_eq : Finset.univ.filter (· ∈ T) = T := by ext y; simp
    rw [← hfilt_inner, hinner_eq]
    refine Finset.sum_congr rfl fun s hsT ↦ ?_
    simp [hrR, hsT]
  rw [hk_sum, hT_int, hRT_cross]
  have hdisj : Disjoint R T := Finset.disjoint_left.2 fun _ hx hxT ↦ (Finset.mem_filter.1 hx).2 hxT
  have hunion : R ∪ T = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R]; tauto
  have hinner : ∀ r : Fin n, (∑ s ∈ Finset.univ.erase r, pairCost M idx r s) =
      (∑ s ∈ R.erase r, pairCost M idx r s) + (∑ s ∈ T.erase r, pairCost M idx r s) := fun r ↦ by
    have hdisj_er : Disjoint (R.erase r) (T.erase r) :=
      Finset.disjoint_left.2 fun s hs1 hs2 ↦
        Finset.disjoint_left.1 hdisj (Finset.mem_of_mem_erase hs1) (Finset.mem_of_mem_erase hs2)
    rw [← Finset.sum_union hdisj_er]; congr 1; ext s
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    have hmem : s ∈ R ∨ s ∈ T := by rw [← Finset.mem_union, hunion]; exact Finset.mem_univ s
    tauto
  simp_rw [hinner, Finset.sum_add_distrib]
  have houter : ∀ h : Fin n → ℕ, (∑ r : Fin n, h r) = (∑ r ∈ R, h r) + (∑ r ∈ T, h r) := fun h ↦ by
    rw [← hunion, Finset.sum_union hdisj]
  rw [houter (fun r ↦ ∑ s ∈ R.erase r, pairCost M idx r s),
    houter (fun r ↦ ∑ s ∈ T.erase r, pairCost M idx r s)]
  have hRT_er : (∑ r ∈ R, ∑ s ∈ T.erase r, pairCost M idx r s) =
      ∑ r ∈ R, ∑ s ∈ T, pairCost M idx r s :=
    Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr
      (Finset.erase_eq_of_notMem fun h ↦ Finset.disjoint_left.1 hdisj hr h) fun _ _ ↦ rfl
  have hTR_er : (∑ r ∈ T, ∑ s ∈ R.erase r, pairCost M idx r s) =
      ∑ r ∈ T, ∑ s ∈ R, pairCost M idx r s :=
    Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr
      (Finset.erase_eq_of_notMem fun h ↦ Finset.disjoint_right.1 hdisj hr h) fun _ _ ↦ rfl
  rw [hRT_er, hTR_er]; omega

/-- Ordered enumeration of items present in bitmask `m`. -/
@[expose] def maskItems (n : ℕ) (m : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ m.testBit i.1

private lemma mem_maskItems_iff {n : ℕ} (m : ℕ) (i : Fin n) :
    i ∈ maskItems n m ↔ m.testBit i.1 = true := by
  simp [maskItems]

private lemma nodup_maskItems {n : ℕ} (m : ℕ) : (maskItems n m).Nodup :=
  (List.nodup_finRange n).filter _

private lemma length_maskItems_finsetMask {n : ℕ} (S : Finset (Fin n)) :
    (maskItems n (finsetMask S)).length = #S := by
  have hmem : ∀ i : Fin n, i ∈ maskItems n (finsetMask S) ↔ i ∈ S := fun i ↦ by
    rw [mem_maskItems_iff, testBit_finsetMask]
  have h1 : (maskItems n (finsetMask S)).toFinset = S := by ext i; simpa using hmem i
  rw [← List.toFinset_card_of_nodup (nodup_maskItems (finsetMask S)), h1]

/-- Tail-submatrix dual certificate check: validates that for every mask of `n - k` items, either
`maskInternal + maskCross + maskPairLB ≥ target` OR an explicit `(k × k)` submatrix dual
certificate `(comps, trans)` certifies `maskInternal + maskCross + subTarget ≥ target`. -/
@[expose] def checkTCUTailsWithDuals {n k : ℕ} (M : Fin n → Fin n → ℕ) (target : ℤ)
    (certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ))) : Bool :=
  (submasks n (2 ^ n - 1)).all fun tmask ↦
    if maskPopcount n tmask != n - k then true
    else
      let rmask := (2 ^ n - 1) - tmask
      let base : ℤ := ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ)
      if decide (target ≤ base + (maskPairLB n M rmask : ℤ)) then true
      else
        let upperList := maskItems n rmask
        if hlen : upperList.length = k then
          let f : Fin k → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
          match certs.find? fun e ↦ e.1 == tmask with
          | some (_, comps, ctrans) => checkDual (subMatrix M f) comps ctrans (target - base)
          | none => false
        else false

theorem checkTCUTailsWithDuals_def {n k : ℕ} (M : Fin n → Fin n → ℕ) (target : ℤ)
    (certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ))) :
    checkTCUTailsWithDuals M target certs =
      (submasks n (2 ^ n - 1)).all fun tmask ↦
        if maskPopcount n tmask != n - k then true else
          let rmask := (2 ^ n - 1) - tmask
          let base : ℤ := ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ)
          if decide (target ≤ base + (maskPairLB n M rmask : ℤ)) then true else
            let upperList := maskItems n rmask
            if hlen : upperList.length = k then
              let f : Fin k → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
              match certs.find? fun e ↦ e.1 == tmask with
              | some (_, cs, ts) => checkDual (subMatrix M f) cs ts (target - base)
              | none => false
            else false := by rfl

private lemma tcu_subOrder_ge_of_checkDual {n k : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {B : BucketOrder n} (htail : B.HasTailSize k)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (himg : ∀ i : Fin k, f i ∈ Finset.univ.filter fun r : Fin n ↦
      r ∉ B.lastBucket (BucketOrder.hasTailSize_iff.1 htail).1)
    (hcardR : #(Finset.univ.filter fun r : Fin n ↦
      r ∉ B.lastBucket (BucketOrder.hasTailSize_iff.1 htail).1) = k)
    {comps : List (Fin k × Fin k × ℕ)} {ctrans : List (Fin k × Fin k × Fin k × ℕ)}
    {subTar : ℤ} (hdual : checkDual (subMatrix M f) comps ctrans subTar = true) :
    subTar ≤ (natCostOfIdx k (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) : ℤ) := by
  classical
  have hpos := (BucketOrder.hasTailSize_iff.1 htail).1
  let T := B.lastBucket hpos
  let R := Finset.univ.filter fun r : Fin n ↦ r ∉ T
  have hbij : Finset.univ.image f = R := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact himg i
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin, hcardR]
  by_cases hp2 : 2 ≤ B.numBuckets
  · let idx_sub : Fin k → Fin (B.numBuckets - 1) := fun i ↦
      ⟨(B.bucketIdx (f i)).1, by
        have hnot := (Finset.mem_filter.1 (himg i)).2
        rw [B.mem_lastBucket_iff hpos] at hnot
        have hlt := (B.bucketIdx (f i)).2
        omega⟩
    have hsurj : Function.Surjective idx_sub := by
      intro u
      rcases B.nonempty_bucket ⟨u.1, by omega⟩ with ⟨r, hr⟩
      have hr_idx : B.bucketIdx r = ⟨u.1, by omega⟩ := (B.mem_buckets_iff_bucketIdx_eq r _).1 hr
      have hrR : r ∈ R := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ r, ?_⟩
        rw [B.mem_lastBucket_iff hpos, hr_idx]; dsimp; omega
      rw [← hbij, Finset.mem_image] at hrR
      rcases hrR with ⟨i, _, rfl⟩
      exact ⟨i, Fin.ext (by simp [idx_sub, hr_idx])⟩
    let B_sub := BucketOrder.ofSurjective idx_sub hsurj
    have hsub_ge := obopDist_ge_of_checkDual (isNatPairOrder_subMatrix hM hf) comps ctrans subTar
      hdual B_sub
    rw [obopDist_ofSurjective_scaledMatrix (isNatPairOrder_subMatrix hM hf) idx_sub hsurj,
      div_le_div_iff_of_pos_right (by norm_num)] at hsub_ge
    have hval_eq : (fun i : Fin k ↦ (idx_sub i : ℕ)) = fun i ↦ (B.bucketIdx (f i) : ℕ) := rfl
    rw [hval_eq] at hsub_ge
    exact_mod_cast hsub_ge
  · have hp1 : B.numBuckets = 1 := by omega
    have hT_eq : T = Finset.univ := by
      ext r; simp only [T, BucketOrder.mem_lastBucket_iff, Finset.mem_univ, iff_true]
      have hlt := (B.bucketIdx r).2; omega
    have hR_empty : R = ∅ := by
      ext r; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      rw [hT_eq]; exact Finset.mem_univ r
    have hR_zero : #R = 0 := by rw [hR_empty, Finset.card_empty]
    have hk0 : k = 0 := hcardR.symm.trans hR_zero
    subst hk0
    have hcost0 : natCostOfIdx 0 (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) = 0 := by
      simp [natCostOfIdx_def, foldUpperSum_eq]
    rw [hcost0]
    exact checkDual_zero_nonpos (subMatrix M f) comps ctrans subTar hdual

/-- Soundness of `checkTCUTailsWithDuals`: every bucket order `B : BucketOrder n` with
`B.HasTailSize k` (`1 ≤ k`) satisfies `target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)`. -/
theorem tcu_obopDist_ge_of_checkTCUTailsWithDuals {n k : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) (target : ℤ)
    (certs : List (ℕ × List (Fin k × Fin k × ℕ) × List (Fin k × Fin k × Fin k × ℕ)))
    (hc : checkTCUTailsWithDuals M target certs = true)
    {B : BucketOrder n} (htail : B.HasTailSize k) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  classical
  rcases BucketOrder.hasTailSize_iff.1 htail with ⟨hpos, hcard⟩
  let T := B.lastBucket hpos
  let R := Finset.univ.filter fun r : Fin n ↦ r ∉ T
  let tmask := finsetMask T
  let rmask := finsetMask R
  have hmem : tmask ∈ submasks n (2 ^ n - 1) := by
    rw [← finsetMask_univ (n := n)]; exact mem_submasks_of_subset (Finset.subset_univ T)
  have hpop : maskPopcount n tmask = n - k := by rw [maskPopcount_finsetMask, hcard]
  have hdisj : Disjoint R T := Finset.disjoint_left.2 fun _ hx hxT ↦ (Finset.mem_filter.1 hx).2 hxT
  have hunion : R ∪ T = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R]; tauto
  have hrmask_eq : rmask = (2 ^ n - 1) - tmask := by
    have hadd := finsetMask_disjUnion R T hdisj
    rw [hunion, finsetMask_univ] at hadd; omega
  have hall := List.all_eq_true.1 hc tmask hmem
  dsimp only [checkTCUTailsWithDuals] at hall
  have hne_pop : (maskPopcount n tmask != n - k) = false := by simp [hpop]
  have hall1 : (if false = true then true
      else
        let rmask_1 := 2 ^ n - 1 - tmask;
        let base := ↑(maskInternal n M tmask + maskCross n M rmask_1 tmask);
        if decide (target ≤ base + ↑(maskPairLB n M rmask_1)) = true then true
        else
          let upperList := maskItems n rmask_1;
          if hlen : upperList.length = k then
            let f : Fin k → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm);
            match List.find? (fun e ↦ e.1 == tmask) certs with
            | some (_, comps, ctrans) => checkDual (subMatrix M f) comps ctrans (target - base)
            | none => false
          else false) = true := by rw [hne_pop] at hall; exact hall
  have hhall : (if decide (target ≤ ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ) +
        (maskPairLB n M rmask : ℤ)) then true
      else let upperList := maskItems n rmask
        if hlen : upperList.length = k then
          let f : Fin k → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
          match certs.find? fun e ↦ e.1 == tmask with
          | some (_, comps, ctrans) => checkDual (subMatrix M f) comps ctrans
              (target - ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ))
          | none => false
        else false) = true := by
    simpa only [← hrmask_eq, Bool.false_eq_true, ↓reduceIte] using hall1
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  have hkn : k ≤ n := by
    by_contra hlt; have h0 : n - k = 0 := by omega
    rw [h0] at hcard
    have hne : (B.lastBucket hpos).Nonempty := by
      simpa [BucketOrder.lastBucket_def] using
        B.nonempty_bucket ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩
    exact absurd hcard (Finset.card_pos.2 hne).ne'
  have hcardR : #R = k := by
    have hadd_c := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard] at hadd_c; omega
  have hlen : (maskItems n rmask).length = k := (length_maskItems_finsetMask R).trans hcardR
  let f : Fin k → Fin n := fun i ↦ (maskItems n rmask)[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
  have hf : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (nodup_maskItems rmask)).1 hij)
  have himg : ∀ i : Fin k, f i ∈ R := fun i ↦ by
    rw [← testBit_finsetMask, ← mem_maskItems_iff]; exact List.getElem_mem _
  have hcost_eq := obopDist_bucketOrder_tcu_eq hM htail f hf himg
  change natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
    maskInternal n M tmask + maskCross n M rmask tmask +
      natCostOfIdx k (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) at hcost_eq
  by_cases hpair : target ≤ ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ) +
      (maskPairLB n M rmask : ℤ)
  · have hpair_le := maskPairLB_le_natCostOfIdx hM R f hf himg hcardR
      (fun i ↦ (B.bucketIdx (f i) : ℕ))
    change maskPairLB n M rmask ≤
      natCostOfIdx k (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) at hpair_le
    have hfinal : target ≤ (natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) : ℤ) := by
      rw [hcost_eq]; omega
    exact_mod_cast hfinal
  · have hnd : ¬ decide (target ≤ ((maskInternal n M tmask + maskCross n M rmask tmask : ℕ) : ℤ) +
        (maskPairLB n M rmask : ℤ)) = true := fun h ↦ hpair (of_decide_eq_true h)
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnd), dite_eq_left hlen] at hhall
    cases hfind : certs.find? fun e ↦ e.1 == tmask with
    | none => simp [hfind] at hhall
    | some val =>
      rcases val with ⟨tm, comps, ctrans⟩
      simp only [hfind] at hhall
      have hsub := tcu_subOrder_ge_of_checkDual hM htail f hf himg hcardR hhall
      have hfinal : target ≤ (natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) : ℤ) := by
        rw [hcost_eq]; push_cast; omega
      exact_mod_cast hfinal

/-- Explicit 13-element list of all weak-order equivalence classes on `Fin 3`. -/
@[expose] def allWeakOrders3 : List (Fin 3 → ℕ) :=
  [ fun | 0 => 0 | 1 => 0 | 2 => 0,
    fun | 0 => 0 | 1 => 0 | 2 => 1,
    fun | 0 => 0 | 1 => 1 | 2 => 0,
    fun | 0 => 1 | 1 => 0 | 2 => 0,
    fun | 0 => 0 | 1 => 1 | 2 => 1,
    fun | 0 => 1 | 1 => 0 | 2 => 1,
    fun | 0 => 1 | 1 => 1 | 2 => 0,
    fun | 0 => 0 | 1 => 1 | 2 => 2,
    fun | 0 => 0 | 1 => 2 | 2 => 1,
    fun | 0 => 1 | 1 => 0 | 2 => 2,
    fun | 0 => 1 | 1 => 2 | 2 => 0,
    fun | 0 => 2 | 1 => 0 | 2 => 1,
    fun | 0 => 2 | 1 => 1 | 2 => 0 ]

private lemma idx_order_equiv_allWeakOrders3 (idx : Fin 3 → ℕ) :
    ∃ g ∈ allWeakOrders3,
      ∀ a b : Fin 3, (idx a < idx b ↔ g a < g b) ∧ (idx a = idx b ↔ g a = g b) := by
  have fin3_aux : ∀ g : Fin 3 → ℕ,
      ((idx 0 < idx 1 ↔ g 0 < g 1) ∧ (idx 0 = idx 1 ↔ g 0 = g 1)) →
      ((idx 0 < idx 2 ↔ g 0 < g 2) ∧ (idx 0 = idx 2 ↔ g 0 = g 2)) →
      ((idx 1 < idx 2 ↔ g 1 < g 2) ∧ (idx 1 = idx 2 ↔ g 1 = g 2)) →
      ∀ a b : Fin 3, (idx a < idx b ↔ g a < g b) ∧ (idx a = idx b ↔ g a = g b) := by
    intro g h01 h02 h12 a b
    fin_cases a <;> fin_cases b <;> dsimp
    · exact ⟨by simp, by simp⟩
    · exact h01
    · exact h02
    · exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩
    · exact ⟨by simp, by simp⟩
    · exact h12
    · exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩
    · exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩
    · exact ⟨by simp, by simp⟩
  let g000 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 0 | 2 => 0
  let g001 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 0 | 2 => 1
  let g010 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 0
  let g100 : Fin 3 → ℕ := fun | 0 => 1 | 1 => 0 | 2 => 0
  let g011 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 1
  let g101 : Fin 3 → ℕ := fun | 0 => 1 | 1 => 0 | 2 => 1
  let g110 : Fin 3 → ℕ := fun | 0 => 1 | 1 => 1 | 2 => 0
  let g012 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 2
  let g021 : Fin 3 → ℕ := fun | 0 => 0 | 1 => 2 | 2 => 1
  let g102 : Fin 3 → ℕ := fun | 0 => 1 | 1 => 0 | 2 => 2
  let g120 : Fin 3 → ℕ := fun | 0 => 1 | 1 => 2 | 2 => 0
  let g201 : Fin 3 → ℕ := fun | 0 => 2 | 1 => 0 | 2 => 1
  let g210 : Fin 3 → ℕ := fun | 0 => 2 | 1 => 1 | 2 => 0
  rcases lt_trichotomy (idx 0) (idx 1) with h01 | h01 | h01 <;>
    rcases lt_trichotomy (idx 0) (idx 2) with h02 | h02 | h02 <;>
    rcases lt_trichotomy (idx 1) (idx 2) with h12 | h12 | h12
  · exact ⟨g012, by simp [allWeakOrders3, g012],
      fin3_aux g012 (by dsimp [g012]; omega) (by dsimp [g012]; omega) (by dsimp [g012]; omega)⟩
  · exact ⟨g011, by simp [allWeakOrders3, g011],
      fin3_aux g011 (by dsimp [g011]; omega) (by dsimp [g011]; omega) (by dsimp [g011]; omega)⟩
  · exact ⟨g021, by simp [allWeakOrders3, g021],
      fin3_aux g021 (by dsimp [g021]; omega) (by dsimp [g021]; omega) (by dsimp [g021]; omega)⟩
  · omega
  · omega
  · exact ⟨g010, by simp [allWeakOrders3, g010],
      fin3_aux g010 (by dsimp [g010]; omega) (by dsimp [g010]; omega) (by dsimp [g010]; omega)⟩
  · omega
  · omega
  · exact ⟨g120, by simp [allWeakOrders3, g120],
      fin3_aux g120 (by dsimp [g120]; omega) (by dsimp [g120]; omega) (by dsimp [g120]; omega)⟩
  · exact ⟨g001, by simp [allWeakOrders3, g001],
      fin3_aux g001 (by dsimp [g001]; omega) (by dsimp [g001]; omega) (by dsimp [g001]; omega)⟩
  · omega
  · omega
  · omega
  · exact ⟨g000, by simp [allWeakOrders3, g000],
      fin3_aux g000 (by dsimp [g000]; omega) (by dsimp [g000]; omega) (by dsimp [g000]; omega)⟩
  · omega
  · omega
  · omega
  · exact ⟨g110, by simp [allWeakOrders3, g110],
      fin3_aux g110 (by dsimp [g110]; omega) (by dsimp [g110]; omega) (by dsimp [g110]; omega)⟩
  · exact ⟨g102, by simp [allWeakOrders3, g102],
      fin3_aux g102 (by dsimp [g102]; omega) (by dsimp [g102]; omega) (by dsimp [g102]; omega)⟩
  · omega
  · omega
  · exact ⟨g101, by simp [allWeakOrders3, g101],
      fin3_aux g101 (by dsimp [g101]; omega) (by dsimp [g101]; omega) (by dsimp [g101]; omega)⟩
  · omega
  · omega
  · exact ⟨g201, by simp [allWeakOrders3, g201],
      fin3_aux g201 (by dsimp [g201]; omega) (by dsimp [g201]; omega) (by dsimp [g201]; omega)⟩
  · exact ⟨g100, by simp [allWeakOrders3, g100],
      fin3_aux g100 (by dsimp [g100]; omega) (by dsimp [g100]; omega) (by dsimp [g100]; omega)⟩
  · exact ⟨g210, by simp [allWeakOrders3, g210],
      fin3_aux g210 (by dsimp [g210]; omega) (by dsimp [g210]; omega) (by dsimp [g210]; omega)⟩

/-- Exact TCU-`3` lower bound checker combining `maskPairLB` pruning with 13-way 3-item search. -/
@[expose] def checkTCUTails3 {n : ℕ} (M : Fin n → Fin n → ℕ) (target : ℕ) : Bool :=
  (submasks n (2 ^ n - 1)).all fun tmask ↦
    if maskPopcount n tmask != n - 3 then true
    else
      let rmask := (2 ^ n - 1) - tmask
      let base := maskInternal n M tmask + maskCross n M rmask tmask
      if decide (target ≤ base + maskPairLB n M rmask) then true
      else
        let upperList := maskItems n rmask
        if hlen : upperList.length = 3 then
          let f : Fin 3 → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
          allWeakOrders3.all fun g ↦ decide (target ≤ base + natCostOfIdx 3 (subMatrix M f) g)
        else false

/-- Soundness of `checkTCUTails3` for TCU-`3` OBOP (`B.HasTailSize 3`). -/
theorem tcu3_obopDist_ge_of_check {n : ℕ} {M : Fin n → Fin n → ℕ} (hM : IsNatPairOrder M)
    (target : ℕ) (hc : checkTCUTails3 M target = true)
    {B : BucketOrder n} (htail : B.HasTailSize 3) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  classical
  rcases BucketOrder.hasTailSize_iff.1 htail with ⟨hpos, hcard⟩
  let T := B.lastBucket hpos
  let R := Finset.univ.filter fun r : Fin n ↦ r ∉ T
  let tmask := finsetMask T
  let rmask := finsetMask R
  have hmem : tmask ∈ submasks n (2 ^ n - 1) := by
    rw [← finsetMask_univ (n := n)]; exact mem_submasks_of_subset (Finset.subset_univ T)
  have hpop : maskPopcount n tmask = n - 3 := by rw [maskPopcount_finsetMask, hcard]
  have hdisj : Disjoint R T := Finset.disjoint_left.2 fun _ hx hxT ↦ (Finset.mem_filter.1 hx).2 hxT
  have hunion : R ∪ T = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, R]; tauto
  have hrmask_eq : rmask = (2 ^ n - 1) - tmask := by
    have hadd := finsetMask_disjUnion R T hdisj
    rw [hunion, finsetMask_univ] at hadd; omega
  have hall := List.all_eq_true.1 hc tmask hmem
  dsimp only [checkTCUTails3] at hall
  have hne_pop : (maskPopcount n tmask != n - 3) = false := by simp [hpop]
  have hall1 : (if false = true then true
      else
        let rmask_1 := 2 ^ n - 1 - tmask;
        let base := maskInternal n M tmask + maskCross n M rmask_1 tmask;
        if decide (target ≤ base + maskPairLB n M rmask_1) = true then true
        else
          let upperList := maskItems n rmask_1;
          if hlen : upperList.length = 3 then
            let f : Fin 3 → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm);
            allWeakOrders3.all fun g ↦ decide (target ≤ base + natCostOfIdx 3 (subMatrix M f) g)
          else false) = true := by rw [hne_pop] at hall; exact hall
  have hhall : (if decide (target ≤ maskInternal n M tmask + maskCross n M rmask tmask +
        maskPairLB n M rmask) then true
      else let upperList := maskItems n rmask
        if hlen : upperList.length = 3 then
          let f : Fin 3 → Fin n := fun i ↦ upperList[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
          allWeakOrders3.all fun g ↦
            decide (target ≤ maskInternal n M tmask + maskCross n M rmask tmask +
              natCostOfIdx 3 (subMatrix M f) g)
        else false) = true := by
    simpa only [← hrmask_eq, Bool.false_eq_true, ↓reduceIte] using hall1
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  have h3le : 3 ≤ n := by
    by_contra hlt; have h0 : n - 3 = 0 := by omega
    rw [h0] at hcard
    have hne : (B.lastBucket hpos).Nonempty := by
      simpa [BucketOrder.lastBucket_def] using
        B.nonempty_bucket ⟨B.numBuckets - 1, Nat.sub_lt hpos zero_lt_one⟩
    exact absurd hcard (Finset.card_pos.2 hne).ne'
  have hcardR : #R = 3 := by
    have hadd_c := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard] at hadd_c; omega
  have hlen : (maskItems n rmask).length = 3 := (length_maskItems_finsetMask R).trans hcardR
  let f : Fin 3 → Fin n := fun i ↦ (maskItems n rmask)[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
  have hf : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff (nodup_maskItems rmask)).1 hij)
  have himg : ∀ i : Fin 3, f i ∈ R := fun i ↦ by
    rw [← testBit_finsetMask, ← mem_maskItems_iff]; exact List.getElem_mem _
  have hcost_eq := obopDist_bucketOrder_tcu_eq hM htail f hf himg
  change natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) =
    maskInternal n M tmask + maskCross n M rmask tmask +
      natCostOfIdx 3 (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) at hcost_eq
  by_cases hpair : target ≤ maskInternal n M tmask + maskCross n M rmask tmask +
      maskPairLB n M rmask
  · have hpair_le := maskPairLB_le_natCostOfIdx hM R f hf himg hcardR
      (fun i ↦ (B.bucketIdx (f i) : ℕ))
    change maskPairLB n M rmask ≤
      natCostOfIdx 3 (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) at hpair_le
    have hfinal : target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
      rw [hcost_eq]; omega
    exact_mod_cast hfinal
  · have hnd : ¬ decide (target ≤ maskInternal n M tmask + maskCross n M rmask tmask +
        maskPairLB n M rmask) = true := fun h ↦ hpair (of_decide_eq_true h)
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnd), dite_eq_left hlen] at hhall
    rcases idx_order_equiv_allWeakOrders3 (fun i ↦ (B.bucketIdx (f i) : ℕ)) with
      ⟨g, hgmem, hg_eq⟩
    have hg_cost : natCostOfIdx 3 (subMatrix M f) (fun i ↦ (B.bucketIdx (f i) : ℕ)) =
        natCostOfIdx 3 (subMatrix M f) g := by
      simp only [natCostOfIdx_def, foldUpperSum_eq]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [(hg_eq r s).1, (hg_eq r s).2]
    have hle_g := of_decide_eq_true (List.all_eq_true.1 hhall g hgmem)
    have hfinal : target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
      rw [hcost_eq, hg_cost]; exact hle_g
    exact_mod_cast hfinal

/-! ### Exact 2-Bucket Prescribed-Size Split Verifier -/

/-- Exact 2-bucket prescribed-size check `(q₀, n - q₀)`: verifies every `q₀`-element first bucket
achieves total cost `≥ target`. -/
@[expose] def checkTwoBucketSizes {n : ℕ} (M : Fin n → Fin n → ℕ) (q0 target : ℕ) : Bool :=
  (submasks n (2 ^ n - 1)).all fun b0 ↦
    if maskPopcount n b0 != q0 then true
    else
      let b1 := (2 ^ n - 1) - b0
      decide (target ≤ maskInternal n M b0 + maskInternal n M b1 + maskCross n M b0 b1)

/-- Soundness of `checkTwoBucketSizes`: every bucket order `B` with `B.numBuckets = 2` and
`#(B.buckets 0) = q0` satisfies `target / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M)`. -/
theorem twoBucketSizes_obopDist_ge_of_check {n : ℕ} {M : Fin n → Fin n → ℕ}
    (hM : IsNatPairOrder M) {q0 target : ℕ} (hc : checkTwoBucketSizes M q0 target = true)
    {B : BucketOrder n} (hnum : B.numBuckets = 2)
    (hcard0 : #(B.buckets ⟨0, by omega⟩) = q0) :
    (target : ℝ) / 100 ≤ obopDist B.bucketMatrix (scaledMatrix M) := by
  classical
  let u0 : Fin B.numBuckets := ⟨0, by omega⟩
  let u1 : Fin B.numBuckets := ⟨1, by omega⟩
  let B0 := B.buckets u0
  let B1 := B.buckets u1
  have hmem : finsetMask B0 ∈ submasks n (2 ^ n - 1) := by
    rw [← finsetMask_univ (n := n)]; exact mem_submasks_of_subset (Finset.subset_univ B0)
  have hpop : maskPopcount n (finsetMask B0) = q0 := by rw [maskPopcount_finsetMask]; exact hcard0
  have hdisj : Disjoint B0 B1 := B.pairwise_disjoint (by simp [u0, u1, Fin.ext_iff])
  have hunion : B0 ∪ B1 = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true, B0, B1,
      B.mem_buckets_iff_bucketIdx_eq]
    have hlt := (B.bucketIdx r).2
    rcases (by omega : (B.bucketIdx r : ℕ) = 0 ∨ (B.bucketIdx r : ℕ) = 1) with h | h <;>
      [left; right] <;> exact Fin.ext h
  have hmask1 : finsetMask B1 = (2 ^ n - 1) - finsetMask B0 := by
    have hadd := finsetMask_disjUnion B0 B1 hdisj; rw [hunion, finsetMask_univ] at hadd; omega
  have hall := List.all_eq_true.1 hc (finsetMask B0) hmem
  dsimp only [checkTwoBucketSizes] at hall
  have hne : (maskPopcount n (finsetMask B0) != q0) = false := by simp [hpop]
  have hhall : decide (target ≤ maskInternal n M (finsetMask B0) +
      maskInternal n M ((2 ^ n - 1) - finsetMask B0) +
      maskCross n M (finsetMask B0) ((2 ^ n - 1) - finsetMask B0)) = true := by
    rw [hne] at hall; exact hall
  have hcost_target : target ≤ maskInternal n M (finsetMask B0) + maskInternal n M (finsetMask B1) +
      maskCross n M (finsetMask B0) (finsetMask B1) := by
    simpa only [← hmask1] using of_decide_eq_true hhall
  have hpref_sum := natCostOfIdx_eq_prefix_sum hM B
  have hfin2 : ∀ g : Fin B.numBuckets → ℕ, (∑ u : Fin B.numBuckets, g u) = g u0 + g u1 := by
    intro g
    have heq : (Finset.univ : Finset (Fin B.numBuckets)) = {u0, u1} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hlt := u.2
      by_cases h0 : u.1 = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by dsimp [u1]; omega)
    rw [heq, Finset.sum_pair (by simp [u0, u1, Fin.ext_iff])]
  rw [hfin2] at hpref_sum
  have hfilt0 : (Finset.univ.filter fun r : Fin n ↦ B.bucketIdx r < u0) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; exact Nat.not_lt_zero _ h
  have hfilt1 : (Finset.univ.filter fun r : Fin n ↦ B.bucketIdx r < u1) = B0 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B0,
      B.mem_buckets_iff_bucketIdx_eq, Fin.lt_def, Fin.ext_iff]; dsimp [u0, u1]; omega
  have hcross0 : maskCross n M (finsetMask (∅ : Finset (Fin n))) (finsetMask B0) = 0 := by
    rw [maskCross_finsetMask]; simp
  rw [hfilt0, hcross0, add_zero, hfilt1] at hpref_sum
  rw [obopDist_bucketMatrix_scaledMatrix_eq hM, div_le_div_iff_of_pos_right (by norm_num)]
  have hfinal : target ≤ natCostOfIdx n M (fun r ↦ (B.bucketIdx r : ℕ)) := by
    rw [hpref_sum]; change target ≤ maskInternal n M (finsetMask B0) +
      (maskInternal n M (finsetMask B1) + maskCross n M (finsetMask B0) (finsetMask B1)); omega
  exact_mod_cast hfinal

end

end Papers.arxiv_2511_19345

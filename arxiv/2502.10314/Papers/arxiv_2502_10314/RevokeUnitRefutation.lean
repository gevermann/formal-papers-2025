module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christodoulos Karavasilis, "Interval
   Selection with Binary Predictions", arXiv:2502.10314, https://arxiv.org/abs/2502.10314.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10314.Defs
public import Papers.arxiv_2502_10314.RevokeUnit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interval Selection with Binary Predictions — Refutation of Theorem 4.3 & Corollary 4.4

Formal disproof of Theorem 4.3 (`theo:unw-rev-robust`, `main.tex:358-405`) and Corollary 4.4
(`main.tex:407-409`) of Christodoulos Karavasilis, *Interval Selection with Binary Predictions*
(`arXiv:2502.10314`), under all standing and local hypotheses of the paper.

## Main results

- `revokeUnitAlg_not_two_mul_add_one_robust`: for every `k ≥ 1`, `Revoke-Unit` is **not**
  `(2k + 1)`-robust on unit-weight instances with at most `k` distinct interval lengths
  (`ALG = 1`, `OPT ≥ 4k > 2k + 1`).
- `revokeUnitAlg_not_max_two_mul_add_one_tradeoff`: for every `k ≥ 1`, there exists a `Nodup`
  unit-weight instance with at most `k` distinct lengths such that
  `ALG < max (OPT - η) (OPT / (2k + 1))`.
- `revokeUnit_refutation_nonvacuity_k1`: concrete non-vacuity witness at `k = 1` (7 distinct
  intervals of uniform length `20`, `ALG = 1`, `OPT ≥ 4 > 3`).
-/

public section

namespace Papers.arxiv_2502_10314

/-- Helper to construct a `RealInterval` from integer endpoints `a < b`. -/
private def mkInt (a b : ℤ) (h : a < b) : RealInterval :=
  ⟨(a : ℝ), (b : ℝ), by exact_mod_cast h⟩

private theorem mkInt_start (a b : ℤ) (h : a < b) : (mkInt a b h).start = (a : ℝ) := rfl
private theorem mkInt_finish (a b : ℤ) (h : a < b) : (mkInt a b h).finish = (b : ℝ) := rfl

private theorem mkInt_length (a b : ℤ) (h : a < b) :
    (mkInt a b h).length = ((b - a : ℤ) : ℝ) := by
  simp [mkInt, RealInterval.length_mk]

private theorem mkInt_conflicts_iff {a b c d : ℤ} {h1 : a < b} {h2 : c < d} :
    Conflicts (mkInt a b h1) (mkInt c d h2) ↔ a < d ∧ c < b := by
  rw [conflicts_iff]
  simp only [mkInt_start, mkInt_finish]
  exact_mod_cast Iff.rfl

private theorem mkInt_subsumes_iff {a b c d : ℤ} {h1 : a < b} {h2 : c < d} :
    Subsumes (mkInt a b h1) (mkInt c d h2) ↔ a ≤ c ∧ d ≤ b ∧ (a ≠ c ∨ b ≠ d) := by
  rw [subsumes_iff]
  simp only [mkInt_start, mkInt_finish]
  constructor
  · rintro ⟨hs, hf, hne⟩
    have hs' : a ≤ c := by exact_mod_cast hs
    have hf' : d ≤ b := by exact_mod_cast hf
    refine ⟨hs', hf', ?_⟩
    by_contra hboth
    push Not at hboth
    apply hne
    ext <;> simp [mkInt, hboth.1, hboth.2]
  · rintro ⟨hs, hf, hne⟩
    refine ⟨by exact_mod_cast hs, by exact_mod_cast hf, fun heq ↦ ?_⟩
    have hs' : (a : ℝ) = (c : ℝ) := congrArg RealInterval.start heq
    have hf' : (b : ℝ) = (d : ℝ) := congrArg RealInterval.finish heq
    have ha : a = c := by exact_mod_cast hs'
    have hb : b = d := by exact_mod_cast hf'
    rcases hne with h | h <;> contradiction

private theorem mkInt_partialConflict_of_left {a b c d : ℤ} {h1 : a < b} {h2 : c < d}
    (hca : c < a) (had : a < d) (hdb : d < b) :
    PartialConflict (mkInt a b h1) (mkInt c d h2) := by
  rw [partialConflict_iff_left_or_right]
  left
  rw [leftPartialConflict_iff]
  simp only [mkInt_start, mkInt_finish]
  exact ⟨by exact_mod_cast hca, by exact_mod_cast had, by exact_mod_cast hdb⟩

private theorem mkInt_partialConflict_of_right {a b c d : ℤ} {h1 : a < b} {h2 : c < d}
    (hac : a < c) (hcb : c < b) (hbd : b < d) :
    PartialConflict (mkInt a b h1) (mkInt c d h2) := by
  rw [partialConflict_iff_left_or_right]
  right
  rw [rightPartialConflict_iff]
  simp only [mkInt_start, mkInt_finish]
  exact ⟨by exact_mod_cast hac, by exact_mod_cast hcb, by exact_mod_cast hbd⟩

/-- Shift parameter `D(k) = 122(k - 1) + 28` separating the left and right chains. -/
private def refD (k : ℕ) : ℤ := 122 * ((k - 1 : ℕ) : ℤ) + 28

private def refL (j : ℕ) : RealInterval :=
  mkInt (-(100 * (j : ℤ))) (20 + 22 * (j : ℤ)) (by omega)

private def refOL (j : ℕ) : RealInterval :=
  mkInt (-(100 * (j : ℤ)) - 18) (-(100 * (j : ℤ)) + 2) (by omega)

private def refOR (j : ℕ) : RealInterval :=
  mkInt (22 * (j : ℤ) + 4) (22 * (j : ℤ) + 24) (by omega)

private def refR (k j : ℕ) : RealInterval :=
  mkInt (refD k - 22 * (j : ℤ)) (refD k + 20 + 100 * (j : ℤ)) (by omega)

private def refRL (k j : ℕ) : RealInterval :=
  mkInt (refD k - 22 * (j : ℤ) - 2) (refD k - 22 * (j : ℤ) + 18) (by omega)

private def refRR (k j : ℕ) : RealInterval :=
  mkInt (refD k + 100 * (j : ℤ) + 19) (refD k + 100 * (j : ℤ) + 39) (by omega)

private def refMid (k : ℕ) : RealInterval :=
  mkInt 16 (122 * ((k - 1 : ℕ) : ℤ) + 36) (by omega)

/-- Left chain arrivals from level `m` down to `0`. -/
private def leftChain : ℕ → List RealInterval
  | 0 => [refL 0, refOL 0, refOR 0]
  | m + 1 => [refL (m + 1), refOL (m + 1), refOR (m + 1)] ++ leftChain m

/-- Right chain arrivals from level `m` down to `0`. -/
private def rightChain (k : ℕ) : ℕ → List RealInterval
  | 0 => [refR k 0, refRL k 0, refRR k 0]
  | m + 1 => [refR k (m + 1), refRL k (m + 1), refRR k (m + 1)] ++ rightChain k m

/-- Complete `(6k + 1)`-interval counterexample arrival sequence for `k ≥ 1`. -/
private def refSeq (k : ℕ) : List RealInterval :=
  leftChain (k - 1) ++ rightChain k (k - 1) ++ [refMid k]

private theorem revokeUnit_leftBlock (S0 : Finset RealInterval) (j : ℕ)
    (hS0 : S0 = ∅ ∨ S0 = {refL (j + 1)}) :
    ([refL j, refOL j, refOR j].map fun I ↦ (I, false)).foldl revokeUnitStep ⟨S0, ∅⟩ =
      ⟨{refL j}, ∅⟩ := by
  classical
  have h1 : revokeUnitStep ⟨S0, ∅⟩ (refL j, false) = ⟨{refL j}, ∅⟩ := by
    rcases hS0 with rfl | rfl
    · have hb1 : revokeUnitBranch1 ∅ (refL j) := revokeUnitBranch1_iff.mpr (Or.inl (by simp))
      rw [revokeUnitStep_of_branch1 hb1]; simp
    · have hsub : Subsumes (refL (j + 1)) (refL j) := by
        rw [refL, refL, mkInt_subsumes_iff]; omega
      have hc : Conflicts (refL j) (refL (j + 1)) :=
        conflicts_symm (subsumes_imp_conflicts hsub)
      have hb1 : revokeUnitBranch1 {refL (j + 1)} (refL j) := by
        rw [revokeUnitBranch1_iff]; right
        exact ⟨refL (j + 1), Finset.mem_singleton_self _, hsub,
          fun K hK _ ↦ Finset.mem_singleton.mp hK⟩
      have hfilt : ({refL (j + 1)} : Finset RealInterval).filter
          (fun K ↦ ¬ Conflicts (refL j) K) = ∅ := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_not]
        rintro rfl; exact hc
      rw [revokeUnitStep_of_branch1 hb1, hfilt]; simp
  have h2 : revokeUnitStep ⟨{refL j}, ∅⟩ (refOL j, false) = ⟨{refL j}, ∅⟩ := by
    have hc : Conflicts (refOL j) (refL j) := by rw [refOL, refL, mkInt_conflicts_iff]; omega
    have hnb1 : ¬ revokeUnitBranch1 {refL j} (refOL j) := by
      rw [revokeUnitBranch1_iff]
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno _ (Finset.mem_singleton_self _) hc
      · rw [Finset.mem_singleton.mp hI', refL, refOL, mkInt_subsumes_iff] at hsub; omega
    have hnb2 : ¬ revokeUnitBranch2 {refL j} ∅ (refOL j) false := by
      rw [revokeUnitBranch2_iff]; intro h; cases h.2.2.1
    exact revokeUnitStep_of_reject hnb1 hnb2
  have h3 : revokeUnitStep ⟨{refL j}, ∅⟩ (refOR j, false) = ⟨{refL j}, ∅⟩ := by
    have hc : Conflicts (refOR j) (refL j) := by rw [refOR, refL, mkInt_conflicts_iff]; omega
    have hnb1 : ¬ revokeUnitBranch1 {refL j} (refOR j) := by
      rw [revokeUnitBranch1_iff]
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno _ (Finset.mem_singleton_self _) hc
      · rw [Finset.mem_singleton.mp hI', refL, refOR, mkInt_subsumes_iff] at hsub; omega
    have hnb2 : ¬ revokeUnitBranch2 {refL j} ∅ (refOR j) false := by
      rw [revokeUnitBranch2_iff]; intro h; cases h.2.2.1
    exact revokeUnitStep_of_reject hnb1 hnb2
  simp [h1, h2, h3]

private theorem revokeUnit_leftChain (m : ℕ) (S0 : Finset RealInterval)
    (hS0 : S0 = ∅ ∨ S0 = {refL (m + 1)}) :
    ((leftChain m).map fun I ↦ (I, false)).foldl revokeUnitStep ⟨S0, ∅⟩ = ⟨{refL 0}, ∅⟩ := by
  induction m generalizing S0 with
  | zero => exact revokeUnit_leftBlock S0 0 hS0
  | succ m ih =>
    simp only [leftChain, List.map_append, List.foldl_append]
    rw [revokeUnit_leftBlock S0 (m + 1) hS0]
    exact ih {refL (m + 1)} (Or.inr rfl)

private theorem revokeUnit_rightBlock [DecidableEq RealInterval] (k j : ℕ) (hjk : j ≤ k - 1)
    (S0 : Finset RealInterval) (hS0 : S0 = {refL 0} ∨ S0 = {refL 0, refR k (j + 1)}) :
    ([refR k j, refRL k j, refRR k j].map fun I ↦ (I, false)).foldl revokeUnitStep ⟨S0, ∅⟩ =
      ⟨{refL 0, refR k j}, ∅⟩ := by
  classical
  have hnc_L_R : ¬ Conflicts (refR k j) (refL 0) := by
    rw [refR, refL, mkInt_conflicts_iff]; dsimp [refD]; omega
  have hnc_L_RL : ¬ Conflicts (refRL k j) (refL 0) := by
    rw [refRL, refL, mkInt_conflicts_iff]; dsimp [refD]; omega
  have hnc_L_RR : ¬ Conflicts (refRR k j) (refL 0) := by
    rw [refRR, refL, mkInt_conflicts_iff]; dsimp [refD]; omega
  have h1 : revokeUnitStep ⟨S0, ∅⟩ (refR k j, false) = ⟨{refL 0, refR k j}, ∅⟩ := by
    rcases hS0 with hS0_eq | hS0_eq
    · rw [hS0_eq]
      have hb1 : revokeUnitBranch1 {refL 0} (refR k j) :=
        revokeUnitBranch1_iff.mpr
          (Or.inl fun K hK ↦ by rw [Finset.mem_singleton.mp hK]; exact hnc_L_R)
      have hfilt : ({refL 0} : Finset RealInterval).filter (fun K ↦ ¬ Conflicts (refR k j) K) =
          {refL 0} := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hnc_L_R⟩⟩
      rw [revokeUnitStep_of_branch1 hb1, hfilt]
      simp only [Finset.notMem_empty, and_false, exists_false, ↓reduceIte]
      congr 1; ext K; simp [or_comm]
    · rw [hS0_eq]
      have hsub : Subsumes (refR k (j + 1)) (refR k j) := by
        rw [refR, refR, mkInt_subsumes_iff]; dsimp [refD]; omega
      have hc : Conflicts (refR k j) (refR k (j + 1)) :=
        conflicts_symm (subsumes_imp_conflicts hsub)
      have hb1 : revokeUnitBranch1 {refL 0, refR k (j + 1)} (refR k j) := by
        rw [revokeUnitBranch1_iff]; right
        refine ⟨refR k (j + 1), by simp, hsub, fun K hK hKc ↦ ?_⟩
        rcases Finset.mem_insert.mp hK with rfl | hK'
        · exact (hnc_L_R hKc).elim
        · exact Finset.mem_singleton.mp hK'
      have hfilt : ({refL 0, refR k (j + 1)} : Finset RealInterval).filter
          (fun K ↦ ¬ Conflicts (refR k j) K) = {refL 0} := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hnc⟩
          · rfl
          · exact (hnc hc).elim
        · rintro rfl; exact ⟨Or.inl rfl, hnc_L_R⟩
      rw [revokeUnitStep_of_branch1 hb1, hfilt]
      simp only [Finset.notMem_empty, and_false, exists_false, ↓reduceIte]
      congr 1; ext K; simp [or_comm]
  have h2 : revokeUnitStep ⟨{refL 0, refR k j}, ∅⟩ (refRL k j, false) =
      ⟨{refL 0, refR k j}, ∅⟩ := by
    have hc : Conflicts (refRL k j) (refR k j) := by
      rw [refRL, refR, mkInt_conflicts_iff]; dsimp [refD]; omega
    have hnb1 : ¬ revokeUnitBranch1 {refL 0, refR k j} (refRL k j) := by
      rw [revokeUnitBranch1_iff]
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno (refR k j) (by simp) hc
      · rcases Finset.mem_insert.mp hI' with rfl | hI''
        · exact hnc_L_RL (conflicts_symm (subsumes_imp_conflicts hsub))
        · rw [Finset.mem_singleton.mp hI'', refR, refRL, mkInt_subsumes_iff] at hsub
          dsimp [refD] at hsub; omega
    have hnb2 : ¬ revokeUnitBranch2 {refL 0, refR k j} ∅ (refRL k j) false := by
      rw [revokeUnitBranch2_iff]; intro h; cases h.2.2.1
    exact revokeUnitStep_of_reject hnb1 hnb2
  have h3 : revokeUnitStep ⟨{refL 0, refR k j}, ∅⟩ (refRR k j, false) =
      ⟨{refL 0, refR k j}, ∅⟩ := by
    have hc : Conflicts (refRR k j) (refR k j) := by
      rw [refRR, refR, mkInt_conflicts_iff]; dsimp [refD]; omega
    have hnb1 : ¬ revokeUnitBranch1 {refL 0, refR k j} (refRR k j) := by
      rw [revokeUnitBranch1_iff]
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno (refR k j) (by simp) hc
      · rcases Finset.mem_insert.mp hI' with rfl | hI''
        · exact hnc_L_RR (conflicts_symm (subsumes_imp_conflicts hsub))
        · rw [Finset.mem_singleton.mp hI'', refR, refRR, mkInt_subsumes_iff] at hsub
          dsimp [refD] at hsub; omega
    have hnb2 : ¬ revokeUnitBranch2 {refL 0, refR k j} ∅ (refRR k j) false := by
      rw [revokeUnitBranch2_iff]; intro h; cases h.2.2.1
    exact revokeUnitStep_of_reject hnb1 hnb2
  simp [h1, h2, h3]

private theorem revokeUnit_rightChain [DecidableEq RealInterval] (k m : ℕ) (hmk : m ≤ k - 1)
    (S0 : Finset RealInterval) (hS0 : S0 = {refL 0} ∨ S0 = {refL 0, refR k (m + 1)}) :
    ((rightChain k m).map fun I ↦ (I, false)).foldl revokeUnitStep ⟨S0, ∅⟩ =
      ⟨{refL 0, refR k 0}, ∅⟩ := by
  induction m generalizing S0 with
  | zero => exact revokeUnit_rightBlock k 0 (Nat.zero_le _) S0 hS0
  | succ m ih =>
    simp only [rightChain, List.map_append, List.foldl_append]
    rw [revokeUnit_rightBlock k (m + 1) hmk S0 hS0]
    exact ih (Nat.le_of_succ_le hmk) {refL 0, refR k (m + 1)} (Or.inr rfl)

private theorem mem_leftChain_iff {m : ℕ} {I : RealInterval} :
    I ∈ leftChain m ↔ ∃ j ≤ m, I = refL j ∨ I = refOL j ∨ I = refOR j := by
  induction m with
  | zero => simp [leftChain]
  | succ m ih =>
    simp only [leftChain, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨j, hj, h⟩)
      · exact ⟨m + 1, le_rfl, Or.inl rfl⟩
      · exact ⟨m + 1, le_rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨m + 1, le_rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨j, Nat.le_succ_of_le hj, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, h⟩

private theorem mem_rightChain_iff {k m : ℕ} {I : RealInterval} :
    I ∈ rightChain k m ↔ ∃ j ≤ m, I = refR k j ∨ I = refRL k j ∨ I = refRR k j := by
  induction m with
  | zero => simp [rightChain]
  | succ m ih =>
    simp only [rightChain, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨j, hj, h⟩)
      · exact ⟨m + 1, le_rfl, Or.inl rfl⟩
      · exact ⟨m + 1, le_rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨m + 1, le_rfl, Or.inr (Or.inr rfl)⟩
      · exact ⟨j, Nat.le_succ_of_le hj, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, h⟩

private theorem leftChain_nodup (m : ℕ) : (leftChain m).Nodup := by
  induction m with
  | zero =>
    rw [leftChain, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;>
        (have hs := congrArg RealInterval.start h;
         simp only [refL, refOL, refOR, mkInt_start] at hs;
         have hi : _ := Int.cast_injective hs; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      have hs := congrArg RealInterval.start h
      simp only [refOL, refOR, mkInt_start] at hs
      have hi : _ := Int.cast_injective hs; omega
  | succ m ih =>
    rw [leftChain, List.nodup_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h) <;>
          (have hs := congrArg RealInterval.start h;
           simp only [refL, refOL, refOR, mkInt_start] at hs;
           have hi : _ := Int.cast_injective hs; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro h
        have hs := congrArg RealInterval.start h
        simp only [refOL, refOR, mkInt_start] at hs
        have hi : _ := Int.cast_injective hs; omega
    · intro A hA B hB hAB
      subst hAB
      rcases mem_leftChain_iff.mp hB with ⟨j, hj, rfl | rfl | rfl⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hA;
         rcases hA with h | h | h <;>
           (have hs := congrArg RealInterval.start h;
            simp only [refL, refOL, refOR, mkInt_start] at hs;
            have hi : _ := Int.cast_injective hs; omega))

private theorem rightChain_nodup (k m : ℕ) : (rightChain k m).Nodup := by
  induction m with
  | zero =>
    rw [rightChain, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;>
        (have hs := congrArg RealInterval.start h;
         simp only [refR, refRL, refRR, mkInt_start] at hs;
         have hi : _ := Int.cast_injective hs; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      have hs := congrArg RealInterval.start h
      simp only [refRL, refRR, mkInt_start] at hs
      have hi : _ := Int.cast_injective hs; omega
  | succ m ih =>
    rw [rightChain, List.nodup_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h) <;>
          (have hs := congrArg RealInterval.start h;
           simp only [refR, refRL, refRR, mkInt_start] at hs;
           have hi : _ := Int.cast_injective hs; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro h
        have hs := congrArg RealInterval.start h
        simp only [refRL, refRR, mkInt_start] at hs
        have hi : _ := Int.cast_injective hs; omega
    · intro A hA B hB hAB
      subst hAB
      rcases mem_rightChain_iff.mp hB with ⟨j, hj, rfl | rfl | rfl⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hA;
         rcases hA with h | h | h <;>
           (have hs := congrArg RealInterval.start h;
            simp only [refR, refRL, refRR, mkInt_start] at hs;
            have hi : _ := Int.cast_injective hs; omega))

private theorem refSeq_nodup (k : ℕ) : (refSeq k).Nodup := by
  rw [refSeq, List.nodup_append, List.nodup_append]
  refine ⟨⟨leftChain_nodup _, rightChain_nodup _ _, ?_⟩, List.nodup_singleton _, ?_⟩
  · intro A hA B hB hAB
    subst hAB
    rcases mem_leftChain_iff.mp hA with ⟨j1, hj1, rfl | rfl | rfl⟩ <;>
      rcases mem_rightChain_iff.mp hB with ⟨j2, hj2, h | h | h⟩ <;>
      (have hs := congrArg RealInterval.start h;
       simp only [refL, refOL, refOR, refR, refRL, refRR, mkInt_start] at hs;
       have hi : _ := Int.cast_injective hs; dsimp [refD] at hi; omega)
  · intro A hA B hB hAB
    rw [List.mem_singleton.mp hB] at hAB
    subst hAB
    rcases List.mem_append.mp hA with hL | hR
    · rcases mem_leftChain_iff.mp hL with ⟨j, hj, h | h | h⟩ <;>
        (have hs := congrArg RealInterval.start h;
         simp only [refL, refOL, refOR, refMid, mkInt_start] at hs;
         have hi : _ := Int.cast_injective hs; omega)
    · rcases mem_rightChain_iff.mp hR with ⟨j, hj, h | h | h⟩ <;>
        (have hs := congrArg RealInterval.start h;
         simp only [refR, refRL, refRR, refMid, mkInt_start] at hs;
         have hi : _ := Int.cast_injective hs; dsimp [refD] at hi; omega)

/-- Core counterexample witness for Theorem 4.3 (`theo:unw-rev-robust`) and Corollary 4.4:
for every `k ≥ 1`, `refSeq k` is `Nodup`, uses at most `k` distinct interval lengths, admits an
optimal solution `opt` with `OPT ≥ 4k`, and produces `ALG = 1` under `Revoke-Unit`. -/
private theorem refSeq_properties (k : ℕ) (hk : 1 ≤ k) :
    let seq := refSeq k
    let prd : RealInterval → Bool := fun I ↦ by classical exact decide (I = refMid k)
    seq.Nodup ∧
    distinctLengthCount (intervalFinset seq) ≤ k ∧
    totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) = 1 ∧
    ∃ opt, IsOptimal unitWeight (intervalFinset seq) opt ∧
      (4 * k : ℝ) ≤ totalWeight unitWeight opt := by
  classical
  let seq := refSeq k
  let prd : RealInterval → Bool := fun I ↦ decide (I = refMid k)
  have hnodup : seq.Nodup := refSeq_nodup k
  have hlen : distinctLengthCount (intervalFinset seq) ≤ k := by
    rw [distinctLengthCount_eq_card]
    let lens : Finset ℝ := (Finset.range k).image fun (j : ℕ) ↦ ((122 * (j : ℤ) + 20 : ℤ) : ℝ)
    have hsub : (intervalFinset seq).image RealInterval.length ⊆ lens := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨I, hI, rfl⟩
      rw [mem_intervalFinset] at hI
      simp only [seq, refSeq, List.mem_append, List.mem_singleton] at hI
      rcases hI with (hL | hR) | rfl
      · rcases mem_leftChain_iff.mp hL with ⟨j, hj, rfl | rfl | rfl⟩
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refL, mkInt_length]; congr 1; omega
        · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refOL, mkInt_length]; congr 1; omega
        · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refOR, mkInt_length]; congr 1; omega
      · rcases mem_rightChain_iff.mp hR with ⟨j, hj, rfl | rfl | rfl⟩
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refR, mkInt_length]; congr 1; omega
        · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refRL, mkInt_length]; congr 1; omega
        · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [refRR, mkInt_length]; congr 1; omega
      · refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [refMid, mkInt_length]; congr 1; omega
    calc ((intervalFinset seq).image RealInterval.length).card
        ≤ lens.card := Finset.card_le_card hsub
      _ ≤ (Finset.range k).card := Finset.card_image_le
      _ = k := Finset.card_range k
  have hprd_left : stream (leftChain (k - 1)) prd =
      (leftChain (k - 1)).map fun I ↦ (I, false) := by
    have hmap : ∀ (l : List RealInterval), (∀ I ∈ l, I ≠ refMid k) →
        stream l prd = l.map fun I ↦ (I, false) := by
      intro l hl
      induction l with
      | nil => rw [stream_nil]; rfl
      | cons a rest ih =>
        have ha : a ≠ refMid k := hl a List.mem_cons_self
        rw [stream_cons, List.map_cons, ih (fun I hI ↦ hl I (List.mem_cons_of_mem _ hI))]
        simp [prd, ha]
    apply hmap
    intro I hI heq
    exact (List.nodup_append.mp hnodup).2.2 I (List.mem_append_left _ hI) (refMid k)
      (List.mem_singleton_self _) heq
  have hprd_right : stream (rightChain k (k - 1)) prd =
      (rightChain k (k - 1)).map fun I ↦ (I, false) := by
    have hmap : ∀ (l : List RealInterval), (∀ I ∈ l, I ≠ refMid k) →
        stream l prd = l.map fun I ↦ (I, false) := by
      intro l hl
      induction l with
      | nil => rw [stream_nil]; rfl
      | cons a rest ih =>
        have ha : a ≠ refMid k := hl a List.mem_cons_self
        rw [stream_cons, List.map_cons, ih (fun I hI ↦ hl I (List.mem_cons_of_mem _ hI))]
        simp [prd, ha]
    apply hmap
    intro I hI heq
    exact (List.nodup_append.mp hnodup).2.2 I (List.mem_append_right _ hI) (refMid k)
      (List.mem_singleton_self _) heq
  have hrun_eq : revokeUnitAlg.run (stream seq prd) = {refMid k} := by
    rw [revokeUnitAlg_run_eq_sol]
    have hstr : stream seq prd =
        ((leftChain (k - 1)).map fun I ↦ (I, false)) ++
        ((rightChain k (k - 1)).map fun I ↦ (I, false)) ++
        [(refMid k, true)] := by
      simp only [seq, refSeq, stream_append, hprd_left, hprd_right, stream_cons, stream_nil,
        prd, decide_true]
    rw [hstr, revokeUnitState_append, revokeUnitState_append]
    have hstL : revokeUnitState ((leftChain (k - 1)).map fun I ↦ (I, false)) = ⟨{refL 0}, ∅⟩ := by
      rw [← List.nil_append ((leftChain (k - 1)).map fun I ↦ (I, false)),
        revokeUnitState_append, revokeUnitState_nil]
      exact revokeUnit_leftChain (k - 1) ∅ (Or.inl rfl)
    rw [hstL, revokeUnit_rightChain k (k - 1) le_rfl {refL 0} (Or.inl rfl)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hcL : Conflicts (refMid k) (refL 0) := by rw [refMid, refL, mkInt_conflicts_iff]; omega
    have hcR : Conflicts (refMid k) (refR k 0) := by
      rw [refMid, refR, mkInt_conflicts_iff]; dsimp [refD]; omega
    have hneLR : refL 0 ≠ refR k 0 := by
      intro h; have hs := congrArg RealInterval.start h
      simp only [refL, refR, mkInt_start] at hs
      have hi : _ := Int.cast_injective hs; dsimp [refD] at hi; omega
    have hnb1 : ¬ revokeUnitBranch1 {refL 0, refR k 0} (refMid k) := by
      rw [revokeUnitBranch1_iff]
      rintro (hno | ⟨I', _, _, huniq⟩)
      · exact hno (refL 0) (by simp) hcL
      · have h1 := huniq (refL 0) (by simp) hcL
        have h2 := huniq (refR k 0) (by simp) hcR
        exact hneLR (h1.trans h2.symm)
    have hb2 : revokeUnitBranch2 {refL 0, refR k 0} ∅ (refMid k) true := by
      rw [revokeUnitBranch2_iff]
      refine ⟨⟨refL 0, by simp, hcL⟩, ?_, rfl, by simp⟩
      intro J hJ _
      rcases Finset.mem_insert.mp hJ with rfl | hJ'
      · exact mkInt_partialConflict_of_left (by omega) (by omega) (by omega)
      · rw [Finset.mem_singleton.mp hJ']
        exact mkInt_partialConflict_of_right (by dsimp [refD]; omega) (by dsimp [refD]; omega)
          (by dsimp [refD]; omega)
    have hfilt : ({refL 0, refR k 0} : Finset RealInterval).filter
        (fun J ↦ ¬ Conflicts (refMid k) J) = ∅ := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and, not_not]
      rintro (rfl | rfl)
      · exact hcL
      · exact hcR
    rw [revokeUnitStep_of_branch2 hnb1 hb2, hfilt]
    simp
  have halg : totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) = 1 := by
    rw [hrun_eq, totalWeight_singleton, unitWeight_eq]
  let S_OL := (Finset.range k).image refOL
  let S_OR := (Finset.range k).image refOR
  let S_RL := (Finset.range k).image (refRL k)
  let S_RR := (Finset.range k).image (refRR k)
  let cand := S_OL ∪ S_OR ∪ S_RL ∪ S_RR
  have hcand_sub : cand ⊆ intervalFinset seq := by
    intro I hI
    rw [mem_intervalFinset]
    simp only [seq, refSeq, List.mem_append, List.mem_singleton]
    simp only [cand, S_OL, S_OR, S_RL, S_RR, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hI
    rcases hI with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl (mem_leftChain_iff.mpr ⟨j, by omega, Or.inr (Or.inl rfl)⟩))
    · exact Or.inl (Or.inl (mem_leftChain_iff.mpr ⟨j, by omega, Or.inr (Or.inr rfl)⟩))
    · exact Or.inl (Or.inr (mem_rightChain_iff.mpr ⟨j, by omega, Or.inr (Or.inl rfl)⟩))
    · exact Or.inl (Or.inr (mem_rightChain_iff.mpr ⟨j, by omega, Or.inr (Or.inr rfl)⟩))
  have hcand_ind : IsIndependent cand := by
    rw [isIndependent_iff]
    intro A hA B hB hne hc
    simp only [cand, S_OL, S_OR, S_RL, S_RR, Finset.mem_union, Finset.mem_image,
      Finset.mem_range] at hA hB
    rcases hA with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
      rcases hB with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;>
      (simp only [refOL, refOR, refRL, refRR, mkInt_conflicts_iff] at hc;
       try dsimp [refD] at hc;
       first
       | omega
       | ((have hij : i = j := by omega); rw [hij] at hne; exact hne rfl))
  have hcard_OL : S_OL.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have hs := congrArg RealInterval.start h
      simp only [refOL, mkInt_start] at hs; have hi : _ := Int.cast_injective hs; omega),
      Finset.card_range]
  have hcard_OR : S_OR.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have hs := congrArg RealInterval.start h
      simp only [refOR, mkInt_start] at hs; have hi : _ := Int.cast_injective hs; omega),
      Finset.card_range]
  have hcard_RL : S_RL.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have hs := congrArg RealInterval.start h
      simp only [refRL, mkInt_start] at hs; have hi : _ := Int.cast_injective hs; omega),
      Finset.card_range]
  have hcard_RR : S_RR.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have hs := congrArg RealInterval.start h
      simp only [refRR, mkInt_start] at hs; have hi : _ := Int.cast_injective hs; omega),
      Finset.card_range]
  have hdisj1 : Disjoint S_OL S_OR := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, hj, h⟩
    have hs := congrArg RealInterval.start h
    simp only [refOL, refOR, mkInt_start] at hs; have hi' : _ := Int.cast_injective hs; omega
  have hdisj2 : Disjoint (S_OL ∪ S_OR) S_RL := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    have hjlt := Finset.mem_range.mp hj
    rcases Finset.mem_union.mp h1 with h1' | h1' <;>
      (rcases Finset.mem_image.mp h1' with ⟨i, hi, h⟩;
       have hilt := Finset.mem_range.mp hi;
       have hs := congrArg RealInterval.start h;
       simp only [refOL, refOR, refRL, mkInt_start] at hs;
       have hi' : _ := Int.cast_injective hs; dsimp [refD] at hi'; omega)
  have hdisj3 : Disjoint (S_OL ∪ S_OR ∪ S_RL) S_RR := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
    have hjlt := Finset.mem_range.mp hj
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · rcases Finset.mem_union.mp h1' with h1'' | h1'' <;>
        (rcases Finset.mem_image.mp h1'' with ⟨i, hi, h⟩;
         have hilt := Finset.mem_range.mp hi;
         have hs := congrArg RealInterval.start h;
         simp only [refOL, refOR, refRR, mkInt_start] at hs;
         have hi' : _ := Int.cast_injective hs; dsimp [refD] at hi'; omega)
    · rcases Finset.mem_image.mp h1' with ⟨i, hi, h⟩
      have hilt := Finset.mem_range.mp hi
      have hs := congrArg RealInterval.start h
      simp only [refRL, refRR, mkInt_start] at hs
      have hi' : _ := Int.cast_injective hs; dsimp [refD] at hi'; omega
  have hcand_card : cand.card = 4 * k := by
    dsimp [cand]
    rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, hcard_OL, hcard_OR, hcard_RL, hcard_RR]
    omega
  obtain ⟨opt, hopt⟩ := exists_isOptimal unitWeight (intervalFinset seq)
  have hopt_ge : (4 * k : ℝ) ≤ totalWeight unitWeight opt := by
    have hle := hopt.le_of_isIndependent cand hcand_sub hcand_ind
    rw [totalWeight_unitWeight, hcand_card] at hle
    simpa using hle
  exact ⟨hnodup, hlen, halg, opt, hopt, hopt_ge⟩

/-- **Refutation of Theorem 4.3** (`theo:unw-rev-robust`, `main.tex:358-405`): For every `k ≥ 1`,
Algorithm `Revoke-Unit` is **not** `(2k + 1)`-robust on unit-weight instances with at most `k`
distinct interval lengths. In fact, there is a `Nodup` instance with at most `k` distinct lengths
achieving `ALG = 1` and `OPT ≥ 4k > 2k + 1`. -/
public theorem revokeUnitAlg_not_two_mul_add_one_robust (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsRobustBoundedLengths revokeUnitAlg k ((2 * k + 1 : ℕ) : ℝ) := by
  classical
  intro hrob
  rw [isRobustBoundedLengths_iff] at hrob
  obtain ⟨hnodup, hlen, halg, opt, hopt, hopt_ge⟩ := refSeq_properties k hk
  have hle := hrob (refSeq k) hnodup hlen opt (fun I ↦ decide (I = refMid k)) hopt
  rw [halg, mul_one] at hle
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast at hle
  linarith

/-- **Refutation of Corollary 4.4** (`main.tex:407-409`): For every `k ≥ 1`, there exist a `Nodup`
unit-weight instance with at most `k` distinct lengths, an optimal solution `opt`, and predictions
`prd` such that `ALG < max (OPT - η) (OPT / (2k + 1))`. -/
public theorem revokeUnitAlg_not_max_two_mul_add_one_tradeoff (k : ℕ) (hk : 1 ≤ k) :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ distinctLengthCount (intervalFinset seq) ≤ k ∧
      IsOptimal unitWeight (intervalFinset seq) opt ∧
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) <
        max (totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd)
          (totalWeight unitWeight opt / ((2 * k + 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨hnodup, hlen, halg, opt, hopt, hopt_ge⟩ := refSeq_properties k hk
  refine ⟨refSeq k, opt, fun I ↦ decide (I = refMid k), hnodup, hlen, hopt, ?_⟩
  rw [halg]
  apply lt_max_of_lt_right
  have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ hpos, one_mul]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  linarith

/-- Standing-hypothesis non-vacuity witness for the refutation of Theorem 4.3 at `k = 1`:
there exists a 7-interval `Nodup` instance of uniform length (`distinctLengthCount ≤ 1`) with an
optimal solution of unit weight `≥ 4`, while `Revoke-Unit` outputs weight `1` (violating
`OPT ≤ 3 * ALG`). -/
public theorem revokeUnit_refutation_nonvacuity_k1 :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ (intervalFinset seq).card = 7 ∧
      distinctLengthCount (intervalFinset seq) ≤ 1 ∧
      IsOptimal unitWeight (intervalFinset seq) opt ∧
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) = 1 ∧
      (4 : ℝ) ≤ totalWeight unitWeight opt := by
  classical
  obtain ⟨hnodup, hlen, halg, opt, hopt, hopt_ge⟩ := refSeq_properties 1 le_rfl
  refine ⟨refSeq 1, opt, fun I ↦ decide (I = refMid 1), hnodup, ?_, hlen, hopt, halg, ?_⟩
  · rw [card_intervalFinset_of_nodup hnodup]; rfl
  · norm_num at hopt_ge; linarith

end Papers.arxiv_2502_10314

end

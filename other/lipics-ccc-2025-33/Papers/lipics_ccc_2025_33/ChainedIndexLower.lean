module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs
public import Papers.lipics_ccc_2025_33.Prelims
public import Papers.lipics_ccc_2025_33.ChainedIndexDS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Chained Index Lower Bound (CCC 2025, Section 4)

Formalizes the lower-bound analysis of **Algorithm 2 (`DS`)** on the promise distribution `χ_k`
for `CHAININD_{k,n}`:
- `card_chainIndPromise` and `hardDistChi_toOuterMeasure_toReal`;
- **Claim 30 / Claim 33** (`claim_30_chi_ratio_le_two_unif`);
- **Remark 27** (`remark_27_gamma_bound`) and **Lemma 28** (`lemma_28_good_leaf_acc`);
- **Lemma 29** (`lemma_29_bad_prob_le`) and **Lemma 26** (`lemma_26_acc_le_avg_fixed`);
- **Claim 32** (`claim_32_avg_fixed_le`), **Lemma 31** (`lemma_31_sum_avg_fixed_le`), and the
  counterexample `base2_tail_sum_gt_one` to Eq. (7)'s `≤ 1` bound in base-2 logarithms;
- **Theorem 22** (`theorem_22_chained_index_lower`) and **Theorem 7**
  (`theorem_7_chained_index_randomized`) together with a non-degenerate witness.
-/

public section

namespace Papers.lipics_ccc_2025_33

open PaperLib.CommunicationComplexity
open scoped ENNReal Finset

/-! ### 1. Exact `χ_k` Counting and Claim 30 / Claim 33 -/

private lemma card_stageRectB_zero {k n : ℕ} [NeZero n] (hk : 2 ≤ k) (b : Bool) :
    (stageRectB k n 0 (fun _ : Fin k => (0 : Fin n)) (fun _ => Finset.univ) b).card =
      n ^ k * 2 ^ ((n - 1) * (k - 1) + n) := by
  classical
  let proj : ChainIndInput k n → Fin k → Fin n := fun z j => (z j).1
  let fiber : (Fin k → Fin n) → Finset (ChainIndInput k n) := fun ρ =>
    Fintype.piFinset fun j : Fin k => ({ρ j} : Finset (Fin n)) ×ˢ
      (if h : j.1 + 1 < k then Finset.univ.filter fun f => f (ρ ⟨j.1 + 1, h⟩) = b else Finset.univ)
  have hfeq : ∀ ρ : Fin k → Fin n,
      ((stageRectB k n 0 (fun _ : Fin k => (0 : Fin n))
        (fun _ => Finset.univ) b).filter fun z => proj z = ρ) = fiber ρ := fun ρ => by
    ext z
    simp only [mem_stageRectB, stageRect_zero, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_product, Finset.mem_singleton, fiber]
    refine ⟨fun ⟨hb, hρ⟩ j => ⟨congrFun hρ j, ?_⟩, fun hz => ⟨fun ⟨j, hj⟩ => ?_,
      funext fun j => (hz j).1⟩⟩
    · split_ifs with hj
      · simpa [proj, ← congrFun hρ ⟨j.1 + 1, hj⟩] using hb ⟨j.1, by omega⟩
      · exact Finset.mem_univ _
    · have h2 := (hz ⟨j, by omega⟩).2; have hjk : j + 1 < k := by omega
      simp only [hjk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      simpa [(hz ⟨j + 1, hjk⟩).1] using h2
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t :=
    Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfc : ∀ ρ : Fin k → Fin n,
      ((stageRectB k n 0 (fun _ : Fin k => (0 : Fin n))
        (fun _ => Finset.univ) b).filter fun z => proj z = ρ).card =
        2 ^ ((n - 1) * (k - 1) + n) := fun ρ => by
    rw [hfeq ρ, Fintype.card_piFinset]
    have ht : ∀ j : Fin k, (({ρ j} : Finset (Fin n)) ×ˢ
        (if h : j.1 + 1 < k then Finset.univ.filter fun f : Fin n → Bool => f (ρ ⟨j.1 + 1, h⟩) = b
         else Finset.univ)).card = if j.1 + 1 < k then 2 ^ (n - 1) else 2 ^ n := fun j => by
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      split_ifs
      · exact card_vec_fix_bit _ _
      · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp_rw [ht, Finset.prod_ite]
    have hc1 : (Finset.univ.filter fun j : Fin k => j.1 + 1 < k).card = k - 1 := by
      have heq : Finset.univ.filter (fun j : Fin k => j.1 + 1 < k) =
          Finset.univ.erase ⟨k - 1, by omega⟩ := by ext ⟨j, hj⟩; simp [Fin.ext_iff]; omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.filter fun j : Fin k => ¬ j.1 + 1 < k).card = 1 := by
      have heq : Finset.univ.filter (fun j : Fin k => ¬ j.1 + 1 < k) = {⟨k - 1, by omega⟩} := by
        ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [heq, Finset.card_singleton]
    rw [Finset.prod_const, Finset.prod_const, hc1, hc2, pow_one, ← pow_mul, ← pow_add]
  rw [Finset.sum_congr rfl (fun ρ _ => hfc ρ), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

theorem card_chainIndPromise {k n : ℕ} [NeZero n] (hk : 2 ≤ k) :
    (Finset.univ.filter (chainIndPromise (k := k) (n := n))).card =
      n ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1) := by
  have h := chiCount_eq_add_stageRectB (m := 0) hk (fun _ : Fin k => (0 : Fin n))
    (fun _ => Finset.univ)
  rw [chiCount_def, stageRect_zero, card_stageRectB_zero hk false,
    card_stageRectB_zero hk true] at h
  rw [h, pow_succ _ ((n - 1) * (k - 1) + n)]
  ring

theorem hardDistChi_toOuterMeasure_toReal {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (S : Finset (ChainIndInput k n)) :
    ((hardDistChi k n).toOuterMeasure (S : Set (ChainIndInput k n))).toReal = chiWeight k n S := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe]
  rw [← Finset.sum_filter (p := (· ∈ S))]
  have htot := card_chainIndPromise (k := k) (n := n) hk
  have hval : ∀ z ∈ Finset.univ.filter (· ∈ S), hardDistChi k n z =
      if chainIndPromise z then ((n ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := fun z _ => by rw [hardDistChi_apply, htot]
  rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ.filter (· ∈ S)).filter chainIndPromise = S.filter chainIndPromise := by
    ext a; simp
  rw [hfilt, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, chiWeight_def, chiCount_def, div_eq_mul_inv]
  push_cast; rfl

/-- **Claim 30 / Claim 33** (`paper.md`, lines 783 & 916):
for `t.1 + 1 < k`, advancing from stage `t + 1` to `t + 2` satisfies
`χ_k(R_{t+2}) ≤ 2 · (|X_t| / (n · 2^n)) · χ_k(R_{t+1})`. -/
theorem claim_30_chi_ratio_le_two_unif {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    (t : Fin k) (ht : t.1 + 1 < k) (σ : Fin k → Fin n)
    (X : ∀ _ : Fin k, Finset (Fin n → Bool)) :
    chiWeight k n (stageRect k n (t.1 + 2) σ X) ≤
      2 * ((#(X t) : ℝ) / (n * (2 : ℝ) ^ n)) *
        chiWeight k n (stageRect k n (t.1 + 1) σ X) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h2n_nat : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
  let t1 : Fin k := ⟨t.1 + 1, ht⟩
  let dropMid : ChainIndInput k n → ChainIndInput k n := fun z j =>
    if j = t then ((z t).1, fun _ => false) else if j = t1 then (0, (z t1).2) else z j
  let patch : ChainIndInput k n → (Fin n → Bool) → Fin n → ChainIndInput k n := fun y f ρ j =>
    if j = t then ((y t).1, f) else if j = t1 then (ρ, (y t1).2) else y j
  have hne_tt1 : t ≠ t1 := Fin.ne_of_lt (by simp [Fin.lt_def, t1])
  have hB : ∀ b : Bool, (stageRectB k n (t.1 + 2) σ X b).card * (n * 2 ^ (n - 1)) ≤
      (stageRectB k n (t.1 + 1) σ X b).card * #(X t) := fun b => by
    set A := stageRectB k n (t.1 + 2) σ X b
    set B := stageRectB k n (t.1 + 1) σ X b
    have hAB : A ⊆ B := by
      intro z hz; simp only [A, B, mem_stageRectB, mem_stageRect] at hz ⊢
      refine ⟨fun j => ⟨?_, ?_⟩, hz.2⟩
      · split_ifs with h1
        · simpa [(show j.1 < t.1 + 2 by omega)] using (hz.1 j).1
        · exact Finset.mem_univ _
      · split_ifs with h1
        · simpa [(show j.1 + 1 < t.1 + 2 by omega)] using (hz.1 j).2
        · exact Finset.mem_univ _
    have hfibA : A.card = ∑ y ∈ A.image dropMid, (A.filter fun z => dropMid z = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem dropMid hz)
    have hfibB : B.card = ∑ y ∈ B.image dropMid, (B.filter fun z => dropMid z = y).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem dropMid hz)
    have hA_le : ∀ y, (A.filter fun z => dropMid z = y).card ≤ #(X t) := fun y => by
      refine Finset.card_le_card_of_injOn (fun z => (z t).2) (fun z hz => ?_)
        (fun z1 hz1 z2 hz2 heq => ?_)
      · have hzA := (mem_stageRectB.mp (Finset.mem_filter.mp hz).1).1
        simpa [(show t.1 + 1 < t.1 + 2 by omega)] using (mem_stageRect.mp hzA t).2
      · have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
        have hz1A := (mem_stageRectB.mp (Finset.mem_filter.mp hz1).1).1
        have hz2A := (mem_stageRectB.mp (Finset.mem_filter.mp hz2).1).1
        funext j
        by_cases hjt : j = t
        · rw [hjt]
          have hs1 := (mem_stageRect.mp hz1A t).1; have hs2 := (mem_stageRect.mp hz2A t).1
          simp only [(show t.1 < t.1 + 2 by omega), ↓reduceIte, Finset.mem_singleton] at hs1 hs2
          exact Prod.ext (hs1.trans hs2.symm) heq
        · by_cases hjt1 : j = t1
          · rw [hjt1]
            have hs1 := (mem_stageRect.mp hz1A t1).1; have hs2 := (mem_stageRect.mp hz2A t1).1
            simp only [t1, (show t.1 + 1 < t.1 +
              2 by omega), ↓reduceIte, Finset.mem_singleton] at hs1 hs2
            have hx := congrArg Prod.snd (congrFun (h1.trans h2.symm) t1)
            simp only [dropMid, hne_tt1.symm, ↓reduceIte] at hx
            exact Prod.ext (hs1.trans hs2.symm) hx
          · simpa [dropMid, hjt, hjt1] using congrFun (h1.trans h2.symm) j
    have hB_ge : ∀ y ∈ A.image dropMid, n * 2 ^ (n - 1) ≤ (B.filter fun z => dropMid z =
      y).card := by
      intro y hy; obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hy
      let validPairs : Finset (Fin n × (Fin n → Bool)) := Finset.univ.filter fun p => p.2 p.1 = b
      have hcard_vp : validPairs.card = n * 2 ^ (n - 1) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        have heq : ∀ ρ : Fin n, (validPairs.filter fun p => p.1 = ρ).card = 2 ^ (n - 1) :=
          fun ρ => by
          rw [← card_vec_fix_bit ρ b]
          refine Finset.card_bij (fun p _ => p.2)
            (fun p hp => by simp only [Finset.mem_filter, validPairs, Finset.mem_univ,
              true_and] at hp ⊢; rw [← hp.2]; exact hp.1)
            (fun p1 hp1 p2 hp2 h =>
              Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h)
            (fun f hf => ⟨(ρ, f), by simpa [validPairs] using hf, rfl⟩)
        rw [Finset.sum_congr rfl (fun ρ _ => heq ρ), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [← hcard_vp]
      refine Finset.card_le_card_of_injOn (fun p => patch (dropMid z₀) p.2 p.1)
        (fun p hp => ?_) (fun p1 _ p2 _ heq => ?_)
      · have hp' : p.2 p.1 = b := by rw [Finset.mem_coe] at hp; exact (Finset.mem_filter.mp hp).2
        have hz₀_rect := mem_stageRectB.mp hz₀
        rw [Finset.mem_coe, Finset.mem_filter, mem_stageRectB, mem_stageRect]
        refine ⟨⟨fun j => ⟨?_, ?_⟩, fun ⟨j, hj_lt⟩ => ?_⟩, funext fun j => ?_⟩
        · by_cases hjt : j = t
          · rw [hjt]; simpa [patch, dropMid, show t.1 < t.1 + 1 by omega, show t.1 < t.1 +
            2 by omega] using
              (mem_stageRect.mp hz₀_rect.1 t).1
          · by_cases hjt1 : j = t1
            · rw [hjt1]; simp [patch, hne_tt1.symm, t1]
            · have := (mem_stageRect.mp hz₀_rect.1 j).1
              simp only [patch, dropMid, hjt, hjt1, ↓reduceIte]
              split_ifs at this ⊢ with hj1 hj2
              · exact this
              · exfalso; exact hj2 (by omega)
              · exact Finset.mem_univ _
              · exact Finset.mem_univ _
        · by_cases hjt : j = t
          · rw [hjt]; simp [patch]
          · by_cases hjt1 : j = t1
            · rw [hjt1]; simp [patch, hne_tt1.symm, t1, show ¬ t.1 + 1 + 1 < t.1 + 1 by omega]
            · have := (mem_stageRect.mp hz₀_rect.1 j).2
              simp only [patch, dropMid, hjt, hjt1, ↓reduceIte]
              split_ifs at this ⊢ with hj1 hj2
              · exact this
              · exfalso; exact hj2 (by omega)
              · exact Finset.mem_univ _
              · exact Finset.mem_univ _
        · by_cases hjt : j = t.1
          · rw [(Fin.ext hjt : (⟨j, by omega⟩ : Fin k) =
            t), (Fin.ext (by simp [t1, hjt]) : (⟨j + 1, by omega⟩ : Fin k) = t1)]
            simp only [patch, ↓reduceIte, hne_tt1.symm]; exact hp'
          · have hneq_t : (⟨j, by omega⟩ : Fin k) ≠ t := fun h => hjt (congrArg Fin.val h)
            have hneq_t1 : (⟨j + 1, by omega⟩ : Fin k) ≠ t1 := fun h =>
              hjt (by have := congrArg Fin.val h; simp [t1] at this; omega)
            have hval1 : (patch (dropMid z₀) p.2 p.1 ⟨j, by omega⟩).2 = (z₀ ⟨j, by omega⟩).2 := by
              by_cases h1 : (⟨j, by omega⟩ : Fin k) = t1
              · simp [patch, dropMid, h1, hne_tt1.symm]
              · simp [patch, dropMid, hneq_t, h1]
            have hval2 : (patch (dropMid z₀) p.2 p.1 ⟨j + 1, by omega⟩).1 =
              (z₀ ⟨j + 1, by omega⟩).1 := by
              by_cases h1 : (⟨j + 1, by omega⟩ : Fin k) = t
              · simp [patch, dropMid, h1]
              · simp [patch, dropMid, hneq_t1, h1]
            rw [hval1, hval2]; exact hz₀_rect.2 ⟨j, hj_lt⟩
        · by_cases hjt : j = t
          · rw [hjt]; simp [dropMid, patch]
          · by_cases hjt1 : j = t1
            · rw [hjt1]; simp [dropMid, patch, hne_tt1.symm]
            · simp [dropMid, patch, hjt, hjt1]
      · have hp1 := congrArg Prod.fst (congrFun heq t1); have hp2 :=
        congrArg Prod.snd (congrFun heq t)
        simp only [patch, ↓reduceIte, hne_tt1.symm] at hp1 hp2; exact Prod.ext hp1 hp2
    calc A.card * (n * 2 ^ (n - 1))
        = ∑ y ∈ A.image dropMid, (A.filter fun z => dropMid z = y).card * (n * 2 ^ (n - 1)) := by
            rw [hfibA, Finset.sum_mul]
      _ ≤ ∑ y ∈ A.image dropMid, #(X t) * (B.filter fun z => dropMid z = y).card := by
            refine Finset.sum_le_sum fun y hy => ?_
            have h1 := hA_le y; have h2 := hB_ge y hy; nlinarith
      _ = #(X t) * ∑ y ∈ A.image dropMid, (B.filter fun z => dropMid z = y).card := by
        rw [← Finset.mul_sum]
      _ ≤ #(X t) * B.card := by
            gcongr; rw [hfibB]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_image hAB)
      _ = B.card * #(X t) := mul_comm _ _
  have hcount_le : chiCount k n (stageRect k n (t.1 + 2) σ X) * (n * 2 ^ n) ≤
      2 * chiCount k n (stageRect k n (t.1 + 1) σ X) * #(X t) := by
    rw [chiCount_eq_add_stageRectB hk, chiCount_eq_add_stageRectB hk, h2n_nat]
    have hF := hB false; have hT := hB true; nlinarith
  have hcast : (chiCount k n (stageRect k n (t.1 + 2) σ X) : ℝ) * (n * (2 : ℝ) ^ n) ≤
      2 * (chiCount k n (stageRect k n (t.1 + 1) σ X) : ℝ) * (#(X t) : ℝ) := by
        exact_mod_cast hcount_le
  have hdenom : (0 : ℝ) < (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1) := by positivity
  have h2n_pos : (0 : ℝ) < n * (2 : ℝ) ^ n := by positivity
  have hdiv := div_le_div_of_nonneg_right hcast hdenom.le
  rw [chiWeight_def, chiWeight_def]
  calc chiCount k n (stageRect k n (t.1 + 2) σ X) /
        ((n : ℝ) ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1))
      = (chiCount k n (stageRect k n (t.1 + 2) σ X) : ℝ) * (n * 2 ^ n) /
          ((n : ℝ) ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1)) / (n * 2 ^ n) := by
            field_simp [hn_pos.ne']
    _ ≤ (2 * (chiCount k n (stageRect k n (t.1 + 1) σ X) : ℝ) * (#(X t) : ℝ)) /
          ((n : ℝ) ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1)) / (n * 2 ^ n) :=
          div_le_div_of_nonneg_right hdiv h2n_pos.le
    _ = 2 * ((#(X t) : ℝ) / (n * 2 ^ n)) *
          (chiCount k n (stageRect k n (t.1 + 1) σ X) /
            ((n : ℝ) ^ k * 2 ^ ((n - 1) * (k - 1) + n + 1))) := by ring

/-! ### 2. Remark 27 and Lemma 28 -/

/-- **Remark 27** (`paper.md`, line 701): for `m ≥ 1` and `ε ∈ (0, 1/4]`,
`log₂(1 + ((1 - 2ε)/(1 + 2ε))^{1/m}) ≤ 1 - 2ε/m`. -/
theorem remark_27_gamma_bound {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ))) ≤ 1 - 2 * ε / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p : 0 < 1 + 2 * ε := by linarith
  have h1m : 0 < 1 - 2 * ε := by linarith
  have hexp_ratio : (1 - 2 * ε) / (1 + 2 * ε) ≤ Real.exp (-4 * ε) := by
    let f : ℝ → ℝ := fun x => (1 + x) * Real.exp (-2 * x) - (1 - x)
    have hf_deriv : ∀ x, HasDerivAt f (1 - (1 + 2 * x) * Real.exp (-2 * x)) x := fun x => by
      have h1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have h2 : HasDerivAt (fun t => Real.exp (-2 * t)) (Real.exp (-2 * x) * (-2)) x := by
        convert ((hasDerivAt_id' x).const_mul (-2)).exp using 1; ring
      have h3 : HasDerivAt (fun t => 1 - t) (-1) x := by simpa using (hasDerivAt_id' x).const_sub 1
      convert (h1.mul h2).sub h3 using 1; ring
    have hf_mono : MonotoneOn f (Set.Icc 0 (2 * ε)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt) fun x _ => ?_
      rw [(hf_deriv x).deriv, sub_nonneg]
      calc (1 + 2 * x) * Real.exp (-2 * x)
          ≤ Real.exp (2 * x) * Real.exp (-2 * x) := by
            gcongr; linarith [Real.add_one_le_exp (2 * x)]
        _ = 1 := by rw [← Real.exp_add]; simp
    have h0le := hf_mono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith)
    simp only [f, add_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at h0le
    rw [div_le_iff₀ h1p, show (-4 : ℝ) * ε = -2 * (2 * ε) by ring]; linarith
  set u : ℝ := 2 * ε / m
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hm_pos]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hrpow : ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) ≤ Real.exp (-2 * u) :=
    (Real.rpow_le_rpow (by positivity) hexp_ratio (by positivity)).trans
      (le_of_eq (by rw [← Real.exp_mul]; congr 1; simp only [u]; ring))
  have h2pow : Real.exp (-2 * u) ≤ 2 * (2 : ℝ) ^ (-u) - 1 := by
    let c : ℝ := 2 - Real.log 2
    let g : ℝ → ℝ := fun v => 2 * Real.exp (c * v) - Real.exp (2 * v)
    have hg_deriv : ∀ v, HasDerivAt g (2 * Real.exp (c * v) * (c - Real.exp (v * Real.log 2))) v :=
      fun v => by
        have h1 : HasDerivAt (fun t => 2 * Real.exp (c * t)) (2 * (Real.exp (c * v) * c)) v := by
          convert ((hasDerivAt_id' v).const_mul c).exp.const_mul 2 using 1; ring
        have h2 : HasDerivAt (fun t => Real.exp (2 * t)) (Real.exp (2 * v) * 2) v := by
          convert ((hasDerivAt_id' v).const_mul 2).exp using 1; ring
        convert h1.sub h2 using 1
        have hexp : Real.exp (c * v) * Real.exp (v * Real.log 2) = Real.exp (2 * v) := by
          rw [← Real.exp_add]; congr 1; simp only [c]; ring
        linarith
    have hgu : 1 ≤ g u := by
      by_cases hcmp : Real.exp (u * Real.log 2) ≤ c
      · have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun v _ => (hg_deriv v).continuousAt.continuousWithinAt)
            (fun v _ => (hg_deriv v).differentiableAt.differentiableWithinAt) fun v hv => ?_
          have hv' := interior_subset hv; rw [(hg_deriv v).deriv]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr
            ((Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hv'.2 (Real.log_nonneg one_le_two))).trans hcmp))
        have h0 := hg_mono (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0.le
        rw [show g 0 = 1 by simp [g]; norm_num] at h0; exact h0
      · push Not at hcmp
        have hg_anti : AntitoneOn g (Set.Icc u (1 / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun v _ => (hg_deriv v).continuousAt.continuousWithinAt)
            (fun v _ => (hg_deriv v).differentiableAt.differentiableWithinAt) fun v hv => ?_
          have hv' := interior_subset hv; rw [(hg_deriv v).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
            (hcmp.le.trans (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hv'.1 (Real.log_nonneg one_le_two)))))
        have hhalf := hg_anti (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1) hu1
        have hsq : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
          rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← Real.exp_nat_mul]
          simp [show (2 : ℝ) * (Real.log 2 / 2) = Real.log 2 by ring,
            Real.exp_log (by positivity : (0 : ℝ) < 2)]
        have hghalf : g (1 / 2) = Real.exp 1 * (Real.sqrt 2 - 1) := by
          simp only [g, c]
          have h1 : Real.exp ((2 - Real.log 2) * (1 / 2)) = Real.exp 1 * (Real.sqrt 2)⁻¹ := by
            rw [← hsq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          have hsq2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
            rw [eq_comm, eq_mul_inv_iff_mul_eq₀ (Real.sqrt_ne_zero'.mpr (by positivity)),
              Real.mul_self_sqrt (by positivity)]
          rw [h1, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
          calc 2 * (Real.exp 1 * (Real.sqrt 2)⁻¹) - Real.exp 1
              = Real.exp 1 * (2 * (Real.sqrt 2)⁻¹ - 1) := by ring
            _ = Real.exp 1 * (Real.sqrt 2 - 1) := by rw [hsq2]
        have hexp1 : 2.718 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hrt2 : 1.41 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        exact (by rw [hghalf]; nlinarith : 1 ≤ g (1 / 2)).trans hhalf
    have h2u : (2 : ℝ) ^ (-u) = Real.exp (-u * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
    rw [h2u, le_sub_iff_add_le]
    calc Real.exp (-2 * u) + 1
        = Real.exp (-2 * u) * (1 + Real.exp (2 * u)) := by
          rw [mul_add, mul_one, ← Real.exp_add]; simp
      _ ≤ Real.exp (-2 * u) * (g u + Real.exp (2 * u)) := by gcongr
      _ = 2 * Real.exp (-u * Real.log 2) := by
            simp only [g, c]; rw [sub_add_cancel, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hsum_le : 1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) ≤ (2 : ℝ) ^ (1 - u) := by
    have h1u : (2 : ℝ) ^ (1 - u) = 2 * (2 : ℝ) ^ (-u) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    linarith
  have hpos_lhs : 0 < 1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) := by positivity
  calc Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)))
      ≤ Real.logb 2 ((2 : ℝ) ^ (1 - u)) := Real.logb_le_logb_of_le (by norm_num) hpos_lhs hsum_le
    _ = 1 - u := by rw [Real.logb_rpow (by norm_num) (by norm_num)]

/-- Set of talking parties (`partyDepth ≥ 1`) of a `OneWayTree`. -/
def talkingParties {k n : ℕ} (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    Finset (Fin k) :=
  Finset.univ.filter fun t => 1 ≤ P.partyDepth t.1

@[simp] lemma mem_talkingParties {k n : ℕ}
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k) :
    t ∈ talkingParties P ↔ 1 ≤ P.partyDepth t.1 := by
  simp [talkingParties]

private lemma dsStartStates_silent_univ {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    (∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm,
      (∀ t, s.tree.partyDepth t ≤ P.partyDepth t) ∧
      (∀ j : Fin k, P.partyDepth j.1 = 0 → s.sets j = Finset.univ)) ∧
    (∀ ℓ ∈ dsLeaves γ hγ hk P, ∀ j : Fin k, P.partyDepth j.1 = 0 → ℓ.sets j = Finset.univ) := by
  have hst : ∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm,
      (∀ t, s.tree.partyDepth t ≤ P.partyDepth t) ∧
      (∀ j : Fin k, P.partyDepth j.1 = 0 → s.sets j = Finset.univ) := by
    intro m hm; induction m with
    | zero =>
        intro s hs; simp only [dsStartStates_zero, List.mem_map] at hs; obtain ⟨_, _, rfl⟩ := hs
        exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
    | succ m ih =>
        intro s' hs'; simp only [dsStartStates_succ, List.mem_flatMap] at hs'
        obtain ⟨s, hs, e, he, hrest⟩ := hs'
        cases hnext : e.next with
        | inl _ => simp [hnext] at hrest
        | inr p =>
            obtain ⟨hnm, cont⟩ := p; simp only [hnext, List.mem_map] at hrest
            obtain ⟨ρ, _, rfl⟩ := hrest
            obtain ⟨ih1, ih2⟩ := ih (by omega) s hs
            have hep := partyRoundAux_partyDepth γ (by omega : m < k) _ _ _ _ _ _ _ _ e he
            refine ⟨fun t => (hep.2.1 hnm cont hnext t).trans (ih1 t), fun j hj => ?_⟩
            simp only [dsStepState_sets]
            by_cases hjm : j.1 = m
            · have hjm' : j = ⟨m, by omega⟩ := Fin.ext hjm
              rw [hjm', Function.update_self]; rw [hjm'] at hj
              exact (hep.1 (Nat.eq_zero_of_le_zero (hj ▸ ih1 m))).1.trans (ih2 ⟨m, by omega⟩ hj)
            · have hjm' : j ≠ ⟨m, by omega⟩ := fun h => hjm (congrArg Fin.val h)
              rw [Function.update_of_ne hjm']; exact ih2 j hj
  refine ⟨hst, fun ℓ hℓ j hj => ?_⟩
  simp only [dsLeaves_def, List.mem_flatMap, List.mem_filterMap] at hℓ
  obtain ⟨s, hs, e, he, hsome⟩ := hℓ
  cases hnext : e.next with
  | inr p => obtain ⟨hnm, _⟩ := p; exfalso; omega
  | inl out =>
      simp only [hnext, Option.some.injEq] at hsome; subst hsome
      obtain ⟨ih1, ih2⟩ := hst (k - 1) (Nat.sub_lt hk one_pos) s hs
      have hep := partyRoundAux_partyDepth γ (Nat.sub_lt hk one_pos) _ _ _ _ _ _ _ _ e he
      simp only [dsMakeLeaf_sets]
      by_cases hjl : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩
      · rw [hjl, Function.update_self]; rw [hjl] at hj
        exact (hep.1 (Nat.eq_zero_of_le_zero (hj ▸ ih1 (k - 1)))).1.trans
          (ih2 ⟨k - 1, Nat.sub_lt hk one_pos⟩ hj)
      · rw [Function.update_of_ne hjl]; exact ih2 j hj

private lemma card_leaf_rect_fiber {k n : ℕ} {γ : ℝ} (hk : 2 ≤ k) (ℓ : DSLeaf k n γ)
    (xLast : Fin n → Bool)
    (hxLast : xLast ∈ (ℓ.sets ⟨k - 1, by omega⟩).map (vecBoolEquiv n).symm.toEmbedding)
    (b : Bool) :
    (ℓ.rectFinset.filter fun z =>
        (∀ i : Fin (k - 1), (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = b) ∧
        (z ⟨k - 1, by omega⟩).2 = xLast).card =
      ∏ i : Fin (k - 1),
        (((ℓ.sets ⟨i.1, by omega⟩).map (vecBoolEquiv n).symm.toEmbedding).filter
          fun g => g (ℓ.σ ⟨i.1 + 1, by omega⟩) = b).card := by
  classical
  let lastFin : Fin k := ⟨k - 1, by omega⟩
  let boolSets : Fin k → Finset (Fin n → Bool) :=
    fun j => (ℓ.sets j).map (vecBoolEquiv n).symm.toEmbedding
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij (fun z _ i => (z ⟨i.1, by omega⟩).2) (fun z hz => ?_)
    (fun z1 hz1 z2 hz2 h => ?_) (fun f hf => ?_)
  · simp only [Finset.mem_filter, DSLeaf.rectFinset_eq, mem_stageRect] at hz
    simp only [Fintype.mem_piFinset, Finset.mem_filter]
    intro i; refine ⟨by simpa [boolSets, (show i.1 + 1 < k + 1 by omega)] using
      (hz.1 ⟨i.1, by omega⟩).2, ?_⟩
    have hsig1 : (z ⟨i.1 + 1, by omega⟩).1 = ℓ.σ ⟨i.1 + 1, by omega⟩ := by
      simpa [(show i.1 + 1 < k + 1 by omega)] using (hz.1 ⟨i.1 + 1, by omega⟩).1
    rw [← hsig1]; exact hz.2.1 i
  · simp only [Finset.mem_filter, DSLeaf.rectFinset_eq, mem_stageRect] at hz1 hz2
    funext j; by_cases hj : j.1 < k - 1
    · have hs1 := (hz1.1 j).1; have hs2 := (hz2.1 j).1
      simp only [(show j.1 < k + 1 by omega), ↓reduceIte, Finset.mem_singleton] at hs1 hs2
      exact Prod.ext (hs1.trans hs2.symm) (congrFun h ⟨j.1, hj⟩)
    · have hjl : j = lastFin := Fin.ext (by simp [lastFin]; omega); subst hjl
      have hs1 := (hz1.1 lastFin).1; have hs2 := (hz2.1 lastFin).1
      simp only [lastFin, (show k - 1 < k +
        1 by omega), ↓reduceIte, Finset.mem_singleton] at hs1 hs2
      exact Prod.ext (hs1.trans hs2.symm) (hz1.2.2.trans hz2.2.2.symm)
  · simp only [Fintype.mem_piFinset, Finset.mem_filter] at hf
    let z : ChainIndInput k n := fun j =>
      if h : j.1 < k - 1 then (ℓ.σ j, f ⟨j.1, h⟩) else (ℓ.σ lastFin, xLast)
    refine ⟨z, ?_, funext fun i => by simp [z, i.isLt]⟩
    simp only [Finset.mem_filter, DSLeaf.rectFinset_eq, mem_stageRect]
    refine ⟨fun j => ⟨?_, ?_⟩, fun i => ?_, ?_⟩
    · have hj_lt : j.1 < k := j.isLt
      dsimp only [z]; simp only [(show j.1 < k + 1 by omega), ↓reduceIte, Finset.mem_singleton]
      split_ifs with hj
      · rfl
      · exact congrArg ℓ.σ (Fin.ext (by simp [lastFin]; omega))
    · dsimp only [z]; simp only [(show j.1 + 1 < k + 1 by omega), ↓reduceIte]
      split_ifs with hj
      · exact (hf ⟨j.1, hj⟩).1
      · have : j = lastFin := Fin.ext (by simp [lastFin]; omega); subst this; exact hxLast
    · have hi_lt : i.1 < k - 1 := i.isLt
      have h1 : (z ⟨i.1, by omega⟩).2 = f i := by simp [z, hi_lt]
      have h2 : (z ⟨i.1 + 1, by omega⟩).1 = ℓ.σ ⟨i.1 + 1, by omega⟩ := by
        dsimp only [z]; split_ifs with h'
        · rfl
        · have heq : (⟨i.1 + 1, by omega⟩ : Fin k) = lastFin :=
            Fin.ext (by simp [lastFin]; omega)
          rw [heq]
      rw [h1, h2]; exact (hf i).2
    · dsimp only [z, lastFin]; split_ifs with h <;> [omega; rfl]

private def leafFactor {k n : ℕ} {γ : ℝ} (hk : 2 ≤ k) (ℓ : DSLeaf k n γ)
    (i : Fin (k - 1)) (b : Bool) : ℕ :=
  (((ℓ.sets ⟨i.1, by omega⟩).map (vecBoolEquiv n).symm.toEmbedding).filter
    fun g => g (ℓ.σ ⟨i.1 + 1, by omega⟩) = b).card

private def leafFib {k n : ℕ} {γ : ℝ} (hk : 2 ≤ k) (ℓ : DSLeaf k n γ) (b : Bool) : ℕ :=
  ∏ i : Fin (k - 1), leafFactor hk ℓ i b

private lemma leaf_step_bias {k n : ℕ} [NeZero n] {γ : ℝ} (hk : 2 ≤ k)
    {ℓ : DSLeaf k n γ} (hbad : ℓ.bad = false) (i : Fin (k - 1)) :
    ((2 : ℝ) ^ γ - 1) * (leafFactor hk ℓ i false : ℝ) ≤ (leafFactor hk ℓ i true : ℝ) ∧
    ((2 : ℝ) ^ γ - 1) * (leafFactor hk ℓ i true : ℝ) ≤ (leafFactor hk ℓ i false : ℝ) ∧
    (ℓ.sets ⟨i.1, by omega⟩ = Finset.univ →
      (leafFactor hk ℓ i false : ℝ) = (leafFactor hk ℓ i true : ℝ)) := by
  classical
  have hmem : ℓ.σ ⟨i.1 + 1, by omega⟩ ∈ ℓ.unfixed ⟨i.1, by omega⟩ := ℓ.bad_false_mem hbad i
  have hcard_eq : ∀ b : Bool, leafFactor hk ℓ i b =
      ((ℓ.sets ⟨i.1, by omega⟩).filter fun v =>
        v (ℓ.σ ⟨i.1 + 1, by omega⟩) = (if b then 1 else 0)).card := fun b => by
    refine Finset.card_bij (fun g _ => vecBoolEquiv n g)
      (fun g hg => by
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hg ⊢
        obtain ⟨⟨v, hv, rfl⟩, hb⟩ := hg
        exact ⟨by simpa using hv, by cases b <;> simp [hb]⟩)
      (fun _ _ _ _ h => (vecBoolEquiv n).injective h)
      (fun v hv => by
        simp only [Finset.mem_filter] at hv
        refine ⟨(vecBoolEquiv n).symm v, Finset.mem_filter.mpr
          ⟨Finset.mem_map.mpr ⟨v, hv.1, rfl⟩, ?_⟩, by simp⟩
        cases b <;> simp [hv.2])
  have hu : (ℓ.sets ⟨i.1, by omega⟩).filter (fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 0) ∪
      (ℓ.sets ⟨i.1, by omega⟩).filter (fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 1) =
      ℓ.sets ⟨i.1, by omega⟩ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
    rcases (by omega : (v (ℓ.σ ⟨i.1 + 1, by omega⟩)).1 = 0 ∨
        (v (ℓ.σ ⟨i.1 + 1, by omega⟩)).1 = 1) with h0 | h1
    · left; exact ⟨hv, Fin.ext h0⟩
    · right; exact ⟨hv, Fin.ext h1⟩
  have hd : Disjoint ((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 0)
      ((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 1) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; cases this
  have hs : ((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 0).card +
      ((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 1).card =
      (ℓ.sets ⟨i.1, by omega⟩).card := by rw [← Finset.card_union_of_disjoint hd, hu]
  have hpos : (0 : ℝ) < (ℓ.sets ⟨i.1, by omega⟩).card :=
    Nat.cast_pos.mpr (ℓ.sets_nonempty ⟨i.1, by omega⟩).card_pos
  have hbound : ∀ c : Fin 2,
      (((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = c).card : ℝ) ≤
        (2 : ℝ) ^ (-γ) * ((ℓ.sets ⟨i.1, by omega⟩).card : ℝ) := fun c => by
    have hp := flatProjPMF_singleton_le_rpow (n := 2) (ℓ.sets_nonempty ⟨i.1, by omega⟩)
      (ℓ.dense ⟨i.1, by omega⟩) hmem c
    exact (div_le_iff₀ hpos).mp (by simpa using hp)
  have h2g : (0 : ℝ) < (2 : ℝ) ^ γ := by positivity
  have hinv : (2 : ℝ) ^ (-γ) * (2 : ℝ) ^ γ = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hsumR : (((ℓ.sets ⟨i.1, by omega⟩).filter fun v =>
        v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 0).card : ℝ) +
      (((ℓ.sets ⟨i.1, by omega⟩).filter fun v => v (ℓ.σ ⟨i.1 + 1, by omega⟩) = 1).card : ℝ) =
      ((ℓ.sets ⟨i.1, by omega⟩).card : ℝ) := by exact_mod_cast hs
  rw [hcard_eq false, hcard_eq true]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right (hbound 0) h2g.le],
    by nlinarith [mul_le_mul_of_nonneg_right (hbound 1) h2g.le], fun huniv => ?_⟩
  have hfin2 : ∀ c : Fin 2, (Finset.univ.filter fun v : Fin n → Fin 2 =>
      v (ℓ.σ ⟨i.1 + 1, by omega⟩) = c).card = 2 ^ (n - 1) := fun c => by
    rw [← card_vec_fix_bit (ℓ.σ ⟨i.1 + 1, by omega⟩) (c == 1)]
    refine Finset.card_bij (fun v _ => (vecBoolEquiv n).symm v)
      (fun v hv => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                      fin_cases c <;> simp [hv])
      (fun _ _ _ _ h => (vecBoolEquiv n).symm.injective h)
      (fun f hf => ⟨vecBoolEquiv n f, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        fin_cases c <;> simp [hf], by simp⟩)
  rw [huniv, hfin2 0, hfin2 1]

private lemma leaf_split_counts {k n : ℕ} {γ : ℝ} (hk : 2 ≤ k) (ℓ : DSLeaf k n γ) :
    let lastFin : Fin k := ⟨k - 1, by omega⟩
    let boolSets := fun j => (ℓ.sets j).map (vecBoolEquiv n).symm.toEmbedding
    (ℓ.rectFinset.filter fun z =>
        chainIndPromise z ∧ ℓ.outFn (z lastFin) = chainIndTarget hk z).card =
      ∑ xLast ∈ boolSets lastFin, leafFib hk ℓ (ℓ.outFn (ℓ.σ lastFin, xLast)) ∧
    chiCount k n ℓ.rectFinset =
      ∑ _xLast ∈ boolSets lastFin, (leafFib hk ℓ false + leafFib hk ℓ true) := by
  classical
  let lastFin : Fin k := ⟨k - 1, by omega⟩
  let boolSets : Fin k → Finset (Fin n → Bool) :=
    fun j => (ℓ.sets j).map (vecBoolEquiv n).symm.toEmbedding
  refine ⟨?_, ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun z => (z lastFin).2) (t := boolSets lastFin)
      (fun z hz => by
        have hzr := (Finset.mem_filter.mp hz).1; rw [DSLeaf.rectFinset_eq] at hzr
        simpa [lastFin, boolSets, (show (k - 1) + 1 < k + 1 by omega)] using
          (mem_stageRect.mp hzr lastFin).2)]
    refine Finset.sum_congr rfl fun xLast hxLast => ?_
    have hfilt : (ℓ.rectFinset.filter fun z =>
          chainIndPromise z ∧ ℓ.outFn (z lastFin) = chainIndTarget hk z).filter
          (fun z => (z lastFin).2 = xLast) =
        ℓ.rectFinset.filter fun z =>
          (∀ i : Fin (k - 1),
            (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = ℓ.outFn (ℓ.σ lastFin, xLast)) ∧
          (z lastFin).2 = xLast := by
      ext z; simp only [Finset.mem_filter, DSLeaf.rectFinset_eq, mem_stageRect,
        chainIndPromise_iff, chainIndTarget_eq]
      refine ⟨fun ⟨⟨hzr, ⟨b, hb⟩, hout⟩, hx⟩ => ⟨hzr, ?_, hx⟩, fun ⟨hzr, hb, hx⟩ => ?_⟩
      · have hsig : (z lastFin).1 = ℓ.σ lastFin := by
          simpa [lastFin, (show k - 1 < k + 1 by omega)] using (hzr lastFin).1
        have h1 := hb ⟨k - 2, by omega⟩
        have hk2 : (⟨k - 2 + 1, by omega⟩ : Fin k) = lastFin := Fin.ext (by simp [lastFin]; omega)
        have hzl : z lastFin = (ℓ.σ lastFin, xLast) := Prod.ext hsig hx
        rw [hk2, ← hout, hzl] at h1; simpa [h1] using hb
      · refine ⟨⟨hzr, ⟨ℓ.outFn (ℓ.σ lastFin, xLast), hb⟩, ?_⟩, hx⟩
        have hsig : (z lastFin).1 = ℓ.σ lastFin := by
          simpa [lastFin, (show k - 1 < k + 1 by omega)] using (hzr lastFin).1
        have h1 := hb ⟨k - 2, by omega⟩
        have hk2 : (⟨k - 2 + 1, by omega⟩ : Fin k) = lastFin := Fin.ext (by simp [lastFin]; omega)
        have hzl : z lastFin = (ℓ.σ lastFin, xLast) := Prod.ext hsig hx
        rw [hk2] at h1; rw [hzl] at h1 ⊢; exact h1.symm
    rw [hfilt]; exact card_leaf_rect_fiber hk ℓ xLast hxLast (ℓ.outFn (ℓ.σ lastFin, xLast))
  · rw [chiCount_def, Finset.card_eq_sum_card_fiberwise (f := fun z => (z lastFin).2)
      (t := boolSets lastFin) (fun z hz => by
        have hzr := (Finset.mem_filter.mp hz).1; rw [DSLeaf.rectFinset_eq] at hzr
        simpa [lastFin, boolSets, (show (k - 1) + 1 < k + 1 by omega)] using
          (mem_stageRect.mp hzr lastFin).2)]
    refine Finset.sum_congr rfl fun xLast hxLast => ?_
    have hunion : ((ℓ.rectFinset.filter chainIndPromise).filter fun z => (z lastFin).2 = xLast) =
        ((ℓ.rectFinset.filter fun z => (∀ i : Fin (k - 1),
            (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = false) ∧ (z lastFin).2 = xLast) ∪
          (ℓ.rectFinset.filter fun z => (∀ i : Fin (k - 1),
            (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = true) ∧ (z lastFin).2 = xLast)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union, chainIndPromise_iff,
        Bool.exists_bool]; tauto
    have hdisj : Disjoint
        (ℓ.rectFinset.filter fun z => (∀ i : Fin (k - 1),
            (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = false) ∧ (z lastFin).2 = xLast)
        (ℓ.rectFinset.filter fun z => (∀ i : Fin (k - 1),
            (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = true) ∧ (z lastFin).2 = xLast) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have := ((Finset.mem_filter.mp h1).2.1 ⟨0, by omega⟩).symm.trans
          ((Finset.mem_filter.mp h2).2.1 ⟨0, by omega⟩)
        cases this
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_leaf_rect_fiber hk ℓ xLast hxLast false, card_leaf_rect_fiber hk ℓ xLast hxLast true]
    rfl

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Active-party-count version of **Lemma 28**: on every good leaf (`ℓ.bad = false`), `ℓ.outFn`
achieves accuracy at most `1/2 + ε` under `χ_k` whenever at most `m` (`1 ≤ m`) coordinates
`i < k - 1` have `ℓ.sets i ≠ Finset.univ`. -/
theorem lemma_28_good_leaf_acc_of_card_le {k n m : ℕ} [NeZero n] {γ ε : ℝ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hγ1 : γ ≤ 1)
    (hγ : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ))) ≤ γ)
    {ℓ : DSLeaf k n γ} (hbad : ℓ.bad = false)
    (hcard : (Finset.univ.filter fun i : Fin (k - 1) =>
      ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ m) :
    ((ℓ.rectFinset.filter fun z =>
        chainIndPromise z ∧ ℓ.outFn (z ⟨k - 1, by omega⟩) = chainIndTarget hk z).card : ℝ) ≤
      (1 / 2 + ε) * (chiCount k n ℓ.rectFinset : ℝ) := by
  classical
  have h1p : 0 < 1 + 2 * ε := by linarith
  have hpow_pos : 0 < ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) h1p) _
  have hγ_pos : 0 < γ := (Real.logb_pos (by norm_num) (by linarith)).trans_le hγ
  have hratio_pow : ((1 - 2 * ε) / (1 + 2 * ε)) ≤ ((2 : ℝ) ^ γ - 1) ^ m := by
    have hpos : 0 < 1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) := by linarith
    have hge_one : 1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) ≤ (2 : ℝ) ^ γ :=
      ((Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hpos).symm.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ)
    have hpow_max := Real.rpow_le_rpow hpow_pos.le
      (by linarith : ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ)) ≤ (2 : ℝ) ^ γ - 1)
      (Nat.cast_nonneg m)
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [← Real.rpow_mul (div_nonneg (by linarith) h1p.le), one_div_mul_cancel hm_ne,
      Real.rpow_one, Real.rpow_natCast] at hpow_max
    exact hpow_max
  let lastFin : Fin k := ⟨k - 1, by omega⟩
  have hfib_ratio : ∀ b : Bool,
      (leafFib hk ℓ b : ℝ) ≤ (1 / 2 + ε) * ((leafFib hk ℓ false : ℝ) + (leafFib hk ℓ true : ℝ)) :=
    fun b => by
    have hprod_le : ((1 - 2 * ε) / (1 + 2 * ε)) * (leafFib hk ℓ b : ℝ) ≤
        (leafFib hk ℓ (!b) : ℝ) := by
      let r : Fin (k - 1) → ℝ := fun i =>
        if ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ then (2 : ℝ) ^ γ - 1 else 1
      have hr_nn : ∀ i : Fin (k - 1), 0 ≤ r i := fun i => by
        dsimp only [r]; split_ifs
        · linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hγ_pos]
        · norm_num
      have hfac : ∀ i : Fin (k - 1),
          r i * (leafFactor hk ℓ i b : ℝ) ≤ (leafFactor hk ℓ i (!b) : ℝ) := fun i => by
        have hs := leaf_step_bias hk hbad i; dsimp only [r]; split_ifs with hne
        · cases b <;> [exact hs.1; exact hs.2.1]
        · have huniv : ℓ.sets ⟨i.1, by omega⟩ = Finset.univ := not_not.mp hne
          cases b
          · rw [one_mul, hs.2.2 huniv]; rfl
          · rw [one_mul, ← hs.2.2 huniv]; rfl
      have hpr := real_prod_le_prod Finset.univ
        (fun i => r i * (leafFactor hk ℓ i b : ℝ)) (fun i => (leafFactor hk ℓ i (!b) : ℝ))
        (fun i _ => mul_nonneg (hr_nn i) (Nat.cast_nonneg _)) (fun i _ => hfac i)
      rw [Finset.prod_mul_distrib] at hpr
      have hr_prod : ((2 : ℝ) ^ γ - 1) ^ m ≤ ∏ i : Fin (k - 1), r i := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        exact pow_le_pow_of_le_one
          (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hγ_pos])
          (by linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ1])
          hcard
      have hfib_cast : ∀ c : Bool,
          (leafFib hk ℓ c : ℝ) = ∏ i : Fin (k - 1), (leafFactor hk ℓ i c : ℝ) := fun c => by
        rw [leafFib, Nat.cast_prod]
      rw [hfib_cast b, hfib_cast (!b)]
      exact (mul_le_mul_of_nonneg_right hratio_pow (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hr_prod (by positivity)).trans hpr)
    have hsymm : (leafFib hk ℓ false : ℝ) + (leafFib hk ℓ true : ℝ) =
        (leafFib hk ℓ b : ℝ) + (leafFib hk ℓ (!b) : ℝ) := by
      cases b <;> [rfl; exact add_comm _ _]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1p] at hprod_le; nlinarith
  obtain ⟨hsplit_acc, hsplit_chi⟩ := leaf_split_counts hk ℓ
  change ((ℓ.rectFinset.filter fun z =>
      chainIndPromise z ∧ ℓ.outFn (z lastFin) = chainIndTarget hk z).card : ℝ) ≤
    (1 / 2 + ε) * (chiCount k n ℓ.rectFinset : ℝ)
  rw [hsplit_acc, hsplit_chi]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun xLast _ => hfib_ratio (ℓ.outFn (ℓ.σ lastFin, xLast))

/-- **Lemma 28** (`paper.md`, line 714): on every good leaf (`ℓ.bad = false`), `ℓ.outFn`
achieves accuracy at most `1/2 + ε` under `χ_k`, provided
`γ ≥ log₂(1 + ((1-2ε)/(1+2ε))^{1/max(1,m)})` where `m = |talkingParties P|`. -/
theorem lemma_28_good_leaf_acc {k n : ℕ} [NeZero n] {γ ε : ℝ} (hk : 2 ≤ k) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 4) (hγ1 : γ ≤ 1)
    {P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0}
    (hγ : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^
      (1 / (max 1 (talkingParties P).card : ℝ))) ≤ γ)
    {ℓ : DSLeaf k n γ} (hℓ : ℓ ∈ dsLeaves γ hγ1 (by omega) P) (hbad : ℓ.bad = false) :
    ((ℓ.rectFinset.filter fun z =>
        chainIndPromise z ∧ ℓ.outFn (z ⟨k - 1, by omega⟩) = chainIndTarget hk z).card : ℝ) ≤
      (1 / 2 + ε) * (chiCount k n ℓ.rectFinset : ℝ) := by
  classical
  have hm_eq : (max (1 : ℝ) ((talkingParties P).card : ℝ)) =
      ((max 1 (talkingParties P).card : ℕ) : ℝ) := by push_cast; rfl
  have hγ' : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^
      (1 / ((max 1 (talkingParties P).card : ℕ) : ℝ))) ≤ γ := by
    rw [← hm_eq]; exact hγ
  have hcard : (Finset.univ.filter fun i : Fin (k - 1) =>
      ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ max 1 (talkingParties P).card := by
    refine le_trans (Finset.card_le_card_of_injOn
        (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin k)) (fun i hi => ?_)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))) (le_max_right _ _)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_coe, mem_talkingParties]
    by_contra h0
    have hpd : P.partyDepth i.1 = 0 := by omega
    exact hi ((dsStartStates_silent_univ γ hγ1 (by omega) P).2 ℓ hℓ ⟨i.1, by omega⟩ hpd)
  exact lemma_28_good_leaf_acc_of_card_le hk (le_max_left _ _) hε0 hε1 hγ1 hγ' hbad hcard

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α)
    (f : α → List β) : (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma stageRect_step_split {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (f : ChainIndInput k n → ℝ) :
    ∑ z ∈ stageRect k n (m + 1) s.σ s.boolSets, f z =
      ((s.exits (by omega : m < k)).map fun e =>
        match e.next with
        | Sum.inl _ => 0
        | Sum.inr ⟨_, cont⟩ =>
            ((List.finRange n).map fun ρ =>
              ∑ z ∈ stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                (dsStepState hm s e cont ρ).boolSets, f z).sum).sum := by
  classical
  let S := stageRect k n (m + 1) s.σ s.boolSets
  have huniv : s.sets ⟨m, by omega⟩ = Finset.univ := (s.future_univ ⟨m, by omega⟩ le_rfl).1
  have h1 : ∑ z ∈ S, f z = ∑ x ∈ s.sets ⟨m, by omega⟩,
      ∑ z ∈ S with vecBoolEquiv n (z ⟨m, by omega⟩).2 = x, f z := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => huniv ▸ Finset.mem_univ _)]
  rw [h1, DSState.exits_eq, partyRoundAux_sum γ (by omega : m < k) s.tree (s.σ ⟨m, by omega⟩)
    (s.sets ⟨m, by omega⟩) (s.sets_nonempty _) (s.unfixed _) (s.fixedVal _)
    (s.fixed_outside _) (s.dense _)]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  cases hnext : e.next with
  | inl out =>
      have hkm := (partyRoundAux_partyDepth γ (by omega : m < k) _ _ _ _ _ _ _ _ e he).2.2 out hnext
      omega
  | inr p =>
      obtain ⟨hnm, cont⟩ := p
      let T := S.filter fun z => vecBoolEquiv n (z ⟨m, by omega⟩).2 ∈ e.sets_i
      have hfib : ∑ x ∈ e.sets_i, ∑ z ∈ S with vecBoolEquiv n (z ⟨m, by omega⟩).2 = x, f z =
          ∑ z ∈ T, f z := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := T)
          (g := fun z => vecBoolEquiv n (z ⟨m, by omega⟩).2) (t := e.sets_i)
          (fun _ hz => (Finset.mem_filter.mp hz).2) f]
        refine Finset.sum_congr rfl fun x hx => ?_
        congr 1; ext z; simp only [T, Finset.mem_filter]
        exact ⟨fun ⟨hz1, hz2⟩ => ⟨⟨hz1, hz2 ▸ hx⟩, hz2⟩, fun ⟨⟨hz1, _⟩, hz2⟩ => ⟨hz1, hz2⟩⟩
      have hfib2 : ∑ z ∈ T, f z =
          ((List.finRange n).map fun ρ =>
            ∑ z ∈ T.filter (fun z => (z ⟨m + 1, hm⟩).1 = ρ), f z).sum := by
        rw [← Fin.sum_univ_def]
        exact (Finset.sum_fiberwise_of_maps_to (s := T)
          (g := fun z => (z ⟨m + 1, hm⟩).1) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) f).symm
      rw [hfib, hfib2]
      refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
      congr 1; exact stageRect_step_filter_eq hm s e cont ρ

lemma dsStartStates_sum {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0)
    (m : ℕ) (hm : m < k) (f : ChainIndInput k n → ℝ) :
    ∑ z : ChainIndInput k n, f z =
      ((dsStartStates γ hγ hk P m hm).map fun s =>
        ∑ z ∈ stageRect k n (m + 1) s.σ s.boolSets, f z).sum := by
  classical
  induction m with
  | zero =>
      rw [dsStartStates_zero, List.map_map, ← Fin.sum_univ_def]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (g := fun z : ChainIndInput k n => (z ⟨0, hk⟩).1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) f]
      refine Finset.sum_congr rfl fun ρ₀ _ => ?_
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_stageRect,
        DSState.boolSets_apply, dsInitState_σ, dsInitState_sets]
      refine ⟨fun h j => ⟨?_, Finset.mem_univ _⟩, fun h => ?_⟩
      · split_ifs with hj
        · have hj0 : j.1 = 0 := by omega
          have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj0
          rw [hj_eq]; simpa using h
        · exact Finset.mem_univ _
      · simpa using (h ⟨0, hk⟩).1
  | succ m ih =>
      rw [ih (by omega), dsStartStates_succ, List.map_flatMap, list_sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      simp only [stageRect_step_split hm s f, List.map_flatMap, list_sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      cases e.next <;> simp [Function.comp_def]

private lemma stageRect_leaf_filter_eq {k n : ℕ} {γ : ℝ} (hk : 0 < k) (s : DSState k n γ (k - 1))
    (e : PartyExit k n γ (k - 1)) (out : ChainIndPartyInput n → Bool) :
    (stageRect k n ((k - 1) + 1) s.σ s.boolSets).filter
        (fun z => vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2 ∈ e.sets_i) =
      (dsMakeLeaf hk s e out).rectFinset := by
  ext z; simp only [Finset.mem_filter, mem_stageRect, DSState.boolSets_apply,
    DSLeaf.rectFinset_eq, dsMakeLeaf_σ, dsMakeLeaf_sets]
  constructor
  · rintro ⟨hz, hset⟩ j; refine ⟨?_, ?_⟩
    · split_ifs with hj
      · have hj1 : j.1 < (k - 1) + 1 := by omega
        simpa [hj1] using (hz j).1
      · exact Finset.mem_univ _
    · split_ifs with hj
      · by_cases hjl : j.1 = k - 1
        · have hj_eq : j = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ext hjl; rw [hj_eq]
          simp only [Function.update_self, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2, hset, by simp⟩
        · have hj1 : j.1 + 1 < (k - 1) + 1 := by omega
          have hne : j ≠ ⟨k - 1, Nat.sub_lt hk one_pos⟩ := fun h => hjl (congrArg Fin.val h)
          simpa [hj1, Function.update_of_ne hne] using (hz j).2
      · exact Finset.mem_univ _
  · intro hz; refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · split_ifs with hj
      · simpa [(show j.1 < k + 1 by omega)] using (hz j).1
      · exact Finset.mem_univ _
    · split_ifs with hj
      · have hne : j ≠ ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
        simpa [(show j.1 + 1 < k + 1 by omega), Function.update_of_ne hne] using (hz j).2
      · exact Finset.mem_univ _
    · have h2 := (hz ⟨k - 1, Nat.sub_lt hk one_pos⟩).2
      simp only [(show k - 1 + 1 < k + 1 by omega), ↓reduceIte, Function.update_self,
        Finset.mem_map, Equiv.coe_toEmbedding] at h2
      obtain ⟨x, hx, hxz⟩ := h2; simpa [← hxz] using hx

lemma dsLeaves_sum {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (f : ChainIndInput k n → ℝ) :
    ∑ z : ChainIndInput k n, f z =
      ((dsLeaves γ hγ hk P).map fun ℓ => ∑ z ∈ ℓ.rectFinset, f z).sum := by
  classical
  rw [dsStartStates_sum γ hγ hk P (k - 1) (Nat.sub_lt hk one_pos) f, dsLeaves_def,
    List.map_flatMap, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  let S := stageRect k n ((k - 1) + 1) s.σ s.boolSets
  have huniv : s.sets ⟨k - 1, Nat.sub_lt hk one_pos⟩ = Finset.univ :=
    (s.future_univ ⟨k - 1, Nat.sub_lt hk one_pos⟩ le_rfl).1
  rw [← Finset.sum_fiberwise_of_maps_to (s := S)
      (g := fun z => vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2)
      (t := s.sets ⟨k - 1, Nat.sub_lt hk one_pos⟩) (fun _ _ => huniv ▸ Finset.mem_univ _) f,
    DSState.exits_eq, partyRoundAux_sum γ (Nat.sub_lt hk one_pos) s.tree
      (s.σ ⟨k - 1, Nat.sub_lt hk one_pos⟩) (s.sets _) (s.sets_nonempty _) (s.unfixed _)
      (s.fixedVal _) (s.fixed_outside _) (s.dense _)]
  have hsum_eq : ∀ (l : List (PartyExit k n γ (k - 1))),
      (l.map fun e => ∑ x ∈ e.sets_i, ∑ z ∈ S with
        vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2 = x, f z).sum =
      ((l.filterMap fun e => match e.next with
        | Sum.inl out => some (dsMakeLeaf hk s e out)
        | Sum.inr ⟨hnext, _⟩ => absurd hnext (by omega)).map fun ℓ =>
          ∑ z ∈ ℓ.rectFinset, f z).sum := by
    intro l; induction l with
    | nil => simp
    | cons e l ihl =>
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
        cases hnext : e.next with
        | inr p => exfalso; exact absurd p.1 (by omega)
        | inl out =>
            simp only [List.map_cons, List.sum_cons]
            have hfib : ∑ x ∈ e.sets_i, ∑ z ∈ S with
                vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2 = x, f z =
                ∑ z ∈ (dsMakeLeaf hk s e out).rectFinset, f z := by
              rw [← stageRect_leaf_filter_eq hk s e out]
              have hsf := Finset.sum_fiberwise_of_maps_to (s := S.filter fun z =>
                vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2 ∈ e.sets_i)
                (g := fun z => vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2)
                (t := e.sets_i) (fun _ hz => (Finset.mem_filter.mp hz).2) f
              rw [← hsf]
              refine Finset.sum_congr rfl fun x hx => ?_
              congr 1; ext z; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hz1, hz2⟩ => ⟨⟨hz1, hz2 ▸ hx⟩, hz2⟩,
                fun ⟨⟨hz1, _⟩, hz2⟩ => ⟨hz1, hz2⟩⟩
            rw [hfib, ihl]
  exact hsum_eq _

/-- **Lemma 29** (`paper.md`, line 743): the total `χ_k`-weight of bad leaves produced by
Algorithm 2 (`DS`) is at most `(2 / n) * ∑_{t < k - 1} avgFixedSize(t)`. -/
theorem lemma_29_bad_prob_le {k n : ℕ} [NeZero n] (γ : ℝ) (hγ : γ ≤ 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    ((dsLeaves γ hγ (by omega) P).filter (fun ℓ => ℓ.bad) |>.map
        fun ℓ => chiWeight k n ℓ.rectFinset).sum ≤
      (2 / (n : ℝ)) * ∑ t : Fin (k - 1), avgFixedSize γ hγ (by omega) P ⟨t.1, by omega⟩ := by
  classical
  let denom : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  let indF : ChainIndInput k n → ℝ := fun z => if chainIndPromise z then 1 / denom else 0
  have hcw : ∀ S : Finset (ChainIndInput k n), chiWeight k n S = ∑ z ∈ S, indF z := fun S => by
    rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero, mul_one_div]
  let badW : (m : ℕ) → m < k → ℝ := fun m hm =>
    ((dsStartStates γ hγ (by omega) P m hm).filter (fun s => s.bad) |>.map
      fun s => chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets)).sum
  have hbad0 : badW 0 (by omega) = 0 := by
    simp only [badW, dsStartStates_zero]
    have hempty : ((List.finRange n).map (dsInitState γ hγ P)).filter (fun s => s.bad) = [] := by
      rw [List.filter_eq_nil_iff]; intro s hs
      simp only [List.mem_map] at hs; obtain ⟨_, _, rfl⟩ := hs; simp [dsInitState_bad]
    rw [hempty]; simp
  have hbad_step : ∀ (m : ℕ) (hm : m + 1 < k),
      badW (m + 1) hm ≤
        badW m (by omega) + (2 / (n : ℝ)) * avgFixedSize γ hγ (by omega) P ⟨m, by omega⟩ := by
    intro m hm
    let p_sum : DSState k n γ m → ℝ := fun s =>
      ((s.exits (by omega : m < k)).map fun e =>
        match e.next with
        | Sum.inl _ => 0
        | Sum.inr ⟨_, cont⟩ =>
            (((List.finRange n).filter fun ρ => s.bad || decide (ρ ∉ e.unfixed_i)).map fun ρ =>
              chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                (dsStepState hm s e cont ρ).boolSets)).sum).sum
    have hflat_eq : badW (m + 1) hm =
        ((dsStartStates γ hγ (by omega) P m (by omega)).map p_sum).sum := by
      simp only [badW, dsStartStates_succ, List.filter_flatMap, List.map_flatMap, list_sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      simp only [p_sum]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      cases e.next with
      | inl _ => simp
      | inr p => simp only [List.filter_map, List.map_map, Function.comp_def, dsStepState_bad]
    have hsplit_s : ∀ s ∈ dsStartStates γ hγ (by omega) P m (by omega),
        p_sum s ≤ (if s.bad then chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) else 0) +
          (2 / (n : ℝ)) * (chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) *
            ((s.exits (by omega : m < k)).map fun e =>
              ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
                ((Finset.univ \ e.unfixed_i).card : ℝ)).sum) := by
      intro s _; by_cases hsbad : s.bad
      · simp only [hsbad, ↓reduceIte]
        have hstep_s := stageRect_step_split hm s indF
        have hcw_s : chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) = p_sum s := by
          rw [hcw, hstep_s]; dsimp only [p_sum]; simp only [hsbad, Bool.true_or, List.filter_true]
          refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
          cases hne : e.next with
          | inl _ => rfl
          | inr p =>
              dsimp only; refine congrArg List.sum (List.map_congr_left fun ρ _ => (hcw _).symm)
        rw [← hcw_s]; exact le_add_of_nonneg_right (by
          refine mul_nonneg (by positivity) (mul_nonneg (chiWeight_nonneg _)
            (List.sum_nonneg fun x hx => ?_))
          simp only [List.mem_map] at hx; obtain ⟨e, _, rfl⟩ := hx; positivity)
      · simp only [hsbad, Bool.false_eq_true, ↓reduceIte, Bool.false_or, zero_add, p_sum]
        rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
        refine list_sum_map_le _ _ _ fun e he => ?_
        cases hnext : e.next with
        | inl out =>
            exfalso
            have :=
              (partyRoundAux_partyDepth γ (by omega : m < k) _ _ _ _ _ _ _ _ e he).2.2 out hnext
            omega
        | inr p =>
            obtain ⟨hnm, cont⟩ := p
            have hbound_ρ : ∀ ρ : Fin n,
                chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                  (dsStepState hm s e cont ρ).boolSets) ≤
                2 * (((e.sets_i.card : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ n)) *
                  chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) := fun ρ => by
              have hcl := claim_30_chi_ratio_le_two_unif hk ⟨m, by omega⟩ hm
                (dsStepState hm s e cont ρ).σ (dsStepState hm s e cont ρ).boolSets
              have hcard_b : ((dsStepState hm s e cont ρ).boolSets ⟨m, by omega⟩).card =
                  e.sets_i.card := by
                simp [DSState.boolSets_apply, dsStepState_sets, Finset.card_map]
              have hrect_eq : stageRect k n (m + 1) (dsStepState hm s e cont ρ).σ
                  (dsStepState hm s e cont ρ).boolSets =
                  stageRect k n (m + 1) s.σ s.boolSets := by
                ext z; simp only [mem_stageRect, DSState.boolSets_apply, dsStepState_σ,
                  dsStepState_sets]
                refine forall_congr' fun j => and_congr ?_ ?_
                · split_ifs with hj
                  · have hne : j ≠ ⟨m + 1, hm⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
                    rw [Function.update_of_ne hne]
                  · rfl
                · split_ifs with hj
                  · have hne : j ≠ ⟨m, by omega⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
                    rw [Function.update_of_ne hne]
                  · rfl
              rw [hcard_b, hrect_eq] at hcl; exact hcl
            have hfilter_len :
                ((List.finRange n).filter fun ρ => decide (ρ ∉ e.unfixed_i)).length =
                (Finset.univ \ e.unfixed_i).card := by
              rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
              congr 1; ext ρ; simp
            have hsum_le :
                (((List.finRange n).filter fun ρ => decide (ρ ∉ e.unfixed_i)).map fun ρ =>
                chiWeight k n (stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
                  (dsStepState hm s e cont ρ).boolSets)).sum ≤
                (((List.finRange n).filter fun ρ => decide (ρ ∉ e.unfixed_i)).length : ℝ) *
                  (2 * ((e.sets_i.card : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)) *
                    chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets)) := by
              calc _ ≤ (((List.finRange n).filter fun ρ => decide (ρ ∉ e.unfixed_i)).map fun _ =>
                    2 * ((e.sets_i.card : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)) *
                      chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets)).sum :=
                    list_sum_map_le _ _ _ fun ρ _ => hbound_ρ ρ
                _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
            refine hsum_le.trans (le_of_eq ?_)
            rw [hfilter_len]; ring
    have hmap_add : ∀ (l : List (DSState k n γ m)) (f g : DSState k n γ m → ℝ),
        (l.map fun s => f s + g s).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    have hmap_ite : ∀ (l : List (DSState k n γ m)) (h : DSState k n γ m → ℝ),
        (l.map fun s => if s.bad then h s else 0).sum = ((l.filter fun s => s.bad).map h).sum := by
      intro l h; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons,
        List.filter_cons]; cases a.bad <;> simp [ih]
    have hsplit_sum : ((dsStartStates γ hγ (by omega) P m (by omega)).map p_sum).sum ≤
        badW m (by omega) + (2 / (n : ℝ)) * avgFixedSize γ hγ (by omega) P ⟨m, by omega⟩ := by
      have hs1 := list_sum_map_le (dsStartStates γ hγ (by omega) P m (by omega)) p_sum _ hsplit_s
      rw [hmap_add, hmap_ite, List.sum_map_mul_left] at hs1
      simpa [badW, avgFixedSize_def] using hs1
    exact hflat_eq ▸ hsplit_sum
  have hbad_rec : ∀ (m : ℕ) (hm : m < k),
      badW m hm ≤ (2 / (n : ℝ)) * ∑ t ∈ Finset.range m,
        if ht : t < k then avgFixedSize γ hγ (by omega) P ⟨t, ht⟩ else 0 := by
    intro m; induction m with
    | zero => intro hm; simp [hbad0]
    | succ m ih =>
        intro hm
        calc badW (m + 1) hm
            ≤ badW m (by omega) + (2 / (n : ℝ)) * avgFixedSize γ hγ (by omega) P ⟨m, by omega⟩ :=
              hbad_step m hm
          _ ≤ (2 / (n : ℝ)) * ∑ t ∈ Finset.range m,
                (if ht : t < k then avgFixedSize γ hγ (by omega) P ⟨t, ht⟩ else 0) +
                (2 / (n : ℝ)) * avgFixedSize γ hγ (by omega) P ⟨m, by omega⟩ := by
              gcongr; exact ih (by omega)
          _ = (2 / (n : ℝ)) * ∑ t ∈ Finset.range (m + 1),
                (if ht : t < k then avgFixedSize γ hγ (by omega) P ⟨t, ht⟩ else 0) := by
              rw [Finset.sum_range_succ, mul_add]
              congr 2; simp [show m < k by omega]
  have hleaf_le : ((dsLeaves γ hγ (by omega) P).filter (fun ℓ => ℓ.bad) |>.map
      fun ℓ => chiWeight k n ℓ.rectFinset).sum ≤ badW (k - 1) (by omega) := by
    rw [dsLeaves_def, List.filter_flatMap, List.map_flatMap, list_sum_flatMap]
    have hmap_ite_l : ∀ (l : List (DSState k n γ (k - 1))) (h : DSState k n γ (k - 1) → ℝ),
        ((l.filter fun s => s.bad).map h).sum = (l.map fun s => if s.bad then h s else 0).sum := by
      intro l h; induction l with
      | nil => simp
      | cons a l ih => simp only [List.filter_cons, List.map_cons,
        List.sum_cons]; cases a.bad <;> simp [ih]
    dsimp only [badW]; rw [hmap_ite_l]
    refine list_sum_map_le _ _ _ fun s _ => ?_
    by_cases hsbad : s.bad
    · simp only [hsbad, ↓reduceIte]
      have hfilter_eq : ∀ (l : List (DSLeaf k n γ)), (∀ ℓ ∈ l, ℓ.bad = true) →
          l.filter (fun ℓ => ℓ.bad) = l := fun l hl => List.filter_eq_self.mpr (fun ℓ hℓ => hl ℓ hℓ)
      rw [hfilter_eq _ (fun ℓ hℓ => by
        simp only [List.mem_filterMap] at hℓ; obtain ⟨e, _, he⟩ := hℓ
        cases hnext : e.next with
        | inr p => exfalso; exact absurd p.1 (by omega)
        | inl out => simp only [hnext, Option.some.injEq] at he; subst he; exact hsbad), hcw]
      let S := stageRect k n ((k - 1) + 1) s.σ s.boolSets
      have huniv : s.sets ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩ = Finset.univ :=
        (s.future_univ ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩ le_rfl).1
      rw [← Finset.sum_fiberwise_of_maps_to (s := S)
          (g := fun z => vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩).2)
          (t := s.sets ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩)
          (fun _ _ => huniv ▸ Finset.mem_univ _) indF,
        DSState.exits_eq, partyRoundAux_sum γ (Nat.sub_lt (by omega) one_pos) s.tree
          (s.σ ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩) (s.sets _) (s.sets_nonempty _) (s.unfixed _)
          (s.fixedVal _) (s.fixed_outside _) (s.dense _)]
      refine le_of_eq ?_; symm
      have hsum_eq : ∀ (l : List (PartyExit k n γ (k - 1))),
          (l.map fun e => ∑ x ∈ e.sets_i, ∑ z ∈ S with
            vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩).2 = x, indF z).sum =
          ((l.filterMap fun e => match e.next with
            | Sum.inl out => some (dsMakeLeaf (by omega) s e out)
            | Sum.inr ⟨hnext, _⟩ => absurd hnext (by omega)).map fun ℓ =>
              chiWeight k n ℓ.rectFinset).sum := by
        intro l; induction l with
        | nil => simp
        | cons e l ihl =>
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons]
            cases hnext : e.next with
            | inr p => exfalso; exact absurd p.1 (by omega)
            | inl out =>
                simp only [List.map_cons, List.sum_cons]
                have hfib : ∑ x ∈ e.sets_i, ∑ z ∈ S with
                    vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩).2 = x, indF z =
                    chiWeight k n (dsMakeLeaf (by omega) s e out).rectFinset := by
                  rw [hcw, ← stageRect_leaf_filter_eq (by omega) s e out]
                  have hsf := Finset.sum_fiberwise_of_maps_to (s := S.filter fun z =>
                    vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩).2 ∈ e.sets_i)
                    (g := fun z => vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩).2)
                    (t := e.sets_i) (fun _ hz => (Finset.mem_filter.mp hz).2) indF
                  rw [← hsf]; refine Finset.sum_congr rfl fun x hx => ?_
                  congr 1; ext z; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨hz1, hz2⟩ => ⟨⟨hz1, hz2 ▸ hx⟩, hz2⟩,
                    fun ⟨⟨hz1, _⟩, hz2⟩ => ⟨hz1, hz2⟩⟩
                rw [hfib, ihl]
      exact hsum_eq _
    · simp only [hsbad, Bool.false_eq_true, ↓reduceIte]
      have hnil : ∀ (l : List (DSLeaf k n γ)), (∀ ℓ ∈ l, ℓ.bad = false) →
          l.filter (fun ℓ => ℓ.bad) = [] := fun l hl =>
        List.filter_eq_nil_iff.mpr fun ℓ hℓ => by simp [hl ℓ hℓ]
      rw [hnil _ (fun ℓ hℓ => by
        simp only [List.mem_filterMap] at hℓ; obtain ⟨e, _, he⟩ := hℓ
        cases hnext : e.next with
        | inr p => exfalso; exact absurd p.1 (by omega)
        | inl out => simp only [hnext, Option.some.injEq] at he; subst he; simp [dsMakeLeaf_bad,
          hsbad])]; simp
  refine hleaf_le.trans ((hbad_rec (k - 1) (by omega)).trans (le_of_eq ?_))
  congr 1
  have hrw : (∑ t : Fin (k - 1), avgFixedSize γ hγ (by omega) P ⟨t.1, by omega⟩) =
      ∑ t : Fin (k - 1),
        if ht : t.1 < k then avgFixedSize γ hγ (by omega) P ⟨t.1, ht⟩ else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_; simp [show t.1 < k by omega]
  rw [hrw, ← Fin.sum_univ_eq_sum_range]

/-- Active-party-count version of **Lemma 26** (`paper.md`, line 691): the accuracy of `P`
on `χ_k` is at most `1/2 + ε + (2/n) ∑_{t < k-1} avgFixedSize(t)` whenever every leaf `ℓ` narrows
at most `m` (`1 ≤ m`) coordinates `i < k - 1` away from `Finset.univ` and
`γ ≥ log₂(1 + ((1-2ε)/(1+2ε))^{1/m})`. -/
theorem lemma_26_acc_le_avg_fixed_of_card_le {k n m : ℕ} [NeZero n] {γ ε : ℝ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hγ1 : γ ≤ 1)
    {P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0}
    (hγ : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^ (1 / (m : ℝ))) ≤ γ)
    (hcard : ∀ ℓ ∈ dsLeaves γ hγ1 (by omega) P,
      (Finset.univ.filter fun i : Fin (k - 1) =>
        ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ m) :
    ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal ≤
      1 / 2 + ε + (2 / (n : ℝ)) *
        ∑ t : Fin (k - 1), avgFixedSize γ hγ1 (by omega) P ⟨t.1, by omega⟩ := by
  classical
  let accS : Finset (ChainIndInput k n) := Finset.univ.filter fun z => P.run z = chainIndTarget hk z
  have hset : ({z | P.run z = chainIndTarget hk z} : Set (ChainIndInput k n)) = (accS : Set _) := by
    ext z; simp [accS]
  have hmeas : ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal =
      chiWeight k n accS := by
    rw [hset, hardDistChi_toOuterMeasure_toReal hk accS]
  rw [hmeas]
  let denom : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdenom : 0 < denom := by dsimp only [denom]; positivity
  let indF : ChainIndInput k n → ℝ := fun z => if chainIndPromise z then 1 / denom else 0
  let accF : ChainIndInput k n → ℝ :=
    fun z => if chainIndPromise z ∧ P.run z = chainIndTarget hk z then 1 / denom else 0
  have hacc_eq : chiWeight k n accS = ∑ z : ChainIndInput k n, accF z := by
    rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const_zero, add_zero, mul_one_div]
    have hcard_f : (accS.filter chainIndPromise).card =
        (Finset.univ.filter fun z => chainIndPromise z ∧ P.run z = chainIndTarget hk z).card := by
      congr 1; ext z; simp [accS, and_comm]
    rw [hcard_f]
  have htot_eq : ((dsLeaves γ hγ1 (by omega) P).map fun ℓ => chiWeight k n ℓ.rectFinset).sum =
      1 := by
    have hcw : ∀ S : Finset (ChainIndInput k n), chiWeight k n S = ∑ z ∈ S, indF z := fun S => by
      rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_const_zero, add_zero, mul_one_div]
    simp_rw [hcw]
    rw [← dsLeaves_sum γ hγ1 (by omega) P indF]
    have h1 := hcw Finset.univ
    rw [← h1, chiWeight_def, chiCount_def, card_chainIndPromise hk]
    push_cast; exact div_self hdenom.ne'
  rw [hacc_eq, dsLeaves_sum γ hγ1 (by omega) P accF]
  have hleaf_le : ∀ ℓ ∈ dsLeaves γ hγ1 (by omega) P,
      (∑ z ∈ ℓ.rectFinset, accF z) ≤
        (1 / 2 + ε) * chiWeight k n ℓ.rectFinset +
          (if ℓ.bad then chiWeight k n ℓ.rectFinset else 0) := by
    intro ℓ hℓ
    by_cases hbad : ℓ.bad
    · simp only [hbad, ↓reduceIte]
      have hle1 : (∑ z ∈ ℓ.rectFinset, accF z) ≤ chiWeight k n ℓ.rectFinset := by
        rw [chiWeight_def, chiCount_def, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, add_zero, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ hdenom.le
        exact_mod_cast Finset.card_le_card fun z hz => by
          simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩
      have hnn : 0 ≤ (1 / 2 + ε) * chiWeight k n ℓ.rectFinset :=
        mul_nonneg (by linarith) (chiWeight_nonneg _)
      linarith
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hbad_f : ℓ.bad = false := Bool.eq_false_iff.mpr hbad
      have hinv := (lemma_24_loop_invariant γ hγ1 (by omega) P).2 ℓ hℓ
      have hsum_acc : (∑ z ∈ ℓ.rectFinset, accF z) =
          ((ℓ.rectFinset.filter fun z =>
            chainIndPromise z ∧ ℓ.outFn (z ⟨k - 1, by omega⟩) = chainIndTarget hk z).card : ℝ) /
            denom := by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
          mul_one_div]
        have hcard_f : (ℓ.rectFinset.filter fun z =>
              chainIndPromise z ∧ P.run z = chainIndTarget hk z).card =
            (ℓ.rectFinset.filter fun z =>
              chainIndPromise z ∧ ℓ.outFn (z ⟨k - 1, by omega⟩) = chainIndTarget hk z).card := by
          congr 1; ext z; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hz, hp, hr⟩ => ⟨hz, hp, (hinv.2.2.2.2 z hz).symm.trans hr⟩,
            fun ⟨hz, hp, ho⟩ => ⟨hz, hp, (hinv.2.2.2.2 z hz).trans ho⟩⟩
        rw [hcard_f]
      rw [hsum_acc, chiWeight_def]
      exact (div_le_div_of_nonneg_right
        (lemma_28_good_leaf_acc_of_card_le hk hm hε0 hε1 hγ1 hγ hbad_f (hcard ℓ hℓ))
        hdenom.le).trans_eq (by ring)
  have hsum_leaves := list_sum_map_le _ _ _ hleaf_le
  have hmap_add : ∀ (l : List (DSLeaf k n γ)) (f g : DSLeaf k n γ → ℝ),
      (l.map fun ℓ => f ℓ + g ℓ).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  have hmap_ite : ∀ (l : List (DSLeaf k n γ)) (h : DSLeaf k n γ → ℝ),
      (l.map fun ℓ => if ℓ.bad then h ℓ else 0).sum = ((l.filter fun ℓ => ℓ.bad).map h).sum := by
    intro l h; induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons,
      List.filter_cons]; cases a.bad <;> simp [ih]
  rw [hmap_add, hmap_ite, List.sum_map_mul_left, htot_eq, mul_one] at hsum_leaves
  refine hsum_leaves.trans (by gcongr; exact lemma_29_bad_prob_le γ hγ1 hk P)

/-- **Lemma 26** (`paper.md`, line 691): the accuracy of `P` on `χ_k` is at most
`1/2 + ε + (2/n) ∑_{t < k-1} avgFixedSize(t)` whenever `γ ≥
  log₂(1 + ((1-2ε)/(1+2ε))^{1/max(1,m)})`. -/
theorem lemma_26_acc_le_avg_fixed {k n : ℕ} [NeZero n] {γ ε : ℝ} (hk : 2 ≤ k) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 4) (hγ1 : γ ≤ 1)
    {P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0}
    (hγ : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^
      (1 / (max 1 (talkingParties P).card : ℝ))) ≤ γ) :
    ((hardDistChi k n).toOuterMeasure {z | P.run z = chainIndTarget hk z}).toReal ≤
      1 / 2 + ε + (2 / (n : ℝ)) *
        ∑ t : Fin (k - 1), avgFixedSize γ hγ1 (by omega) P ⟨t.1, by omega⟩ := by
  classical
  have hm_eq : (max (1 : ℝ) ((talkingParties P).card : ℝ)) =
      ((max 1 (talkingParties P).card : ℕ) : ℝ) := by push_cast; rfl
  have hγ' : Real.logb 2 (1 + ((1 - 2 * ε) / (1 + 2 * ε)) ^
      (1 / ((max 1 (talkingParties P).card : ℕ) : ℝ))) ≤ γ := by
    rw [← hm_eq]; exact hγ
  refine lemma_26_acc_le_avg_fixed_of_card_le hk (le_max_left _ _) hε0 hε1 hγ1 hγ' fun ℓ hℓ => ?_
  refine le_trans (Finset.card_le_card_of_injOn
      (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin k)) (fun i hi => ?_)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))) (le_max_right _ _)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [Finset.mem_coe, mem_talkingParties]
  by_contra h0
  have hpd : P.partyDepth i.1 = 0 := by omega
  exact hi ((dsStartStates_silent_univ γ hγ1 (by omega) P).2 ℓ hℓ ⟨i.1, by omega⟩ hpd)

/-- Boolean vectors `x : Fin n → Fin 2` whose zero or one count deviates below `n / 4`. -/
def badX (n : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun x => 4 * zeroCount x < n ∨ 4 * oneCount x < n

@[simp] lemma mem_badX {n : ℕ} {x : Fin n → Fin 2} :
    x ∈ badX n ↔ 4 * zeroCount x < n ∨ 4 * oneCount x < n := by
  simp [badX]

private lemma fin2_cases_lower (a : Fin 2) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (Fin.ext (by omega))

lemma card_badX_div_le {n : ℕ} :
    ((badX n).card : ℝ) / (2 : ℝ) ^ n ≤ 2 * (9 / 10 : ℝ) ^ n := by
  classical
  let badPos : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun x => (n : ℤ) < 2 * ((zeroCount x : ℤ) - (oneCount x : ℤ))
  let badNeg : Finset (Fin n → Fin 2) :=
    Finset.univ.filter fun x => (n : ℤ) < 2 * ((oneCount x : ℤ) - (zeroCount x : ℤ))
  have hsub : badX n ⊆ badPos ∪ badNeg := by
    intro x hx
    simp only [mem_badX, badPos, badNeg, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and] at hx ⊢
    have hs := zeroCount_add_oneCount x
    rcases hx with h0 | h1 <;> [right; left] <;> omega
  have hflip : badNeg.card = badPos.card := by
    let flip : (Fin n → Fin 2) → (Fin n → Fin 2) := fun x j => if x j = 0 then 1 else 0
    have hflip_inv : ∀ x, flip (flip x) = x := fun x => funext fun j => by
      dsimp only [flip]
      rcases fin2_cases_lower (x j) with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hzc : ∀ x, zeroCount (flip x) = oneCount x := fun x => by
      rw [zeroCount_eq, oneCount_eq]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip]
      rcases fin2_cases_lower (x j) with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hoc : ∀ x, oneCount (flip x) = zeroCount x := fun x => by
      rw [zeroCount_eq, oneCount_eq]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip]
      rcases fin2_cases_lower (x j) with h0 | h1 <;> [simp [h0]; simp [h1]]
    refine Finset.card_bij (fun x _ => flip x)
      (fun x hx => by
        simp only [badNeg, badPos, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hzc, hoc]; exact hx)
      (fun x1 _ x2 _ heq => by simpa [hflip_inv] using congrArg flip heq)
      (fun y hy => ⟨flip y, by
        simp only [badNeg, badPos, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hzc, hoc]; exact hy, hflip_inv y⟩)
  let rad : Fin 2 → ℝ := fun b => if b = 0 then 1 else -1
  have hrad_sum : ∀ x : Fin n → Fin 2,
      ∑ j : Fin n, rad (x j) = (zeroCount x : ℝ) - (oneCount x : ℝ) := fun x => by
    simp only [rad, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
    have h1 : Finset.univ.filter (fun j : Fin n => ¬ x j = 0) =
        Finset.univ.filter (fun j : Fin n => x j = 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin2_cases_lower (x j) with h0 | h1 <;> [simp [h0]; simp [h1]]
    rw [h1, zeroCount_eq, oneCount_eq]; ring
  have hmgf : ∑ x : Fin n → Fin 2, Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) =
      (Real.exp (1 / 2) + Real.exp (-(1 / 2))) ^ n := by
    have hterm : ∀ x : Fin n → Fin 2,
        Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) =
          ∏ j : Fin n, Real.exp ((1 / 2 : ℝ) * rad (x j)) := fun x => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => Real.exp ((1 / 2 : ℝ) * rad b))]
    have h2 : ∑ b : Fin 2, Real.exp ((1 / 2 : ℝ) * rad b) =
        Real.exp (1 / 2) + Real.exp (-(1 / 2)) := by
      rw [Fin.sum_univ_two]; simp [rad]
    simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h12pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h12_lt : Real.exp (1 / 2) < 1.65 := by nlinarith [Real.exp_one_lt_d9]
  have h12_gt : 1.64 < Real.exp (1 / 2) := by nlinarith [Real.exp_one_gt_d9]
  have hm12_lt : Real.exp (-(1 / 2)) < 0.61 := by
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ h12pos (by norm_num)).mpr (by linarith)
  have hsum_exp_le : Real.exp (1 / 2) + Real.exp (-(1 / 2)) ≤ 226 / 100 := by linarith
  have h14_ge : (128 / 100 : ℝ) ≤ Real.exp (1 / 4) := by
    have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : (128 / 100 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by
      have : (128 / 100 : ℝ) ^ 4 < 2.718 := by norm_num
      linarith [Real.exp_one_gt_d9]
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hlt.le
  have htail_pos : ((badPos.card : ℝ) / (2 : ℝ) ^ n) ≤ (9 / 10 : ℝ) ^ n := by
    have hmarkov : (badPos.card : ℝ) * (128 / 100 : ℝ) ^ n ≤ (226 / 100 : ℝ) ^ n := by
      have hterm : ∀ x ∈ badPos, (128 / 100 : ℝ) ^ n ≤
          Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) := fun x hx => by
        have hx' := (Finset.mem_filter.mp hx).2
        have hxR : (n : ℝ) < 2 * ((zeroCount x : ℝ) - (oneCount x : ℝ)) := by exact_mod_cast hx'
        calc (128 / 100 : ℝ) ^ n ≤ (Real.exp (1 / 4)) ^ n := pow_le_pow_left₀ (by norm_num) h14_ge n
          _ = Real.exp ((n : ℝ) * (1 / 4 : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) := by
              rw [hrad_sum]; exact Real.exp_le_exp.mpr (by linarith)
      calc (badPos.card : ℝ) * (128 / 100 : ℝ) ^ n
          = ∑ _x ∈ badPos, (128 / 100 : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ badPos, Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) := Finset.sum_le_sum hterm
        _ ≤ ∑ x : Fin n → Fin 2, Real.exp ((1 / 2 : ℝ) * ∑ j : Fin n, rad (x j)) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => (Real.exp_pos _).le
        _ = (Real.exp (1 / 2) + Real.exp (-(1 / 2))) ^ n := hmgf
        _ ≤ (226 / 100 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hsum_exp_le n
    calc (badPos.card : ℝ) / (2 : ℝ) ^ n
        ≤ ((226 / 100 : ℝ) ^ n / (128 / 100 : ℝ) ^ n) / (2 : ℝ) ^ n := by
          gcongr; exact (le_div_iff₀ (by positivity)).mpr hmarkov
      _ = (113 / 128 : ℝ) ^ n := by
          rw [← div_pow, ← div_pow]; congr 1; norm_num
      _ ≤ (9 / 10 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hcard_le : ((badX n).card : ℝ) ≤ 2 * (badPos.card : ℝ) := by
    have hc : (badX n).card ≤ 2 * badPos.card := by
      calc (badX n).card ≤ (badPos ∪ badNeg).card := Finset.card_le_card hsub
        _ ≤ badPos.card + badNeg.card := Finset.card_union_le _ _
        _ = 2 * badPos.card := by omega
    exact_mod_cast hc
  calc ((badX n).card : ℝ) / (2 : ℝ) ^ n
      ≤ (2 * (badPos.card : ℝ)) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = 2 * ((badPos.card : ℝ) / (2 : ℝ) ^ n) := by ring
    _ ≤ 2 * (9 / 10 : ℝ) ^ n := by gcongr

private def sendCount {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {i : ℕ} → OneWayTree k X Z i → ℕ
  | _, .output _ _ => 0
  | _, .nextParty _ cont => sendCount cont
  | _, .send _ _ b0 b1 => sendCount b0 + sendCount b1 + 1

private lemma sendCount_add_one_le_two_pow_depth {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    ∀ {i : ℕ} (T : OneWayTree k X Z i), sendCount T + 1 ≤ 2 ^ T.depth
  | _, .output _ _ => by simp [sendCount, OneWayTree.depth]
  | _, .nextParty _ cont => by
      dsimp only [sendCount]; change sendCount cont + 1 ≤ 2 ^ cont.depth
      exact sendCount_add_one_le_two_pow_depth cont
  | _, .send _ _ b0 b1 => by
      dsimp only [sendCount]; change sendCount b0 + sendCount b1 + 1 + 1 ≤
        2 ^ (max b0.depth b1.depth + 1)
      have h0 := (sendCount_add_one_le_two_pow_depth b0).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left b0.depth b1.depth))
      have h1 := (sendCount_add_one_le_two_pow_depth b1).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right b0.depth b1.depth))
      rw [pow_succ, mul_two]; omega

private lemma talkingParties_card_le_sendCount_aux {k n : ℕ} :
    ∀ {i : ℕ} (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i),
      (Finset.univ.filter fun t : Fin k => 1 ≤ T.partyDepth t.1).card ≤ sendCount T
  | _, .output _ _ => by simp [OneWayTree.partyDepth_output, sendCount]
  | _, .nextParty _ cont => by
      dsimp only [sendCount]; exact talkingParties_card_le_sendCount_aux cont
  | i, .send hi bit b0 b1 => by
      have hsub : (Finset.univ.filter fun t : Fin k =>
            1 ≤ (OneWayTree.send hi bit b0 b1).partyDepth t.1) ⊆
          insert ⟨i, hi⟩ ((Finset.univ.filter fun t : Fin k => 1 ≤ b0.partyDepth t.1) ∪
              (Finset.univ.filter fun t : Fin k => 1 ≤ b1.partyDepth t.1)) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have hpd : 1 ≤ max (b0.partyDepth t.1) (b1.partyDepth t.1) + (if i = t.1 then 1 else 0) :=
          by simpa [OneWayTree.partyDepth_send] using ht.2
        rw [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hit : i = t.1
        · left; exact Fin.ext hit.symm
        · right; simp only [hit, ↓reduceIte, add_zero] at hpd
          rcases le_max_iff.mp hpd with h0 | h1
          · exact Or.inl ⟨Finset.mem_univ _, h0⟩
          · exact Or.inr ⟨Finset.mem_univ _, h1⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hu := Finset.card_union_le
        (Finset.univ.filter fun t : Fin k => 1 ≤ b0.partyDepth t.1)
        (Finset.univ.filter fun t : Fin k => 1 ≤ b1.partyDepth t.1)
      have h0 := talkingParties_card_le_sendCount_aux b0
      have h1 := talkingParties_card_le_sendCount_aux b1
      dsimp only [sendCount]; omega

lemma talkingParties_card_le_two_pow_depth {k n : ℕ}
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    (talkingParties P).card ≤ 2 ^ P.depth := by
  have heq : talkingParties P = Finset.univ.filter fun t : Fin k => 1 ≤ P.partyDepth t.1 := by
    ext t; simp [mem_talkingParties]
  rw [heq]
  exact (talkingParties_card_le_sendCount_aux P).trans
    (le_trans (Nat.le_succ _) (sendCount_add_one_le_two_pow_depth P))

end Papers.lipics_ccc_2025_33

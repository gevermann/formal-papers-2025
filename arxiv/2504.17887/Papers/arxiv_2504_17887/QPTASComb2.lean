module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASComb

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost Bounds for 1-Boundary Split and `m`-Fork 2-Boundary Combinator

Provides:
1. `plan1CostOK_cluster1Split`: proves `Plan1CostOK` at height `max hM hR + 1` for
   `cluster1SplitPlan` across all three fork modes (`beforeB`, `splitInC`, `beforeA`).
2. `isDecisionTree_node_perm` and `isDecisionTree_interleaveTwoSpines`: permutation invariance
   and generalized prefix interleaving for arbitrary external continuations `contE`.
3. `cluster2SplitPlan_mFork`, `validPlan2_cluster2Split_mFork`, `plan2CostOK_cluster2Split_mFork`:
   combines `(left, right, side)` when `m` is the fork separating `a` and `b`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section Cluster1SplitCost

universe u

variable {V : Type u}

/-- Output small-weight vector of `cluster1SplitPlan` as a function of child profile weights. -/
@[expose] def cluster1SplitOutS {K : ℕ} (Δ : ℕ) (mode : Plan2Mode) (rF : Fin K) (forkW : ℕ)
    (preS postAS sR : Fin K → ℕ) : Fin K → ℕ := fun r ↦
  match mode with
  | .beforeB =>
    if r < rF then preS r + sR r
    else if r = rF then
      if forkW < Δ then preS rF + sR rF + forkW + postAS rF else preS rF + sR rF
    else postAS r
  | .splitInC =>
    if r < rF then preS r + sR r
    else if r = rF then
      if forkW < Δ then preS rF + forkW + postAS rF else preS rF + sR rF
    else postAS r
  | .beforeA =>
    if r < rF then preS r + sR r
    else if r = rF then
      if forkW < Δ then preS rF else preS rF + sR rF
    else 0

theorem cluster1SplitOutS_apply {K : ℕ} (Δ : ℕ) (mode : Plan2Mode) (rF : Fin K) (forkW : ℕ)
    (preS postAS sR : Fin K → ℕ) (r : Fin K) :
    cluster1SplitOutS Δ mode rF forkW preS postAS sR r = match mode with
      | .beforeB =>
        if r < rF then preS r + sR r
        else if r = rF then
          if forkW < Δ then preS rF + sR rF + forkW + postAS rF else preS rF + sR rF
        else postAS r
      | .splitInC =>
        if r < rF then preS r + sR r
        else if r = rF then
          if forkW < Δ then preS rF + forkW + postAS rF else preS rF + sR rF
        else postAS r
      | .beforeA =>
        if r < rF then preS r + sR r
        else if r = rF then
          if forkW < Δ then preS rF else preS rF + sR rF
        else 0 := rfl

/-- Output big-weight vector of `cluster1SplitPlan` as a function of child profile weights. -/
@[expose] def cluster1SplitOutB {K : ℕ} (Δ : ℕ) (mode : Plan2Mode) (rF : Fin K) (forkW : ℕ)
    (preB postAB bR : Fin K → ℕ) : Fin K → ℕ := fun r ↦
  match mode with
  | .beforeB | .splitInC =>
    if r < rF then preB r + bR r
    else if r = rF then
      if forkW < Δ then postAB rF else forkW
    else postAB r
  | .beforeA =>
    if r < rF then preB r + bR r else 0

theorem cluster1SplitOutB_apply {K : ℕ} (Δ : ℕ) (mode : Plan2Mode) (rF : Fin K) (forkW : ℕ)
    (preB postAB bR : Fin K → ℕ) (r : Fin K) :
    cluster1SplitOutB Δ mode rF forkW preB postAB bR r = match mode with
      | .beforeB | .splitInC =>
        if r < rF then preB r + bR r
        else if r = rF then
          if forkW < Δ then postAB rF else forkW
        else postAB r
      | .beforeA =>
        if r < rF then preB r + bR r else 0 := rfl

/-- Small-weight restriction matching `Plan1.suffixFrom`. -/
@[expose] def suffixSmallWeights {K : ℕ} (r₀ : Fin K) (strict : Bool) (f : Fin K → ℕ) :
    Fin K → ℕ :=
  fun r ↦ if r₀ < r ∨ (!strict && r = r₀) then f r else 0

theorem suffixSmallWeights_apply {K : ℕ} (r₀ : Fin K) (strict : Bool) (f : Fin K → ℕ) (r : Fin K) :
    suffixSmallWeights r₀ strict f r =
      if r₀ < r ∨ (!strict && r = r₀) then f r else 0 := rfl

/-- Big-weight restriction matching `Plan1.suffixFrom`. -/
@[expose] def suffixBigWeights {K : ℕ} (r₀ : Fin K) (f : Fin K → ℕ) : Fin K → ℕ :=
  fun r ↦ if r₀ ≤ r then f r else 0

theorem suffixBigWeights_apply {K : ℕ} (r₀ : Fin K) (f : Fin K → ℕ) (r : Fin K) :
    suffixBigWeights r₀ f r = if r₀ ≤ r then f r else 0 := rfl

/-- Weight vector restriction matching `Plan1.prefixSmall` (small slots). -/
@[expose] def prefixSmallWeights {K : ℕ} (r₀ : Fin K) (incl : Bool) (f : Fin K → ℕ) : Fin K → ℕ :=
  fun r ↦ if r < r₀ then f r else if incl && r = r₀ then f r else 0

theorem prefixSmallWeights_apply {K : ℕ} (r₀ : Fin K) (incl : Bool) (f : Fin K → ℕ) (r : Fin K) :
    prefixSmallWeights r₀ incl f r =
      if r < r₀ then f r else if incl && r = r₀ then f r else 0 := rfl

/-- Weight vector restriction matching `Plan1.prefixSmall` (big slots). -/
@[expose] def prefixBigWeights {K : ℕ} (r₀ : Fin K) (f : Fin K → ℕ) : Fin K → ℕ :=
  fun r ↦ if r < r₀ then f r else 0

theorem prefixBigWeights_apply {K : ℕ} (r₀ : Fin K) (f : Fin K → ℕ) (r : Fin K) :
    prefixBigWeights r₀ f r = if r < r₀ then f r else 0 := rfl

/-- `Plan1.suffixFrom` preserves `Plan1CostOK` with restricted weight vectors. -/
theorem plan1CostOK_suffixFrom {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {b : V} {rB r₀ : Fin K}
    {s bW : Fin K → ℕ} {p : Plan1 V K} (strict : Bool)
    (hp : Plan1CostOK w W Δ h b rB s bW p) :
    Plan1CostOK w W Δ h b rB (suffixSmallWeights r₀ strict s) (suffixBigWeights r₀ bW)
      (p.suffixFrom r₀ strict) := by
  obtain ⟨hs, hb, hgt, hbigB, hsm, hbg, haft⟩ := plan1CostOK_iff.mp hp
  refine plan1CostOK_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, haft⟩
  · intro r
    by_cases hc : r₀ < r ∨ (!strict && decide (r = r₀)) = true
    · simp only [Plan1.suffixFrom_small, suffixSmallWeights, hc, ↓reduceIte, hs r]
    · simp only [Plan1.suffixFrom_small, suffixSmallWeights, hc, ↓reduceIte]; rfl
  · intro r
    by_cases hc : r₀ ≤ r
    · simp only [Plan1.suffixFrom_big, suffixBigWeights, hc, ↓reduceIte, hb r]
    · simp only [Plan1.suffixFrom_big, suffixBigWeights, hc, ↓reduceIte]
  · intro r hr
    obtain ⟨h1, h2⟩ := hgt r hr
    simp [Plan1.suffixFrom_small, Plan1.suffixFrom_big, h1, h2]
  · simp only [Plan1.suffixFrom_big, hbigB, ite_self]
  · intro r st hst
    simp only [Plan1.suffixFrom_small] at hst
    by_cases hc : r₀ < r ∨ (!strict && decide (r = r₀)) = true
    · simp only [hc, ↓reduceIte] at hst
      exact hsm r st hst
    · simp only [hc, ↓reduceIte] at hst
      simp at hst
  · intro r st hst
    simp only [Plan1.suffixFrom_big] at hst
    by_cases hc : r₀ ≤ r
    · simp only [hc, ↓reduceIte] at hst
      exact hbg r st hst
    · simp [hc] at hst

/-- Restricting `p.pre` via `Plan1.suffixFrom` preserves `Plan2CostOK`. -/
theorem plan2CostOK_suffixPre {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V}
    {rA rB rF r₀ : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ} {p : Plan2 V K}
    (strict : Bool)
    (hp : Plan2CostOK w W Δ h a b rA rB rF forkW preS preB postAS postAB postBS postBB p) :
    Plan2CostOK w W Δ h a b rA rB rF forkW
      (suffixSmallWeights r₀ strict preS) (suffixBigWeights r₀ preB)
      postAS postAB postBS postBB { p with pre := p.pre.suffixFrom r₀ strict } := by
  obtain ⟨hrF, hps, hpb, hpgt, hpbigF, hpsm, hpbg, hpA, hpB, hpAlt, hpBlt, hbigF, hmode⟩ :=
    plan2CostOK_iff.mp hp
  refine plan2CostOK_iff.mpr ⟨hrF, ?_, ?_, ?_, ?_, ?_, ?_, hpA, hpB, hpAlt, hpBlt, hbigF, hmode⟩
  · intro r
    by_cases hc : r₀ < r ∨ (!strict && decide (r = r₀)) = true
    · simp only [Plan1.suffixFrom_small, suffixSmallWeights, hc, ↓reduceIte, hps r]
    · simp only [Plan1.suffixFrom_small, suffixSmallWeights, hc, ↓reduceIte]; rfl
  · intro r
    by_cases hc : r₀ ≤ r
    · simp only [Plan1.suffixFrom_big, suffixBigWeights, hc, ↓reduceIte, hpb r]
    · simp only [Plan1.suffixFrom_big, suffixBigWeights, hc, ↓reduceIte]
  · intro r hr
    obtain ⟨h1, h2⟩ := hpgt r hr
    simp [Plan1.suffixFrom_small, Plan1.suffixFrom_big, h1, h2]
  · simp only [Plan1.suffixFrom_big, hpbigF, ite_self]
  · intro r st hst
    simp only [Plan1.suffixFrom_small] at hst
    by_cases hc : r₀ < r ∨ (!strict && decide (r = r₀)) = true
    · simp only [hc, ↓reduceIte] at hst
      exact hpsm r st hst
    · simp only [hc, ↓reduceIte] at hst
      simp at hst
  · intro r st hst
    simp only [Plan1.suffixFrom_big] at hst
    by_cases hc : r₀ ≤ r
    · simp only [hc, ↓reduceIte] at hst
      exact hpbg r st hst
    · simp [hc] at hst

/-- Helper: compilation bound for the merged `b`-side tree `(Plan1.merge pM.postB pR_suf).compile b`
at height `max hM hR + 1`. -/
private theorem compile_merged_postB_le {K : ℕ} {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {W Δ hM hR : ℕ} {a b : V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB sR bR : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hCR : Plan1CostOK w W Δ hR b rB sR bR pR)
    (hrFB : rF.1 ≤ rB.1)
    (hbig_lt_B : Δ ≤ forkW → rF.1 < rB.1)
    (hRbigF : Δ ≤ forkW → pR.big rF = none)
    (hbig_post : ∀ r : Fin K, rF ≤ r → pM.postB.big r = none ∨ pR.big r = none)
    (hsmall_lt : ∀ r : Fin K,
      postBS r + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR r < 2 * Δ)
    (hpref : ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ rB.1 → (Δ ≤ forkW → rF.1 < r.1) →
      (0 < postBS r + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR r ∨
       0 < postBB r + suffixBigWeights rF bR r ∨ r = rB) →
      (if Δ ≤ forkW then forkW else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
          ((postBS j + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR j) +
           (postBB j + suffixBigWeights rF bR j))) < (r.1 - rF.1 + 1) * Δ) :
    rF.1 * Δ + forkW +
      ((Plan1.merge pM.postB (pR.suffixFrom rF (decide (Δ ≤ forkW)))).compile b).natCost w ≤
      W + 4 * (max hM hR + 1) * Δ := by
  obtain ⟨_, _, _, _, _, _, _, _, hpB, _, hpBlt, hbigF, _⟩ := plan2CostOK_iff.mp hCM
  set isBig : Bool := decide (Δ ≤ forkW)
  set pR_suf := pR.suffixFrom rF isBig
  have hCR_suf := plan1CostOK_suffixFrom (r₀ := rF) isBig hCR
  have hbig_disj : ∀ r : Fin K, pM.postB.big r = none ∨ pR_suf.big r = none := by
    intro r
    by_cases hlt : r < rF
    · exact Or.inl (hpBlt r hlt).2
    · rcases hbig_post r (not_lt.mp hlt) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp [pR_suf, Plan1.suffixFrom_big, h2])
  have hM_ok := plan1CostOK_merge hbig_disj hpB hCR_suf
  obtain ⟨hMs, hMb, _, _, _, _, _⟩ := plan1CostOK_iff.mp hM_ok
  have hempty : ∀ r : Fin K, r.1 < rF.1 →
      (Plan1.merge pM.postB pR_suf).small r = [] ∧
      (Plan1.merge pM.postB pR_suf).big r = none := by
    intro r hr
    have h1 := hpBlt r hr
    have hnotgt : ¬ rF < r := not_lt.mpr (le_of_lt hr)
    have hnotle : ¬ rF ≤ r := not_le.mpr hr
    have hne : r ≠ rF := ne_of_lt hr
    have h2 : pR_suf.small r = [] ∧ pR_suf.big r = none := by
      simp [pR_suf, Plan1.suffixFrom_small, Plan1.suffixFrom_big, hnotgt, hnotle, hne]
    simp [Plan1.merge_small, Plan1.merge_big, h1.1, h1.2, h2.1, h2.2]
  have hbase := Plan1.compile_natCost_le hM_ok rF.1 (if Δ ≤ forkW then forkW else 0) hrFB
    hempty hsmall_lt (fun r hr1 hr2 hact ↦ by
      apply hpref r hr1 hr2
      · intro hbig
        by_contra hnot
        have hrEq : r = rF := Fin.ext (by omega)
        rw [hrEq] at hact
        have hneB : rF ≠ rB := fun h ↦ by have := hbig_lt_B hbig; rw [h] at this; omega
        have hB0 := hbigF hbig
        have hdec : isBig = true := decide_eq_true hbig
        have hR0 : pR_suf.small rF = [] ∧ pR_suf.big rF = none := by
          simp [pR_suf, hdec, Plan1.suffixFrom_small, Plan1.suffixFrom_big, hRbigF hbig]
        rcases hact with h1 | h2 | h3
        · exact h1 (by simp [Plan1.merge_small, hB0.2.2.1, hR0.1])
        · exact h2 (by simp [Plan1.merge_big, hB0.2.2.2, hR0.2])
        · exact hneB h3
      · rcases hact with h1 | h2 | h3
        · left
          rw [← hMs r]
          cases hls : (Plan1.merge pM.postB pR_suf).small r with
          | nil => exact absurd hls h1
          | cons st rest =>
            simp only [stepsWeight_cons]; have := hw st.q; omega
        · right; left
          rw [← hMb r]
          cases hbg : (Plan1.merge pM.postB pR_suf).big r with
          | none => exact absurd hbg h2
          | some st => dsimp only; have := hw st.q; omega
        · exact Or.inr (Or.inr h3))
  have h4 : W + (4 * max hM hR + 3) * Δ + Δ = W + 4 * (max hM hR + 1) * Δ := by ring
  by_cases hbig : Δ ≤ forkW
  · simp only [hbig, ↓reduceIte] at hbase
    omega
  · simp only [hbig, ↓reduceIte, add_zero] at hbase
    omega

/-- **Cost Preservation of `cluster1SplitPlan` (`plan1CostOK_cluster1Split`)**:
Preserves `Plan1CostOK` at height `max hM hR + 1` across all 3 modes of `pM`. -/
theorem plan1CostOK_cluster1Split {K : ℕ} {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {W Δ hM hR : ℕ} {a b : V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB sR bR : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hCR : Plan1CostOK w W Δ hR b rB sR bR pR)
    (hbig_pre : ∀ r : Fin K, r < rF → pM.pre.big r = none ∨ pR.big r = none)
    (hbig_post : ∀ r : Fin K, rF ≤ r → pM.postB.big r = none ∨ pR.big r = none)
    (hbig_lt_A : Δ ≤ forkW → pM.mode ≠ .beforeA → rF.1 < rA.1)
    (hbig_lt_B : Δ ≤ forkW → pM.mode ≠ .beforeB → rF.1 < rB.1)
    (hRbigF : Δ ≤ forkW → pM.mode ≠ .beforeB → pR.big rF = none)
    (hsmall_lt : pM.mode ≠ .beforeB → ∀ r : Fin K,
      postBS r + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR r < 2 * Δ)
    (hpref : pM.mode ≠ .beforeB → ∀ r : Fin K, rF.1 ≤ r.1 → r.1 ≤ rB.1 →
      (Δ ≤ forkW → rF.1 < r.1) →
      (0 < postBS r + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR r ∨
       0 < postBB r + suffixBigWeights rF bR r ∨ r = rB) →
      (if Δ ≤ forkW then forkW else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rF.1 ≤ j.1 ∧ j.1 < r.1),
          ((postBS j + suffixSmallWeights rF (decide (Δ ≤ forkW)) sR j) +
           (postBB j + suffixBigWeights rF bR j))) < (r.1 - rF.1 + 1) * Δ) :
    Plan1CostOK w W Δ (max hM hR + 1) a rA
      (cluster1SplitOutS Δ pM.mode rF forkW preS postAS sR)
      (cluster1SplitOutB Δ pM.mode rF forkW preB postAB bR)
      (cluster1SplitPlan w Δ a b pM pR) := by
  obtain ⟨hrF, hps, hpb, _, _, hpsm, hpbg, hpA, hpB, _, _, _, hmodeC⟩ :=
    plan2CostOK_iff.mp hCM
  obtain ⟨hpAs, hpAb, hpAgt, hpAbigA, hpAsm, hpAbg, hpAaft⟩ := plan1CostOK_iff.mp hpA
  obtain ⟨_, _, _, _, _, _, hpBaft⟩ := plan1CostOK_iff.mp hpB
  obtain ⟨hRs, hRb, _, _, hRsm, hRbg, hRaft⟩ := plan1CostOK_iff.mp hCR
  have hhM : 4 * hM * Δ ≤ 4 * (max hM hR + 1) * Δ :=
    Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 (Nat.le_succ_of_le (le_max_left hM hR)))
  have hhR : 4 * hR * Δ ≤ 4 * (max hM hR + 1) * Δ :=
    Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 (Nat.le_succ_of_le (le_max_right hM hR)))
  have hmatch_pre : ∀ r : Fin K, r < rF →
      (match (match pM.pre.big r with | some st => some st | none => pR.big r) with
        | none => 0 | some st => w st.q) = preB r + bR r := by
    intro r hr
    rcases hbig_pre r hr with h1 | h2
    · have hb1 : preB r = 0 := by rw [← hpb r, h1]
      rw [h1, hb1, zero_add]; exact hRb r
    · have hb2 : bR r = 0 := by rw [← hRb r, h2]
      cases h1 : pM.pre.big r with
      | none =>
        have hb1 : preB r = 0 := by rw [← hpb r, h1]
        rw [h2, hb1, hb2]
      | some st =>
        have hb1 : w st.q = preB r := by simpa [h1] using hpb r
        dsimp only
        rw [hb1, hb2, add_zero]
  cases hm : pM.mode with
  | beforeB =>
    simp only [hm] at hmodeC hbig_lt_A
    obtain ⟨hrFB, hrBA, hwB, _⟩ := hmodeC
    subst hrF; subst hrFB; subst hwB
    set bStep : SpineStep V := ⟨b, pM.postB.after ++ pR.after⟩
    have hbStep_ok : pM.rFork.1 * Δ + bStep.branchCost w ≤ W + 4 * (max hM hR + 1) * Δ := by
      simp only [bStep, SpineStep.branchCost_eq, listNatCost_append]
      rcases max_choice (listNatCost w pM.postB.after) (listNatCost w pR.after) with h | h <;>
        rw [h] <;> omega
    refine plan1CostOK_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]; dsimp only
      unfold cluster1SplitOutS
      by_cases h1 : r < pM.rFork
      · simp [h1, stepsWeight_append, hps r, hRs r]
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w b < Δ
          · simp only [lt_irrefl, ↓reduceIte, h3]
            rw [stepsWeight_append, stepsWeight_append, stepsWeight_append, hps pM.rFork,
              hRs pM.rFork, hpAs pM.rFork]
            simp [stepsWeight_cons, stepsWeight_nil]
          · simp [h3, stepsWeight_append, hps pM.rFork, hRs pM.rFork]
        · simp [h1, h2, hpAs r]
    · intro r
      rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]; dsimp only
      unfold cluster1SplitOutB
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte]; exact hmatch_pre r h1
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w b < Δ
          · simp only [lt_irrefl, ↓reduceIte, h3]; exact hpAb pM.rFork
          · simp [h3]
        · simp only [h1, h2, ↓reduceIte]; exact hpAb r
    · intro r hr
      have hgtF : ¬ r < pM.rFork ∧ r ≠ pM.rFork :=
        ⟨not_lt.mpr (by omega), fun h ↦ by subst h; omega⟩
      rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]
      simp only [hgtF.1, hgtF.2, ↓reduceIte]
      exact hpAgt r hr
    · rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]; dsimp only
      by_cases heq : rA = pM.rFork
      · subst heq
        have hlt : w b < Δ := by
          by_contra hnot
          have := hbig_lt_A (not_lt.mp hnot) (by decide)
          omega
        simp [hlt, hpAbigA]
      · have hnotlt : ¬ rA < pM.rFork := not_lt.mpr hrBA
        simp [hnotlt, heq, hpAbigA]
    · intro r st hst
      rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm] at hst; dsimp only at hst
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte] at hst
        rcases List.mem_append.mp hst with h | h
        · exact le_trans (hpsm r st h) (by omega)
        · exact le_trans (hRsm r st h) (by omega)
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w b < Δ
          · simp only [lt_irrefl, ↓reduceIte, h3, List.mem_append, List.mem_singleton] at hst
            rcases hst with ((h | h) | rfl) | h
            · exact le_trans (hpsm pM.rFork st h) (by omega)
            · exact le_trans (hRsm pM.rFork st h) (by omega)
            · exact hbStep_ok
            · exact le_trans (hpAsm pM.rFork st h) (by omega)
          · simp only [lt_irrefl, ↓reduceIte, h3, List.mem_append] at hst
            rcases hst with h | h
            · exact le_trans (hpsm pM.rFork st h) (by omega)
            · exact le_trans (hRsm pM.rFork st h) (by omega)
        · simp only [h1, h2, ↓reduceIte] at hst
          exact le_trans (hpAsm r st hst) (by omega)
    · intro r st hst
      rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm] at hst; dsimp only at hst
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte] at hst
        cases hb1 : pM.pre.big r with
        | none => rw [hb1] at hst; exact le_trans (hRbg r st hst) (by omega)
        | some s' =>
          rw [hb1] at hst
          exact le_trans (hpbg r st (by simpa [hb1] using hst)) (by omega)
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w b < Δ
          · simp only [lt_irrefl, ↓reduceIte, h3] at hst
            exact le_trans (hpAbg pM.rFork st hst) (by omega)
          · simp only [lt_irrefl, ↓reduceIte, h3, Option.mem_def, Option.some.injEq] at hst
            subst hst; exact hbStep_ok
        · simp only [h1, h2, ↓reduceIte] at hst
          exact le_trans (hpAbg r st hst) (by omega)
    · rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]; dsimp only
      exact le_trans hpAaft (by omega)
  | splitInC =>
    simp only [hm] at hmodeC hbig_lt_A hbig_lt_B hRbigF hsmall_lt hpref
    obtain ⟨hrFA, hrFB, st, hst, hwF, hst_ok⟩ := hmodeC
    subst hrF; subst hwF
    set isBig : Bool := decide (Δ ≤ w st.q)
    set pR_suf := pR.suffixFrom pM.rFork isBig
    set T_b := (Plan1.merge pM.postB pR_suf).compile b
    set forkStep' : SpineStep V := ⟨st.q, st.offSpine ++ [T_b]⟩
    have hTb_ok : pM.rFork.1 * Δ + w st.q + T_b.natCost w ≤ W + 4 * (max hM hR + 1) * Δ :=
      compile_merged_postB_le hw hCM hCR hrFB (fun h ↦ hbig_lt_B h (by decide))
        (fun h ↦ hRbigF h (by decide)) hbig_post (hsmall_lt (by decide)) (hpref (by decide))
    have hfork_ok : pM.rFork.1 * Δ + forkStep'.branchCost w ≤ W + 4 * (max hM hR + 1) * Δ := by
      simp only [forkStep', SpineStep.branchCost_eq, listNatCost_append, listNatCost_cons,
        listNatCost_nil, max_eq_left (Nat.zero_le _)]
      simp only [SpineStep.branchCost_eq] at hst_ok
      rcases max_choice (listNatCost w st.offSpine) (T_b.natCost w) with h | h <;>
        rw [h] <;> omega
    refine plan1CostOK_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst]; dsimp only
      unfold cluster1SplitOutS
      by_cases h1 : r < pM.rFork
      · simp [h1, Plan1.prefixSmall_small, stepsWeight_append, hps r, hRs r]
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w st.q < Δ
          · have hd : decide (Δ ≤ w st.q) = false := decide_eq_false (not_le.mpr h3)
            simp only [lt_irrefl, ↓reduceIte, h3, hd, Bool.not_false]
            rw [stepsWeight_append, stepsWeight_append, hps pM.rFork, hpAs pM.rFork]
            simp [stepsWeight_cons, stepsWeight_nil]
          · have hge : Δ ≤ w st.q := not_lt.mp h3
            have hd : decide (Δ ≤ w st.q) = true := decide_eq_true hge
            simp [h3, hd, Plan1.prefixSmall_small, stepsWeight_append,
              hps pM.rFork, hRs pM.rFork]
        · simp [h1, h2, hpAs r]
    · intro r
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst]; dsimp only
      unfold cluster1SplitOutB
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_big]
        exact hmatch_pre r h1
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w st.q < Δ
          · have hd : decide (Δ ≤ w st.q) = false := decide_eq_false (not_le.mpr h3)
            simp only [lt_irrefl, ↓reduceIte, h3, hd, Bool.not_false]
            exact hpAb pM.rFork
          · have hge : Δ ≤ w st.q := not_lt.mp h3
            have hd : decide (Δ ≤ w st.q) = true := decide_eq_true hge
            simp [h3, hd]
        · simp only [h1, h2, ↓reduceIte]; exact hpAb r
    · intro r hr
      have hgtF : ¬ r < pM.rFork ∧ r ≠ pM.rFork :=
        ⟨not_lt.mpr (by omega), fun h ↦ by subst h; omega⟩
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst]
      simp only [hgtF.1, hgtF.2, ↓reduceIte]
      exact hpAgt r hr
    · rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst]; dsimp only
      by_cases heq : rA = pM.rFork
      · subst heq
        have hlt : w st.q < Δ := by
          by_contra hnot
          have := hbig_lt_A (not_lt.mp hnot) (by decide)
          omega
        simp [not_le.mpr hlt, hpAbigA]
      · have hnotlt : ¬ rA < pM.rFork := not_lt.mpr hrFA
        simp [hnotlt, heq, hpAbigA]
    · intro r s hs
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst] at hs; dsimp only at hs
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_small] at hs
        rcases List.mem_append.mp hs with h | h
        · exact le_trans (hpsm r s h) (by omega)
        · exact le_trans (hRsm r s h) (by omega)
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w st.q < Δ
          · have hd : decide (Δ ≤ w st.q) = false := decide_eq_false (not_le.mpr h3)
            simp only [lt_irrefl, ↓reduceIte, hd, Bool.not_false, List.mem_append,
              List.mem_singleton] at hs
            rcases hs with (h | rfl) | h
            · exact le_trans (hpsm pM.rFork s h) (by omega)
            · simpa [forkStep', T_b, pR_suf, isBig, hd] using hfork_ok
            · exact le_trans (hpAsm pM.rFork s h) (by omega)
          · have hge : Δ ≤ w st.q := not_lt.mp h3
            have hd : decide (Δ ≤ w st.q) = true := decide_eq_true hge
            simp only [lt_irrefl, ↓reduceIte, hd, Bool.not_true, Bool.false_eq_true,
              Plan1.prefixSmall_small, Bool.true_and, decide_true, List.mem_append] at hs
            rcases hs with h | h
            · exact le_trans (hpsm pM.rFork s h) (by omega)
            · exact le_trans (hRsm pM.rFork s h) (by omega)
        · simp only [h1, h2, ↓reduceIte] at hs
          exact le_trans (hpAsm r s hs) (by omega)
    · intro r s hs
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst] at hs; dsimp only at hs
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_big] at hs
        cases hb1 : pM.pre.big r with
        | none => rw [hb1] at hs; exact le_trans (hRbg r s hs) (by omega)
        | some s' =>
          rw [hb1] at hs
          exact le_trans (hpbg r s (by simpa [hb1] using hs)) (by omega)
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w st.q < Δ
          · have hd : decide (Δ ≤ w st.q) = false := decide_eq_false (not_le.mpr h3)
            simp only [lt_irrefl, ↓reduceIte, hd, Bool.not_false] at hs
            exact le_trans (hpAbg pM.rFork s hs) (by omega)
          · have hge : Δ ≤ w st.q := not_lt.mp h3
            have hd : decide (Δ ≤ w st.q) = true := decide_eq_true hge
            simp only [lt_irrefl, ↓reduceIte, hd, Bool.not_true, Bool.false_eq_true,
              Option.mem_def, Option.some.injEq] at hs
            subst hs
            simpa [forkStep', T_b, pR_suf, isBig, hd] using hfork_ok
        · simp only [h1, h2, ↓reduceIte] at hs
          exact le_trans (hpAbg r s hs) (by omega)
    · rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hst]; dsimp only
      exact le_trans hpAaft (by omega)
  | beforeA =>
    simp only [hm] at hmodeC hbig_lt_B hRbigF hsmall_lt hpref
    obtain ⟨hrFA, hrAB, hwA, _⟩ := hmodeC
    subst hrF; subst hrFA; subst hwA
    set isBig : Bool := decide (Δ ≤ w a)
    set pR_suf := pR.suffixFrom pM.rFork isBig
    set T_after := (Plan1.merge pM.postB pR_suf).compile b
    have hTaft_ok : pM.rFork.1 * Δ + w a + T_after.natCost w ≤ W + 4 * (max hM hR + 1) * Δ :=
      compile_merged_postB_le hw hCM hCR hrAB (fun h ↦ hbig_lt_B h (by decide))
        (fun h ↦ hRbigF h (by decide)) hbig_post (hsmall_lt (by decide)) (hpref (by decide))
    refine plan1CostOK_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]; dsimp only
      unfold cluster1SplitOutS
      by_cases h1 : r < pM.rFork
      · simp [h1, Plan1.prefixSmall_small, stepsWeight_append, hps r, hRs r]
      · by_cases h2 : r = pM.rFork
        · subst h2
          by_cases h3 : w a < Δ
          · have hd : decide (Δ ≤ w a) = false := decide_eq_false (not_le.mpr h3)
            simp [h3, hd, Plan1.prefixSmall_small, hps pM.rFork]
          · have hge : Δ ≤ w a := not_lt.mp h3
            have hd : decide (Δ ≤ w a) = true := decide_eq_true hge
            simp [h3, hd, Plan1.prefixSmall_small, stepsWeight_append,
              hps pM.rFork, hRs pM.rFork]
        · simp [h1, h2, stepsWeight_nil]
    · intro r
      rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]; dsimp only
      unfold cluster1SplitOutB
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_big]
        exact hmatch_pre r h1
      · simp [h1]
    · intro r hr
      have hgtF : ¬ r < pM.rFork ∧ r ≠ pM.rFork :=
        ⟨not_lt.mpr (by omega), fun h ↦ by subst h; omega⟩
      rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]; simp [hgtF.1, hgtF.2]
    · rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]; simp
    · intro r s hs
      rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm] at hs; dsimp only at hs
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_small] at hs
        rcases List.mem_append.mp hs with h | h
        · exact le_trans (hpsm r s h) (by omega)
        · exact le_trans (hRsm r s h) (by omega)
      · by_cases h2 : r = pM.rFork
        · subst h2
          simp only [lt_irrefl, ↓reduceIte] at hs
          rcases List.mem_append.mp hs with h | h
          · exact le_trans (hpsm pM.rFork s h) (by omega)
          · simp only [Plan1.prefixSmall_small, lt_irrefl] at h
            by_cases hc : Δ ≤ w a
            · simp only [decide_eq_true hc, Bool.true_and, decide_true] at h
              exact le_trans (hRsm pM.rFork s h) (by omega)
            · simp [decide_eq_false hc] at h
        · simp [h1, h2] at hs
    · intro r s hs
      rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm] at hs; dsimp only at hs
      by_cases h1 : r < pM.rFork
      · simp only [h1, ↓reduceIte, Plan1.prefixSmall_big] at hs
        cases hb1 : pM.pre.big r with
        | none => rw [hb1] at hs; exact le_trans (hRbg r s hs) (by omega)
        | some s' =>
          rw [hb1] at hs
          exact le_trans (hpbg r s (by simpa [hb1] using hs)) (by omega)
      · simp [h1] at hs
    · rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]
      simp only [listNatCost_append, listNatCost_cons, listNatCost_nil,
        max_eq_left (Nat.zero_le _)]
      rcases max_choice (listNatCost w pM.postA.after) (T_after.natCost w) with h | h <;>
        rw [h] <;> omega

end Cluster1SplitCost

section TwoSpineInterleavingAndMFork

universe u

variable {V : Type u}

/-- Permutation invariance of `IsDecisionTree` on the child list of a node. -/
theorem isDecisionTree_node_perm [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {q : V}
    {cs₁ cs₂ : List (SearchTree V)} (hperm : cs₁.Perm cs₂)
    (hdt : IsDecisionTree T S (.node q cs₁)) : IsDecisionTree T S (.node q cs₂) := by
  obtain ⟨hq, hch, hnd, hcov⟩ := isDecisionTree_node_iff.mp hdt
  rw [isDecisionTree_node_iff]
  refine ⟨hq, fun d hd ↦ hch d (hperm.mem_iff.mpr hd),
    (hperm.map SearchTree.verts).nodup_iff.mp hnd, fun K hK ↦ ?_⟩
  obtain ⟨d, hd, hdv⟩ := hcov K hK
  exact ⟨d, hperm.mem_iff.mp hd, hdv⟩

/-- Generalized atomic external step: identical to `isDecisionTree_prependExtStep`, allowing an
arbitrary external continuation `contE` containing `b`. -/
theorem isDecisionTree_prependExtStepGen [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} (hmain_tree : IsSubtreeSet T C_main) {b : V} (hb : b ∈ C_main)
    (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {st : SpineStep V} {rest : List (SpineStep V)} {contE : SearchTree V}
    (hb_contE : b ∈ contE.verts)
    (hq_ext : ∀ s ∈ st :: rest, s.q ∈ C_ext)
    (hext : IsDecisionTree T (insert b C_ext) (applySteps (st :: rest) contE)) :
    let K_b := compOf T ((insert b C_ext).erase st.q) b
    let C_ext' := K_b.erase b
    (∀ s ∈ rest, s.q ∈ C_ext') ∧
    IsDecisionTree T (insert b C_ext') (applySteps rest contE) ∧
    IsSubtreeSet T (insert b C_ext') ∧
    C_ext' ⊆ C_ext ∧
    (∀ D_rest : SearchTree V, IsDecisionTree T (C_main ∪ C_ext') D_rest →
      IsDecisionTree T (C_main ∪ C_ext) (.node st.q (st.offSpine ++ [D_rest]))) := by
  have hqE : st.q ∈ C_ext := hq_ext st List.mem_cons_self
  have hqb : st.q ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hb (h ▸ hqE)
  rw [applySteps_cons, isDecisionTree_node_iff] at hext
  obtain ⟨_, hch, hch_nd, hch_cov⟩ := hext
  obtain ⟨hkeep, hKb_mem, hcovU, hCext'_sub, hKb_ins⟩ :=
    compSets_union_erase_in_ext hmain_tree hb hdisj hadj_ext hqE
  set K_b := compOf T ((insert b C_ext).erase st.q) b
  set C_ext' := K_b.erase b
  have hKb_tree : IsSubtreeSet T (insert b C_ext') := by
    rw [← hKb_ins]
    exact isSubtreeSet_compOf (Finset.mem_erase.mpr ⟨hqb.symm, Finset.mem_insert_self b C_ext⟩)
  have hcont_dt : IsDecisionTree T (applySteps rest contE).verts (applySteps rest contE) :=
    (hch _ (List.mem_append_right _ List.mem_cons_self)).2
  have hcont_comp : (applySteps rest contE).verts ∈ compSets T ((insert b C_ext).erase st.q) :=
    (hch _ (List.mem_append_right _ List.mem_cons_self)).1
  have hb_in_cont : b ∈ (applySteps rest contE).verts :=
    subset_verts_applySteps rest contE hb_contE
  have hcont_eq_Kb : (applySteps rest contE).verts = K_b :=
    (compOf_eq_of_mem_compSets hcont_comp hb_in_cont).symm
  have hoff_ne_Kb : ∀ d ∈ st.offSpine, d.verts ≠ K_b := by
    intro d hd hEq
    rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
    exact hch_nd.2.2 d.verts (List.mem_map.mpr ⟨d, hd, rfl⟩)
      (applySteps rest contE).verts List.mem_cons_self (hEq.trans hcont_eq_Kb.symm)
  refine ⟨fun s hs ↦ ?_, by rwa [← hKb_ins, ← hcont_eq_Kb], hKb_tree, hCext'_sub,
    fun D_rest hDrest ↦ ?_⟩
  · have hs_in : s.q ∈ K_b := hcont_eq_Kb ▸ mem_verts_applySteps_of_mem rest contE hs
    have hsq_ne_b : s.q ≠ b := fun h ↦
      Finset.disjoint_left.mp hdisj hb (h ▸ hq_ext s (List.mem_cons_of_mem _ hs))
    exact Finset.mem_erase.mpr ⟨hsq_ne_b, hs_in⟩
  · rw [isDecisionTree_node_iff]
    refine ⟨Finset.mem_union_right _ hqE, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with hd_off | hd_r
      · exact ⟨hkeep d.verts (hch d (List.mem_append_left _ hd_off)).1 (hoff_ne_Kb d hd_off),
          (hch d (List.mem_append_left _ hd_off)).2⟩
      · rw [List.mem_singleton] at hd_r; subst hd_r
        rw [hDrest.verts_eq]
        exact ⟨hKb_mem, hDrest⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
      refine ⟨hch_nd.1, List.nodup_singleton _, ?_⟩
      intro K hK K' hK' heq
      rw [List.mem_singleton] at hK'; subst hK'; subst heq
      obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hK
      have hKb_in : b ∈ D_rest.verts := hDrest.verts_eq ▸ Finset.mem_union_left _ hb
      rw [← hdv] at hKb_in
      exact hoff_ne_Kb d hd (compOf_eq_of_mem_compSets
        (hch d (List.mem_append_left _ hd)).1 hKb_in).symm
    · intro L hL
      rcases hcovU L hL with rfl | ⟨hL1, hLne⟩
      · exact ⟨D_rest, List.mem_append_right _ List.mem_cons_self, hDrest.verts_eq⟩
      · obtain ⟨d, hd, hdv⟩ := hch_cov L hL1
        rcases List.mem_append.mp hd with hd_off | hd_r
        · exact ⟨d, List.mem_append_left _ hd_off, hdv⟩
        · rw [List.mem_singleton] at hd_r; subst hd_r
          exact absurd (hdv.symm.trans hcont_eq_Kb) hLne

/-- Generalized prefix interleaving with an arbitrary external continuation `contE`. -/
theorem isDecisionTree_interleaveTwoSpines [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b : V}
    (hT_main : IsSubtreeSet T C_main) (hT_ext : IsSubtreeSet T (insert b C_ext))
    (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {sM sE_pre sE_suf s_merged : List (SpineStep V)} {contM contE : SearchTree V}
    (hint : Interleaves sM sE_pre s_merged)
    (hmain : IsDecisionTree T C_main (applySteps sM contM))
    (hb_contM : b ∈ contM.verts) (hsM_ne : ∀ st ∈ sM, st.q ≠ b)
    (hb_contE : b ∈ contE.verts)
    (hq_ext : ∀ st ∈ sE_pre ++ sE_suf, st.q ∈ C_ext)
    (hext : IsDecisionTree T (insert b C_ext) (applySteps (sE_pre ++ sE_suf) contE)) :
    ∃ C_ext_suf : Finset V,
      C_ext_suf ⊆ C_ext ∧
      IsSubtreeSet T (insert b C_ext_suf) ∧
      (∀ st ∈ sE_suf, st.q ∈ C_ext_suf) ∧
      IsDecisionTree T (insert b C_ext_suf) (applySteps sE_suf contE) ∧
      (∀ contM' : SearchTree V, IsDecisionTree T (contM.verts ∪ C_ext_suf) contM' →
        IsDecisionTree T (C_main ∪ C_ext) (applySteps s_merged contM')) := by
  induction hint generalizing C_main C_ext with
  | nil =>
    simp only [List.nil_append, applySteps_nil] at hmain hq_ext hext ⊢
    refine ⟨C_ext, Finset.Subset.rfl, hT_ext, hq_ext, hext, fun contM' hcont' ↦ ?_⟩
    rwa [hmain.verts_eq] at hcont'
  | left st hint ih =>
    rename_i restM restE restMerged
    have hq_ne : st.q ≠ b := hsM_ne st List.mem_cons_self
    have hb_main : b ∈ C_main :=
      hmain.verts_eq ▸ subset_verts_applySteps (st :: restM) contM hb_contM
    rw [applySteps_cons] at hmain
    have hmain_n := isDecisionTree_node_iff.mp hmain
    have hrest_ch := hmain_n.2.1 _ (List.mem_append_right _ List.mem_cons_self)
    set C_main' := (applySteps restM contM).verts
    have hT_main' : IsSubtreeSet T C_main' := isSubtreeSet_of_mem_compSets hrest_ch.1
    have hC_main'_sub : C_main' ⊆ C_main :=
      (subset_of_mem_compSets hrest_ch.1).trans (Finset.erase_subset _ _)
    obtain ⟨C_suf, hCsuf_sub, hT_suf, hqsuf, hdtsuf, hbuild⟩ :=
      ih hT_main' hT_ext (hdisj.mono_left hC_main'_sub)
        (fun u hu v hv ↦ hadj_ext u hu v (hC_main'_sub hv))
        hrest_ch.2 (fun s hs ↦ hsM_ne s (List.mem_cons_of_mem _ hs)) hq_ext hext
    refine ⟨C_suf, hCsuf_sub, hT_suf, hqsuf, hdtsuf, fun contM' hcont' ↦ ?_⟩
    rw [applySteps_cons]
    exact isDecisionTree_replaceChildAtBoundary hT_ext hb_main hq_ne hdisj hadj_ext hmain
      (subset_verts_applySteps restM contM hb_contM) (hbuild contM' hcont')
  | right st hint ih =>
    rename_i restM restE restMerged
    have hb_main : b ∈ C_main := hmain.verts_eq ▸ subset_verts_applySteps restM contM hb_contM
    rw [List.cons_append] at hq_ext hext
    obtain ⟨hq_rest, hdt_rest, hT_ext', hCext'_sub, hwrap⟩ :=
      isDecisionTree_prependExtStepGen hT_main hb_main hdisj hadj_ext hb_contE hq_ext hext
    set C_ext' := (compOf T ((insert b C_ext).erase st.q) b).erase b
    obtain ⟨C_suf, hCsuf_sub, hT_suf, hqsuf, hdtsuf, hbuild⟩ :=
      ih hT_main hT_ext' (hdisj.mono_right hCext'_sub)
        (fun u hu v hv ↦ hadj_ext u (hCext'_sub hu) v hv) hmain hsM_ne hq_rest hdt_rest
    refine ⟨C_suf, hCsuf_sub.trans hCext'_sub, hT_suf, hqsuf, hdtsuf, fun contM' hcont' ↦ ?_⟩
    rw [applySteps_cons]
    exact hwrap _ (hbuild contM' hcont')

/-- 2-boundary split combinator A (`m` is the fork separating `a` and `b`):
requires `pL.mode = .beforeB`, `pR.mode = .beforeA`, `pL.rFork = pR.rFork = rM`. -/
@[expose] def cluster2SplitPlan_mFork {K : ℕ} (m : V) (pL pR : Plan2 V K)
    (pS : Plan1 V K) : Plan2 V K :=
  ⟨.splitInC, pL.rFork, Plan1.merge (Plan1.merge pL.pre pR.pre) pS,
    some ⟨m, pL.postB.after ++ pR.postA.after ++ pS.after⟩,
    pL.postA, pR.postB⟩

/-- Structural validity of `cluster2SplitPlan_mFork`. -/
theorem validPlan2_cluster2Split_mFork [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hL hR hS : ℕ} {a b m : V} {L R S : Finset V}
    {rA rB rM : Fin K} {forkWL forkWR : ℕ}
    {preSL preBL postASL postABL postBSL postBBL : Fin K → ℕ}
    {preSR preBR postASR postABR postBSR postBBR sS bS : Fin K → ℕ}
    {pL pR : Plan2 V K} {pS : Plan1 V K}
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_S : IsSubtreeSet T (insert m S))
    (hab : a ≠ b) (hbm : b ≠ m)
    (hmL : m ∉ L) (hbL : b ∉ L)
    (haR : a ∉ R) (hmR : m ∉ R)
    (haS : a ∉ S) (hmS : m ∉ S) (hbS : b ∉ S)
    (hdisjLR : Disjoint L R) (hdisjLS : Disjoint L S) (hdisjRS : Disjoint R S)
    (hno_LR : ∀ u ∈ L, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_LS : ∀ u ∈ L, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_RS : ∀ u ∈ R, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_aR : ∀ v ∈ R, ¬ T.Adj a v) (hno_aS : ∀ v ∈ S, ¬ T.Adj a v)
    (hno_bL : ∀ u ∈ L, ¬ T.Adj b u) (hno_bS : ∀ v ∈ S, ¬ T.Adj b v)
    (hno_ab : ¬ T.Adj a b)
    (hVL : ValidPlan2 T L a m pL) (hVR : ValidPlan2 T R m b pR) (hVS : ValidPlan1 T S m pS)
    (hCL : Plan2CostOK w W Δ hL a m rA rM rM forkWL
      preSL preBL postASL postABL postBSL postBBL pL)
    (hCR : Plan2CostOK w W Δ hR m b rM rB rM forkWR
      preSR preBR postASR postABR postBSR postBBR pR)
    (hCS : Plan1CostOK w W Δ hS m rM sS bS pS)
    (hmL_mode : pL.mode = .beforeB) (hmR_mode : pR.mode = .beforeA)
    (hbig_LR : ∀ r : Fin K, r < rM → pL.pre.big r = none ∨ pR.pre.big r = none)
    (hbig_LRS : ∀ r : Fin K, r < rM →
      (pL.pre.big r = none ∧ pR.pre.big r = none) ∨ pS.big r = none) :
    ValidPlan2 T (insert m (L ∪ R ∪ S)) a b (cluster2SplitPlan_mFork m pL pR pS) := by
  obtain ⟨hpreL, hpAL, _, _, hdtL⟩ := validPlan2_iff.mp hVL
  obtain ⟨hpreR, _, hpBR, _, hdtR⟩ := validPlan2_iff.mp hVR
  obtain ⟨hVS_q, hVS_dt⟩ := validPlan1_iff.mp hVS
  obtain ⟨hrFL, _, _, hLgt, hLbigM, _, _, _, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCL
  obtain ⟨hrFR, _, _, hRgt, hRbigM, _, _, _, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCR
  obtain ⟨_, _, hSgt, hSbigM, _, _, _⟩ := plan1CostOK_iff.mp hCS
  subst hrFL
  have hdtL' : IsDecisionTree T (insert a (insert m L))
      (applySteps pL.pre.allSteps (.node m (pL.postB.after ++ [pL.postA.compile a]))) := by
    simpa [Plan2.compile_eq, hmL_mode] using hdtL
  have hdtR' : IsDecisionTree T (insert m (insert b R))
      (applySteps pR.pre.allSteps (.node m (pR.postA.after ++ [pR.postB.compile b]))) := by
    simpa [Plan2.compile_eq, hmR_mode] using hdtR
  have hintLR := interleaves_prefix_merge pL.rFork pL.pre pR.pre hLgt hRgt hLbigM hRbigM hbig_LR
  have hLRgt : ∀ r : Fin K, pL.rFork < r →
      (pL.pre.merge pR.pre).small r = [] ∧ (pL.pre.merge pR.pre).big r = none := by
    intro r hr
    simp [Plan1.merge_small, Plan1.merge_big, (hLgt r hr).1, (hLgt r hr).2,
      (hRgt r hr).1, (hRgt r hr).2]
  have hLRbigM : (pL.pre.merge pR.pre).big pL.rFork = none := by
    simp [Plan1.merge_big, hLbigM, hRbigM]
  have hintLRS := interleaves_prefix_merge pL.rFork (pL.pre.merge pR.pre) pS hLRgt hSgt
    hLRbigM hSbigM (fun r hr ↦ by
      rcases hbig_LRS r hr with ⟨h1, h2⟩ | h3
      · exact Or.inl (by simp [Plan1.merge_big, h1, h2])
      · exact Or.inr h3)
  have hdisj_L_bR : Disjoint (insert a (insert m L)) (insert b R) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_insert.mp hx2 with rfl | hxR
    · rcases Finset.mem_insert.mp hx1 with h1 | hx1'
      · exact hab h1.symm
      · rcases Finset.mem_insert.mp hx1' with h2 | hxL
        · exact hbm h2
        · exact hbL hxL
    · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact haR hxR
      · rcases Finset.mem_insert.mp hx1' with rfl | hxL
        · exact hmR hxR
        · exact Finset.disjoint_left.mp hdisjLR hxL hxR
  have hadj_bR_L : ∀ u ∈ insert b R, ∀ v ∈ insert a (insert m L), T.Adj u v → v = m := by
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hu with rfl | huR
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd hadj.symm hno_ab
      · rcases Finset.mem_insert.mp hv' with rfl | hvL
        · rfl
        · exact absurd hadj (hno_bL v hvL)
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd hadj.symm (hno_aR u huR)
      · rcases Finset.mem_insert.mp hv' with rfl | hvL
        · rfl
        · exact absurd hadj.symm (hno_LR v hvL u huR)
  have hR_sp : ValidSpine1 T (insert b R) m (pR.pre.allSteps ++ [])
      (pR.postA.after ++ [pR.postB.compile b]) := by
    rw [List.append_nil]
    exact validSpine1_iff.mpr ⟨fun st hst ↦ Finset.mem_insert_of_mem (hpreR st hst), hdtR'⟩
  obtain ⟨C_R_suf, hCRsuf_sub, _, hVR_suf, hbuild₁⟩ :=
    isDecisionTree_interleavePrefix hT_L hT_R hdisj_L_bR hadj_bR_L hintLR hdtL'
      (SearchTree.root_mem_verts _) (fun st hst h ↦ hmL (h ▸ hpreL st hst)) hR_sp
  have hcontL_orig := isDecisionTree_cont_of_applySteps pL.pre.allSteps hdtL'
  have hcontL_sub : (SearchTree.node m (pL.postB.after ++ [pL.postA.compile a])).verts ⊆
      insert a (insert m L) :=
    hdtL'.verts_eq ▸ subset_verts_applySteps pL.pre.allSteps _
  have hcont₁ : IsDecisionTree T
      ((SearchTree.node m (pL.postB.after ++ [pL.postA.compile a])).verts ∪ C_R_suf)
      (.node m ((pL.postB.after ++ [pL.postA.compile a]) ++
        (pR.postA.after ++ [pR.postB.compile b]))) :=
    isDecisionTree_attachAtBoundary (SearchTree.root_mem_verts _)
      (hdisj_L_bR.mono hcontL_sub hCRsuf_sub)
      (fun u hu v hv ↦ hadj_bR_L u (hCRsuf_sub hu) v (hcontL_sub hv)) hcontL_orig hVR_suf
  have hdt₁ := hbuild₁ _ hcont₁
  have hT_LR : IsSubtreeSet T (insert a (insert m L) ∪ insert b R) := by
    set U := insert a (insert m L) ∪ insert b R
    have hmU : m ∈ U :=
      Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self m L))
    have : Nonempty (U : Set V) := ⟨⟨m, hmU⟩⟩
    refine isSubtreeSet_iff.mpr ⟨⟨m, hmU⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hreach : ∀ z (hz : z ∈ U), (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨m, hmU⟩ := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨w⟩ := hT_L.connected ⟨z, hz1⟩
          ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_self m L)⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, Finset.mem_union_left _ p.2⟩, fun h ↦ h⟩ :
          T.induce ((insert a (insert m L) : Finset V) : Set V) →g T.induce (U : Set V))⟩
      · obtain ⟨w⟩ := hT_R.connected ⟨z, Finset.mem_insert_of_mem hz2⟩
          ⟨m, Finset.mem_insert_self m _⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, by
          rcases Finset.mem_insert.mp p.2 with hpm | hp
          · rw [hpm]; exact hmU
          · exact Finset.mem_union_right _ hp⟩, fun h ↦ h⟩ :
          T.induce ((insert m (insert b R) : Finset V) : Set V) →g T.induce (U : Set V))⟩
    exact (hreach x hx).trans (hreach y hy).symm
  have hdisj_LR_S : Disjoint (insert a (insert m L) ∪ insert b R) S := by
    rw [Finset.disjoint_left]; intro x hx1 hxS
    rcases Finset.mem_union.mp hx1 with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact haS hxS
      · rcases Finset.mem_insert.mp hx1' with rfl | hxL
        · exact hmS hxS
        · exact Finset.disjoint_left.mp hdisjLS hxL hxS
    · rcases Finset.mem_insert.mp hx2 with rfl | hxR
      · exact hbS hxS
      · exact Finset.disjoint_left.mp hdisjRS hxR hxS
  have hadj_S_LR : ∀ u ∈ S, ∀ v ∈ insert a (insert m L) ∪ insert b R, T.Adj u v → v = m := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_insert.mp hv1 with rfl | hv1'
      · exact absurd hadj.symm (hno_aS u hu)
      · rcases Finset.mem_insert.mp hv1' with rfl | hvL
        · rfl
        · exact absurd hadj.symm (hno_LS v hvL u hu)
    · rcases Finset.mem_insert.mp hv2 with rfl | hvR
      · exact absurd hadj.symm (hno_bS u hu)
      · exact absurd hadj.symm (hno_RS v hvR u hu)
  have hS_sp : ValidSpine1 T S m (pS.allSteps ++ []) pS.after := by
    rw [List.append_nil]; exact validSpine1_iff.mpr ⟨hVS_q, hVS_dt⟩
  have hsLR_ne : ∀ st ∈ (pL.pre.merge pR.pre).allSteps, st.q ≠ m := fun st hst h ↦ by
    rcases hintLR.mem_or st hst with h1 | h2
    · exact hmL (h ▸ hpreL st h1)
    · exact hmR (h ▸ hpreR st h2)
  obtain ⟨C_S_suf, hCSsuf_sub, _, hVS_suf, hbuild₂⟩ :=
    isDecisionTree_interleavePrefix hT_LR hT_S hdisj_LR_S hadj_S_LR hintLRS hdt₁
      (SearchTree.root_mem_verts _) hsLR_ne hS_sp
  have hcont₁_orig := isDecisionTree_cont_of_applySteps (pL.pre.merge pR.pre).allSteps hdt₁
  have hcont₁_sub : (SearchTree.node m ((pL.postB.after ++ [pL.postA.compile a]) ++
      (pR.postA.after ++ [pR.postB.compile b]))).verts ⊆ insert a (insert m L) ∪ insert b R :=
    hdt₁.verts_eq ▸ subset_verts_applySteps (pL.pre.merge pR.pre).allSteps _
  have hcont₂ := isDecisionTree_attachAtBoundary (SearchTree.root_mem_verts _)
    (hdisj_LR_S.mono hcont₁_sub hCSsuf_sub)
    (fun u hu v hv ↦ hadj_S_LR u (hCSsuf_sub hu) v (hcont₁_sub hv)) hcont₁_orig hVS_suf
  have hperm :
      (((pL.postB.after ++ [pL.postA.compile a]) ++
          (pR.postA.after ++ [pR.postB.compile b])) ++ pS.after).Perm
      ((pL.postB.after ++ pR.postA.after ++ pS.after) ++
        [pL.postA.compile a, pR.postB.compile b]) := by
    set A := pL.postB.after
    set B := [pL.postA.compile a]
    set C := pR.postA.after
    set D := [pR.postB.compile b]
    set E := pS.after
    have h1 : (A ++ B) ++ (C ++ D) ++ E = A ++ (B ++ C) ++ (D ++ E) := by simp [List.append_assoc]
    have h2 : (A ++ C ++ E) ++ [pL.postA.compile a, pR.postB.compile b] =
        (A ++ C) ++ ((E ++ B) ++ D) := by simp [B, D, List.append_assoc]
    have h3 : A ++ (C ++ B) ++ (D ++ E) = (A ++ C) ++ (B ++ (D ++ E)) := by
      simp [List.append_assoc]
    rw [h1, h2]
    have hp1 : (A ++ (B ++ C) ++ (D ++ E)).Perm (A ++ (C ++ B) ++ (D ++ E)) :=
      (List.Perm.append_left A List.perm_append_comm).append_right _
    have hp2 : (B ++ (D ++ E)).Perm ((E ++ B) ++ D) :=
      List.perm_append_comm.trans (by rw [List.append_assoc]; exact List.perm_append_comm)
    exact hp1.trans (h3 ▸ List.Perm.append_left (A ++ C) hp2)
  have hdt_final := hbuild₂ _ (isDecisionTree_node_perm hperm hcont₂)
  have hU_eq : (insert a (insert m L) ∪ insert b R) ∪ S =
      insert a (insert b (insert m (L ∪ R ∪ S))) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (((rfl | rfl | hxL) | (rfl | hxR)) | hxS)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hxL))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hxR))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hxS)))
    · rintro (rfl | rfl | rfl | ((hxL | hxR) | hxS))
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr hxL)))
      · exact Or.inl (Or.inr (Or.inr hxR))
      · exact Or.inr hxS
  refine validPlan2_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st hst
    rcases hintLRS.mem_or st hst with hLR | hS
    · rcases hintLR.mem_or st hLR with hL | hR
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hpreL st hL)))
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ (hpreR st hR)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hVS_q st hS))
  · intro st hst
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hpAL st hst)))
  · intro st hst
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hpBR st hst)))
  · exact ⟨⟨m, pL.postB.after ++ pR.postA.after ++ pS.after⟩, rfl, Finset.mem_insert_self m _⟩
  · rw [Plan2.compile_eq]
    dsimp only [cluster2SplitPlan_mFork]
    rw [← hU_eq]
    exact hdt_final

/-- Cost preservation of `cluster2SplitPlan_mFork`. -/
theorem plan2CostOK_cluster2Split_mFork {K : ℕ} {w : V → ℕ} {W Δ hL hR hS : ℕ} {a b m : V}
    {rA rB rM : Fin K} {forkWL forkWR : ℕ}
    {preSL preBL postASL postABL postBSL postBBL : Fin K → ℕ}
    {preSR preBR postASR postABR postBSR postBBR sS bS : Fin K → ℕ}
    {pL pR : Plan2 V K} {pS : Plan1 V K}
    (hCL : Plan2CostOK w W Δ hL a m rA rM rM forkWL
      preSL preBL postASL postABL postBSL postBBL pL)
    (hCR : Plan2CostOK w W Δ hR m b rM rB rM forkWR
      preSR preBR postASR postABR postBSR postBBR pR)
    (hCS : Plan1CostOK w W Δ hS m rM sS bS pS)
    (hmL : pL.mode = .beforeB) (hmR : pR.mode = .beforeA)
    (hbig_LR : ∀ r : Fin K, r < rM → pL.pre.big r = none ∨ pR.pre.big r = none)
    (hbig_LRS : ∀ r : Fin K, r < rM →
      (pL.pre.big r = none ∧ pR.pre.big r = none) ∨ pS.big r = none) :
    Plan2CostOK w W Δ (max (max hL hR) hS + 1) a b rA rB rM (w m)
      (fun r ↦ preSL r + preSR r + sS r) (fun r ↦ preBL r + preBR r + bS r)
      postASL postABL postBSR postBBR
      (cluster2SplitPlan_mFork m pL pR pS) := by
  obtain ⟨hrFL, hpsL, hpbL, hpgtL, hpbigL, hpsmL, hpbgL, hpAL, hpBL, hpALlt, _, hbigFL, hmodeL⟩ :=
    plan2CostOK_iff.mp hCL
  obtain ⟨_, hpsR, hpbR, hpgtR, hpbigR, hpsmR, hpbgR, hpAR, hpBR, _, hpBRlt, hbigFR, hmodeR⟩ :=
    plan2CostOK_iff.mp hCR
  obtain ⟨hsS, hbS, hSgt, hSbigM, hSsm, hSbg, hSaft⟩ := plan1CostOK_iff.mp hCS
  obtain ⟨_, _, _, _, _, _, hpBL_aft⟩ := plan1CostOK_iff.mp hpBL
  obtain ⟨_, _, _, _, _, _, hpAR_aft⟩ := plan1CostOK_iff.mp hpAR
  simp only [hmL] at hmodeL
  simp only [hmR] at hmodeR
  obtain ⟨_, hrMA, hwL, _⟩ := hmodeL
  obtain ⟨_, hrMB, hwR, _⟩ := hmodeR
  set H := max (max hL hR) hS + 1
  have hhL : hL ≤ H := Nat.le_succ_of_le (le_trans (le_max_left hL hR) (le_max_left _ hS))
  have hhR : hR ≤ H := Nat.le_succ_of_le (le_trans (le_max_right hL hR) (le_max_left _ hS))
  have hhS : hS ≤ H := Nat.le_succ_of_le (le_max_right _ hS)
  have h4L : 4 * hL * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhL)
  have h4R : 4 * hR * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhR)
  have h4S : 4 * hS * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhS)
  refine plan2CostOK_iff.mpr ⟨hrFL, ?_, ?_, ?_, ?_, ?_, ?_,
    hpAL.mono_height hhL, hpBR.mono_height hhR, hpALlt, hpBRlt, ?_, ?_⟩
  · intro r
    simp only [cluster2SplitPlan_mFork, Plan1.merge_small, stepsWeight_append,
      hpsL r, hpsR r, hsS r]
  · intro r
    simp only [cluster2SplitPlan_mFork, Plan1.merge_big]
    rcases lt_trichotomy r rM with hlt | heq | hgt
    · rcases hbig_LRS r hlt with ⟨h1, h2⟩ | h3
      · have hL0 : preBL r = 0 := by rw [← hpbL r, h1]
        have hR0 : preBR r = 0 := by rw [← hpbR r, h2]
        simp [h1, h2, hL0, hR0, hbS r]
      · have hS0 : bS r = 0 := by rw [← hbS r, h3]
        rcases hbig_LR r hlt with h1 | h2
        · have hL0 : preBL r = 0 := by rw [← hpbL r, h1]
          cases hr2 : pR.pre.big r with
          | none =>
            have hR0 : preBR r = 0 := by rw [← hpbR r, hr2]
            simp [h1, h3, hL0, hR0, hS0]
          | some st =>
            have hRs : w st.q = preBR r := by simpa [hr2] using hpbR r
            simp [h1, hL0, hRs, hS0]
        · have hR0 : preBR r = 0 := by rw [← hpbR r, h2]
          cases hl1 : pL.pre.big r with
          | none =>
            have hL0 : preBL r = 0 := by rw [← hpbL r, hl1]
            simp [h2, h3, hL0, hR0, hS0]
          | some st =>
            have hLs : w st.q = preBL r := by simpa [hl1] using hpbL r
            simp [hLs, hR0, hS0]
    · rw [heq]
      have hL0 : preBL rM = 0 := by rw [← hpbL rM, hpbigL]
      have hR0 : preBR rM = 0 := by rw [← hpbR rM, hpbigR]
      have hS0 : bS rM = 0 := by rw [← hbS rM, hSbigM]
      simp [hpbigL, hpbigR, hSbigM, hL0, hR0, hS0]
    · have hL0 : preBL r = 0 := by rw [← hpbL r, (hpgtL r hgt).2]
      have hR0 : preBR r = 0 := by rw [← hpbR r, (hpgtR r hgt).2]
      have hS0 : bS r = 0 := by rw [← hbS r, (hSgt r hgt).2]
      simp [(hpgtL r hgt).2, (hpgtR r hgt).2, (hSgt r hgt).2, hL0, hR0, hS0]
  · intro r hr
    simp [cluster2SplitPlan_mFork, Plan1.merge_small, Plan1.merge_big, (hpgtL r hr).1,
      (hpgtL r hr).2, (hpgtR r hr).1, (hpgtR r hr).2, (hSgt r hr).1, (hSgt r hr).2]
  · simp [cluster2SplitPlan_mFork, Plan1.merge_big, hpbigL, hpbigR, hSbigM]
  · intro r st hst
    simp only [cluster2SplitPlan_mFork, Plan1.merge_small, List.mem_append] at hst
    rcases hst with (h | h) | h
    · exact le_trans (hpsmL r st h) (by omega)
    · exact le_trans (hpsmR r st h) (by omega)
    · exact le_trans (hSsm r st h) (by omega)
  · intro r st hst
    simp only [cluster2SplitPlan_mFork, Plan1.merge_big] at hst
    cases h1 : pL.pre.big r with
    | some s1 =>
      rw [h1] at hst
      exact le_trans (hpbgL r st (by simpa [h1] using hst)) (by omega)
    | none =>
      rw [h1] at hst
      cases h2 : pR.pre.big r with
      | some s2 =>
        rw [h2] at hst
        exact le_trans (hpbgR r st (by simpa [h2] using hst)) (by omega)
      | none =>
        rw [h2] at hst
        exact le_trans (hSbg r st hst) (by omega)
  · intro hbig
    have hL0 := hbigFL (hwL ▸ hbig)
    have hR0 := hbigFR (hwR ▸ hbig)
    exact ⟨hL0.1, hL0.2.1, hR0.2.2.1, hR0.2.2.2⟩
  · refine ⟨hrMA, hrMB, ⟨m, pL.postB.after ++ pR.postA.after ++ pS.after⟩, rfl, rfl, ?_⟩
    simp only [SpineStep.branchCost_eq, listNatCost_append]
    rcases max_choice (max (listNatCost w pL.postB.after) (listNatCost w pR.postA.after))
      (listNatCost w pS.after) with h1 | h1
    · rw [h1]
      rcases max_choice (listNatCost w pL.postB.after)
        (listNatCost w pR.postA.after) with h2 | h2 <;> rw [h2] <;> omega
    · rw [h1]; omega

end TwoSpineInterleavingAndMFork

end Papers.arxiv_2504_17887

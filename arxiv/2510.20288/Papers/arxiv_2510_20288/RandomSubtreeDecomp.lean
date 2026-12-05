module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.RandomSubtreeRoot

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Recursive Decomposition for Random-Subtree (`arXiv:2510.20288`, Lemma `lem:fact-4.8`)

Recursive step definition of the Random-Subtree (`RS`) algorithm on `Δ`-ary `α`-HST metrics,
exact and upper-bound forms of Lemma `lem:fact-4.8` (Fact 4.8 in Gupta–Lewi, ICALP 2012;
`main.tex` lines 560–567), a compiling Case-1 counterexample showing literal equality fails
whenever root requests `R'` are nonempty, and routing-support invariants.

## Main definitions

* `Papers.arxiv_2510_20288.rsStep`, `rsMixedCost`: recursive RS step and mixed leaf+root cost.
* `Papers.arxiv_2510_20288.rsTopRoute`, `routedSubReqs`: top-level child routing PMF.

## Main results

* `Papers.arxiv_2510_20288.rs_fact_4_8_exact`: exact decomposition for mixed leaf+root requests.
* `Papers.arxiv_2510_20288.rs_fact_4_8_le`: repaired Lemma `lem:fact-4.8` upper bound.
* `Papers.arxiv_2510_20288.rs_fact_4_8_eq_false_of_nonempty_root`: Case-1 counterexample.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open Cslib.Probability.PMF

/-! ### Recursive Random-Subtree Algorithm, Fact 4.8 & Deterministic Bound -/

section RSAlgorithm

variable {Δ : ℕ}

/-- Root-to-leaf path length `1 + β` in a normalized `α`-HST of height `h` (`0` for `h = 0`). -/
noncomputable def rootLeafDist (h : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.range h, α ^ (-(i : ℤ))

/-- Subtree height tail `β = ∑_{i=1}^{h-1} α^{-i}` (equals `(1/α) * rootLeafDist (h-1) α`). -/
noncomputable def subtreeDepthTail (h : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 h, α ^ (-(i : ℤ))

lemma rootLeafDist_succ (h : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    rootLeafDist (h + 1) α = 1 + α⁻¹ * rootLeafDist h α := by
  unfold rootLeafDist
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, neg_zero, zpow_zero]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα0 : α ≠ 0 := by linarith
  rw [← zpow_neg_one, ← zpow_add₀ hα0]
  congr 1
  omega

lemma subtreeDepthTail_succ (h : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    subtreeDepthTail (h + 1) α = α⁻¹ * rootLeafDist h α := by
  unfold subtreeDepthTail rootLeafDist
  have hmap : Finset.Ico 1 (h + 1) = (Finset.range h).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [hmap, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα0 : α ≠ 0 := by linarith
  simp only [Function.Embedding.coeFn_mk]
  rw [← zpow_neg_one, ← zpow_add₀ hα0]
  congr 1
  omega

lemma subtreeDepthTail_le_one (h : ℕ) {α : ℝ} (hα : 2 ≤ α) :
    subtreeDepthTail h α ≤ 1 := by
  cases h with
  | zero => simp [subtreeDepthTail]
  | succ h =>
    rw [subtreeDepthTail_succ h (by linarith)]
    unfold rootLeafDist
    have hgeom : ∑ i ∈ Finset.range h, α ^ (-(i : ℤ)) ≤ 2 := by
      have hpow : ∀ i : ℕ, α ^ (-(i : ℤ)) = (α⁻¹) ^ i := by
        intro i; rw [zpow_neg, zpow_natCast, inv_pow]
      simp_rw [hpow]
      have hle : ∑ i ∈ Finset.range h, (α⁻¹) ^ i ≤ ∑ i ∈ Finset.range h, ((1 : ℝ) / 2) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) ?_ i
        rw [one_div]; exact inv_anti₀ (by norm_num) hα
      have hsum : ∑ i ∈ Finset.range h, ((1 : ℝ) / 2) ^ i = 2 * (1 - ((1 : ℝ) / 2) ^ h) := by
        rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
        ring
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ h := by positivity
      linarith
    have hinv : α⁻¹ ≤ (1 : ℝ) / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hα
    nlinarith [show (0 : ℝ) ≤ ∑ i ∈ Finset.range h, α ^ (-(i : ℤ)) from
      Finset.sum_nonneg fun i _ ↦ zpow_nonneg (by linarith) _]

/-- Distance from a mixed request `q : Option (Fin h → Fin Δ)` (either a leaf or the root)
to a leaf server `v : Fin h → Fin Δ` in a normalized `α`-HST of height `h`. -/
noncomputable def mixedReqDist (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (q : Option (Fin h → Fin Δ)) (v : Fin h → Fin Δ) : ℝ :=
  match q with
  | none => rootLeafDist h α
  | some u => dist (⟨u⟩ : HSTLeaf Δ h α hα) ⟨v⟩

lemma mixedReqDist_some (h : ℕ) (α : ℝ) (hα : 1 ≤ α) (u v : Fin h → Fin Δ) :
    mixedReqDist h α hα (some u) v = dist (⟨u⟩ : HSTLeaf Δ h α hα) ⟨v⟩ := by rfl

lemma mixedReqDist_zero (α : ℝ) (hα : 1 ≤ α)
    (q : Option (Fin 0 → Fin Δ)) (v : Fin 0 → Fin Δ) :
    mixedReqDist 0 α hα q v = 0 := by
  cases q with
  | none => simp [mixedReqDist, rootLeafDist]
  | some u =>
    have heq : (⟨u⟩ : HSTLeaf Δ 0 α hα) = ⟨v⟩ := by ext i; exact Fin.elim0 i
    simp [mixedReqDist, heq]

lemma mixedReqDist_succ_same {h : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (u v : Fin (h + 1) → Fin Δ) (h0 : u 0 = v 0) :
    mixedReqDist (h + 1) α hα (some u) v =
      α⁻¹ * mixedReqDist h α hα (some (fun k ↦ u k.succ)) (fun k ↦ v k.succ) := by
  simp only [mixedReqDist, HSTLeaf.dist_eq]
  have hlca : HSTLeaf.lcaDepth (⟨u⟩ : HSTLeaf Δ (h + 1) α hα) ⟨v⟩ =
      HSTLeaf.lcaDepth (⟨fun k ↦ u k.succ⟩ : HSTLeaf Δ h α hα) ⟨fun k ↦ v k.succ⟩ + 1 := by
    apply le_antisymm
    · set d := HSTLeaf.lcaDepth (⟨u⟩ : HSTLeaf Δ (h + 1) α hα) ⟨v⟩
      by_cases hd0 : d = 0
      · omega
      · have hle : d - 1 ≤
            HSTLeaf.lcaDepth (⟨fun k ↦ u k.succ⟩ : HSTLeaf Δ h α hα) ⟨fun k ↦ v k.succ⟩ := by
          refine HSTLeaf.le_lcaDepth_of_agree ?_ fun i hi ↦ ?_
          · have := HSTLeaf.lcaDepth_le (⟨u⟩ : HSTLeaf Δ (h + 1) α hα) ⟨v⟩; omega
          · exact HSTLeaf.coords_eq_of_lt_lcaDepth (i := i.succ)
              (by simp only [Fin.val_succ]; omega)
        omega
    · refine HSTLeaf.le_lcaDepth_of_agree ?_ fun i hi ↦ ?_
      · have := HSTLeaf.lcaDepth_le (⟨fun k ↦ u k.succ⟩ : HSTLeaf Δ h α hα) ⟨fun k ↦ v k.succ⟩
        omega
      · refine Fin.cases (fun _ ↦ h0) (fun k hk ↦ ?_) i hi
        exact HSTLeaf.coords_eq_of_lt_lcaDepth (u := ⟨fun r ↦ u r.succ⟩) (v := ⟨fun r ↦ v r.succ⟩)
          (by simp only [Fin.val_succ] at hk; omega)
  rw [hlca]
  set d' := HSTLeaf.lcaDepth (⟨fun k ↦ u k.succ⟩ : HSTLeaf Δ h α hα) ⟨fun k ↦ v k.succ⟩
  have hmap : Finset.Ico (d' + 1) (h + 1) =
      (Finset.Ico d' h).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
  rw [hmap, Finset.sum_map, ← mul_assoc, mul_comm α⁻¹ 2, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα0 : α ≠ 0 := by linarith
  simp only [Function.Embedding.coeFn_mk]
  rw [← zpow_neg_one, ← zpow_add₀ hα0]
  congr 1; omega

lemma mixedReqDist_succ_ne {h : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (u v : Fin (h + 1) → Fin Δ) (h0 : u 0 ≠ v 0) :
    mixedReqDist (h + 1) α hα (some u) v =
      (2 + subtreeDepthTail (h + 1) α) +
        α⁻¹ * mixedReqDist h α hα none (fun k ↦ v k.succ) := by
  simp only [mixedReqDist, HSTLeaf.dist_eq]
  have hlca : HSTLeaf.lcaDepth (⟨u⟩ : HSTLeaf Δ (h + 1) α hα) ⟨v⟩ = 0 := by
    by_contra hne
    have hpos : 0 < HSTLeaf.lcaDepth (⟨u⟩ : HSTLeaf Δ (h + 1) α hα) ⟨v⟩ := Nat.pos_of_ne_zero hne
    exact h0 (HSTLeaf.coords_eq_of_lt_lcaDepth (i := 0) hpos)
  rw [hlca, Nat.Ico_zero_eq_range, ← rootLeafDist, rootLeafDist_succ h hα,
    subtreeDepthTail_succ h hα]
  ring

lemma mixedReqDist_succ_none {h : ℕ} {α : ℝ} (hα : 1 ≤ α) (v : Fin (h + 1) → Fin Δ) :
    mixedReqDist (h + 1) α hα none v =
      1 + α⁻¹ * mixedReqDist h α hα none (fun k ↦ v k.succ) := by
  simp only [mixedReqDist, rootLeafDist_succ h hα]

/-- Single-step server choice distribution of the Random-Subtree algorithm on a `Δ`-ary HST of
height `h`, given server coordinates `S`, currently available servers `avail`, and arriving
mixed request `q : Option (Fin h → Fin Δ)`. -/
noncomputable def rsStep {m : ℕ} [Nonempty (Fin m)] :
    (h : ℕ) → (Fin m → Fin h → Fin Δ) → Finset (Fin m) → Option (Fin h → Fin Δ) → PMF (Fin m)
  | 0, _, avail, _ =>
    if hne : avail.Nonempty then uniformOfFinset avail hne
    else PMF.pure (Classical.arbitrary (Fin m))
  | h + 1, S, avail, some u =>
    let sub := avail.filter fun s ↦ S s 0 = u 0
    if _hsub : sub.Nonempty then
      rsStep h (fun s k ↦ S s k.succ) sub (some fun k ↦ u k.succ)
    else
      let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
      if hact : act.Nonempty then
        (uniformOfFinset act hact).bind fun j ↦
          rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
      else PMF.pure (Classical.arbitrary (Fin m))
  | h + 1, S, avail, none =>
    let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
    if hact : act.Nonempty then
      (uniformOfFinset act hact).bind fun j ↦
        rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
    else PMF.pure (Classical.arbitrary (Fin m))

lemma rsStep_zero {m : ℕ} [Nonempty (Fin m)] (S : Fin m → Fin 0 → Fin Δ)
    (avail : Finset (Fin m)) (q : Option (Fin 0 → Fin Δ)) :
    rsStep 0 S avail q =
      if hne : avail.Nonempty then uniformOfFinset avail hne
      else PMF.pure (Classical.arbitrary (Fin m)) := by rfl

lemma rsStep_succ_none {m h : ℕ} [Nonempty (Fin m)] (S : Fin m → Fin (h + 1) → Fin Δ)
    (avail : Finset (Fin m)) :
    rsStep (h + 1) S avail none =
      let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
      if hact : act.Nonempty then
        (uniformOfFinset act hact).bind fun j ↦
          rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
      else PMF.pure (Classical.arbitrary (Fin m)) := by rfl

lemma rsStep_succ_some {m h : ℕ} [Nonempty (Fin m)] (S : Fin m → Fin (h + 1) → Fin Δ)
    (avail : Finset (Fin m)) (u : Fin (h + 1) → Fin Δ) :
    rsStep (h + 1) S avail (some u) =
      let sub := avail.filter fun s ↦ S s 0 = u 0
      if _hsub : sub.Nonempty then
        rsStep h (fun s k ↦ S s k.succ) sub (some fun k ↦ u k.succ)
      else
        let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
        if hact : act.Nonempty then
          (uniformOfFinset act hact).bind fun j ↦
            rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
        else PMF.pure (Classical.arbitrary (Fin m)) := by rfl

lemma rsStep_support_subset {m : ℕ} [Nonempty (Fin m)] :
    ∀ (h : ℕ) (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m))
      (q : Option (Fin h → Fin Δ)), avail.Nonempty →
      ∀ s ∈ (rsStep h S avail q).support, s ∈ avail := by
  intro h
  induction h with
  | zero =>
    intro S avail q hne s hs
    simp only [rsStep, hne, ↓reduceDIte, mem_support_uniformOfFinset_iff] at hs
    exact hs
  | succ h ih =>
    intro S avail q hne s hs
    have hact_ne : (Finset.univ.filter fun j : Fin Δ ↦
        (avail.filter fun r ↦ S r 0 = j).Nonempty).Nonempty := by
      rcases hne with ⟨r, hr⟩
      exact ⟨S r 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, Finset.mem_filter.2 ⟨hr, rfl⟩⟩⟩⟩
    cases q with
    | none =>
      simp only [rsStep, hact_ne, ↓reduceDIte, PMF.mem_support_bind_iff,
        mem_support_uniformOfFinset_iff] at hs
      rcases hs with ⟨j, hj, hmem⟩
      have hsub_ne : (avail.filter fun r ↦ S r 0 = j).Nonempty := (Finset.mem_filter.1 hj).2
      exact (Finset.mem_filter.1 (ih _ _ _ hsub_ne s hmem)).1
    | some u =>
      by_cases hsub : (avail.filter fun r ↦ S r 0 = u 0).Nonempty
      · simp only [rsStep, hsub, ↓reduceDIte] at hs
        exact (Finset.mem_filter.1 (ih _ _ _ hsub s hs)).1
      · simp only [rsStep, hsub, hact_ne, ↓reduceDIte, PMF.mem_support_bind_iff,
          mem_support_uniformOfFinset_iff] at hs
        rcases hs with ⟨j, hj, hmem⟩
        have hsub_ne : (avail.filter fun r ↦ S r 0 = j).Nonempty := (Finset.mem_filter.1 hj).2
        exact (Finset.mem_filter.1 (ih _ _ _ hsub_ne s hmem)).1

/-- Expected cost `\cost(\RS; S, Q)` of running RS sequentially on mixed leaf+root requests `Q`
starting from available server subset `avail`. -/
noncomputable def rsMixedCost {m : ℕ} [Nonempty (Fin m)] (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin m → Fin h → Fin Δ) : Finset (Fin m) → List (Option (Fin h → Fin Δ)) → ℝ
  | _, [] => 0
  | avail, q :: qs =>
    ∑ s : Fin m, (rsStep h S avail q s).toReal *
      (mixedReqDist h α hα q (S s) + rsMixedCost h α hα S (avail.erase s) qs)

lemma rsMixedCost_nil {m : ℕ} [Nonempty (Fin m)] (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m)) :
    rsMixedCost h α hα S avail [] = 0 := by rfl

lemma rsMixedCost_cons {m : ℕ} [Nonempty (Fin m)] (h : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m))
    (q : Option (Fin h → Fin Δ)) (qs : List (Option (Fin h → Fin Δ))) :
    rsMixedCost h α hα S avail (q :: qs) =
      ∑ s : Fin m, (rsStep h S avail q s).toReal *
        (mixedReqDist h α hα q (S s) + rsMixedCost h α hα S (avail.erase s) qs) := by rfl

/-- Top-level routing PMF at height `h + 1`: records at each step `t` which child subtree `j`
serves request `Q[t]`. -/
noncomputable def rsTopRoute [Nonempty (Fin Δ)] (h : ℕ) :
    (Fin Δ → ℕ) → (Q : List (Option (Fin (h + 1) → Fin Δ))) → PMF (Fin Q.length → Fin Δ)
  | _, [] => PMF.pure Fin.elim0
  | a, none :: qs =>
    let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
    if hact : act.Nonempty then
      (uniformOfFinset act hact).bind fun j ↦
        PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
          (rsTopRoute h (Function.update a j (a j - 1)) qs)
    else PMF.pure (fun _ ↦ Classical.arbitrary (Fin Δ))
  | a, some u :: qs =>
    if 0 < a (u 0) then
      PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) (u 0))
        (rsTopRoute h (Function.update a (u 0) (a (u 0) - 1)) qs)
    else
      let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
      if hact : act.Nonempty then
        (uniformOfFinset act hact).bind fun j ↦
          PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
            (rsTopRoute h (Function.update a j (a j - 1)) qs)
      else PMF.pure (fun _ ↦ Classical.arbitrary (Fin Δ))

/-- Routed request list `X_i = R̂_i ∪ M_i` entering subtree `i` (in arrival order) determined
by top-level choices `choice : Fin Q.length → Fin Δ`. -/
def routedSubReqs {h : ℕ} :
    (Q : List (Option (Fin (h + 1) → Fin Δ))) → (Fin Q.length → Fin Δ) → Fin Δ →
      List (Option (Fin h → Fin Δ))
  | [], _, _ => []
  | q :: qs, choice, i =>
    let rest := routedSubReqs qs (fun s ↦ choice s.succ) i
    if choice 0 = i then
      match q with
      | none => none :: rest
      | some u => (if u 0 = i then some (fun k ↦ u k.succ) else none) :: rest
    else rest

/-- Number `|M_i ∩ R|` of external leaf requests routed into child `i`. -/
def routedExtLeafCount {h : ℕ} :
    (Q : List (Option (Fin (h + 1) → Fin Δ))) → (Fin Q.length → Fin Δ) → Fin Δ → ℕ
  | [], _, _ => 0
  | none :: qs, choice, i => routedExtLeafCount qs (fun s ↦ choice s.succ) i
  | some u :: qs, choice, i =>
    (if choice 0 = i ∧ u 0 ≠ i then 1 else 0) +
      routedExtLeafCount qs (fun s ↦ choice s.succ) i

/-- Number `|M_i ∩ R'|` of root requests routed into child `i`. -/
def routedExtRootCount {h : ℕ} :
    (Q : List (Option (Fin (h + 1) → Fin Δ))) → (Fin Q.length → Fin Δ) → Fin Δ → ℕ
  | [], _, _ => 0
  | none :: qs, choice, i =>
    (if choice 0 = i then 1 else 0) + routedExtRootCount qs (fun s ↦ choice s.succ) i
  | some _ :: qs, choice, i => routedExtRootCount qs (fun s ↦ choice s.succ) i

/-- Total incoming count `|M_i| = |M_i ∩ R| + |M_i ∩ R'|` into child `i`. -/
def routedIncomingCount {h : ℕ}
    (Q : List (Option (Fin (h + 1) → Fin Δ))) (choice : Fin Q.length → Fin Δ) (i : Fin Δ) : ℕ :=
  routedExtLeafCount Q choice i + routedExtRootCount Q choice i

private lemma sum_prod_bilinear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∑ s, p s = 1) (hq : ∑ c, q c = 1)
    (a0 : ℝ) (f : ι → ℝ) (g : ι → κ → ℝ) (h : κ → ℝ) (α' : ℝ) :
    ∑ s, p s * (a0 + α' * f s + ∑ c, q c * (α' * g s c + h c)) =
      ∑ c, q c * (α' * (∑ s, p s * (f s + g s c)) + h c + a0) := by
  have hL : ∑ s, p s * (a0 + α' * f s + ∑ c, q c * (α' * g s c + h c)) =
      a0 + α' * (∑ s, p s * f s) +
        (α' * ∑ c, q c * ∑ s, p s * g s c) + ∑ c, q c * h c := by
    have h1 : ∀ s, p s * (a0 + α' * f s + ∑ c, q c * (α' * g s c + h c)) =
        p s * a0 + α' * (p s * f s) +
          (∑ c, q c * (α' * (p s * g s c))) + p s * (∑ c, q c * h c) := by
      intro s
      have hs : ∑ c, q c * (α' * g s c + h c) =
          (∑ c, q c * (α' * g s c)) + ∑ c, q c * h c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hs, mul_add, mul_add, mul_add, Finset.mul_sum]
      have hmid : ∑ c, p s * (q c * (α' * g s c)) = ∑ c, q c * (α' * (p s * g s c)) :=
        Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hmid]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := ι))]
    have h2 : ∑ c, ∑ s, q c * (α' * (p s * g s c)) = α' * ∑ c, q c * ∑ s, p s * g s c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h2]
  have hR : ∑ c, q c * (α' * (∑ s, p s * (f s + g s c)) + h c + a0) =
      a0 + α' * (∑ s, p s * f s) +
        (α' * ∑ c, q c * ∑ s, p s * g s c) + ∑ c, q c * h c := by
    have h1 : ∀ c, q c * (α' * (∑ s, p s * (f s + g s c)) + h c + a0) =
        q c * (α' * ∑ s, p s * f s) + α' * (q c * ∑ s, p s * g s c) + q c * h c + q c * a0 := by
      intro c
      have hc : ∑ s, p s * (f s + g s c) = (∑ s, p s * f s) + ∑ s, p s * g s c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hc]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul]
    ring
  rw [hL, hR]

/-- **Exact Fact 4.8** (`lem:fact-4.8`, `main.tex` lines 560–567):
For height `h + 1`, the expected cost of RS decomposes as the expected sum of recursive subtree
costs (scaled by `1 / α`), plus `(2 + β)` per leaf request traversing a root-edge, plus `1` per
root request traversing a root-edge. (When `R' = ∅`, this gives literal equality in `lem:fact-4.8`;
when `R' ≠ ∅`, each root request contributes `1 < 2 + β`.) -/
theorem rs_fact_4_8_exact {m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin Δ)] {h : ℕ} {α : ℝ}
    (hα : 1 ≤ α) (S : Fin m → Fin (h + 1) → Fin Δ) (Q : List (Option (Fin (h + 1) → Fin Δ))) :
    ∀ avail : Finset (Fin m), Q.length ≤ avail.card →
      let a : Fin Δ → ℕ := fun i ↦ (avail.filter fun s ↦ S s 0 = i).card
      rsMixedCost (h + 1) α hα S avail Q =
        ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
          (α⁻¹ * (∑ i : Fin Δ,
              rsMixedCost h α hα (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)) +
            (2 + subtreeDepthTail (h + 1) α) *
              (∑ i : Fin Δ, (routedExtLeafCount Q choice i : ℝ)) +
            ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ)) := by
  induction Q with
  | nil =>
    intro avail _
    simp [rsMixedCost, rsTopRoute, routedSubReqs, routedExtLeafCount, routedExtRootCount]
  | cons q qs ih =>
    intro avail hcap
    dsimp only
    set a : Fin Δ → ℕ := fun i ↦ (avail.filter fun s ↦ S s 0 = i).card
    have hav_ne : avail.Nonempty :=
      Finset.card_pos.1 (by simp only [List.length_cons] at hcap; omega)
    have hact_eq : (Finset.univ.filter fun j : Fin Δ ↦ 0 < a j) =
        (Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty) := by
      ext j; simp [a, Finset.card_pos]
    have hact_ne : (Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).Nonempty := by
      rcases hav_ne with ⟨s, hs⟩
      exact ⟨S s 0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩⟩⟩
    -- Helper: removing a server `s ∈ subAvail j` updates `a` to `update a j (a j - 1)` and only
    -- changes child `j`'s server set.
    have herase_a : ∀ (j : Fin Δ) (s : Fin m), s ∈ avail.filter (fun r ↦ S r 0 = j) →
        (fun i : Fin Δ ↦ ((avail.erase s).filter fun r ↦ S r 0 = i).card) =
          Function.update a j (a j - 1) := by
      intro j s hs
      have hs_av : s ∈ avail := (Finset.mem_filter.1 hs).1
      have hs0 : S s 0 = j := (Finset.mem_filter.1 hs).2
      funext i
      by_cases hij : i = j
      · subst hij
        have heq : (avail.erase s).filter (fun r ↦ S r 0 = i) =
            (avail.filter fun r ↦ S r 0 = i).erase s := by
          ext r; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem hs, Function.update_self]
      · have heq : (avail.erase s).filter (fun r ↦ S r 0 = i) =
            avail.filter (fun r ↦ S r 0 = i) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · exact fun h ↦ ⟨h.1.2, h.2⟩
          · intro h; refine ⟨⟨fun hrs ↦ hij (by subst hrs; exact h.2.symm.trans hs0), h.1⟩, h.2⟩
        rw [heq, Function.update_of_ne hij]
    have herase_sub_eq : ∀ (j : Fin Δ) (s : Fin m), s ∈ avail.filter (fun r ↦ S r 0 = j) →
        ∀ i : Fin Δ, i ≠ j →
          (avail.erase s).filter (fun r ↦ S r 0 = i) = avail.filter (fun r ↦ S r 0 = i) := by
      intro j s hs i hij
      have hs0 : S s 0 = j := (Finset.mem_filter.1 hs).2
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun h ↦ ⟨h.1.2, h.2⟩
      · intro h; refine ⟨⟨fun hrs ↦ hij (by subst hrs; exact h.2.symm.trans hs0), h.1⟩, h.2⟩
    have herase_sub_self : ∀ (j : Fin Δ) (s : Fin m),
        (avail.erase s).filter (fun r ↦ S r 0 = j) = (avail.filter fun r ↦ S r 0 = j).erase s := by
      intro j s; ext r; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    -- Helper: expectation of a single child branch `j` with sub-request `q_sub` and extra cost `c`.
    have hbranch : ∀ (j : Fin Δ) (hj : (avail.filter fun s ↦ S s 0 = j).Nonempty)
        (q_sub : Option (Fin h → Fin Δ)) (c : ℝ)
        (hdist : ∀ s ∈ avail.filter (fun r ↦ S r 0 = j),
          mixedReqDist (h + 1) α hα q (S s) =
            c + α⁻¹ * mixedReqDist h α hα q_sub (fun k ↦ S s k.succ)),
        ∑ s : Fin m,
          (rsStep h (fun r k ↦ S r k.succ) (avail.filter fun r ↦ S r 0 = j) q_sub s).toReal *
            (mixedReqDist (h + 1) α hα q (S s) + rsMixedCost (h + 1) α hα S (avail.erase s) qs) =
          ∑ ch : Fin qs.length → Fin Δ,
            (rsTopRoute h (Function.update a j (a j - 1)) qs ch).toReal *
              (α⁻¹ * (rsMixedCost h α hα (fun r k ↦ S r k.succ)
                  (avail.filter fun r ↦ S r 0 = j) (q_sub :: routedSubReqs qs ch j) +
                ∑ i ∈ Finset.univ.erase j,
                  rsMixedCost h α hα (fun r k ↦ S r k.succ)
                    (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i)) +
                (2 + subtreeDepthTail (h + 1) α) *
                  (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) +
                (∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ)) + c) := by
      intro j hj q_sub c hdist
      set p_s := rsStep h (fun r k ↦ S r k.succ) (avail.filter fun r ↦ S r 0 = j) q_sub
      set p_ch := rsTopRoute h (Function.update a j (a j - 1)) qs
      have hsum_ps : ∑ s : Fin m, (p_s s).toReal = 1 := by
        have ht := p_s.tsum_coe
        rw [tsum_fintype] at ht
        have := congrArg ENNReal.toReal ht
        rw [ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top _ s), ENNReal.toReal_one] at this
        exact this
      have hsum_pch : ∑ ch : Fin qs.length → Fin Δ, (p_ch ch).toReal = 1 := by
        have ht := p_ch.tsum_coe
        rw [tsum_fintype] at ht
        have := congrArg ENNReal.toReal ht
        rw [ENNReal.toReal_sum (fun ch _ ↦ PMF.apply_ne_top _ ch), ENNReal.toReal_one] at this
        exact this
      have hterm : ∀ s : Fin m, (p_s s).toReal *
          (mixedReqDist (h + 1) α hα q (S s) + rsMixedCost (h + 1) α hα S (avail.erase s) qs) =
          (p_s s).toReal *
            (c + α⁻¹ * mixedReqDist h α hα q_sub (fun k ↦ S s k.succ) +
              ∑ ch : Fin qs.length → Fin Δ, (p_ch ch).toReal *
                (α⁻¹ * (rsMixedCost h α hα (fun r k ↦ S r k.succ)
                    ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j) +
                  ∑ i ∈ Finset.univ.erase j,
                    rsMixedCost h α hα (fun r k ↦ S r k.succ)
                      (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i)) +
                  (2 + subtreeDepthTail (h + 1) α) *
                    (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) +
                  ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ))) := by
        intro s
        by_cases hs0 : p_s s = 0
        · simp [hs0]
        · have hs_mem : s ∈ avail.filter (fun r ↦ S r 0 = j) :=
            rsStep_support_subset h _ _ _ hj s ((PMF.mem_support_iff _ _).2 hs0)
          have hcap' : qs.length ≤ (avail.erase s).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hs_mem).1]
            simp only [List.length_cons] at hcap; omega
          rw [hdist s hs_mem, ih (avail.erase s) hcap', herase_a j s hs_mem]
          congr 2
          refine Finset.sum_congr rfl fun ch _ ↦ ?_
          congr 1
          have hsum_i : ∑ i : Fin Δ,
              rsMixedCost h α hα (fun r k ↦ S r k.succ)
                ((avail.erase s).filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i) =
              rsMixedCost h α hα (fun r k ↦ S r k.succ)
                ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j) +
              ∑ i ∈ Finset.univ.erase j,
                rsMixedCost h α hα (fun r k ↦ S r k.succ)
                  (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), herase_sub_self j s]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [herase_sub_eq j s hs_mem i (Finset.mem_erase.1 hi).1]
          rw [hsum_i]
      simp_rw [hterm]
      -- Swap `∑ s` and `∑ ch` via `sum_prod_bilinear`, forming `rsMixedCost h ... (q_sub :: ...)`.
      have hswap := sum_prod_bilinear
        (fun s ↦ (p_s s).toReal) (fun ch ↦ (p_ch ch).toReal) hsum_ps hsum_pch c
        (fun s ↦ mixedReqDist h α hα q_sub (fun k ↦ S s k.succ))
        (fun s ch ↦ rsMixedCost h α hα (fun r k ↦ S r k.succ)
          ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j))
        (fun ch ↦ α⁻¹ * (∑ i ∈ Finset.univ.erase j,
            rsMixedCost h α hα (fun r k ↦ S r k.succ)
              (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i)) +
          (2 + subtreeDepthTail (h + 1) α) *
            (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) +
          ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ))
        α⁻¹
      have hlhs_eq :
          ∑ s : Fin m, (p_s s).toReal *
            (c + α⁻¹ * mixedReqDist h α hα q_sub (fun k ↦ S s k.succ) +
              ∑ ch : Fin qs.length → Fin Δ, (p_ch ch).toReal *
                (α⁻¹ * (rsMixedCost h α hα (fun r k ↦ S r k.succ)
                    ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j) +
                  ∑ i ∈ Finset.univ.erase j,
                    rsMixedCost h α hα (fun r k ↦ S r k.succ)
                      (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i)) +
                  (2 + subtreeDepthTail (h + 1) α) *
                    (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) +
                  ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ))) =
          ∑ s : Fin m, (p_s s).toReal *
            (c + α⁻¹ * mixedReqDist h α hα q_sub (fun k ↦ S s k.succ) +
              ∑ ch : Fin qs.length → Fin Δ, (p_ch ch).toReal *
                (α⁻¹ * rsMixedCost h α hα (fun r k ↦ S r k.succ)
                    ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j) +
                  (α⁻¹ * (∑ i ∈ Finset.univ.erase j,
                    rsMixedCost h α hα (fun r k ↦ S r k.succ)
                      (avail.filter fun r ↦ S r 0 = i) (routedSubReqs qs ch i)) +
                  (2 + subtreeDepthTail (h + 1) α) *
                    (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) +
                  ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ)))) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 2
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        ring
      rw [hlhs_eq, hswap]
      refine Finset.sum_congr rfl fun ch _ ↦ ?_
      have hrec : ∑ s : Fin m, (p_s s).toReal *
          (mixedReqDist h α hα q_sub (fun k ↦ S s k.succ) +
            rsMixedCost h α hα (fun r k ↦ S r k.succ)
              ((avail.filter fun r ↦ S r 0 = j).erase s) (routedSubReqs qs ch j)) =
          rsMixedCost h α hα (fun r k ↦ S r k.succ)
            (avail.filter fun r ↦ S r 0 = j) (q_sub :: routedSubReqs qs ch j) := rfl
      rw [hrec]
      ring
    -- Helper: rewrite `∑ choice` over `PMF.map (Fin.cons j) p` into `∑ ch` over `p`.
    have hmap_cons : ∀ (j : Fin Δ) (p : PMF (Fin qs.length → Fin Δ))
        (F : (Fin (q :: qs).length → Fin Δ) → ℝ),
        ∑ choice : Fin (q :: qs).length → Fin Δ,
            (PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j) p choice).toReal * F choice =
          ∑ ch : Fin qs.length → Fin Δ,
            (p ch).toReal * F (Fin.cons (α := fun _ ↦ Fin Δ) j ch) := by
      intro j p F
      exact Cslib.Probability.PMF.sum_map_mul p (Fin.cons (α := fun _ ↦ Fin Δ) j) F
    -- Helper: simplify `routedSubReqs`, `routedExtLeafCount`, `routedExtRootCount`.
    have hcons_tail : ∀ (j : Fin Δ) (ch : Fin qs.length → Fin Δ),
        (fun s : Fin qs.length ↦ Fin.cons (α := fun _ ↦ Fin Δ) j ch s.succ) = ch := by
      intro j ch; funext s; simp
    have hstep_none : rsStep (h + 1) S avail none =
        let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
        if hact : act.Nonempty then
          (uniformOfFinset act hact).bind fun j ↦
            rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
        else PMF.pure (Classical.arbitrary (Fin m)) := rfl
    have hstep_some : ∀ u : Fin (h + 1) → Fin Δ, rsStep (h + 1) S avail (some u) =
        let sub := avail.filter fun s ↦ S s 0 = u 0
        if _hsub : sub.Nonempty then
          rsStep h (fun s k ↦ S s k.succ) sub (some fun k ↦ u k.succ)
        else
          let act := Finset.univ.filter fun j : Fin Δ ↦ (avail.filter fun s ↦ S s 0 = j).Nonempty
          if hact : act.Nonempty then
            (uniformOfFinset act hact).bind fun j ↦
              rsStep h (fun s k ↦ S s k.succ) (avail.filter fun s ↦ S s 0 = j) none
          else PMF.pure (Classical.arbitrary (Fin m)) := fun _ ↦ rfl
    have hcost_cons : ∀ q' : Option (Fin (h + 1) → Fin Δ),
        rsMixedCost (h + 1) α hα S avail (q' :: qs) =
          ∑ s : Fin m, (rsStep (h + 1) S avail q' s).toReal *
            (mixedReqDist (h + 1) α hα q' (S s) + rsMixedCost (h + 1) α hα S (avail.erase s) qs) :=
      fun _ ↦ rfl
    have hroute_none : rsTopRoute h a (none :: qs) =
        let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
        if hact : act.Nonempty then
          (uniformOfFinset act hact).bind fun j ↦
            PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
              (rsTopRoute h (Function.update a j (a j - 1)) qs)
        else PMF.pure (fun _ ↦ Classical.arbitrary (Fin Δ)) := rfl
    have hroute_some : ∀ u : Fin (h + 1) → Fin Δ, rsTopRoute h a (some u :: qs) =
        if 0 < a (u 0) then
          PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) (u 0))
            (rsTopRoute h (Function.update a (u 0) (a (u 0) - 1)) qs)
        else
          let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
          if hact : act.Nonempty then
            (uniformOfFinset act hact).bind fun j ↦
              PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
                (rsTopRoute h (Function.update a j (a j - 1)) qs)
          else PMF.pure (fun _ ↦ Classical.arbitrary (Fin Δ)) := fun _ ↦ rfl
    have hact_ne' : (Finset.univ.filter fun j : Fin Δ ↦
        (avail.filter fun s ↦ S s 0 = j).Nonempty).Nonempty := hact_eq ▸ hact_ne
    -- Now split on `q` (`none` vs `some u` local vs `some u` overflow).
    cases q with
    | none =>
      rw [hcost_cons, hstep_none, hroute_none]
      simp only [hact_ne', hact_ne, ↓reduceDIte]
      rw [Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_bind_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hunif_eq : uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦
            (avail.filter fun s ↦ S s 0 = r).Nonempty) hact_ne' j =
          uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j := by
        simp [uniformOfFinset_apply, hact_eq]
      rw [hunif_eq]
      by_cases hj : 0 < a j
      · have hj_ne : (avail.filter fun s ↦ S s 0 = j).Nonempty := Finset.card_pos.1 hj
        rw [hbranch j hj_ne none 1 (fun s _ ↦ mixedReqDist_succ_none hα (S s)), hmap_cons]
        congr 1
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        congr 1
        have hsub_sum : ∑ i : Fin Δ,
            rsMixedCost h α hα (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = i)
              (routedSubReqs (none :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i) =
            rsMixedCost h α hα (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = j) (none :: routedSubReqs qs ch j) +
            ∑ i ∈ Finset.univ.erase j,
              rsMixedCost h α hα (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs qs ch i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          · simp [routedSubReqs]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : j ≠ i := (Finset.mem_erase.1 hi).1.symm
            simp [routedSubReqs, hij]
        have hleaf_sum : ∑ i : Fin Δ,
            (routedExtLeafCount (none :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
            ∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [routedExtLeafCount]
        have hroot_sum : ∑ i : Fin Δ,
            (routedExtRootCount (none :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
            (∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ)) + 1 := by
          have : ∀ i : Fin Δ,
              (routedExtRootCount (none :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
              (routedExtRootCount qs ch i : ℝ) + if i = j then 1 else 0 := by
            intro i
            simp only [routedExtRootCount, Fin.cons_zero, hcons_tail]
            by_cases hij : i = j
            · subst hij; simp [add_comm]
            · simp [hij, Ne.symm hij]
          simp_rw [this, Finset.sum_add_distrib]
          simp
        rw [hsub_sum, hleaf_sum, hroot_sum]
        ring
      · have h0 : uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j = 0 := by
          simp [uniformOfFinset_apply, hj]
        simp [h0]
    | some u =>
      by_cases hu : 0 < a (u 0)
      · have hu_ne : (avail.filter fun s ↦ S s 0 = u 0).Nonempty := Finset.card_pos.1 hu
        rw [hcost_cons, hstep_some, hroute_some]
        simp only [hu, hu_ne, ↓reduceDIte, ↓reduceIte]
        rw [hbranch (u 0) hu_ne (some fun k ↦ u k.succ) 0 (fun s hs ↦ by
            have hs0 : u 0 = S s 0 := (Finset.mem_filter.1 hs).2.symm
            rw [zero_add]
            exact mixedReqDist_succ_same hα u (S s) hs0), hmap_cons]
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        congr 1
        have hsub_sum : ∑ i : Fin Δ,
            rsMixedCost h α hα (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = i)
              (routedSubReqs (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) (u 0) ch) i) =
            rsMixedCost h α hα (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = u 0)
              (some (fun k ↦ u k.succ) :: routedSubReqs qs ch (u 0)) +
            ∑ i ∈ Finset.univ.erase (u 0),
              rsMixedCost h α hα (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i) (routedSubReqs qs ch i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (u 0))]
          congr 1
          · simp [routedSubReqs]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : u 0 ≠ i := (Finset.mem_erase.1 hi).1.symm
            simp [routedSubReqs, hij]
        have hleaf_sum : ∑ i : Fin Δ,
            (routedExtLeafCount (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) (u 0) ch) i : ℝ) =
            ∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [routedExtLeafCount, Fin.cons_zero, hcons_tail]
          by_cases hi : u 0 = i <;> simp [hi]
        have hroot_sum : ∑ i : Fin Δ,
            (routedExtRootCount (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) (u 0) ch) i : ℝ) =
            ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [routedExtRootCount]
        rw [hsub_sum, hleaf_sum, hroot_sum]
        ring
      · have hu_empty : ¬ (avail.filter fun s ↦ S s 0 = u 0).Nonempty := by
          simpa [a, Finset.card_pos] using hu
        rw [hcost_cons, hstep_some, hroute_some]
        simp only [hu, hu_empty, hact_ne', hact_ne, ↓reduceDIte, ↓reduceIte]
        rw [Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_bind_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hunif_eq : uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦
              (avail.filter fun s ↦ S s 0 = r).Nonempty) hact_ne' j =
            uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j := by
          simp [uniformOfFinset_apply, hact_eq]
        rw [hunif_eq]
        by_cases hj : 0 < a j
        · have hj_ne : (avail.filter fun s ↦ S s 0 = j).Nonempty := Finset.card_pos.1 hj
          have huj : u 0 ≠ j := fun h' ↦ hu (h' ▸ hj)
          rw [hbranch j hj_ne none (2 + subtreeDepthTail (h + 1) α) (fun s hs ↦ by
              have hs0 : S s 0 = j := (Finset.mem_filter.1 hs).2
              exact mixedReqDist_succ_ne hα u (S s) (hs0.symm ▸ huj)), hmap_cons]
          congr 1
          refine Finset.sum_congr rfl fun ch _ ↦ ?_
          congr 1
          have hsub_sum : ∑ i : Fin Δ,
              rsMixedCost h α hα (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = i)
                (routedSubReqs (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i) =
              rsMixedCost h α hα (fun s k ↦ S s k.succ)
                (avail.filter fun s ↦ S s 0 = j) (none :: routedSubReqs qs ch j) +
              ∑ i ∈ Finset.univ.erase j,
                rsMixedCost h α hα (fun s k ↦ S s k.succ)
                  (avail.filter fun s ↦ S s 0 = i) (routedSubReqs qs ch i) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            congr 1
            · simp [routedSubReqs, huj]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hij : j ≠ i := (Finset.mem_erase.1 hi).1.symm
              simp [routedSubReqs, hij]
          have hleaf_sum : ∑ i : Fin Δ,
              (routedExtLeafCount (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
              (∑ i : Fin Δ, (routedExtLeafCount qs ch i : ℝ)) + 1 := by
            have : ∀ i : Fin Δ,
                (routedExtLeafCount (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
                (routedExtLeafCount qs ch i : ℝ) + if i = j then 1 else 0 := by
              intro i
              simp only [routedExtLeafCount, Fin.cons_zero, hcons_tail]
              by_cases hij : i = j
              · subst hij; simp [huj, add_comm]
              · simp [hij, Ne.symm hij]
            simp_rw [this, Finset.sum_add_distrib]
            simp
          have hroot_sum : ∑ i : Fin Δ,
              (routedExtRootCount (some u :: qs) (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
              ∑ i : Fin Δ, (routedExtRootCount qs ch i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [routedExtRootCount]
          rw [hsub_sum, hleaf_sum, hroot_sum]
          ring
        · have h0 : uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j = 0 := by
            simp [uniformOfFinset_apply, hj]
          simp [h0]

/-- **Repaired Lemma `lem:fact-4.8`** (Fact 4.8 in Gupta–Lewi 2012, `main.tex` lines 560–567):
for any mixed leaf+root request list `Q`, the upper-bound version of Fact 4.8 holds unconditionally
(with exact equality when `R' = ∅`). -/
theorem rs_fact_4_8_le {m : ℕ} [Nonempty (Fin m)] [Nonempty (Fin Δ)] {h : ℕ} {α : ℝ}
    (hα : 1 ≤ α) (S : Fin m → Fin (h + 1) → Fin Δ) (Q : List (Option (Fin (h + 1) → Fin Δ)))
    (avail : Finset (Fin m)) (hcap : Q.length ≤ avail.card) :
    let a : Fin Δ → ℕ := fun i ↦ (avail.filter fun s ↦ S s 0 = i).card
    rsMixedCost (h + 1) α hα S avail Q ≤
      ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
        (α⁻¹ * (∑ i : Fin Δ,
            rsMixedCost h α hα (fun s k ↦ S s k.succ)
              (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)) +
          (2 + subtreeDepthTail (h + 1) α) *
            (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) := by
  dsimp only
  rw [rs_fact_4_8_exact hα S Q avail hcap]
  refine Finset.sum_le_sum fun choice _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have htail_nonneg : 0 ≤ subtreeDepthTail (h + 1) α :=
    Finset.sum_nonneg fun i _ ↦ zpow_nonneg (by linarith) _
  have hinc : ∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ) =
      (∑ i : Fin Δ, (routedExtLeafCount Q choice i : ℝ)) +
        ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ) := by
    simp only [routedIncomingCount, Nat.cast_add, Finset.sum_add_distrib]
  rw [hinc]
  have hroot_nonneg : 0 ≤ ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  nlinarith

/-- **Case-1 Counterexample for literal equality in `lem:fact-4.8`** (`main.tex` lines 560–567):
on the `2`-ary `2`-HST of height `h = 2` with `1` server and `1` root request (`R = ∅`,
`|R'| = 1`), the true cost is `1 + β = 3/2`, while the literal RHS of `lem:fact-4.8` equals
`β + (2 + β) = 3 ≠ 3/2`. -/
theorem rs_fact_4_8_eq_false_of_nonempty_root :
    let h := 1
    let Δ := 2
    let α : ℝ := 2
    let hα : 1 ≤ α := by norm_num
    let S : Fin 1 → Fin (h + 1) → Fin Δ := fun _ _ ↦ 0
    let Q : List (Option (Fin (h + 1) → Fin Δ)) := [none]
    let avail : Finset (Fin 1) := Finset.univ
    let a : Fin Δ → ℕ := fun i ↦ (avail.filter fun s ↦ S s 0 = i).card
    let subCost : (Fin Q.length → Fin Δ) → ℝ := fun choice ↦
      α⁻¹ * ∑ i : Fin Δ,
        rsMixedCost h α hα (fun s k ↦ S s k.succ)
          (avail.filter fun s ↦ S s 0 = i) (routedSubReqs Q choice i)
    rsMixedCost (h + 1) α hα S avail Q ≠
      ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
        (subCost choice +
          (2 + subtreeDepthTail (h + 1) α) *
            (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) := by
  intro h Δ α hα S Q avail a subCost
  have hcap : Q.length ≤ avail.card := by simp [Q, avail]
  rw [rs_fact_4_8_exact hα S Q avail hcap]
  have htail : subtreeDepthTail (h + 1) α = 1 / 2 := by
    simp [subtreeDepthTail, h, α]
  have hsum_one : ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal = 1 := by
    have ht := (rsTopRoute h a Q).tsum_coe
    rw [tsum_fintype] at ht
    have := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_sum (fun c _ ↦ PMF.apply_ne_top _ c), ENNReal.toReal_one] at this
    exact this
  have hroot_one : ∀ choice : Fin Q.length → Fin Δ,
      ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ) = 1 := by
    intro choice
    have : ∀ i : Fin Δ, (routedExtRootCount Q choice i : ℝ) =
        if choice 0 = i then 1 else 0 := by
      intro i; simp [Q, routedExtRootCount]
    simp_rw [this]
    simp
  have hleaf_zero : ∀ choice : Fin Q.length → Fin Δ,
      ∑ i : Fin Δ, (routedExtLeafCount Q choice i : ℝ) = 0 := by
    intro choice
    simp [Q, routedExtLeafCount]
  have hdiff : ∀ choice : Fin Q.length → Fin Δ,
      (subCost choice +
        (2 + subtreeDepthTail (h + 1) α) *
          (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ))) -
      (subCost choice +
        (2 + subtreeDepthTail (h + 1) α) *
          (∑ i : Fin Δ, (routedExtLeafCount Q choice i : ℝ)) +
        ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ)) = 3 / 2 := by
    intro choice
    have hinc : ∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ) = 1 := by
      simp only [routedIncomingCount, Nat.cast_add, Finset.sum_add_distrib, hleaf_zero, hroot_one,
        zero_add]
    rw [hinc, hleaf_zero, hroot_one, htail]
    ring
  have hsub :
      (∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
          (subCost choice +
            (2 + subtreeDepthTail (h + 1) α) *
              (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)))) -
      (∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
          (subCost choice +
            (2 + subtreeDepthTail (h + 1) α) *
              (∑ i : Fin Δ, (routedExtLeafCount Q choice i : ℝ)) +
            ∑ i : Fin Δ, (routedExtRootCount Q choice i : ℝ))) = 3 / 2 := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ choice : Fin Q.length → Fin Δ,
        (rsTopRoute h a Q choice).toReal * _ - (rsTopRoute h a Q choice).toReal * _ =
          (rsTopRoute h a Q choice).toReal * (3 / 2) := fun choice ↦ by
      rw [← mul_sub, hdiff choice]
    simp_rw [this, ← Finset.sum_mul, hsum_one, one_mul]
  exact ne_of_lt (sub_pos.1 (by dsimp only [a, subCost] at hsub ⊢; rw [hsub]; norm_num))

/-- Expected total incoming count `∑ i E[|M_i|]` under `rsTopRoute` equals `rsTopTraversals`. -/
lemma sum_routedIncomingCount_eq_rsTopTraversals [Nonempty (Fin Δ)] {h : ℕ}
    (Q : List (Option (Fin (h + 1) → Fin Δ))) :
    ∀ a : Fin Δ → ℕ, Q.length ≤ ∑ i : Fin Δ, a i →
      ∑ choice : Fin Q.length → Fin Δ, (rsTopRoute h a Q choice).toReal *
          (∑ i : Fin Δ, (routedIncomingCount Q choice i : ℝ)) =
        rsTopTraversals a (Q.map (Option.map fun u ↦ u 0)) := by
  induction Q with
  | nil =>
    intro a _
    simp [rsTopRoute, rsTopTraversals_nil, routedIncomingCount, routedExtLeafCount,
      routedExtRootCount]
  | cons q qs ih =>
    intro a hcap
    have hact_ne : (Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∀ j : Fin Δ, a j = 0 := by
        intro j
        have : j ∉ Finset.univ.filter (fun r : Fin Δ ↦ 0 < a r) := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
        exact this
      simp only [List.length_cons, h0, Finset.sum_const_zero] at hcap
      omega
    have hcons_tail : ∀ (j : Fin Δ) (ch : Fin qs.length → Fin Δ),
        (fun s : Fin qs.length ↦ Fin.cons (α := fun _ ↦ Fin Δ) j ch s.succ) = ch :=
      fun _ _ ↦ by funext s; simp
    have hsum_route_one : ∀ (a' : Fin Δ → ℕ),
        ∑ ch : Fin qs.length → Fin Δ, (rsTopRoute h a' qs ch).toReal = 1 := by
      intro a'
      have ht := (rsTopRoute h a' qs).tsum_coe
      rw [tsum_fintype] at ht
      have := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_sum (fun c _ ↦ PMF.apply_ne_top _ c), ENNReal.toReal_one] at this
      exact this
    have hcap_dec : ∀ j : Fin Δ, 0 < a j →
        qs.length ≤ ∑ i : Fin Δ, Function.update a j (a j - 1) i := by
      intro j hj
      have hsum : ∑ i : Fin Δ, Function.update a j (a j - 1) i = (∑ i : Fin Δ, a i) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
            ∑ i ∈ Finset.univ.erase j, a i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.1 hi).1 _ _
        rw [hrest]; omega
      simp only [List.length_cons] at hcap
      omega
    cases q with
    | none =>
      simp only [List.map_cons, Option.map_none, rsTopRoute, rsTopTraversals_cons_none, hact_ne,
        ↓reduceDIte, ↓reduceIte]
      rw [Cslib.Probability.PMF.sum_bind_mul]
      have hterm : ∀ j : Fin Δ,
          (uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j).toReal *
            ∑ choice : Fin (none :: qs).length → Fin Δ,
              (PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
                (rsTopRoute h (Function.update a j (a j - 1)) qs) choice).toReal *
                (∑ i : Fin Δ, (routedIncomingCount (none :: qs) choice i : ℝ)) =
          if 0 < a j then
            ((Finset.univ.filter fun r : Fin Δ ↦ 0 < a r).card : ℝ)⁻¹ *
              (1 + rsTopTraversals (Function.update a j (a j - 1))
                (qs.map (Option.map fun u ↦ u 0)))
          else 0 := by
        intro j
        by_cases hj : 0 < a j
        · simp only [hj, ↓reduceIte, uniformOfFinset_apply, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Cslib.Probability.PMF.sum_map_mul]
          congr 1
          have hinc : ∀ ch : Fin qs.length → Fin Δ,
              ∑ i : Fin Δ, (routedIncomingCount (none :: qs)
                  (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
                1 + ∑ i : Fin Δ, (routedIncomingCount qs ch i : ℝ) := by
            intro ch
            have : ∀ i : Fin Δ, (routedIncomingCount (none :: qs)
                  (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
                (if i = j then 1 else 0) + (routedIncomingCount qs ch i : ℝ) := by
              intro i
              simp only [routedIncomingCount, routedExtLeafCount, routedExtRootCount, Fin.cons_zero,
                hcons_tail]
              by_cases hij : i = j
              · subst hij; simp; ring
              · simp [hij, Ne.symm hij]
            simp_rw [this, Finset.sum_add_distrib]
            simp
          simp_rw [hinc, mul_add, Finset.sum_add_distrib, mul_one, hsum_route_one,
            ih _ (hcap_dec j hj)]
        · simp [hj, uniformOfFinset_apply]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_ne : ((Finset.univ.filter fun r : Fin Δ ↦ 0 < a r).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 hact_ne).ne'
      field_simp [hcard_ne]
    | some u =>
      by_cases hu : 0 < a (u 0)
      · simp only [List.map_cons, Option.map_some, rsTopRoute, rsTopTraversals_cons_some, hu,
          ↓reduceIte]
        rw [Cslib.Probability.PMF.sum_map_mul]
        have hinc : ∀ ch : Fin qs.length → Fin Δ,
            ∑ i : Fin Δ, (routedIncomingCount (some u :: qs)
                (Fin.cons (α := fun _ ↦ Fin Δ) (u 0) ch) i : ℝ) =
              ∑ i : Fin Δ, (routedIncomingCount qs ch i : ℝ) := by
          intro ch
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [routedIncomingCount, routedExtLeafCount, routedExtRootCount, Fin.cons_zero,
            hcons_tail]
          by_cases hi : u 0 = i <;> simp [hi]
        simp_rw [hinc]
        exact ih _ (hcap_dec (u 0) hu)
      · simp only [List.map_cons, Option.map_some, rsTopRoute, rsTopTraversals_cons_some, hu,
          hact_ne, ↓reduceDIte, ↓reduceIte]
        rw [Cslib.Probability.PMF.sum_bind_mul]
        have hterm : ∀ j : Fin Δ,
            (uniformOfFinset (Finset.univ.filter fun r : Fin Δ ↦ 0 < a r) hact_ne j).toReal *
              ∑ choice : Fin (some u :: qs).length → Fin Δ,
                (PMF.map (Fin.cons (α := fun _ ↦ Fin Δ) j)
                  (rsTopRoute h (Function.update a j (a j - 1)) qs) choice).toReal *
                  (∑ i : Fin Δ, (routedIncomingCount (some u :: qs) choice i : ℝ)) =
            if 0 < a j then
              ((Finset.univ.filter fun r : Fin Δ ↦ 0 < a r).card : ℝ)⁻¹ *
                (1 + rsTopTraversals (Function.update a j (a j - 1))
                  (qs.map (Option.map fun u ↦ u 0)))
            else 0 := by
          intro j
          by_cases hj : 0 < a j
          · have huj : u 0 ≠ j := fun h' ↦ hu (h' ▸ hj)
            simp only [hj, ↓reduceIte, uniformOfFinset_apply, Finset.mem_filter, Finset.mem_univ,
              true_and]
            rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Cslib.Probability.PMF.sum_map_mul]
            congr 1
            have hinc : ∀ ch : Fin qs.length → Fin Δ,
                ∑ i : Fin Δ, (routedIncomingCount (some u :: qs)
                    (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
                  1 + ∑ i : Fin Δ, (routedIncomingCount qs ch i : ℝ) := by
              intro ch
              have : ∀ i : Fin Δ, (routedIncomingCount (some u :: qs)
                    (Fin.cons (α := fun _ ↦ Fin Δ) j ch) i : ℝ) =
                  (if i = j then 1 else 0) + (routedIncomingCount qs ch i : ℝ) := by
                intro i
                simp only [routedIncomingCount, routedExtLeafCount, routedExtRootCount,
                  Fin.cons_zero, hcons_tail]
                by_cases hij : i = j
                · subst hij; simp [huj]; ring
                · simp [hij, Ne.symm hij]
              simp_rw [this, Finset.sum_add_distrib]
              simp
            simp_rw [hinc, mul_add, Finset.sum_add_distrib, mul_one, hsum_route_one,
              ih _ (hcap_dec j hj)]
          · simp [hj, uniformOfFinset_apply]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_ne : ((Finset.univ.filter fun r : Fin Δ ↦ 0 < a r).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 hact_ne).ne'
        field_simp [hcard_ne]

/-- Number of leaf requests in mixed request list `Q` lying in the subtree rooted at node `v`. -/
def mixedReqSubtreeCount {h : ℕ} (Q : List (Option (Fin h → Fin Δ))) (v : HSTNode Δ h) : ℕ :=
  Q.countP fun q ↦
    match q with
    | none => false
    | some u =>
      decide (∀ j : Fin v.1.1, u ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 j)

lemma mixedReqSubtreeCount_eq_countP {h : ℕ} (Q : List (Option (Fin h → Fin Δ))) (v : HSTNode Δ h) :
    mixedReqSubtreeCount Q v = Q.countP (fun q ↦
      match q with
      | none => false
      | some u =>
        decide (∀ j : Fin v.1.1,
          u ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 j)) := by rfl

/-- Number of servers in `avail` lying in the subtree rooted at node `v`. -/
def availSubtreeCount {m h : ℕ} (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m))
    (v : HSTNode Δ h) : ℕ :=
  (avail.filter fun s ↦
    ∀ j : Fin v.1.1, S s ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 j).card

lemma availSubtreeCount_eq_card {m h : ℕ} (S : Fin m → Fin h → Fin Δ) (avail : Finset (Fin m))
    (v : HSTNode Δ h) :
    availSubtreeCount S avail v =
      (avail.filter fun s ↦
        ∀ j : Fin v.1.1, S s ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 j).card := by
  rfl

/-- Number of root requests (`none`) in mixed request list `Q`. -/
def mixedRootCount {h : ℕ} (Q : List (Option (Fin h → Fin Δ))) : ℕ :=
  Q.countP (·.isNone)

lemma mixedRootCount_eq_countP {h : ℕ} (Q : List (Option (Fin h → Fin Δ))) :
    mixedRootCount Q = Q.countP (·.isNone) := by rfl


/-- Structural invariants of every routing outcome `choice` in the support of `rsTopRoute`. -/
lemma rsTopRoute_support_props [Nonempty (Fin Δ)] {h : ℕ}
    (Q : List (Option (Fin (h + 1) → Fin Δ))) :
    ∀ (a : Fin Δ → ℕ) (_hcap : Q.length ≤ ∑ i : Fin Δ, a i)
      (choice : Fin Q.length → Fin Δ),
      choice ∈ (rsTopRoute h a Q).support →
      (∀ i : Fin Δ, (routedSubReqs Q choice i).length ≤ a i) ∧
      (∀ i : Fin Δ, mixedRootCount (routedSubReqs Q choice i) = routedIncomingCount Q choice i) ∧
      (∀ (i : Fin Δ) (v : HSTNode Δ h),
        mixedReqSubtreeCount (routedSubReqs Q choice i) v ≤
          mixedReqSubtreeCount Q ⟨⟨v.1.1 + 1, Nat.succ_lt_succ v.1.2⟩,
            Fin.cons i v.2⟩) := by
  induction Q with
  | nil =>
    intro a _ choice _
    refine ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | cons q qs ih =>
    intro a hcap choice hsupp
    have hact_ne : (Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∀ j : Fin Δ, a j = 0 := by
        intro j
        have : j ∉ Finset.univ.filter (fun r : Fin Δ ↦ 0 < a r) := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
        exact this
      simp only [List.length_cons, h0, Finset.sum_const_zero] at hcap
      omega
    have hcons_tail : ∀ (j : Fin Δ) (ch : Fin qs.length → Fin Δ),
        (fun s : Fin qs.length ↦ Fin.cons (α := fun _ ↦ Fin Δ) j ch s.succ) = ch :=
      fun _ _ ↦ by funext s; simp
    have hcap_dec : ∀ j : Fin Δ, 0 < a j →
        qs.length ≤ ∑ i : Fin Δ, Function.update a j (a j - 1) i := by
      intro j hj
      have hsum : ∑ i : Fin Δ, Function.update a j (a j - 1) i = (∑ i : Fin Δ, a i) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
            ∑ i ∈ Finset.univ.erase j, a i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.1 hi).1 _ _
        rw [hrest]; omega
      simp only [List.length_cons] at hcap
      omega
    have hstep_check : ∀ (j : Fin Δ) (ch : Fin qs.length → Fin Δ),
        choice = Fin.cons (α := fun _ ↦ Fin Δ) j ch → 0 < a j →
        ch ∈ (rsTopRoute h (Function.update a j (a j - 1)) qs).support →
        (∀ i : Fin Δ, (routedSubReqs (q :: qs) choice i).length ≤ a i) ∧
        (∀ i : Fin Δ, mixedRootCount (routedSubReqs (q :: qs) choice i) =
          routedIncomingCount (q :: qs) choice i) ∧
        (∀ (i : Fin Δ) (v : HSTNode Δ h),
          mixedReqSubtreeCount (routedSubReqs (q :: qs) choice i) v ≤
            mixedReqSubtreeCount (q :: qs)
              ⟨⟨v.1.1 + 1, Nat.succ_lt_succ v.1.2⟩, Fin.cons i v.2⟩) := by
      intro j ch rfl hj hch
      obtain ⟨hlen, hroot, hsub⟩ := ih (Function.update a j (a j - 1)) (hcap_dec j hj) ch hch
      refine ⟨?_, ?_, ?_⟩
      · intro i
        have hli := hlen i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self] at hli
          simp only [routedSubReqs, Fin.cons_zero, ↓reduceIte, hcons_tail]
          cases q <;> simp only [List.length_cons] <;> omega
        · rw [Function.update_of_ne hij] at hli
          simp only [routedSubReqs, Fin.cons_zero, Ne.symm hij, ↓reduceIte, hcons_tail]
          exact hli
      · intro i
        have hri := hroot i
        cases q with
        | none =>
          simp only [routedSubReqs, routedIncomingCount, routedExtLeafCount, routedExtRootCount,
            mixedRootCount, Fin.cons_zero, hcons_tail] at hri ⊢
          by_cases hij : j = i
          · subst hij; simp [hri]; omega
          · simp [hij, hri]
        | some u =>
          simp only [routedSubReqs, routedIncomingCount, routedExtLeafCount, routedExtRootCount,
            mixedRootCount, Fin.cons_zero, hcons_tail] at hri ⊢
          by_cases hij : j = i
          · subst hij
            by_cases hui : u 0 = j <;> simp [hui, hri] ; omega
          · simp [hij, hri]
      · intro i v
        have hsi := hsub i v
        cases q with
        | none =>
          simp only [routedSubReqs, mixedReqSubtreeCount, Fin.cons_zero, hcons_tail,
            List.countP_cons, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
          by_cases hij : j = i <;> simp [hij, hsi]
        | some u =>
          simp only [routedSubReqs, mixedReqSubtreeCount, Fin.cons_zero, hcons_tail] at hsi ⊢
          by_cases hij : j = i
          · subst hij
            by_cases hui : u 0 = j
            · simp only [↓reduceIte, hui, List.countP_cons]
              have hdec : decide (∀ r : Fin v.1.1,
                    u (⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ v.1.2)⟩ : Fin h).succ =
                      v.2 r) =
                  decide (∀ r : Fin (v.1.1 + 1),
                    u ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt_succ (Nat.succ_lt_succ v.1.2))⟩ =
                      Fin.cons (α := fun _ ↦ Fin Δ) j v.2 r) := by
                simp only [decide_eq_decide]
                constructor
                · intro hall r
                  exact Fin.cases hui (fun r' ↦ hall r') r
                · intro hall r
                  exact hall r.succ
              simp only [hdec]
              split_ifs <;> omega
            · simp only [↓reduceIte, hui, List.countP_cons, Bool.false_eq_true]
              split_ifs <;> omega
          · simp only [hij, ↓reduceIte, List.countP_cons]
            split_ifs <;> omega
    cases q with
    | none =>
      unfold rsTopRoute at hsupp
      simp only [hact_ne, ↓reduceDIte, PMF.mem_support_bind_iff, mem_support_uniformOfFinset_iff,
        PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨j, hj, ch, hch, rfl⟩
      exact hstep_check j ch rfl (Finset.mem_filter.1 hj).2 hch
    | some u =>
      unfold rsTopRoute at hsupp
      by_cases hu : 0 < a (u 0)
      · simp only [hu, ↓reduceIte, PMF.mem_support_map_iff] at hsupp
        rcases hsupp with ⟨ch, hch, rfl⟩
        exact hstep_check (u 0) ch rfl hu hch
      · simp only [hu, hact_ne, ↓reduceIte, ↓reduceDIte, PMF.mem_support_bind_iff,
          mem_support_uniformOfFinset_iff, PMF.mem_support_map_iff] at hsupp
        rcases hsupp with ⟨j, hj, ch, hch, rfl⟩
        exact hstep_check j ch rfl (Finset.mem_filter.1 hj).2 hch

end RSAlgorithm

end Papers.arxiv_2510_20288

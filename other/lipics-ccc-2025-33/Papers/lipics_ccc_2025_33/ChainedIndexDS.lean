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

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chained Index Decomposition and Sampling (`lipics-ccc-2025-33`, §4.1, Appendix A)

Formalization of Algorithm 2 (`DS`), the uniform-stage process `Unif_t`, and the accuracy vs.
average fixed size relation for the `k`-party Chained Index problem:
- **Exact `χ_k` counting** (`chiCount_stageRect`, **Claim 30 / Claim 33**): Equation (12) and
  `χ_k(R_{t+1}) / χ_k(R_t) ≤ 2 · U_k(R_{t+1}) / U_k(R_t)`.
- **Algorithm 2 (`DS`) and Lemma 24** (`dsLeaves`, `lemma_24_loop_invariant`): recursive
  one-way protocol decomposition into `γ`-dense rectangles fixed outside `J_i`.
- **Definition 25** (`avgFixedSize`): average fixed size `E_{J_t ~ Unif_t(Π)}[|J_t^c|]`.
- **Remark 27** (`remark_27_gamma_bound`): `γ = 1 - 2ε/k ≥ log₂(1 + ((1-2ε)/(1+2ε))^{1/k})`.
- **Lemma 28** (`lemma_28_good_leaf_acc`): accuracy on any good leaf is at most `1/2 + ε`.
- **Lemma 29** (`lemma_29_bad_prob_le`): `Pr_{DS}[bad = true] ≤ (2 / n) ∑ t, avgFixedSize Π t`.
- **Lemma 26** (`lemma_26_acc_le_avg_fixed`): `Acc_Π(χ_k) ≤ 1/2 + ε + (2 / n) ∑ t, avgFixedSize`.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

/-! ### 1. Density-Restoring Partition on `Fin n → Bool` -/

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i == 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Bijection between boolean vectors `Fin n → Bool` and `Fin n → Fin 2`. -/
def vecBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight (fun _ => boolEquivFin2)

@[simp] lemma vecBoolEquiv_apply {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    vecBoolEquiv n f i = if f i then 1 else 0 := by unfold vecBoolEquiv boolEquivFin2; rfl

@[simp] lemma vecBoolEquiv_symm_apply {n : ℕ} (v : Fin n → Fin 2) (i : Fin n) :
    (vecBoolEquiv n).symm v i = (v i == 1) := by unfold vecBoolEquiv boolEquivFin2; rfl

/-! ### 2. Exact `χ_k` Counting and Claim 30 / Claim 33 -/

/-- Number of inputs in `S ⊆ ChainIndInput k n` satisfying `chainIndPromise`. -/
def chiCount (k n : ℕ) (S : Finset (ChainIndInput k n)) : ℕ :=
  by
    classical
    exact (S.filter chainIndPromise).card

/-- Weight `χ_k(S)` of `S ⊆ ChainIndInput k n` under the hard distribution `χ_k`. -/
noncomputable def chiWeight (k n : ℕ) (S : Finset (ChainIndInput k n)) : ℝ :=
  (chiCount k n S : ℝ) / ((n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1))

lemma chiWeight_nonneg {k n : ℕ} (S : Finset (ChainIndInput k n)) :
    0 ≤ chiWeight k n S := by
  unfold chiWeight; positivity

lemma chiCount_def (k n : ℕ) (S : Finset (ChainIndInput k n)) :
    chiCount k n S = by classical exact (S.filter chainIndPromise).card := by
  classical unfold chiCount; rfl

lemma chiWeight_def (k n : ℕ) (S : Finset (ChainIndInput k n)) :
    chiWeight k n S =
      (chiCount k n S : ℝ) / ((n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)) := by
  unfold chiWeight; rfl

lemma card_vec_fix_bit {n : ℕ} [NeZero n] (idx : Fin n) (b : Bool) :
    (Finset.univ.filter fun f : Fin n → Bool => f idx = b).card = 2 ^ (n - 1) := by
  classical
  set A := Finset.univ.filter fun f : Fin n → Bool => f idx = b
  set B := Finset.univ.filter fun f : Fin n → Bool => f idx = !b
  have hbij : A.card = B.card := Finset.card_bij (fun f _ => Function.update f idx (!b))
    (fun _ _ => by simp [B])
    (fun f1 hf1 f2 hf2 h => funext fun i => by
      by_cases hi : i = idx
      · subst hi; exact (Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm
      · simpa [Function.update_of_ne hi] using congrFun h i)
    (fun g hg => ⟨Function.update g idx b, by simp [A], funext fun i => by
      by_cases hi : i = idx
      · subst hi; simp [(Finset.mem_filter.mp hg).2]
      · simp [Function.update_of_ne hi]⟩)
  have hunion : A ∪ B = Finset.univ := by
    ext f; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases hfi : f idx <;> cases b <;> simp [A, B, hfi]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun f hf1 hf2 => by
    have h1 := (Finset.mem_filter.mp hf1).2; have h2 := (Finset.mem_filter.mp hf2).2
    rw [h1] at h2; cases b <;> simp at h2
  have htot : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
  omega

/-- Stage rectangle `R_m` (`0 ≤ m ≤ k + 1`):
fixes `σ_j` for `j < m` and restricts `x_j ∈ X_j` for `j + 1 < m`. -/
def stageRect (k n m : ℕ) (σ : Fin k → Fin n)
    (X : ∀ _ : Fin k, Finset (Fin n → Bool)) : Finset (ChainIndInput k n) :=
  Fintype.piFinset fun j : Fin k =>
    (if j.1 < m then ({σ j} : Finset (Fin n)) else Finset.univ) ×ˢ
    (if j.1 + 1 < m then X j else Finset.univ)

@[simp] lemma mem_stageRect {k n m : ℕ} {σ : Fin k → Fin n}
    {X : ∀ _ : Fin k, Finset (Fin n → Bool)} {z : ChainIndInput k n} :
    z ∈ stageRect k n m σ X ↔
      ∀ j : Fin k, ((z j).1 ∈ if j.1 < m then ({σ j} : Finset (Fin n)) else Finset.univ) ∧
        ((z j).2 ∈ if j.1 + 1 < m then X j else Finset.univ) := by
  simp [stageRect, Fintype.mem_piFinset, Finset.mem_product]

lemma stageRect_zero (k n : ℕ) (σ : Fin k → Fin n) (X : ∀ _ : Fin k, Finset (Fin n → Bool)) :
    stageRect k n 0 σ X = Finset.univ := by
  ext z; simp [stageRect]

/-- Promise-restricted stage rectangle `R_m` with constant bit `b`. -/
def stageRectB (k n m : ℕ) (σ : Fin k → Fin n)
    (X : ∀ _ : Fin k, Finset (Fin n → Bool)) (b : Bool) : Finset (ChainIndInput k n) := by
  classical
  exact (stageRect k n m σ X).filter fun z =>
    ∀ j : Fin (k - 1), (z ⟨j.1, by omega⟩).2 (z ⟨j.1 + 1, by omega⟩).1 = b

@[simp] lemma mem_stageRectB {k n m : ℕ} {σ : Fin k → Fin n}
    {X : ∀ _ : Fin k, Finset (Fin n → Bool)} {b : Bool} {z : ChainIndInput k n} :
    z ∈ stageRectB k n m σ X b ↔
      z ∈ stageRect k n m σ X ∧
        ∀ j : Fin (k - 1), (z ⟨j.1, by omega⟩).2 (z ⟨j.1 + 1, by omega⟩).1 = b := by
  classical simp [stageRectB]

lemma chiCount_eq_add_stageRectB {k n m : ℕ} (hk : 2 ≤ k) (σ : Fin k → Fin n)
    (X : ∀ _ : Fin k, Finset (Fin n → Bool)) :
    chiCount k n (stageRect k n m σ X) =
      (stageRectB k n m σ X false).card + (stageRectB k n m σ X true).card := by
  classical
  have hunion : (stageRect k n m σ X).filter chainIndPromise =
      stageRectB k n m σ X false ∪ stageRectB k n m σ X true := by
    ext z; simp only [Finset.mem_filter, stageRectB, Finset.mem_union, chainIndPromise_iff,
      Bool.exists_bool]; tauto
  have hdisj : Disjoint (stageRectB k n m σ X false) (stageRectB k n m σ X true) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      have hf := (Finset.mem_filter.mp h1).2 ⟨0, by omega⟩
      have ht := (Finset.mem_filter.mp h2).2 ⟨0, by omega⟩
      rw [hf] at ht; exact Bool.noConfusion ht
  rw [chiCount, hunion, Finset.card_union_of_disjoint hdisj]

/-! ### 3. Algorithm 2 (`DS`), Lemma 24, and Definition 25 -/

/-- Exit of a single party `i` after running its `.send` steps in Algorithm 2 (`DS`). -/
structure PartyExit (k n : ℕ) (γ : ℝ) (i : ℕ) where
  /-- Remaining input set `X_i` at this exit. -/
  sets_i : Finset (Fin n → Fin 2)
  sets_i_nonempty : sets_i.Nonempty
  /-- Unfixed coordinates `J_i` at this exit. -/
  unfixed_i : Finset (Fin n)
  /-- Fixed coordinate assignment outside `J_i`. -/
  fixedVal_i : Fin n → Fin 2
  fixed_outside_i : ∀ x ∈ sets_i, ∀ c ∉ unfixed_i, x c = fixedVal_i c
  dense_i : IsBlockwiseDense 2 γ unfixed_i (flatProjPMF sets_i sets_i_nonempty unfixed_i)
  /-- Output function (if final party) or continuation subtree for party `i + 1`. -/
  next : (ChainIndPartyInput n → Bool) ⊕
    (Σ' _ : i + 1 < k, OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1))

private lemma finset_sum_pieces {n : ℕ} (γ : ℝ) (J : Finset (Fin n)) (X : Finset (Fin n → Fin 2))
    (hfix : ∀ x ∈ X, ∀ y ∈ X, ∀ c ∉ J, x c = y c) (f : (Fin n → Fin 2) → ℝ) :
    ∑ x ∈ X, f x =
      ∑ idx : Fin (greedyDensityPartition γ J X).length,
        ∑ x ∈ (greedyDensityPartition γ J X)[idx].part, f x := by
  classical
  have hp := isDensityRestoringPartition_greedyDensityPartition γ J X hfix
  set L := greedyDensityPartition γ J X
  have hbi : (Finset.univ : Finset (Fin L.length)).biUnion (fun idx => (L[idx]).part) = X := by
    ext x; simp [hp.mem_iff]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun idx : Fin L.length => (L[idx]).part) := fun a _ b _ hab => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hp.pairwise_disjoint a.1 b.1 a.2 b.2 hlt
    · exact (List.pairwise_iff_getElem.mp hp.pairwise_disjoint b.1 a.1 b.2 a.2 hgt).symm
  conv_lhs => rw [← hbi]
  rw [Finset.sum_biUnion hdisj]

/-- Branch state produced by filtering and running `greedyDensityPartition`. -/
structure BranchState (n : ℕ) (γ : ℝ) where
  /-- Input subset `X_i` for this density-restoring piece. -/
  part : Finset (Fin n → Fin 2)
  nonempty : part.Nonempty
  /-- Unfixed coordinates `J_i` remaining in this piece. -/
  unfixed : Finset (Fin n)
  /-- Fixed coordinate assignment outside `unfixed`. -/
  fixedVal : Fin n → Fin 2
  fixed_outside : ∀ x ∈ part, ∀ c ∉ unfixed, x c = fixedVal c
  dense : IsBlockwiseDense 2 γ unfixed (flatProjPMF part nonempty unfixed)

/-- Partition of the `b`-filtered branch of `X_i` at party `i`. -/
noncomputable def splitSendBranch {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) (b : Bool) : List (BranchState n γ) :=
  let Xb := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b
  if _ : Xb.Nonempty then
    let pieces := greedyDensityPartition γ J_i Xb
    have hp := isDensityRestoringPartition_greedyDensityPartition γ J_i Xb
      (fun x hx y hy c hc => (hfix_i x (Finset.mem_filter.mp hx).1 c hc).trans
        (hfix_i y (Finset.mem_filter.mp hy).1 c hc).symm)
    (List.finRange pieces.length).map fun idx =>
      let q : DensityPiece (Fin n) (Fin 2) := pieces[idx]
      have hq_fix : ∀ x ∈ q.part, ∀ c ∉ (J_i \ q.coords),
          x c = (if c ∈ q.coords then q.assign c else β_i c) := fun x hx c hc => by
        simp only [Finset.mem_sdiff, not_and, not_not] at hc
        by_cases hcJ : c ∈ J_i
        · have hcc : c ∈ q.coords := hc hcJ
          simp only [hcc, ↓reduceIte]; exact hp.fixed_on_coords idx x hx c hcc
        · have hcc : c ∉ q.coords := fun h => hcJ (hp.coords_subset idx h)
          simp only [hcc, ↓reduceIte]
          exact hfix_i x (Finset.mem_filter.mp (hp.part_subset idx hx)).1 c hcJ
      ⟨q.part, hp.part_nonempty idx, J_i \ q.coords,
        fun c => if c ∈ q.coords then q.assign c else β_i c, hq_fix, hp.dense_sdiff idx⟩
  else []

lemma splitSendBranch_empty {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) (b : Bool)
    (h : ¬ (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b).Nonempty) :
    splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b = [] := by
  unfold splitSendBranch; dsimp only; split_ifs; rfl

lemma splitSendBranch_nonempty_parts {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) (b : Bool)
    (h : (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b).Nonempty) :
    let Xb := X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b
    let pieces := greedyDensityPartition γ J_i Xb
    (splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map (fun q => (q.part, J_i \ q.unfixed)) =
      (List.finRange pieces.length).map fun idx =>
        ((pieces[idx]).part, (pieces[idx]).coords) := by
  unfold splitSendBranch; dsimp only; split_ifs
  rw [List.map_map]; refine List.map_congr_left fun idx _ => ?_
  have hp := isDensityRestoringPartition_greedyDensityPartition γ J_i
    (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b)
    (fun x hx y hy c hc => (hfix_i x (Finset.mem_filter.mp hx).1 c hc).trans
      (hfix_i y (Finset.mem_filter.mp hy).1 c hc).symm)
  exact Prod.ext rfl (Finset.sdiff_sdiff_eq_self (hp.coords_subset idx))

lemma splitSendBranch_sum {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) (b : Bool) (f : (Fin n → Fin 2) → ℝ) :
    ∑ x ∈ X_i.filter (fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b), f x =
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).map fun q => ∑ x ∈ q.part, f x).sum := by
  unfold splitSendBranch; dsimp only; split_ifs with hXb
  · rw [finset_sum_pieces γ J_i _ (fun x hx y hy c hc =>
      (hfix_i x (Finset.mem_filter.mp hx).1 c hc).trans
        (hfix_i y (Finset.mem_filter.mp hy).1 c hc).symm) f]
    rw [Fin.sum_univ_def, List.map_map]; rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp hXb]

lemma splitSendBranch_spec {n : ℕ} (γ : ℝ) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (bit : ChainIndPartyInput n → Bool) (b : Bool) :
    ∀ q ∈ splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b,
      q.part ⊆ X_i ∧ q.unfixed ⊆ J_i ∧
      ∀ x ∈ q.part, bit (σ_i, (vecBoolEquiv n).symm x) = b := by
  intro q hq; unfold splitSendBranch at hq; dsimp only at hq; split_ifs at hq with hXb
  · simp only [List.mem_map] at hq; obtain ⟨idx, _, rfl⟩ := hq
    have hp := isDensityRestoringPartition_greedyDensityPartition γ J_i
      (X_i.filter fun x => bit (σ_i, (vecBoolEquiv n).symm x) = b)
      (fun x hx y hy c hc => (hfix_i x (Finset.mem_filter.mp hx).1 c hc).trans
        (hfix_i y (Finset.mem_filter.mp hy).1 c hc).symm)
    refine ⟨(hp.part_subset idx).trans (Finset.filter_subset _ _), Finset.sdiff_subset,
      fun x hx => (Finset.mem_filter.mp (hp.part_subset idx hx)).2⟩
  · simp at hq

/-- Recursive partition of party `i`'s `.send` subtree in Algorithm 2 (`DS`). -/
noncomputable def partyRoundAux {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    List (PartyExit k n γ i) :=
  match P with
  | .output _ out => [⟨X_i, hX_i, J_i, β_i, hfix_i, hdense_i, Sum.inl out⟩]
  | .nextParty hnext cont => [⟨X_i, hX_i, J_i, β_i, hfix_i, hdense_i, Sum.inr ⟨hnext, cont⟩⟩]
  | .send _ bit b0 b1 =>
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit false).flatMap fun q =>
        partyRoundAux γ hi b0 σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense) ++
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit true).flatMap fun q =>
        partyRoundAux γ hi b1 σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense)
termination_by sizeOf P

lemma partyRoundAux_output {k n : ℕ} (γ : ℝ) (hk : 0 < k) (hi : k - 1 < k)
    (out : ChainIndPartyInput n → Bool) (σ_i : Fin n) (X_i : Finset (Fin n → Fin 2))
    (hX_i : X_i.Nonempty) (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    partyRoundAux γ hi (.output hk out) σ_i X_i hX_i J_i β_i hfix_i hdense_i =
      [⟨X_i, hX_i, J_i, β_i, hfix_i, hdense_i, Sum.inl out⟩] := by rw [partyRoundAux]

lemma partyRoundAux_nextParty {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k) (hnext : i + 1 < k)
    (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1)) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty) (J_i : Finset (Fin n)) (β_i : Fin n →
      Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    partyRoundAux γ hi (.nextParty hnext cont) σ_i X_i hX_i J_i β_i hfix_i hdense_i =
      [⟨X_i, hX_i, J_i, β_i, hfix_i, hdense_i, Sum.inr ⟨hnext, cont⟩⟩] := by
  rw [partyRoundAux]

lemma partyRoundAux_send {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k) (hi' : i < k)
    (bit : ChainIndPartyInput n → Bool)
    (b0 b1 : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty) (J_i : Finset (Fin n)) (β_i : Fin n →
      Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    partyRoundAux γ hi (.send hi' bit b0 b1) σ_i X_i hX_i J_i β_i hfix_i hdense_i =
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit false).flatMap fun q =>
        partyRoundAux γ hi b0 σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense) ++
      ((splitSendBranch γ σ_i X_i J_i β_i hfix_i bit true).flatMap fun q =>
        partyRoundAux γ hi b1 σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense)
          := by
  rw [partyRoundAux]

lemma partyRoundAux_partyDepth {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty) (J_i : Finset (Fin n)) (β_i : Fin n →
      Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    ∀ e ∈ partyRoundAux γ hi T σ_i X_i hX_i J_i β_i hfix_i hdense_i,
      (T.partyDepth i = 0 → e.sets_i = X_i ∧ e.unfixed_i = J_i) ∧
      (∀ (hnext : i + 1 < k) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1)),
        e.next = Sum.inr ⟨hnext, cont⟩ → ∀ t : ℕ, cont.partyDepth t ≤ T.partyDepth t) ∧
      (∀ out, e.next = Sum.inl out → i = k - 1) := by
  induction T generalizing X_i J_i β_i with
  | output _ _ =>
      intro e he; simp only [partyRoundAux, List.mem_singleton] at he; subst he
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ h => ?_, fun _ _ => rfl⟩; simp at h
  | nextParty _ cont =>
      intro e he; simp only [partyRoundAux, List.mem_singleton] at he; subst he
      refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ cont' h t => ?_, fun _ h => ?_⟩
      · cases h; exact le_rfl
      · simp at h
  | send hi' bit b0 b1 ih0 ih1 =>
      intro e he; unfold partyRoundAux at he; rw [List.mem_append] at he
      rcases he with h0 | h1
      · rw [List.mem_flatMap] at h0; obtain ⟨q, _, heq⟩ := h0
        have hr := ih0 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
        refine ⟨fun h => absurd h (by simp [OneWayTree.partyDepth_send]),
          fun hnext cont h t => ?_, hr.2.2⟩
        simp only [OneWayTree.partyDepth_send]
        exact (hr.2.1 hnext cont h t).trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      · rw [List.mem_flatMap] at h1; obtain ⟨q, _, heq⟩ := h1
        have hr := ih1 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
        refine ⟨fun h => absurd h (by simp [OneWayTree.partyDepth_send]), fun hnext cont h t => ?_,
          hr.2.2⟩
        simp only [OneWayTree.partyDepth_send]
        exact (hr.2.1 hnext cont h t).trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _))

lemma partyRoundAux_sum {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i))
    (f : (Fin n → Fin 2) → ℝ) :
    ∑ x ∈ X_i, f x =
      ((partyRoundAux γ hi P σ_i X_i hX_i J_i β_i hfix_i hdense_i).map fun e =>
        ∑ x ∈ e.sets_i, f x).sum := by
  induction P generalizing X_i J_i β_i with
  | output _ _ => simp [partyRoundAux]
  | nextParty _ _ => simp [partyRoundAux]
  | send _ bit b0 b1 ih0 ih1 =>
      unfold partyRoundAux
      rw [List.map_append, List.sum_append]
      have hflat : ∀ (l : List (BranchState n γ))
          (subP : OneWayTree k (fun _ => ChainIndPartyInput n) Bool _),
          (∀ q ∈ l, ∑ x ∈ q.part, f x =
            ((partyRoundAux γ hi subP σ_i q.part q.nonempty q.unfixed q.fixedVal
              q.fixed_outside q.dense).map fun e => ∑ x ∈ e.sets_i, f x).sum) →
          ((l.flatMap fun q => partyRoundAux γ hi subP σ_i q.part q.nonempty q.unfixed
              q.fixedVal q.fixed_outside q.dense).map fun e => ∑ x ∈ e.sets_i, f x).sum =
            (l.map fun q => ∑ x ∈ q.part, f x).sum := by
        intro l subP hl; induction l with
        | nil => simp
        | cons a l ihl =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons]
            rw [← hl a (by simp), ihl fun q hq => hl q (by simp [hq])]
      have h0 := hflat (splitSendBranch γ σ_i X_i J_i β_i hfix_i bit false) b0
        fun q _ => ih0 hi _ _ _ _ _ _
      have h1 := hflat (splitSendBranch γ σ_i X_i J_i β_i hfix_i bit true) b1
        fun q _ => ih1 hi _ _ _ _ _ _
      rw [h0, h1, ← splitSendBranch_sum, ← splitSendBranch_sum]
      have h := Finset.sum_filter_add_sum_filter_not X_i
        (fun x => bit (σ_i, (vecBoolEquiv n).symm x) = false) f
      have heq : X_i.filter (fun x => ¬ bit (σ_i, (vecBoolEquiv n).symm x) = false) =
          X_i.filter (fun x => bit (σ_i, (vecBoolEquiv n).symm x) = true) := by ext x; simp
      rw [← h, heq]

/-- Evaluation of a `PartyExit.next` continuation on input `z`. -/
def PartyExit.evalNext {k n : ℕ} {i : ℕ} (hk : 0 < k)
    (next : (ChainIndPartyInput n → Bool) ⊕
      (Σ' _ : i + 1 < k, OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1)))
    (z : ChainIndInput k n) : Bool :=
  match next with
  | Sum.inl out => out (z ⟨k - 1, Nat.sub_lt hk one_pos⟩)
  | Sum.inr ⟨_, cont⟩ => cont.run z

lemma partyRoundAux_spec {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    ∀ e ∈ partyRoundAux γ hi P σ_i X_i hX_i J_i β_i hfix_i hdense_i,
      e.sets_i ⊆ X_i ∧ e.unfixed_i ⊆ J_i ∧
      (∀ z : ChainIndInput k n, (z ⟨i, hi⟩).1 = σ_i →
        vecBoolEquiv n (z ⟨i, hi⟩).2 ∈ e.sets_i →
        P.run z = PartyExit.evalNext (Nat.zero_lt_of_lt hi) e.next z) := by
  induction P generalizing X_i J_i β_i with
  | output hk out =>
      intro e he; simp only [partyRoundAux, List.mem_singleton] at he; subst he
      exact ⟨Subset.rfl, Subset.rfl, fun _ _ _ => rfl⟩
  | nextParty hnext cont =>
      intro e he; simp only [partyRoundAux, List.mem_singleton] at he; subst he
      exact ⟨Subset.rfl, Subset.rfl, fun _ _ _ => rfl⟩
  | send hi' bit b0 b1 ih0 ih1 =>
      intro e he; unfold partyRoundAux at he; rw [List.mem_append] at he
      have hbr : ∀ (b : Bool) (subP : OneWayTree k (fun _ => ChainIndPartyInput n) Bool _),
          (∀ X' hX' J' β' hfix' hdense', ∀ e ∈ partyRoundAux γ hi subP σ_i X' hX' J' β' hfix'
            hdense', e.sets_i ⊆ X' ∧ e.unfixed_i ⊆ J' ∧
            ∀ z, (z ⟨_, hi⟩).1 = σ_i → vecBoolEquiv n (z ⟨_, hi⟩).2 ∈ e.sets_i →
              subP.run z = PartyExit.evalNext (Nat.zero_lt_of_lt hi) e.next z) →
          e ∈ (splitSendBranch γ σ_i X_i J_i β_i hfix_i bit b).flatMap (fun q =>
            partyRoundAux γ hi subP σ_i q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside
              q.dense) →
          e.sets_i ⊆ X_i ∧ e.unfixed_i ⊆ J_i ∧ ∀ z, (z ⟨_, hi⟩).1 = σ_i →
            vecBoolEquiv n (z ⟨_, hi⟩).2 ∈ e.sets_i →
            subP.run z = PartyExit.evalNext (Nat.zero_lt_of_lt hi) e.next z ∧
            bit (z ⟨_, hi'⟩) = b := by
        intro b subP ih hm; rw [List.mem_flatMap] at hm; obtain ⟨q, hq, heq⟩ := hm
        have hqs := splitSendBranch_spec γ σ_i X_i J_i β_i hfix_i bit b q hq
        obtain ⟨hs, hu, hr⟩ := ih _ _ _ _ _ _ e heq
        refine ⟨hs.trans hqs.1, hu.trans hqs.2.1, fun z hz1 hz2 => ⟨hr z hz1 hz2, ?_⟩⟩
        simpa [(rfl : (⟨_, hi'⟩ : Fin k) = ⟨_, hi⟩), ← hz1, Prod.mk.eta] using hqs.2.2 _ (hs hz2)
      rcases he with h0 | h1
      · obtain ⟨hs, hu, hr⟩ := hbr false b0 (ih0 hi) h0
        refine ⟨hs, hu, fun z hz1 hz2 => ?_⟩
        change (if bit (z ⟨_, hi'⟩) then b1.run z else b0.run z) = _
        rw [(hr z hz1 hz2).2]; simpa using (hr z hz1 hz2).1
      · obtain ⟨hs, hu, hr⟩ := hbr true b1 (ih1 hi) h1
        refine ⟨hs, hu, fun z hz1 hz2 => ?_⟩
        change (if bit (z ⟨_, hi'⟩) then b1.run z else b0.run z) = _
        rw [(hr z hz1 hz2).2]; simpa using (hr z hz1 hz2).1

/-- State of Algorithm 2 (`DS`) at the start of party `i`. -/
structure DSState (k n : ℕ) (γ : ℝ) (i : ℕ) where
  /-- Current protocol subtree starting at party `i`. -/
  tree : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i
  /-- Selected index coordinates `σ_j` for parties `j < i` (and `ρ₀` at `0`). -/
  σ : Fin k → Fin n
  /-- Remaining input subsets `X_j ⊆ Fin n → Fin 2` for each party `j`. -/
  sets : ∀ _ : Fin k, Finset (Fin n → Fin 2)
  sets_nonempty : ∀ j, (sets j).Nonempty
  /-- Remaining unfixed coordinates `J_j ⊆ Fin n` for each party `j`. -/
  unfixed : ∀ _ : Fin k, Finset (Fin n)
  /-- Fixed coordinate assignments outside `unfixed j` for each party `j`. -/
  fixedVal : ∀ _ : Fin k, Fin n → Fin 2
  fixed_outside : ∀ j, ∀ x ∈ sets j, ∀ c ∉ unfixed j, x c = fixedVal j c
  dense : ∀ j, IsBlockwiseDense 2 γ (unfixed j)
    (flatProjPMF (sets j) (sets_nonempty j) (unfixed j))
  /-- Whether a bad event `σ_{j+1} ∉ unfixed j` has occurred at some earlier party `j < i`. -/
  bad : Bool
  future_univ : ∀ j : Fin k, i ≤ j.1 → sets j = Finset.univ ∧ unfixed j = Finset.univ
  bad_false_mem : bad = false →
    ∀ j : Fin k, j.1 < i → ∃ hj : j.1 + 1 < k, σ ⟨j.1 + 1, hj⟩ ∈ unfixed j

/-- Leaf rectangle produced by Algorithm 2 (`DS`). -/
structure DSLeaf (k n : ℕ) (γ : ℝ) where
  /-- Selected index coordinates `σ_j` across all `k` parties. -/
  σ : Fin k → Fin n
  /-- Remaining input subsets `X_j ⊆ Fin n → Fin 2` at the leaf. -/
  sets : ∀ _ : Fin k, Finset (Fin n → Fin 2)
  sets_nonempty : ∀ j, (sets j).Nonempty
  /-- Remaining unfixed coordinates `J_j ⊆ Fin n` at the leaf. -/
  unfixed : ∀ _ : Fin k, Finset (Fin n)
  /-- Fixed coordinate assignments outside `unfixed j` at the leaf. -/
  fixedVal : ∀ _ : Fin k, Fin n → Fin 2
  fixed_outside : ∀ j, ∀ x ∈ sets j, ∀ c ∉ unfixed j, x c = fixedVal j c
  dense : ∀ j, IsBlockwiseDense 2 γ (unfixed j)
    (flatProjPMF (sets j) (sets_nonempty j) (unfixed j))
  /-- Whether the bad event occurred along this root-to-leaf path. -/
  bad : Bool
  bad_false_mem : bad = false →
    ∀ j : Fin (k - 1), σ ⟨j.1 + 1, by omega⟩ ∈ unfixed ⟨j.1, by omega⟩
  /-- Output function of the last party `k - 1` at this leaf. -/
  outFn : ChainIndPartyInput n → Bool

/-- Boolean input sets `X_j ⊆ (Fin n → Bool)` of a `DSState`. -/
@[expose] def DSState.boolSets {k n i : ℕ} {γ : ℝ} (s : DSState k n γ i) :
    Fin k → Finset (Fin n → Bool) :=
  fun j => (s.sets j).map (vecBoolEquiv n).symm.toEmbedding

/-- Full input rectangle `∏ i, ({σ_i} × X_i)` associated with a `DSLeaf`. -/
@[expose] def DSLeaf.rectFinset {k n : ℕ} {γ : ℝ} (ℓ : DSLeaf k n γ) :
    Finset (ChainIndInput k n) :=
  stageRect k n (k + 1) ℓ.σ (fun j => (ℓ.sets j).map (vecBoolEquiv n).symm.toEmbedding)

/-- Initial state of Algorithm 2 (`DS`) at party `0` for a given `σ₀ = ρ₀`. -/
@[expose] noncomputable def dsInitState {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (ρ₀ : Fin n) : DSState k n γ 0 where
  tree := P; σ := fun _ => ρ₀; sets := fun _ => Finset.univ
  sets_nonempty := fun _ => Finset.univ_nonempty; unfixed := fun _ => Finset.univ
  fixedVal := fun _ _ => 0; fixed_outside := fun _ _ _ _ h => absurd (Finset.mem_univ _) h
  dense := fun _ => isGammaDense_flatProjPMF_univ hγ Finset.univ; bad := false
  future_univ := fun _ _ => ⟨rfl, rfl⟩; bad_false_mem := fun _ _ hj => by omega

lemma update_sets_ne {k n : ℕ} (sets : Fin k → Finset (Fin n → Fin 2))
    (hs : ∀ j, (sets j).Nonempty) (i : Fin k) (X' : Finset (Fin n → Fin 2)) (hX' : X'.Nonempty) :
    ∀ j, (Function.update sets i X' j).Nonempty := fun j => by
  by_cases hj : j = i
  · subst hj; simpa using hX'
  · simpa [hj] using hs j

lemma update_fixed_out {k n : ℕ} (sets : Fin k → Finset (Fin n → Fin 2))
    (unf : Fin k → Finset (Fin n)) (fv : Fin k → Fin n → Fin 2)
    (h : ∀ j, ∀ x ∈ sets j, ∀ c ∉ unf j, x c = fv j c) (i : Fin k)
    (X' : Finset (Fin n → Fin 2)) (J' : Finset (Fin n)) (β' : Fin n → Fin 2)
    (h' : ∀ x ∈ X', ∀ c ∉ J', x c = β' c) :
    ∀ j, ∀ x ∈ Function.update sets i X' j, ∀ c ∉ Function.update unf i J' j,
      x c = Function.update fv i β' j c := fun j x hx c hc => by
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self] at hx hc ⊢; exact h' x hx c hc
  · simp only [Function.update_of_ne hj] at hx hc ⊢; exact h j x hx c hc

lemma update_dense {k n : ℕ} {γ : ℝ} (sets : Fin k → Finset (Fin n → Fin 2))
    (hs : ∀ j, (sets j).Nonempty) (unf : Fin k → Finset (Fin n))
    (hd : ∀ j, IsBlockwiseDense 2 γ (unf j) (flatProjPMF (sets j) (hs j) (unf j)))
    (i : Fin k) (X' : Finset (Fin n → Fin 2)) (hX' : X'.Nonempty) (J' : Finset (Fin n))
    (hd' : IsBlockwiseDense 2 γ J' (flatProjPMF X' hX' J')) :
    ∀ j, IsBlockwiseDense 2 γ (Function.update unf i J' j)
      (flatProjPMF (Function.update sets i X' j) (update_sets_ne sets hs i X' hX' j)
        (Function.update unf i J' j)) := fun j => by
  by_cases hj : j = i
  · subst hj; convert hd' <;> simp
  · convert hd j <;> simp [Function.update_of_ne hj]

/-- Transition of Algorithm 2 (`DS`) from party `m` to `m + 1` given `e` and `ρ`. -/
@[expose] noncomputable def dsStepState {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) : DSState k n γ (m + 1) :=
  let mFin : Fin k := ⟨m, by omega⟩; let m1Fin : Fin k := ⟨m + 1, hm⟩
  { tree := cont, σ := Function.update s.σ m1Fin ρ, sets := Function.update s.sets mFin e.sets_i
    sets_nonempty := update_sets_ne s.sets s.sets_nonempty mFin e.sets_i e.sets_i_nonempty
    unfixed := Function.update s.unfixed mFin e.unfixed_i
    fixedVal := Function.update s.fixedVal mFin e.fixedVal_i
    fixed_outside := update_fixed_out s.sets s.unfixed s.fixedVal s.fixed_outside mFin
      e.sets_i e.unfixed_i e.fixedVal_i e.fixed_outside_i
    dense := update_dense s.sets s.sets_nonempty s.unfixed s.dense mFin
      e.sets_i e.sets_i_nonempty e.unfixed_i e.dense_i
    bad := s.bad || decide (ρ ∉ e.unfixed_i)
    future_univ := fun j hj => by
      have hne : j ≠ mFin := Fin.ne_of_gt (by simp [Fin.lt_def, mFin]; omega)
      simpa [Function.update_of_ne hne] using s.future_univ j (by omega)
    bad_false_mem := fun hbad j hj => by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hbad
      by_cases hjm : j.1 = m
      · have hjm' : j = mFin := Fin.ext hjm; subst hjm'; refine ⟨hm, ?_⟩
        simp only [Function.update_self]
        rw [(rfl : (⟨mFin.1 + 1, hm⟩ : Fin k) = m1Fin), Function.update_self]; exact hbad.2
      · obtain ⟨hj1, hmem⟩ := s.bad_false_mem hbad.1 j (by omega)
        have hne1 : (⟨j.1 + 1, hj1⟩ : Fin k) ≠ m1Fin := by
          intro h; have := congrArg Fin.val h; simp [m1Fin] at this; omega
        have hne2 : j ≠ mFin := fun h => hjm (congrArg Fin.val h)
        exact ⟨hj1, by simpa [Function.update_of_ne hne1, Function.update_of_ne hne2] using hmem⟩ }

/-- Final leaf produced by Algorithm 2 (`DS`) from state `s` at party `k - 1`. -/
@[expose] noncomputable def dsMakeLeaf {k n : ℕ} {γ : ℝ} (hk : 0 < k) (s : DSState k n γ (k - 1))
    (e : PartyExit k n γ (k - 1)) (out : ChainIndPartyInput n → Bool) : DSLeaf k n γ :=
  let lastFin : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  { σ := s.σ, sets := Function.update s.sets lastFin e.sets_i
    sets_nonempty := update_sets_ne s.sets s.sets_nonempty lastFin e.sets_i e.sets_i_nonempty
    unfixed := Function.update s.unfixed lastFin e.unfixed_i
    fixedVal := Function.update s.fixedVal lastFin e.fixedVal_i
    fixed_outside := update_fixed_out s.sets s.unfixed s.fixedVal s.fixed_outside lastFin
      e.sets_i e.unfixed_i e.fixedVal_i e.fixed_outside_i
    dense := update_dense s.sets s.sets_nonempty s.unfixed s.dense lastFin
      e.sets_i e.sets_i_nonempty e.unfixed_i e.dense_i
    bad := s.bad
    bad_false_mem := fun hbad j => by
      have hj_lt : j.1 < k - 1 := j.isLt
      obtain ⟨hj1, hmem⟩ := s.bad_false_mem hbad ⟨j.1, by omega⟩ (by simp)
      have hne : (⟨j.1, by omega⟩ : Fin k) ≠ lastFin := by
        intro h; have := congrArg Fin.val h; simp only [lastFin] at this; exact absurd this hj_lt.ne
      simpa [Function.update_of_ne hne] using hmem
    outFn := out }

/-- Party exits obtained by running `partyRoundAux` on state `s` at party `m`. -/
@[expose] noncomputable def DSState.exits {k n m : ℕ} {γ : ℝ} (hm : m < k)
    (s : DSState k n γ m) : List (PartyExit k n γ m) :=
  partyRoundAux γ hm s.tree (s.σ ⟨m, hm⟩) (s.sets ⟨m, hm⟩) (s.sets_nonempty ⟨m, hm⟩)
    (s.unfixed ⟨m, hm⟩) (s.fixedVal ⟨m, hm⟩) (s.fixed_outside ⟨m, hm⟩) (s.dense ⟨m, hm⟩)

@[simp] lemma DSState.boolSets_apply {k n i : ℕ} {γ : ℝ} (s : DSState k n γ i) (j : Fin k) :
    s.boolSets j = (s.sets j).map (vecBoolEquiv n).symm.toEmbedding :=
  rfl

lemma DSLeaf.rectFinset_eq {k n : ℕ} {γ : ℝ} (ℓ : DSLeaf k n γ) :
    ℓ.rectFinset =
      stageRect k n (k + 1) ℓ.σ (fun j => (ℓ.sets j).map (vecBoolEquiv n).symm.toEmbedding) :=
  rfl

lemma DSState.exits_eq {k n m : ℕ} {γ : ℝ} (hm : m < k) (s : DSState k n γ m) :
    s.exits hm = partyRoundAux γ hm s.tree (s.σ ⟨m, hm⟩) (s.sets ⟨m, hm⟩)
      (s.sets_nonempty ⟨m, hm⟩) (s.unfixed ⟨m, hm⟩) (s.fixedVal ⟨m, hm⟩)
      (s.fixed_outside ⟨m, hm⟩) (s.dense ⟨m, hm⟩) :=
  rfl

@[simp] lemma dsInitState_tree {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (ρ₀ : Fin n) :
    (dsInitState γ hγ P ρ₀).tree = P :=
  rfl

@[simp] lemma dsInitState_σ {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (ρ₀ : Fin n) :
    (dsInitState γ hγ P ρ₀).σ = fun _ => ρ₀ :=
  rfl

@[simp] lemma dsInitState_sets {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (ρ₀ : Fin n) :
    (dsInitState γ hγ P ρ₀).sets = fun _ => Finset.univ :=
  rfl

@[simp] lemma dsInitState_bad {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (ρ₀ : Fin n) :
    (dsInitState γ hγ P ρ₀).bad = false :=
  rfl

@[simp] lemma dsStepState_tree {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) :
    (dsStepState hm s e cont ρ).tree = cont :=
  rfl

@[simp] lemma dsStepState_σ {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) :
    (dsStepState hm s e cont ρ).σ = Function.update s.σ ⟨m + 1, hm⟩ ρ :=
  rfl

@[simp] lemma dsStepState_sets {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) :
    (dsStepState hm s e cont ρ).sets = Function.update s.sets ⟨m, by omega⟩ e.sets_i :=
  rfl

@[simp] lemma dsStepState_bad {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) :
    (dsStepState hm s e cont ρ).bad = (s.bad || decide (ρ ∉ e.unfixed_i)) :=
  rfl

@[simp] lemma dsMakeLeaf_σ {k n : ℕ} {γ : ℝ} (hk : 0 < k) (s : DSState k n γ (k - 1))
    (e : PartyExit k n γ (k - 1)) (out : ChainIndPartyInput n → Bool) :
    (dsMakeLeaf hk s e out).σ = s.σ :=
  rfl

@[simp] lemma dsMakeLeaf_sets {k n : ℕ} {γ : ℝ} (hk : 0 < k) (s : DSState k n γ (k - 1))
    (e : PartyExit k n γ (k - 1)) (out : ChainIndPartyInput n → Bool) :
    (dsMakeLeaf hk s e out).sets =
      Function.update s.sets ⟨k - 1, Nat.sub_lt hk one_pos⟩ e.sets_i :=
  rfl

@[simp] lemma dsMakeLeaf_bad {k n : ℕ} {γ : ℝ} (hk : 0 < k) (s : DSState k n γ (k - 1))
    (e : PartyExit k n γ (k - 1)) (out : ChainIndPartyInput n → Bool) :
    (dsMakeLeaf hk s e out).bad = s.bad :=
  rfl

/-- Stage-by-stage start states of **Algorithm 2 (`DS`)** at party `m` (`m < k`). -/
noncomputable def dsStartStates {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    (m : ℕ) → m < k → List (DSState k n γ m)
  | 0, _ => (List.finRange n).map (dsInitState γ hγ P)
  | m + 1, hm =>
      (dsStartStates γ hγ hk P m (by omega)).flatMap fun s =>
        (s.exits (by omega : m < k)).flatMap fun e =>
          match e.next with
          | Sum.inl _ => []
          | Sum.inr ⟨_, cont⟩ => (List.finRange n).map (dsStepState hm s e cont)

/-- All leaves produced by **Algorithm 2 (`DS`)** (`paper.md`, lines 643–671). -/
noncomputable def dsLeaves {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) : List (DSLeaf k n γ) :=
  (dsStartStates γ hγ hk P (k - 1) (Nat.sub_lt hk one_pos)).flatMap fun s =>
    (s.exits (Nat.sub_lt hk one_pos)).filterMap fun e =>
      match e.next with
      | Sum.inl out => some (dsMakeLeaf hk s e out)
      | Sum.inr ⟨hnext, _⟩ => absurd hnext (by omega)

/-- **Definition 25** (`paper.md`, line 686): average fixed size `E_{J_t ~ Unif_t(Π)}[|J_t^c|]`
of party `t` in Algorithm 2 (`DS`). -/
noncomputable def avgFixedSize {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k) : ℝ :=
  ((dsStartStates γ hγ hk P t.1 t.2).map fun s =>
    chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
      ((s.exits t.2).map fun e =>
        ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) * ((Finset.univ \ e.unfixed_i).card : ℝ)).sum).sum

lemma dsStartStates_zero {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    dsStartStates γ hγ hk P 0 hk = (List.finRange n).map (dsInitState γ hγ P) := by
      rw [dsStartStates]

lemma dsStartStates_succ {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (m : ℕ) (hm : m + 1 < k) :
    dsStartStates γ hγ hk P (m + 1) hm =
      (dsStartStates γ hγ hk P m (by omega)).flatMap fun s =>
        (s.exits (by omega : m < k)).flatMap fun e =>
          match e.next with
          | Sum.inl _ => []
          | Sum.inr ⟨_, cont⟩ => (List.finRange n).map (dsStepState hm s e cont) := by
  rw [dsStartStates]; rfl

lemma dsLeaves_def {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    dsLeaves γ hγ hk P =
      (dsStartStates γ hγ hk P (k - 1) (Nat.sub_lt hk one_pos)).flatMap fun s =>
        (s.exits (Nat.sub_lt hk one_pos)).filterMap fun e =>
          match e.next with
          | Sum.inl out => some (dsMakeLeaf hk s e out)
          | Sum.inr ⟨hnext, _⟩ => absurd hnext (by omega) := by unfold dsLeaves; rfl

lemma avgFixedSize_def {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) (t : Fin k) :
    avgFixedSize γ hγ hk P t =
      ((dsStartStates γ hγ hk P t.1 t.2).map fun s =>
        chiWeight k n (stageRect k n (t.1 + 1) s.σ s.boolSets) *
          ((s.exits t.2).map fun e =>
            ((e.sets_i.card : ℝ) / (2 : ℝ) ^ n) *
              ((Finset.univ \ e.unfixed_i).card : ℝ)).sum).sum := by unfold avgFixedSize; rfl

/-- **Lemma 24** (`paper.md`, line 675): every leaf `ℓ` produced by Algorithm 2 (`DS`) has
nonempty `γ`-dense projection sets fixed outside `unfixed`, agrees with `ℓ.outFn` on `ℓ.rectFinset`,
and satisfies `σ_{i+1} ∈ unfixed_i` when `bad = false`. -/
theorem lemma_24_loop_invariant {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    (∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm,
      ∀ z ∈ stageRect k n (m + 1) s.σ s.boolSets, P.run z = s.tree.run z) ∧
    (∀ ℓ ∈ dsLeaves γ hγ hk P,
      (∀ j, (ℓ.sets j).Nonempty) ∧
      (∀ j, IsBlockwiseDense 2 γ (ℓ.unfixed j)
        (flatProjPMF (ℓ.sets j) (ℓ.sets_nonempty j) (ℓ.unfixed j))) ∧
      (∀ j, ∀ x ∈ ℓ.sets j, ∀ c ∉ ℓ.unfixed j, x c = ℓ.fixedVal j c) ∧
      (ℓ.bad = false → ∀ j : Fin (k - 1), ℓ.σ ⟨j.1 + 1, by omega⟩ ∈ ℓ.unfixed ⟨j.1, by omega⟩) ∧
      (∀ z ∈ ℓ.rectFinset, P.run z = ℓ.outFn (z ⟨k - 1, Nat.sub_lt hk one_pos⟩))) := by
  have hstart : ∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm,
      ∀ z ∈ stageRect k n (m + 1) s.σ s.boolSets, P.run z = s.tree.run z := by
    intro m hm; induction m with
    | zero =>
        intro s hs z _; simp only [dsStartStates_zero, List.mem_map] at hs
        obtain ⟨_, _, rfl⟩ := hs; rfl
    | succ m ih =>
        intro s' hs' z hz; simp only [dsStartStates_succ, List.mem_flatMap] at hs'
        obtain ⟨s, hs, e, he, hrest⟩ := hs'
        cases hnext : e.next with
        | inl _ => simp [hnext] at hrest
        | inr p =>
            obtain ⟨hnm, cont⟩ := p; simp only [hnext, List.mem_map] at hrest
            obtain ⟨ρ, _, rfl⟩ := hrest
            have hz_prev : z ∈ stageRect k n (m + 1) s.σ s.boolSets := by
              simp only [mem_stageRect] at hz ⊢; intro j; have hzj := hz j; refine ⟨?_, ?_⟩
              · split_ifs with hjm
                · have hne : j ≠ ⟨m + 1, hm⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
                  simpa [dsStepState, (by omega : j.1 < m + 2), Function.update_of_ne hne]
                    using hzj.1
                · exact Finset.mem_univ _
              · split_ifs with hjm1
                · have hne : j ≠ ⟨m, by omega⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
                  simpa [DSState.boolSets, dsStepState, (by omega : j.1 + 1 < m + 2),
                    Function.update_of_ne hne] using hzj.2
                · exact Finset.mem_univ _
            have hspec := partyRoundAux_spec γ (by omega : m < k) s.tree (s.σ ⟨m, by omega⟩)
              (s.sets ⟨m, by omega⟩) (s.sets_nonempty ⟨m, by omega⟩) (s.unfixed ⟨m, by omega⟩)
              (s.fixedVal ⟨m, by omega⟩) (s.fixed_outside ⟨m, by omega⟩)
              (s.dense ⟨m, by omega⟩) e he
            have hz_sig : (z ⟨m, by omega⟩).1 = s.σ ⟨m, by omega⟩ := by
              have hne : (⟨m, by omega⟩ : Fin k) ≠ ⟨m + 1, hm⟩ :=
                Fin.ne_of_lt (by simp [Fin.lt_def])
              simpa [dsStepState, (show m < m + 2 by omega), Function.update_of_ne hne] using
                (mem_stageRect.mp hz ⟨m, by omega⟩).1
            have hz_set : vecBoolEquiv n (z ⟨m, by omega⟩).2 ∈ e.sets_i := by
              have hzj := (mem_stageRect.mp hz ⟨m, by omega⟩).2
              simp only [DSState.boolSets, dsStepState, (show m + 1 < m + 2 by omega), ↓reduceIte,
                Function.update_self, Finset.mem_map, Equiv.coe_toEmbedding] at hzj
              obtain ⟨x, hx, hxz⟩ := hzj; simpa [← hxz] using hx
            have heval := hspec.2.2 z hz_sig hz_set
            simp only [hnext, PartyExit.evalNext] at heval
            exact (ih (by omega) s hs z hz_prev).trans heval
  refine ⟨hstart, fun ℓ hℓ => ⟨ℓ.sets_nonempty, ℓ.dense, ℓ.fixed_outside, ℓ.bad_false_mem,
    fun z hz => ?_⟩⟩
  simp only [dsLeaves_def, List.mem_flatMap, List.mem_filterMap] at hℓ
  obtain ⟨s, hs, e, he, hsome⟩ := hℓ
  cases hnext : e.next with
  | inr p => obtain ⟨hnm, _⟩ := p; exfalso; omega
  | inl out =>
      simp only [hnext, Option.some.injEq] at hsome; subst hsome
      have hz_prev : z ∈ stageRect k n ((k - 1) + 1) s.σ s.boolSets := by
        simp only [DSLeaf.rectFinset, mem_stageRect] at hz ⊢; intro j; have hzj := hz j
        refine ⟨?_, ?_⟩
        · split_ifs with hj
          · simpa [dsMakeLeaf, (show j.1 < k + 1 by omega)] using hzj.1
          · exact Finset.mem_univ _
        · split_ifs with hj1
          · have hne : j ≠ ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
              Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
            simpa [DSState.boolSets, dsMakeLeaf, (show j.1 + 1 < k + 1 by omega),
              Function.update_of_ne hne] using hzj.2
          · exact Finset.mem_univ _
      have hspec := partyRoundAux_spec γ (Nat.sub_lt hk one_pos) s.tree
        (s.σ ⟨k - 1, Nat.sub_lt hk one_pos⟩) (s.sets ⟨k - 1, Nat.sub_lt hk one_pos⟩)
        (s.sets_nonempty ⟨k - 1, Nat.sub_lt hk one_pos⟩) (s.unfixed ⟨k - 1, Nat.sub_lt hk one_pos⟩)
        (s.fixedVal ⟨k - 1, Nat.sub_lt hk one_pos⟩) (s.fixed_outside ⟨k - 1, Nat.sub_lt hk one_pos⟩)
        (s.dense ⟨k - 1, Nat.sub_lt hk one_pos⟩) e he
      have hz_sig : (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).1 = s.σ ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
        simpa [dsMakeLeaf, (show k - 1 < k + 1 by omega)] using
          (mem_stageRect.mp hz ⟨k - 1, Nat.sub_lt hk one_pos⟩).1
      have hz_set : vecBoolEquiv n (z ⟨k - 1, Nat.sub_lt hk one_pos⟩).2 ∈ e.sets_i := by
        have hzj := (mem_stageRect.mp hz ⟨k - 1, Nat.sub_lt hk one_pos⟩).2
        simp only [dsMakeLeaf, (show k - 1 + 1 < k + 1 by omega), ↓reduceIte,
          Function.update_self, Finset.mem_map, Equiv.coe_toEmbedding] at hzj
        obtain ⟨x, hx, hxz⟩ := hzj; simpa [← hxz] using hx
      have heval := hspec.2.2 z hz_sig hz_set
      simp only [hnext, PartyExit.evalNext] at heval
      exact (hstart (k - 1) (Nat.sub_lt hk one_pos) s hs z hz_prev).trans heval

lemma partyRoundAux_depth_step {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    ∀ e ∈ partyRoundAux γ hi T σ_i X_i hX_i J_i β_i hfix_i hdense_i,
      ∀ (hnext : i + 1 < k)
        (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1)),
        e.next = Sum.inr ⟨hnext, cont⟩ →
        (e.sets_i = X_i ∧ cont.depth ≤ T.depth) ∨ cont.depth + 1 ≤ T.depth := by
  induction T generalizing X_i J_i β_i with
  | output _ _ =>
      intro e he hnext cont h
      simp only [partyRoundAux, List.mem_singleton] at he; subst he; simp at h
  | nextParty _ cont' =>
      intro e he hnext cont h
      simp only [partyRoundAux, List.mem_singleton] at he; subst he; cases h
      left; exact ⟨rfl, le_rfl⟩
  | send hi' bit b0 b1 ih0 ih1 =>
      intro e he hnext cont h; unfold partyRoundAux at he; rw [List.mem_append] at he
      rcases he with h0 | h1
      · rw [List.mem_flatMap] at h0; obtain ⟨q, _, heq⟩ := h0
        have hr := ih0 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
          hnext cont h
        right; change cont.depth + 1 ≤ max b0.depth b1.depth + 1
        rcases hr with ⟨_, hle⟩ | hlt <;> omega
      · rw [List.mem_flatMap] at h1; obtain ⟨q, _, heq⟩ := h1
        have hr := ih1 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
          hnext cont h
        right; change cont.depth + 1 ≤ max b0.depth b1.depth + 1
        rcases hr with ⟨_, hle⟩ | hlt <;> omega

/-- Along every leaf `ℓ` of Algorithm 2 (`DS`), the number of parties `i < k - 1` whose set
`ℓ.sets i` was narrowed away from `Finset.univ` is at most `min k P.depth`. -/
theorem dsLeaves_active_card_le_min_depth {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 2 ≤ k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    ∀ ℓ ∈ dsLeaves γ hγ (by omega) P,
      (Finset.univ.filter fun i : Fin (k - 1) =>
        ℓ.sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ min k P.depth := by
  classical
  let active : ∀ (m : ℕ), DSState k n γ m → ℕ := fun m s =>
    (Finset.univ.filter fun j : Fin k => j.1 < m ∧ s.sets j ≠ Finset.univ).card
  have hinv : ∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ (by omega) P m hm,
      active m s + s.tree.depth ≤ P.depth := by
    intro m; induction m with
    | zero =>
        intro hm s hs
        simp only [dsStartStates_zero, List.mem_map] at hs
        obtain ⟨ρ, _, rfl⟩ := hs
        have h0 : active 0 (dsInitState γ hγ P ρ) = 0 := by
          simp [active]
        rw [h0, zero_add]; exact le_rfl
    | succ m ih =>
        intro hm s' hs'
        simp only [dsStartStates_succ, List.mem_flatMap] at hs'
        obtain ⟨s, hs, e, he, hrest⟩ := hs'
        cases hnext : e.next with
        | inl _ => simp [hnext] at hrest
        | inr p =>
            obtain ⟨hnm, cont⟩ := p
            simp only [hnext, List.mem_map] at hrest
            obtain ⟨ρ, _, rfl⟩ := hrest
            have hih := ih (by omega) s hs
            have hds := partyRoundAux_depth_step γ (by omega : m < k) s.tree _ _ _ _ _ _ _ e he
              hnm cont hnext
            have hself : s.sets ⟨m, by omega⟩ = Finset.univ :=
              (s.future_univ ⟨m, by omega⟩ le_rfl).1
            rcases hds with ⟨heq, hle⟩ | hlt
            · have hact_eq : active (m + 1) (dsStepState hm s e cont ρ) = active m s := by
                dsimp only [active]; congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [dsStepState_sets]
                by_cases hjm : j.1 = m
                · have hje : j = ⟨m, by omega⟩ := Fin.ext hjm
                  rw [hje, Function.update_self, heq, hself]
                  simp
                · have hne : j ≠ ⟨m, by omega⟩ := fun h => hjm (congrArg Fin.val h)
                  rw [Function.update_of_ne hne]
                  constructor <;> rintro ⟨hlt', hne'⟩ <;> exact ⟨by omega, hne'⟩
              rw [hact_eq, dsStepState_tree]; omega
            · have hact_le : active (m + 1) (dsStepState hm s e cont ρ) ≤ active m s + 1 := by
                dsimp only [active]
                have hsub : (Finset.univ.filter fun j : Fin k =>
                      j.1 < m + 1 ∧ (dsStepState hm s e cont ρ).sets j ≠ Finset.univ) ⊆
                    insert ⟨m, by omega⟩
                      (Finset.univ.filter fun j : Fin k => j.1 < m ∧ s.sets j ≠ Finset.univ) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [dsStepState_sets] at hj
                  by_cases hjm : j.1 = m
                  · left; exact Fin.ext hjm
                  · right
                    have hne : j ≠ ⟨m, by omega⟩ := fun h => hjm (congrArg Fin.val h)
                    rw [Function.update_of_ne hne] at hj
                    exact ⟨by omega, hj.2⟩
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              rw [dsStepState_tree]; omega
  intro ℓ hℓ
  simp only [dsLeaves_def, List.mem_flatMap, List.mem_filterMap] at hℓ
  obtain ⟨s, hs, e, _, hsome⟩ := hℓ
  cases hnext : e.next with
  | inr p => exfalso; exact absurd p.1 (by omega)
  | inl out =>
      simp only [hnext, Option.some.injEq] at hsome; subst hsome
      have hih := hinv (k - 1) (by omega) s hs
      have hle_depth : (Finset.univ.filter fun i : Fin (k - 1) =>
            (dsMakeLeaf (by omega) s e out).sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤
          P.depth := by
        refine le_trans (Finset.card_le_card_of_injOn
            (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin k))
            (fun i hi => ?_) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)))
          (le_trans le_self_add hih)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hne : (⟨i.1, by omega⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_lt (by omega) one_pos⟩ := by
          intro h; have := congrArg Fin.val h; exact absurd this i.isLt.ne
        rw [dsMakeLeaf_sets, Function.update_of_ne hne] at hi
        exact ⟨i.isLt, hi⟩
      have hle_k : (Finset.univ.filter fun i : Fin (k - 1) =>
            (dsMakeLeaf (by omega) s e out).sets ⟨i.1, by omega⟩ ≠ Finset.univ).card ≤ k := by
        calc _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_filter_le _ _
          _ = k - 1 := Fintype.card_fin _
          _ ≤ k := Nat.sub_le _ _
      exact le_min hle_k hle_depth

/-! ### 4. Per-Round Bit Counts, Exact `χ_k` Child Density, and Hamming Tail -/

/-- Exact number of bits sent by party `i` along the path of `T` on `(σ_i, x)`. -/
@[expose] def treePartyBits {k n : ℕ} :
    {i : ℕ} → OneWayTree k (fun _ => ChainIndPartyInput n) Bool i →
      Fin n → (Fin n → Fin 2) → ℕ
  | _, .output _ _, _, _ => 0
  | _, .nextParty _ _, _, _ => 0
  | _, .send _ bit b0 b1, σ_i, x =>
      1 + if bit (σ_i, (vecBoolEquiv n).symm x) then treePartyBits b1 σ_i x
          else treePartyBits b0 σ_i x

@[simp] lemma treePartyBits_output {k n : ℕ} (hk : 0 < k) (out : ChainIndPartyInput n → Bool)
    (σ_i : Fin n) (x : Fin n → Fin 2) :
    treePartyBits (OneWayTree.output (k := k) (X := fun _ => ChainIndPartyInput n) hk out)
      σ_i x = 0 := rfl

@[simp] lemma treePartyBits_nextParty {k n i : ℕ} (hi : i + 1 < k)
    (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1))
    (σ_i : Fin n) (x : Fin n → Fin 2) :
    treePartyBits (OneWayTree.nextParty hi cont) σ_i x = 0 := rfl

@[simp] lemma treePartyBits_send {k n i : ℕ} (hi : i < k) (bit : ChainIndPartyInput n → Bool)
    (b0 b1 : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i)
    (σ_i : Fin n) (x : Fin n → Fin 2) :
    treePartyBits (OneWayTree.send hi bit b0 b1) σ_i x =
      1 + if bit (σ_i, (vecBoolEquiv n).symm x) then treePartyBits b1 σ_i x
          else treePartyBits b0 σ_i x := rfl

lemma treePartyBits_le_depth {k n : ℕ} :
    ∀ {i : ℕ} (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i)
      (σ_i : Fin n) (x : Fin n → Fin 2), treePartyBits T σ_i x ≤ T.depth
  | _, .output _ _, _, _ => le_rfl
  | _, .nextParty _ _, _, _ => Nat.zero_le _
  | _, .send hi bit b0 b1, σ_i, x => by
      dsimp only [treePartyBits]
      change (1 + if bit (σ_i, (vecBoolEquiv n).symm x) then treePartyBits b1 σ_i x
        else treePartyBits b0 σ_i x) ≤ max b0.depth b1.depth + 1
      have h0 := treePartyBits_le_depth b0 σ_i x
      have h1 := treePartyBits_le_depth b1 σ_i x
      split_ifs <;> omega

lemma treePartyBits_le_partyDepth {k n : ℕ} :
    ∀ {i : ℕ} (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i)
      (σ_i : Fin n) (x : Fin n → Fin 2), treePartyBits T σ_i x ≤ T.partyDepth i
  | _, .output _ _, _, _ => le_rfl
  | _, .nextParty _ _, _, _ => Nat.zero_le _
  | i, .send hi _ b0 b1, σ_i, x => by
      dsimp only [treePartyBits]
      simp only [OneWayTree.partyDepth_send, ↓reduceIte]
      have h0 := treePartyBits_le_partyDepth b0 σ_i x
      have h1 := treePartyBits_le_partyDepth b1 σ_i x
      split_ifs <;> omega

lemma treePartyBits_eq_zero_of_partyDepth_zero {k n : ℕ} :
    ∀ {i : ℕ} (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i)
      (σ_i : Fin n) (x : Fin n → Fin 2), T.partyDepth i = 0 → treePartyBits T σ_i x = 0
  | _, .output _ _, _, _, _ => rfl
  | _, .nextParty _ _, _, _, _ => rfl
  | i, .send hi bit b0 b1, _, _, h => by
      simp [OneWayTree.partyDepth_send] at h

lemma treePartyBits_add_cont_depth_le {k n : ℕ} (γ : ℝ) {i : ℕ} (hi : i < k)
    (T : OneWayTree k (fun _ => ChainIndPartyInput n) Bool i) (σ_i : Fin n)
    (X_i : Finset (Fin n → Fin 2)) (hX_i : X_i.Nonempty)
    (J_i : Finset (Fin n)) (β_i : Fin n → Fin 2)
    (hfix_i : ∀ x ∈ X_i, ∀ c ∉ J_i, x c = β_i c)
    (hdense_i : IsBlockwiseDense 2 γ J_i (flatProjPMF X_i hX_i J_i)) :
    ∀ e ∈ partyRoundAux γ hi T σ_i X_i hX_i J_i β_i hfix_i hdense_i,
      ∀ (hnext : i + 1 < k)
        (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (i + 1)),
        e.next = Sum.inr ⟨hnext, cont⟩ →
        ∀ x ∈ e.sets_i, treePartyBits T σ_i x + cont.depth ≤ T.depth := by
  induction T generalizing X_i J_i β_i with
  | output _ _ =>
      intro e he hnext cont h
      simp only [partyRoundAux, List.mem_singleton] at he; subst he; simp at h
  | nextParty _ cont' =>
      intro e he hnext cont h x _
      simp only [partyRoundAux, List.mem_singleton] at he; subst he; cases h
      change 0 + cont'.depth ≤ cont'.depth; omega
  | send hi' bit b0 b1 ih0 ih1 =>
      intro e he hnext cont h x hx
      unfold partyRoundAux at he; rw [List.mem_append] at he
      dsimp only [treePartyBits]
      change (1 + if bit (σ_i, (vecBoolEquiv n).symm x) then treePartyBits b1 σ_i x
        else treePartyBits b0 σ_i x) + cont.depth ≤ max b0.depth b1.depth + 1
      rcases he with h0 | h1
      · rw [List.mem_flatMap] at h0; obtain ⟨q, hq, heq⟩ := h0
        have hqs := splitSendBranch_spec γ σ_i X_i J_i β_i hfix_i bit false q hq
        have hspec := partyRoundAux_spec γ hi b0 σ_i q.part q.nonempty q.unfixed q.fixedVal
          q.fixed_outside q.dense e heq
        have hbit : bit (σ_i, (vecBoolEquiv n).symm x) = false := hqs.2.2 x (hspec.1 hx)
        have hr := ih0 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
          hnext cont h x hx
        simp only [hbit, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [List.mem_flatMap] at h1; obtain ⟨q, hq, heq⟩ := h1
        have hqs := splitSendBranch_spec γ σ_i X_i J_i β_i hfix_i bit true q hq
        have hspec := partyRoundAux_spec γ hi b1 σ_i q.part q.nonempty q.unfixed q.fixedVal
          q.fixed_outside q.dense e heq
        have hbit : bit (σ_i, (vecBoolEquiv n).symm x) = true := hqs.2.2 x (hspec.1 hx)
        have hr := ih1 hi q.part q.nonempty q.unfixed q.fixedVal q.fixed_outside q.dense e heq
          hnext cont h x hx
        simp only [hbit, ↓reduceIte]; omega

lemma stageRect_step_filter_eq {k n m : ℕ} {γ : ℝ} (hm : m + 1 < k) (s : DSState k n γ m)
    (e : PartyExit k n γ m) (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (m + 1))
    (ρ : Fin n) :
    ((stageRect k n (m + 1) s.σ s.boolSets).filter
        fun z => vecBoolEquiv n (z ⟨m, by omega⟩).2 ∈ e.sets_i).filter
        (fun z => (z ⟨m + 1, hm⟩).1 = ρ) =
      stageRect k n (m + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets := by
  ext z; simp only [Finset.mem_filter, mem_stageRect, DSState.boolSets_apply, dsStepState_σ,
    dsStepState_sets]
  constructor
  · rintro ⟨⟨hz, hset⟩, hsig⟩ j; refine ⟨?_, ?_⟩
    · split_ifs with hj
      · by_cases hj1 : j.1 = m + 1
        · have hj_eq : j = ⟨m + 1, hm⟩ := Fin.ext hj1; subst hj_eq
          simpa using hsig
        · have hj_lt : j.1 < m + 1 := by omega
          have hne : j ≠ ⟨m + 1, hm⟩ := fun h => hj1 (congrArg Fin.val h)
          simpa [hj_lt, Function.update_of_ne hne] using (hz j).1
      · exact Finset.mem_univ _
    · split_ifs with hj
      · by_cases hjm : j.1 = m
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm; rw [hj_eq]
          simp only [Function.update_self, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨vecBoolEquiv n (z ⟨m, by omega⟩).2, hset, by simp⟩
        · have hj_lt : j.1 + 1 < m + 1 := by omega
          have hne : j ≠ ⟨m, by omega⟩ := fun h => hjm (congrArg Fin.val h)
          simpa [hj_lt, Function.update_of_ne hne] using (hz j).2
      · exact Finset.mem_univ _
  · intro hz; refine ⟨⟨fun j => ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · split_ifs with hj
      · have hj2 : j.1 < m + 2 := by omega
        have hne : j ≠ ⟨m + 1, hm⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
        simpa [hj2, Function.update_of_ne hne] using (hz j).1
      · exact Finset.mem_univ _
    · split_ifs with hj
      · have hj2 : j.1 + 1 < m + 2 := by omega
        have hne : j ≠ ⟨m, by omega⟩ := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
        simpa [hj2, Function.update_of_ne hne] using (hz j).2
      · exact Finset.mem_univ _
    · have h2 := (hz ⟨m, by omega⟩).2
      simp only [(show m + 1 < m + 2 by omega), ↓reduceIte, Function.update_self,
        Finset.mem_map, Equiv.coe_toEmbedding] at h2
      obtain ⟨x, hx, hxz⟩ := h2; simpa [← hxz] using hx
    · simpa [(show m + 1 < m + 2 by omega)] using (hz ⟨m + 1, hm⟩).1

/-- Number of `0` entries in `x : Fin n → Fin 2`. -/
def zeroCount {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun ρ : Fin n => x ρ = 0).card

/-- Number of `1` entries in `x : Fin n → Fin 2`. -/
def oneCount {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun ρ : Fin n => x ρ = 1).card

lemma zeroCount_eq {n : ℕ} (x : Fin n → Fin 2) :
    zeroCount x = (Finset.univ.filter fun ρ : Fin n => x ρ = 0).card := by
  unfold zeroCount; rfl

lemma oneCount_eq {n : ℕ} (x : Fin n → Fin 2) :
    oneCount x = (Finset.univ.filter fun ρ : Fin n => x ρ = 1).card := by
  unfold oneCount; rfl

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (Fin.ext (by omega))

lemma zeroCount_add_oneCount {n : ℕ} (x : Fin n → Fin 2) : zeroCount x + oneCount x = n := by
  classical
  have hd : Disjoint (Finset.univ.filter fun ρ : Fin n => x ρ = 0)
      (Finset.univ.filter fun ρ : Fin n => x ρ = 1) :=
    Finset.disjoint_left.mpr fun ρ h0 h1 => by
      have h0' := (Finset.mem_filter.mp h0).2; have h1' := (Finset.mem_filter.mp h1).2
      rw [h0'] at h1'; exact absurd h1' (by decide)
  have hu : (Finset.univ.filter fun ρ : Fin n => x ρ = 0) ∪
      (Finset.univ.filter fun ρ : Fin n => x ρ = 1) = Finset.univ := by
    ext ρ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_cases (x ρ)
  rw [zeroCount, oneCount, ← Finset.card_union_of_disjoint hd, hu, Finset.card_univ,
    Fintype.card_fin]

private lemma stageRectB_step_sum_card {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    {γ : ℝ} (t : Fin (k - 1)) (hm : t.1 + 1 < k) (s : DSState k n γ t.1)
    (e : PartyExit k n γ t.1)
    (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (t.1 + 1)) (b : Bool) :
    (∑ ρ : Fin n, (stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets b).card) * (n * 2 ^ (n - 1)) =
      (stageRectB k n (t.1 + 1) s.σ s.boolSets b).card *
        ∑ x ∈ e.sets_i, (if b then oneCount x else zeroCount x) := by
  classical
  let tFin : Fin k := ⟨t.1, by omega⟩
  let t1Fin : Fin k := ⟨t.1 + 1, hm⟩
  have hne_tt1 : tFin ≠ t1Fin := Fin.ne_of_lt (by simp [Fin.lt_def, tFin, t1Fin])
  let B := stageRectB k n (t.1 + 1) s.σ s.boolSets b
  let BE := B.filter fun z => vecBoolEquiv n (z tFin).2 ∈ e.sets_i
  have hstep_b : ∀ ρ : Fin n,
      stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets b = BE.filter fun z => (z t1Fin).1 = ρ := fun ρ => by
    have hrect := stageRect_step_filter_eq hm s e cont ρ
    ext z; simp only [BE, B, Finset.mem_filter, mem_stageRectB]
    have hmem : z ∈ stageRect k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets ↔
        (z ∈ stageRect k n (t.1 + 1) s.σ s.boolSets ∧
          vecBoolEquiv n (z tFin).2 ∈ e.sets_i) ∧ (z t1Fin).1 = ρ := by
      rw [← hrect]; simp [Finset.mem_filter, tFin, t1Fin]
    tauto
  have hBE_sum : ∑ ρ : Fin n, (stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
      (dsStepState hm s e cont ρ).boolSets b).card = BE.card := by
    simp_rw [hstep_b]
    exact (Finset.card_eq_sum_card_fiberwise (s := BE) (f := fun z : ChainIndInput k n =>
      (z t1Fin).1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [hBE_sum]
  let dropMid : ChainIndInput k n → ChainIndInput k n := fun z j =>
    if j = tFin then ((z tFin).1, fun _ => false)
    else if j = t1Fin then (0, (z t1Fin).2) else z j
  let patch : ChainIndInput k n → (Fin n → Bool) → Fin n → ChainIndInput k n := fun y f ρ j =>
    if j = tFin then ((y tFin).1, f) else if j = t1Fin then (ρ, (y t1Fin).2) else y j
  have hpatch_mem : ∀ z₀ ∈ B, ∀ (f : Fin n → Bool) (ρ : Fin n), f ρ = b →
      patch (dropMid z₀) f ρ ∈ B := fun z₀ hz₀ f ρ hfp => by
    have hz₀_r := mem_stageRectB.mp hz₀
    rw [mem_stageRectB, mem_stageRect]
    refine ⟨fun j => ⟨?_, ?_⟩, fun ⟨j, hj_lt⟩ => ?_⟩
    · by_cases hjt : j = tFin
      · rw [hjt]; simpa [patch, dropMid] using (mem_stageRect.mp hz₀_r.1 tFin).1
      · by_cases hjt1 : j = t1Fin
        · rw [hjt1]; simp [patch, hne_tt1.symm, t1Fin]
        · simpa [patch, dropMid, hjt, hjt1] using (mem_stageRect.mp hz₀_r.1 j).1
    · by_cases hjt : j = tFin
      · rw [hjt]; simp [patch, tFin]
      · by_cases hjt1 : j = t1Fin
        · rw [hjt1]; simp [patch, hne_tt1.symm, t1Fin, show ¬ t.1 + 1 + 1 < t.1 + 1 by omega]
        · simpa [patch, dropMid, hjt, hjt1] using (mem_stageRect.mp hz₀_r.1 j).2
    · by_cases hjt : j = t.1
      · rw [(Fin.ext hjt : (⟨j, by omega⟩ : Fin k) = tFin),
          (Fin.ext (by simp [t1Fin, hjt]) : (⟨j + 1, by omega⟩ : Fin k) = t1Fin)]
        simp only [patch, ↓reduceIte, hne_tt1.symm]; exact hfp
      · have hneq_t : (⟨j, by omega⟩ : Fin k) ≠ tFin := fun h => hjt (congrArg Fin.val h)
        have hneq_t1 : (⟨j + 1, by omega⟩ : Fin k) ≠ t1Fin := fun h =>
          hjt (by have := congrArg Fin.val h; simp [t1Fin] at this; omega)
        have hval1 : (patch (dropMid z₀) f ρ ⟨j, by omega⟩).2 = (z₀ ⟨j, by omega⟩).2 := by
          by_cases h1 : (⟨j, by omega⟩ : Fin k) = t1Fin
          · simp [patch, dropMid, h1, hne_tt1.symm]
          · simp [patch, dropMid, hneq_t, h1]
        have hval2 : (patch (dropMid z₀) f ρ ⟨j + 1, by omega⟩).1 =
            (z₀ ⟨j + 1, by omega⟩).1 := by
          by_cases h1 : (⟨j + 1, by omega⟩ : Fin k) = tFin
          · simp [patch, dropMid, h1]
          · simp [patch, dropMid, hneq_t1, h1]
        rw [hval1, hval2]; exact hz₀_r.2 ⟨j, hj_lt⟩
  have hdrop_patch : ∀ (z₀ : ChainIndInput k n) (f : Fin n → Bool) (ρ : Fin n),
      dropMid (patch (dropMid z₀) f ρ) = dropMid z₀ := fun z₀ f ρ => by
    funext j
    by_cases hjt : j = tFin
    · rw [hjt]; simp [dropMid, patch]
    · by_cases hjt1 : j = t1Fin
      · rw [hjt1]; simp [dropMid, patch, hne_tt1.symm]
      · simp [dropMid, patch, hjt, hjt1]
  have hinj_drop : ∀ z1 ∈ B, ∀ z2 ∈ B, dropMid z1 = dropMid z2 →
      (z1 tFin).2 = (z2 tFin).2 → (z1 t1Fin).1 = (z2 t1Fin).1 → z1 = z2 := by
    intro z1 hz1 z2 hz2 hdrop hf hρ
    have hz1_r := (mem_stageRectB.mp hz1).1; have hz2_r := (mem_stageRectB.mp hz2).1
    funext j
    by_cases hjt : j = tFin
    · rw [hjt]
      have hs1 := (mem_stageRect.mp hz1_r tFin).1; have hs2 := (mem_stageRect.mp hz2_r tFin).1
      simp only [tFin, (show t.1 < t.1 + 1 by omega), ↓reduceIte, Finset.mem_singleton] at hs1 hs2
      exact Prod.ext (hs1.trans hs2.symm) hf
    · by_cases hjt1 : j = t1Fin
      · rw [hjt1]
        have hx := congrArg Prod.snd (congrFun hdrop t1Fin)
        simp only [dropMid, hne_tt1.symm, ↓reduceIte] at hx
        exact Prod.ext hρ hx
      · simpa [dropMid, hjt, hjt1] using congrFun hdrop j
  have hB_fib : ∀ y ∈ B.image dropMid,
      (B.filter fun z => dropMid z = y).card = n * 2 ^ (n - 1) := by
    intro y hy; obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hy
    let validPairs : Finset ((Fin n → Bool) × Fin n) :=
      Finset.univ.filter fun p => p.1 p.2 = b
    have hcard_vp : validPairs.card = n * 2 ^ (n - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      have heq : ∀ ρ : Fin n, (validPairs.filter fun p => p.2 = ρ).card = 2 ^ (n - 1) :=
        fun ρ => by
        rw [← card_vec_fix_bit ρ b]
        refine Finset.card_bij (fun p _ => p.1)
          (fun p hp => by
            simp only [Finset.mem_filter, validPairs, Finset.mem_univ, true_and] at hp ⊢
            rw [← hp.2]; exact hp.1)
          (fun p1 hp1 p2 hp2 h =>
            Prod.ext h ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm))
          (fun f hf => ⟨(f, ρ), by simpa [validPairs] using hf, rfl⟩)
      rw [Finset.sum_congr rfl (fun ρ _ => heq ρ), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [← hcard_vp]
    refine Finset.card_bij (fun z _ => ((z tFin).2, (z t1Fin).1))
      (fun z hz => by
        simp only [Finset.mem_filter] at hz
        have hpr := (mem_stageRectB.mp hz.1).2 ⟨t.1, t.isLt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [tFin, t1Fin] using hpr⟩)
      (fun z1 hz1 z2 hz2 heq =>
        hinj_drop z1 (Finset.mem_filter.mp hz1).1 z2 (Finset.mem_filter.mp hz2).1
          ((Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz2).2.symm)
          (congrArg Prod.fst heq) (congrArg Prod.snd heq))
      (fun p hp => by
        simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨patch (dropMid z₀) p.1 p.2, Finset.mem_filter.mpr
          ⟨hpatch_mem z₀ hz₀ p.1 p.2 hp, hdrop_patch z₀ p.1 p.2⟩, ?_⟩
        simp [patch, hne_tt1.symm])
  have hBE_fib : ∀ y ∈ B.image dropMid,
      (BE.filter fun z => dropMid z = y).card =
        ∑ x ∈ e.sets_i, (if b then oneCount x else zeroCount x) := by
    intro y hy; obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hy
    let validPairsE : Finset ((Fin n → Fin 2) × Fin n) :=
      (e.sets_i ×ˢ Finset.univ).filter fun p => (vecBoolEquiv n).symm p.1 p.2 = b
    have hcard_vp : validPairsE.card =
        ∑ x ∈ e.sets_i, (if b then oneCount x else zeroCount x) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zeroCount, Finset.card_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [vecBoolEquiv_symm_apply]
        rcases fin2_cases (x ρ) with h0 | h1 <;> [simp [h0]; simp [h1]]
      · simp only [↓reduceIte, oneCount, Finset.card_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [vecBoolEquiv_symm_apply]
        rcases fin2_cases (x ρ) with h0 | h1 <;> [simp [h0]; simp [h1]]
    rw [← hcard_vp]
    refine Finset.card_bij (fun z _ => (vecBoolEquiv n (z tFin).2, (z t1Fin).1))
      (fun z hz => by
        simp only [BE, Finset.mem_filter] at hz
        have hpr := (mem_stageRectB.mp hz.1.1).2 ⟨t.1, t.isLt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz.1.2, Finset.mem_univ _⟩, ?_⟩
        rw [Equiv.symm_apply_apply]; simpa [tFin, t1Fin] using hpr)
      (fun z1 hz1 z2 hz2 heq =>
        hinj_drop z1 (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1
          z2 (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
          ((Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz2).2.symm)
          ((vecBoolEquiv n).injective (congrArg Prod.fst heq)) (congrArg Prod.snd heq))
      (fun p hp => by
        simp only [validPairsE, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true] at hp
        refine ⟨patch (dropMid z₀) ((vecBoolEquiv n).symm p.1) p.2, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hpatch_mem z₀ hz₀ _ p.2 hp.2, ?_⟩,
            hdrop_patch z₀ _ p.2⟩, ?_⟩
        · simpa [patch] using hp.1
        · simp [patch, hne_tt1.symm])
  have hBE_tot : BE.card =
      (B.image dropMid).card * ∑ x ∈ e.sets_i, (if b then oneCount x else zeroCount x) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := dropMid) (t := B.image dropMid)
      (fun z hz => Finset.mem_image_of_mem dropMid (Finset.mem_filter.mp hz).1)]
    rw [Finset.sum_congr rfl (fun y hy => hBE_fib y hy), Finset.sum_const, smul_eq_mul]
  have hB_tot : B.card = (B.image dropMid).card * (n * 2 ^ (n - 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := dropMid) (t := B.image dropMid)
      (fun z hz => Finset.mem_image_of_mem dropMid hz)]
    rw [Finset.sum_congr rfl (fun y hy => hB_fib y hy), Finset.sum_const, smul_eq_mul]
  rw [hBE_tot, hB_tot]; ring

/-- Promise-bit-`b` component of `chiWeight` at stage state `s`. -/
noncomputable def stageWeightB {k n m : ℕ} {γ : ℝ} (s : DSState k n γ m) (b : Bool) : ℝ :=
  ((stageRectB k n (m + 1) s.σ s.boolSets b).card : ℝ) /
    ((n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1))

/-- Exact conditional `χ_k` density of `x : Fin n → Fin 2` given stage state `s`. -/
noncomputable def chiNextDensity {k n m : ℕ} {γ : ℝ} (s : DSState k n γ m)
    (x : Fin n → Fin 2) : ℝ :=
  stageWeightB s false * (2 * (zeroCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)) +
    stageWeightB s true * (2 * (oneCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n))

lemma stageWeightB_nonneg {k n m : ℕ} {γ : ℝ} (s : DSState k n γ m) (b : Bool) :
    0 ≤ stageWeightB s b := by
  unfold stageWeightB; positivity

lemma stageWeightB_add {k n m : ℕ} (hk : 2 ≤ k) {γ : ℝ} (s : DSState k n γ m) :
    stageWeightB s false + stageWeightB s true =
      chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) := by
  unfold stageWeightB
  rw [← add_div, chiWeight_def, chiCount_eq_add_stageRectB hk]
  push_cast; rfl

lemma chiNextDensity_nonneg {k n m : ℕ} {γ : ℝ} (s : DSState k n γ m)
    (x : Fin n → Fin 2) : 0 ≤ chiNextDensity s x := by
  unfold chiNextDensity
  exact add_nonneg (mul_nonneg (stageWeightB_nonneg s false) (by positivity))
    (mul_nonneg (stageWeightB_nonneg s true) (by positivity))

private lemma real_chi_step_alg {S B C D M : ℝ} (hD : D ≠ 0) (hM : M ≠ 0)
    (hnat : S * M = B * C) : S / D = (B / D) * (C / M) := by
  field_simp [hD, hM]; linarith

lemma sum_dsStepState_chiWeight_eq {k n : ℕ} [NeZero n] (hk : 2 ≤ k)
    {γ : ℝ} (t : Fin (k - 1)) (hm : t.1 + 1 < k) (s : DSState k n γ t.1)
    (e : PartyExit k n γ t.1)
    (cont : OneWayTree k (fun _ => ChainIndPartyInput n) Bool (t.1 + 1)) :
    ∑ ρ : Fin n, chiWeight k n (stageRect k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets) =
      ∑ x ∈ e.sets_i, chiNextDensity s x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hnat : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
    exact_mod_cast hnat
  let D : ℝ := (n : ℝ) ^ k * (2 : ℝ) ^ ((n - 1) * (k - 1) + n + 1)
  let M : ℝ := (n : ℝ) * (2 : ℝ) ^ (n - 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hsplit_b : ∀ b : Bool,
      (∑ ρ : Fin n, ((stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets b).card : ℝ)) / D =
        stageWeightB s b * ∑ x ∈ e.sets_i,
          (2 * ((if b then oneCount x else zeroCount x : ℕ) : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)) := by
    intro b
    have hnat : (∑ ρ : Fin n, ((stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
          (dsStepState hm s e cont ρ).boolSets b).card : ℝ)) * M =
        ((stageRectB k n (t.1 + 1) s.σ s.boolSets b).card : ℝ) *
          (∑ x ∈ e.sets_i, ((if b then oneCount x else zeroCount x : ℕ) : ℝ)) := by
      dsimp only [M]; exact_mod_cast stageRectB_step_sum_card hk t hm s e cont b
    have hterm : ∀ x : Fin n → Fin 2,
        2 * ((if b then oneCount x else zeroCount x : ℕ) : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n) =
          ((if b then oneCount x else zeroCount x : ℕ) : ℝ) / M := fun x => by
      dsimp only [M]; rw [h2n]; ring_nf
    simp_rw [hterm, ← Finset.sum_div, stageWeightB]
    exact real_chi_step_alg hD_pos.ne' hM_pos.ne' hnat
  have hcw : ∀ ρ : Fin n,
      chiWeight k n (stageRect k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
        (dsStepState hm s e cont ρ).boolSets) =
      (((stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
          (dsStepState hm s e cont ρ).boolSets false).card : ℝ) +
        ((stageRectB k n (t.1 + 2) (dsStepState hm s e cont ρ).σ
          (dsStepState hm s e cont ρ).boolSets true).card : ℝ)) / D := fun ρ => by
    rw [chiWeight_def, chiCount_eq_add_stageRectB hk]; push_cast; rfl
  simp_rw [hcw, ← Finset.sum_div, Finset.sum_add_distrib, add_div, hsplit_b false, hsplit_b true]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

lemma chiWeight_div_le_two_chiNextDensity {k n m : ℕ} [NeZero n] (hk : 2 ≤ k) {γ : ℝ}
    (s : DSState k n γ m) {x : Fin n → Fin 2} (h0 : n ≤ 4 * zeroCount x)
    (h1 : n ≤ 4 * oneCount x) :
    chiWeight k n (stageRect k n (m + 1) s.σ s.boolSets) / (2 : ℝ) ^ n ≤
      2 * chiNextDensity s x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h0ge : (n : ℝ) ≤ 4 * (zeroCount x : ℝ) := by exact_mod_cast h0
  have h1ge : (n : ℝ) ≤ 4 * (oneCount x : ℝ) := by exact_mod_cast h1
  have hz_ge : (1 / 2 : ℝ) / (2 : ℝ) ^ n ≤ 2 * (zeroCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ho_ge : (1 / 2 : ℝ) / (2 : ℝ) ^ n ≤ 2 * (oneCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [← stageWeightB_add hk s]
  have hsw0 := stageWeightB_nonneg s false
  have hsw1 := stageWeightB_nonneg s true
  unfold chiNextDensity
  calc (stageWeightB s false + stageWeightB s true) / (2 : ℝ) ^ n
      = 2 * (stageWeightB s false * ((1 / 2 : ℝ) / (2 : ℝ) ^ n) +
          stageWeightB s true * ((1 / 2 : ℝ) / (2 : ℝ) ^ n)) := by ring
    _ ≤ 2 * (stageWeightB s false * (2 * (zeroCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n)) +
          stageWeightB s true * (2 * (oneCount x : ℝ) / ((n : ℝ) * (2 : ℝ) ^ n))) := by gcongr

lemma dsStartStates_depth_le {k n : ℕ} (γ : ℝ) (hγ : γ ≤ 1) (hk : 0 < k)
    (P : OneWayTree k (fun _ => ChainIndPartyInput n) Bool 0) :
    ∀ (m : ℕ) (hm : m < k), ∀ s ∈ dsStartStates γ hγ hk P m hm, s.tree.depth ≤ P.depth := by
  intro m; induction m with
  | zero =>
      intro hm s hs; simp only [dsStartStates_zero, List.mem_map] at hs
      obtain ⟨_, _, rfl⟩ := hs; exact le_rfl
  | succ m ih =>
      intro hm s' hs'; simp only [dsStartStates_succ, List.mem_flatMap] at hs'
      obtain ⟨s, hs, e, he, hrest⟩ := hs'
      cases hnext : e.next with
      | inl _ => simp [hnext] at hrest
      | inr p =>
          obtain ⟨hnm, cont⟩ := p; simp only [hnext, List.mem_map] at hrest
          obtain ⟨_, _, rfl⟩ := hrest
          have hds := partyRoundAux_depth_step γ (by omega : m < k) s.tree _ _ _ _ _ _ _ e he
            hnm cont hnext
          have hle : cont.depth ≤ s.tree.depth := by rcases hds with ⟨_, h⟩ | h <;> omega
          exact hle.trans (ih (by omega) s hs)

end Papers.lipics_ccc_2025_33

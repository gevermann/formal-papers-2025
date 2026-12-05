module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Modularity
public import PaperLib.Probability.Combinatorics.PreferentialAttachment
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2501_06771.Martingales

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2501_06771.MartingaleInequalities

/-!
# Two-Part Modularity Representation and Pair-Greedy Edge Gain

This module formalizes the two-part modularity identity in terms of inter-part cut edges and
volume imbalance, the sequential online pair-greedy bipartition on `paGraph h n ω`, deterministic
cut-edge accounting along the greedy trajectory, and conditional fourth-moment anti-concentration
with pair-level Azuma–Hoeffding concentration, proved in Lean with standard Lean axioms.

## Source correspondence

* `modularity_PA.tex`, `\label{thm:Prokh_Gnh_modularity}`
  (Theorem 2, lines 197--207), formalizing the pair-greedy modularity lower-bound machinery of
  Prokhorenkova, Prałat, and Raigorodskii (*Internet Mathematics*, 2017).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### Two-part modularity representation in terms of cut edges and volume imbalance -/

section TwoPartModularity

variable {α : Type*} {β : Type*}

/-- Two-part modularity score identity in terms of cut edges `e(A, V \ A)` and volume imbalance
`vol(A) - vol(V \ A)` on any finite multigraph with `e(G) ≥ 1`. -/
theorem modularityScore_pair_compl_eq_cut_sub_imbalance_sq {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hE : E(G).Nonempty) {A : Set α} (hAne : A.Nonempty) :
    G.modularityScore {A, V(G) \ A} =
      ((G.edgeCount : ℝ) - 2 * (G.edgesBetween A (V(G) \ A) : ℝ)) / (2 * (G.edgeCount : ℝ)) -
        ((G.volume A : ℝ) - (G.volume (V(G) \ A) : ℝ)) ^ 2 / (8 * (G.edgeCount : ℝ) ^ 2) := by
  have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.edgeCount_pos hE).ne'
  have hdisj : Disjoint (A ∩ V(G)) (V(G) \ A) :=
    disjoint_sdiff_self_right.mono_left inter_subset_left
  have hunion : (A ∩ V(G)) ∪ (V(G) \ A) = V(G) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hv_union : G.volume A + G.volume (V(G) \ A) = G.graphVolume := by
    rw [← G.volume_inter_vertexSet A, ← G.volume_union_disjoint hdisj, hunion, G.graphVolume_def]
  have hv_sum : (G.volume A : ℝ) + (G.volume (V(G) \ A) : ℝ) = 2 * (G.edgeCount : ℝ) := by
    rw [G.graphVolume_eq_two_mul_edgeCount] at hv_union; exact_mod_cast hv_union
  rw [G.modularityScore_pair_compl_eq_mul_volume_sub hAne,
    show (G.volume (V(G) \ A) : ℝ) = 2 * (G.edgeCount : ℝ) - (G.volume A : ℝ) by linarith]
  field_simp; ring

/-- Any nonempty proper subset `A ⊂ V(G)` lower-bounds `G.modularity` by
`((M - 2 e(A, V \ A)) / (2M)) - (vol(A) - vol(V \ A))^2 / (8 M^2)`. -/
theorem cut_sub_imbalance_sq_le_modularity {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) {A : Set α} (hA : A ⊆ V(G)) (hAne : A.Nonempty)
    (hCne : (V(G) \ A).Nonempty) :
    ((G.edgeCount : ℝ) - 2 * (G.edgesBetween A (V(G) \ A) : ℝ)) / (2 * (G.edgeCount : ℝ)) -
        ((G.volume A : ℝ) - (G.volume (V(G) \ A) : ℝ)) ^ 2 / (8 * (G.edgeCount : ℝ) ^ 2) ≤
      G.modularity := by
  rw [← modularityScore_pair_compl_eq_cut_sub_imbalance_sq hE hAne]
  exact G.modularityScore_le_modularity (G.isVertexPartition_pair_compl hA hAne hCne)

end TwoPartModularity

/-! ### Online sequential pair-greedy bipartition and step imbalance -/

section GreedyDefinition

/-- Block index bound `2 h (k - 1) + 2 h ≤ h n` when `1 ≤ k` and `2 k ≤ n`. -/
theorem block_le_mul {h n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    2 * h * (k - 1) + 2 * h ≤ h * n := by
  calc 2 * h * (k - 1) + 2 * h = h * (2 * (k - 1) + 2) := by ring
    _ = h * (2 * k) := by rw [show 2 * (k - 1) + 2 = 2 * k by omega]
    _ ≤ h * n := Nat.mul_le_mul_left h hkn

/-- Online step `η_s`: `+1` if `a_s ∈ mA`, `-1` if `a_s ∈ mB`, and `0` otherwise. -/
noncomputable def pairGreedyEta {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (mA mB : Set ℕ) (ω : PATrajectory M) (s : Fin (2 * h)) : ℝ :=
  let a := (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀⟩).1 + 1
  mA.indicator (fun _ ↦ 1) a - mB.indicator (fun _ ↦ 1) a

/-- Definitional unfolding of `pairGreedyEta`. -/
theorem pairGreedyEta_def {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (mA mB : Set ℕ) (ω : PATrajectory M) (s : Fin (2 * h)) :
    pairGreedyEta M₀ hM₀ mA mB ω s =
      let a := (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀⟩).1 + 1
      mA.indicator (fun _ ↦ 1) a - mB.indicator (fun _ ↦ 1) a := by rw [pairGreedyEta]

/-- Alternating sign `ε_s = +1` for `s < h` and `-1` for `h ≤ s` on `Fin (2 * h)`. -/
def pairGreedySign (h : ℕ) (s : Fin (2 * h)) : ℝ := if s.1 < h then 1 else -1

/-- Definitional unfolding of `pairGreedySign`. -/
theorem pairGreedySign_def (h : ℕ) (s : Fin (2 * h)) :
    pairGreedySign h s = if s.1 < h then 1 else -1 := by rw [pairGreedySign]

/-- Alternating signs sum to zero over `Fin (2 * h)`. -/
@[simp, grind =]
theorem sum_pairGreedySign (h : ℕ) : ∑ s : Fin (2 * h), pairGreedySign h s = 0 := by
  let e : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨h + i.1, by omega⟩)
      invFun := fun i ↦ if hi : i.1 < h then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - h, by omega⟩
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun i ↦ by by_cases hi : i.1 < h <;> simp [hi, Fin.ext_iff]; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [e, pairGreedySign_def]

/-- Pair imbalance `L = ∑ s : Fin (2 * h), ε_s * η_s` across a `2 * h`-step block. -/
noncomputable def pairGreedyBlockImb {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (mA mB : Set ℕ) (ω : PATrajectory M) : ℝ :=
  ∑ s : Fin (2 * h), pairGreedySign h s * pairGreedyEta M₀ hM₀ mA mB ω s

/-- Definitional unfolding of `pairGreedyBlockImb`. -/
theorem pairGreedyBlockImb_def {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (mA mB : Set ℕ) (ω : PATrajectory M) :
    pairGreedyBlockImb M₀ hM₀ mA mB ω =
      ∑ s : Fin (2 * h), pairGreedySign h s * pairGreedyEta M₀ hM₀ mA mB ω s := by
  rw [pairGreedyBlockImb]

/-- Number of steps in a `2 * h`-step block starting at `M₀` whose target `a_s` exceeds `M₀`. -/
noncomputable def pairGreedyBlockRecent {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (ω : PATrajectory M) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 * h) ↦
    M₀ < (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀⟩).1 + 1).card

/-- Definitional unfolding of `pairGreedyBlockRecent`. -/
theorem pairGreedyBlockRecent_def {h M : ℕ} (M₀ : ℕ) (hM₀ : M₀ + 2 * h ≤ M)
    (ω : PATrajectory M) :
    pairGreedyBlockRecent M₀ hM₀ ω =
      (Finset.univ.filter fun s : Fin (2 * h) ↦
        M₀ < (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀⟩).1 + 1).card := by
  rw [pairGreedyBlockRecent]

/-- Prefix pair-greedy vertex partition `A_k` on `{1, …, 2 * k}` for `k ≥ r₀`. -/
noncomputable def pairGreedyPrefix {h n : ℕ} (r₀ : ℕ) (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    ℕ → Set ℕ
  | 0 => A₀ ∩ Set.Icc 1 (2 * r₀)
  | k + 1 =>
    if _ : k + 1 ≤ r₀ then A₀ ∩ Set.Icc 1 (2 * r₀)
    else if hkn : 2 * (k + 1) ≤ n then
      let Aprev := pairGreedyPrefix r₀ A₀ ω k
      let Bprev := Set.Icc 1 (2 * k) \ Aprev
      let L := pairGreedyBlockImb (2 * h * k) (block_le_mul (Nat.succ_pos k) hkn)
        (paMiniVertices h (2 * k) Aprev) (paMiniVertices h (2 * k) Bprev) ω
      if 0 ≤ L then insert (2 * k + 1) Aprev else insert (2 * k + 2) Aprev
    else pairGreedyPrefix r₀ A₀ ω k

/-- Unfolding characterization of `pairGreedyPrefix` at `k ≤ r₀`. -/
theorem pairGreedyPrefix_of_le {h n : ℕ} {r₀ k : ℕ} (hk : k ≤ r₀) (A₀ : Set ℕ)
    (ω : PATrajectory (h * n)) : pairGreedyPrefix r₀ A₀ ω k = A₀ ∩ Set.Icc 1 (2 * r₀) := by
  cases k with
  | zero => rw [pairGreedyPrefix]
  | succ k => rw [pairGreedyPrefix, dite_eq_left_of_eq_true (eq_true hk)]

/-- Unfolding characterization of `pairGreedyPrefix` at `r₀ ≤ k` with `2 * (k + 1) ≤ n`. -/
theorem pairGreedyPrefix_succ {h n : ℕ} {r₀ k : ℕ} (hr : r₀ ≤ k) (hkn : 2 * (k + 1) ≤ n)
    (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    let Aprev := pairGreedyPrefix r₀ A₀ ω k
    let Bprev := Set.Icc 1 (2 * k) \ Aprev
    let L := pairGreedyBlockImb (2 * h * k) (block_le_mul (Nat.succ_pos k) hkn)
      (paMiniVertices h (2 * k) Aprev) (paMiniVertices h (2 * k) Bprev) ω
    pairGreedyPrefix r₀ A₀ ω (k + 1) =
      if 0 ≤ L then insert (2 * k + 1) Aprev else insert (2 * k + 2) Aprev := by
  rw [pairGreedyPrefix, dite_eq_right_of_eq_false (eq_false (by omega))]
  exact dite_eq_left_of_eq_true (eq_true hkn)

/-- Final vertex subset `A(ω) = pairGreedyPrefix r₀ A₀ ω (n / 2)` on `paGraph h n ω`. -/
noncomputable def pairGreedyPartition {h n : ℕ} (r₀ : ℕ) (A₀ : Set ℕ)
    (ω : PATrajectory (h * n)) : Set ℕ := pairGreedyPrefix r₀ A₀ ω (n / 2)

/-- Definitional unfolding of `pairGreedyPartition`. -/
theorem pairGreedyPartition_def {h n : ℕ} (r₀ : ℕ) (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    pairGreedyPartition r₀ A₀ ω = pairGreedyPrefix r₀ A₀ ω (n / 2) := by rw [pairGreedyPartition]

/-- Pair-step imbalance `L_k(ω)` for `1 ≤ k` and `2 * k ≤ n` (`0` outside range). -/
noncomputable def pairGreedyStepImb {h n : ℕ} (r₀ : ℕ) (A₀ : Set ℕ)
    (ω : PATrajectory (h * n)) (k : ℕ) : ℝ :=
  if hkn : 2 * k ≤ n ∧ 1 ≤ k then
    let Aprev := pairGreedyPrefix r₀ A₀ ω (k - 1)
    let Bprev := Set.Icc 1 (2 * (k - 1)) \ Aprev
    pairGreedyBlockImb (2 * h * (k - 1)) (block_le_mul hkn.2 hkn.1)
      (paMiniVertices h (2 * (k - 1)) Aprev) (paMiniVertices h (2 * (k - 1)) Bprev) ω
  else 0

/-- Definitional unfolding of `pairGreedyStepImb`. -/
theorem pairGreedyStepImb_def {h n : ℕ} (r₀ : ℕ) (A₀ : Set ℕ)
    (ω : PATrajectory (h * n)) (k : ℕ) :
    pairGreedyStepImb r₀ A₀ ω k =
      if hkn : 2 * k ≤ n ∧ 1 ≤ k then
        let Aprev := pairGreedyPrefix r₀ A₀ ω (k - 1)
        let Bprev := Set.Icc 1 (2 * (k - 1)) \ Aprev
        pairGreedyBlockImb (2 * h * (k - 1)) (block_le_mul hkn.2 hkn.1)
          (paMiniVertices h (2 * (k - 1)) Aprev) (paMiniVertices h (2 * (k - 1)) Bprev) ω
      else 0 := by rw [pairGreedyStepImb]

/-- Recent-target count `recent_k(ω)` at pair `k` (`1 ≤ k`, `2 * k ≤ n`). -/
noncomputable def pairGreedyRecentCount {h n : ℕ} (ω : PATrajectory (h * n)) (k : ℕ) : ℕ :=
  if hkn : 2 * k ≤ n ∧ 1 ≤ k then
    pairGreedyBlockRecent (2 * h * (k - 1)) (block_le_mul hkn.2 hkn.1) ω
  else 0

/-- Definitional unfolding of `pairGreedyRecentCount`. -/
theorem pairGreedyRecentCount_def {h n : ℕ} (ω : PATrajectory (h * n)) (k : ℕ) :
    pairGreedyRecentCount ω k =
      if hkn : 2 * k ≤ n ∧ 1 ≤ k then
        pairGreedyBlockRecent (2 * h * (k - 1)) (block_le_mul hkn.2 hkn.1) ω
      else 0 := by rw [pairGreedyRecentCount]

/-- Upper bound `pairGreedyRecentCount ω k ≤ 2 * h`. -/
theorem pairGreedyRecentCount_le {h n : ℕ} (ω : PATrajectory (h * n)) (k : ℕ) :
    pairGreedyRecentCount ω k ≤ 2 * h := by
  dsimp only [pairGreedyRecentCount]; split_ifs
  · rw [pairGreedyBlockRecent_def]; exact (Finset.card_filter_le _ _).trans (by simp)
  · exact Nat.zero_le _

end GreedyDefinition

/-! ### Structural invariants, prefix measurability, and deterministic cut-edge accounting -/

section CutAccounting

/-- Prefix greedy subset `A_k` stays inside `{1, …, 2 * k}` for `k ≥ r₀` with `2 * k ≤ n`. -/
theorem pairGreedyPrefix_subset_Icc_of_ge {h n : ℕ} {r₀ k : ℕ} (hr : r₀ ≤ k) (hkn : 2 * k ≤ n)
    (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    pairGreedyPrefix r₀ A₀ ω k ⊆ Set.Icc 1 (2 * k) := by
  induction k, hr using Nat.le_induction with
  | base => rw [pairGreedyPrefix_of_le le_rfl]; exact Set.inter_subset_right
  | succ k hk ih =>
    rw [pairGreedyPrefix_succ hk hkn]; have ih' := ih (by omega); intro x hx
    split_ifs at hx <;> rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      exact ⟨by first | omega | exact (ih' hx').1,
        by first | omega | exact (ih' hx').2.trans (by omega)⟩

/-- Final greedy subset `pairGreedyPartition r₀ A₀ ω` is a subset of `{1, …, n}`. -/
theorem pairGreedyPartition_subset_Icc {h n : ℕ} {r₀ : ℕ} (hr : 2 * r₀ ≤ n)
    (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    pairGreedyPartition r₀ A₀ ω ⊆ Set.Icc 1 n := fun x hx ↦
  let h := pairGreedyPrefix_subset_Icc_of_ge (by omega : r₀ ≤ n / 2) (by omega) A₀ ω hx
  ⟨h.1, h.2.trans (by omega)⟩

/-- Stability of `pairGreedyPrefix` on vertices `≤ 2 * j` after step `j`. -/
theorem mem_pairGreedyPrefix_iff_of_le {h n : ℕ} {r₀ j k : ℕ} (hr : r₀ ≤ j) (hjk : j ≤ k)
    (hkn : 2 * k ≤ n) (A₀ : Set ℕ) (ω : PATrajectory (h * n)) {x : ℕ} (hx : x ≤ 2 * j) :
    x ∈ pairGreedyPrefix r₀ A₀ ω k ↔ x ∈ pairGreedyPrefix r₀ A₀ ω j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [pairGreedyPrefix_succ (hr.trans hjk) (by omega)]
    split_ifs <;> simp [Set.mem_insert_iff, show x ≠ 2 * k + 1 by omega,
      show x ≠ 2 * k + 2 by omega, ih (by omega)]

/-- Every consecutive pair `{2k - 1, 2k}` (`r₀ + 1 ≤ k`, `2k ≤ n`) splits across
`pairGreedyPartition` and its complement. -/
theorem mem_pairGreedyPartition_pair_swap {h n : ℕ} {r₀ k : ℕ} (hr : r₀ + 1 ≤ k) (hk : 2 * k ≤ n)
    (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    (2 * k - 1 ∈ pairGreedyPartition r₀ A₀ ω ↔ 2 * k ∉ pairGreedyPartition r₀ A₀ ω) ∧
      (2 * k ∈ pairGreedyPartition r₀ A₀ ω ↔ 2 * k - 1 ∉ pairGreedyPartition r₀ A₀ ω) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := mem_pairGreedyPrefix_iff_of_le (by omega : r₀ ≤ m + 1) (by omega : m + 1 ≤ n / 2)
    (by omega) A₀ ω (x := 2 * m + 1) (by omega)
  have h2 := mem_pairGreedyPrefix_iff_of_le (by omega : r₀ ≤ m + 1) (by omega : m + 1 ≤ n / 2)
    (by omega) A₀ ω (x := 2 * m + 2) (by omega)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
    pairGreedyPartition_def, h1, h2, pairGreedyPrefix_succ (by omega) hk]
  have hsub := pairGreedyPrefix_subset_Icc_of_ge (by omega : r₀ ≤ m) (by omega : 2 * m ≤ n) A₀ ω
  have ha : 2 * m + 1 ∉ pairGreedyPrefix r₀ A₀ ω m := fun hm ↦ by have := (hsub hm).2; omega
  have hb : 2 * m + 2 ∉ pairGreedyPrefix r₀ A₀ ω m := fun hm ↦ by have := (hsub hm).2; omega
  split_ifs <;> simp [Set.mem_insert_iff, ha, hb]

/-- Pair-greedy prefix decomposition: after step `r₀`, the tail vertices `{2 r₀ + 1, …, 2 k}` add
`k - r₀` vertices to `A_k` and `k - r₀` vertices to `B_k`, preserving `A₀ ∩ [1, 2 r₀]`. -/
theorem ncard_pairGreedyPrefix_sdiff {h n : ℕ} {r₀ k : ℕ} (hr : r₀ ≤ k) (hkn : 2 * k ≤ n)
    (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    pairGreedyPrefix r₀ A₀ ω k ∩ Set.Icc 1 (2 * r₀) = A₀ ∩ Set.Icc 1 (2 * r₀) ∧
      (pairGreedyPrefix r₀ A₀ ω k \ Set.Icc 1 (2 * r₀)).ncard = k - r₀ ∧
      ((Set.Icc 1 (2 * k) \ pairGreedyPrefix r₀ A₀ ω k) \ Set.Icc 1 (2 * r₀)).ncard = k - r₀ := by
  have hinter : pairGreedyPrefix r₀ A₀ ω k ∩ Set.Icc 1 (2 * r₀) = A₀ ∩ Set.Icc 1 (2 * r₀) := by
    ext x; refine ⟨fun ⟨hxA, hxI⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rwa [mem_pairGreedyPrefix_iff_of_le le_rfl hr hkn A₀ ω hxI.2,
        pairGreedyPrefix_of_le le_rfl, Set.mem_inter_iff] at hxA
    · rw [Set.mem_inter_iff, mem_pairGreedyPrefix_iff_of_le le_rfl hr hkn A₀ ω hx.2.2,
        pairGreedyPrefix_of_le le_rfl]
      exact ⟨hx, hx.2⟩
  refine ⟨hinter, ?_⟩
  have htail : ∀ k, r₀ ≤ k → 2 * k ≤ n →
      (pairGreedyPrefix r₀ A₀ ω k \ Set.Icc 1 (2 * r₀)).ncard = k - r₀ ∧
      ((Set.Icc 1 (2 * k) \ pairGreedyPrefix r₀ A₀ ω k) \ Set.Icc 1 (2 * r₀)).ncard = k - r₀ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      intro _
      simp [pairGreedyPrefix_of_le le_rfl, Set.sdiff_eq_empty.mpr Set.inter_subset_right,
        Set.sdiff_eq_empty.mpr Set.sdiff_subset]
    | succ k hk ih =>
      intro hkn'
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      have hsub := pairGreedyPrefix_subset_Icc_of_ge hk (by omega : 2 * k ≤ n) A₀ ω
      have h1_not : 2 * k + 1 ∉ pairGreedyPrefix r₀ A₀ ω k := fun hm ↦ by have := (hsub hm).2; omega
      have h2_not : 2 * k + 2 ∉ pairGreedyPrefix r₀ A₀ ω k := fun hm ↦ by have := (hsub hm).2; omega
      have hstep_set : ∀ (a b : ℕ), 2 * r₀ < a → 2 * r₀ < b → a ≠ b →
          a = 2 * k + 1 ∨ a = 2 * k + 2 → b = 2 * k + 1 ∨ b = 2 * k + 2 →
          (insert a (pairGreedyPrefix r₀ A₀ ω k) \ Set.Icc 1 (2 * r₀)).ncard = k + 1 - r₀ ∧
          ((Set.Icc 1 (2 * (k + 1)) \ insert a (pairGreedyPrefix r₀ A₀ ω k)) \
            Set.Icc 1 (2 * r₀)).ncard = k + 1 - r₀ := by
        intro a b ha_tail hb_tail hab ha_ab hb_ab
        have ha_not : a ∉ pairGreedyPrefix r₀ A₀ ω k := by
          rcases ha_ab with rfl | rfl <;> assumption
        have hb_not : b ∉ Set.Icc 1 (2 * k) := fun hm ↦ by
          rcases hb_ab with rfl | rfl <;> have := hm.2 <;> omega
        have hA_eq : insert a (pairGreedyPrefix r₀ A₀ ω k) \ Set.Icc 1 (2 * r₀) =
            insert a (pairGreedyPrefix r₀ A₀ ω k \ Set.Icc 1 (2 * r₀)) :=
          Set.insert_sdiff_of_notMem _ fun hm ↦ by have := hm.2; omega
        have hB_eq : (Set.Icc 1 (2 * (k + 1)) \ insert a (pairGreedyPrefix r₀ A₀ ω k)) \
            Set.Icc 1 (2 * r₀) = insert b ((Set.Icc 1 (2 * k) \ pairGreedyPrefix r₀ A₀ ω k) \
            Set.Icc 1 (2 * r₀)) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_Icc]
          by_cases hxS : x ∈ pairGreedyPrefix r₀ A₀ ω k
          · have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hxS)
            have hxb : x ≠ b := fun h ↦ hb_not (h ▸ hsub hxS)
            simp [hxS, hxa, hxb]
          · rcases ha_ab with rfl | rfl <;> rcases hb_ab with rfl | rfl <;>
              first | exact absurd rfl hab | (simp [hxS]; omega)
        have ha_not' : a ∉ pairGreedyPrefix r₀ A₀ ω k \ Set.Icc 1 (2 * r₀) :=
          fun hm ↦ ha_not hm.1
        have hb_not' : b ∉ (Set.Icc 1 (2 * k) \ pairGreedyPrefix r₀ A₀ ω k) \
            Set.Icc 1 (2 * r₀) := fun hm ↦ hb_not hm.1.1
        have hfinA : (pairGreedyPrefix r₀ A₀ ω k).Finite :=
          (Set.finite_Icc 1 (2 * k)).subset hsub
        rw [hA_eq, Set.ncard_insert_of_notMem ha_not' (hfinA.subset Set.sdiff_subset), ihA,
          hB_eq, Set.ncard_insert_of_notMem hb_not'
            ((Set.finite_Icc 1 (2 * k)).subset (Set.sdiff_subset.trans Set.sdiff_subset)), ihB]
        omega
      rw [pairGreedyPrefix_succ hk hkn']; split_ifs
      · exact hstep_set (2 * k + 1) (2 * k + 2) (by omega) (by omega) (by omega) (Or.inl rfl)
          (Or.inr rfl)
      · exact hstep_set (2 * k + 2) (2 * k + 1) (by omega) (by omega) (by omega) (Or.inr rfl)
          (Or.inl rfl)
  exact htail k hr hkn

/-- Prefix greedy subset `pairGreedyPrefix r₀ A₀ ω k` depends only on the `(2 * h * k)`-prefix
trajectory of `ω`. -/
theorem pairGreedyPrefix_depends_on_prefix {h n : ℕ} {r₀ k : ℕ} (hk : 2 * k ≤ n)
    (A₀ : Set ℕ) {ω₁ ω₂ : PATrajectory (h * n)}
    (hpref : paPrefixProj (2 * h * k) (by nlinarith) ω₁ =
      paPrefixProj (2 * h * k) (by nlinarith) ω₂) :
    pairGreedyPrefix r₀ A₀ ω₁ k = pairGreedyPrefix r₀ A₀ ω₂ k := by
  induction k with
  | zero => simp [pairGreedyPrefix_of_le (Nat.zero_le r₀)]
  | succ k ih =>
    by_cases hkr : k + 1 ≤ r₀
    · rw [pairGreedyPrefix_of_le hkr, pairGreedyPrefix_of_le hkr]
    · have ih_eq := ih (by omega) (by
        rw [← paPrefixProj_trans (by nlinarith : 2 * h * k ≤ 2 * h * (k + 1)) (by nlinarith) ω₁,
          ← paPrefixProj_trans (by nlinarith : 2 * h * k ≤ 2 * h * (k + 1)) (by nlinarith) ω₂,
          hpref])
      rw [pairGreedyPrefix_succ (by omega) hk, pairGreedyPrefix_succ (by omega) hk, ih_eq]
      congr 1; simp only [pairGreedyBlockImb_def]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := congrFun hpref ⟨2 * h * k + s.1, by nlinarith [s.2]⟩
      simp only [paPrefixProj_apply] at hs; congr 1; simp only [pairGreedyEta_def, hs]

private lemma two_mul_edgesBetween_paGraph_eq_sum {h n : ℕ} (hh : 1 ≤ h)
    (ω : PATrajectory (h * n)) (A : Set ℕ) :
    ((h * n : ℕ) : ℝ) - 2 * ((paGraph h n ω).edgesBetween A (Set.Icc 1 n \ A) : ℝ) =
      ∑ t : Fin (h * n),
        (@ite ℝ (t.1 + 1 ∈ paMiniVertices h n A) (Classical.propDecidable _) 1 (-1)) *
        (@ite ℝ ((ω t).1 + 1 ∈ paMiniVertices h n A) (Classical.propDecidable _) 1 (-1)) := by
  classical
  let mA := paMiniVertices h n A; let mB := Set.Icc 1 (h * n) \ mA
  let P : Fin (h * n) → Prop := fun t ↦
    (t.1 + 1 ∈ mA ∧ (ω t).1 + 1 ∈ mB) ∨ (t.1 + 1 ∈ mB ∧ (ω t).1 + 1 ∈ mA)
  have hedge : ((paGraph h n ω).edgesBetween A (Set.Icc 1 n \ A) : ℝ) =
      ∑ t : Fin (h * n), if P t then (1 : ℝ) else 0 := by
    let G := paTree (h * n) ω
    have hset : {e ∈ E(G) | (∃ x ∈ mA, G.Inc e x) ∧ (∃ y ∈ mB, G.Inc e y)} =
        (fun t : Fin (h * n) ↦ t.1 + 1) '' {t : Fin (h * n) | P t} := by
      ext e; simp only [Set.mem_ofPred_eq, Graph.Inc, isLink_paTree_iff, edgeSet_paTree, G, P,
        Set.mem_Icc, Set.mem_image]
      refine ⟨fun ⟨_, ⟨x, hxA, _, t₁, he₁, h₁⟩, ⟨y, hyB, _, t₂, he₂, h₂⟩⟩ ↦ ?_,
        fun ⟨t, ht, he⟩ ↦ ⟨⟨by omega, by omega⟩, ?_, ?_⟩⟩
      · obtain rfl : t₁ = t₂ := Fin.ext (by omega); refine ⟨t₁, ?_, he₁.symm⟩
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h21, _⟩ | ⟨h21, _⟩ <;>
          first | exact Or.inl ⟨hxA, h21 ▸ hyB⟩ | exact Or.inr ⟨h21 ▸ hyB, hxA⟩ |
            exact absurd (h21 ▸ hyB) (disjoint_left.mp disjoint_sdiff_self_right hxA)
      · rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          [exact ⟨t.1 + 1, h1, _, t, he.symm, Or.inl ⟨rfl, rfl⟩⟩;
           exact ⟨(ω t).1 + 1, h2, _, t, he.symm, Or.inr ⟨rfl, rfl⟩⟩]
      · rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          [exact ⟨(ω t).1 + 1, h2, _, t, he.symm, Or.inr ⟨rfl, rfl⟩⟩;
           exact ⟨t.1 + 1, h1, _, t, he.symm, Or.inl ⟨rfl, rfl⟩⟩]
    rw [edgesBetween_paGraph_eq_paTree hh ω A _, paMiniVertices_sdiff h n A, G.edgesBetween_def,
      hset, show {t : Fin (h * n) | P t} = ↑(Finset.univ.filter P) by ext t; simp,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ Fin.ext (by omega)),
      Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> norm_num
  rw [hedge, Finset.mul_sum, show ((h * n : ℕ) : ℝ) = ∑ _t : Fin (h * n), (1 : ℝ) by simp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have htI : t.1 + 1 ∈ Set.Icc 1 (h * n) := ⟨by omega, t.2⟩
  have haI : (ω t).1 + 1 ∈ Set.Icc 1 (h * n) := ⟨by omega, by have := (ω t).2; omega⟩
  change 1 - 2 * (if P t then (1 : ℝ) else 0) =
    (if t.1 + 1 ∈ mA then (1 : ℝ) else -1) * (if (ω t).1 + 1 ∈ mA then (1 : ℝ) else -1)
  simp only [P, mB, Set.mem_sdiff, htI, haI, true_and]
  by_cases htA : t.1 + 1 ∈ mA <;> by_cases haA : (ω t).1 + 1 ∈ mA <;> simp [htA, haA] <;> norm_num

private lemma sum_Ico_two_mul_h (h : ℕ) {r₀ m : ℕ} (hm : r₀ ≤ m) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico (2 * h * r₀) (2 * h * m), F i =
      ∑ k ∈ Finset.Icc (r₀ + 1) m, ∑ s : Fin (2 * h), F (2 * h * (k - 1) + s.1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have htail : ∑ i ∈ Finset.Ico (2 * h * m) (2 * h * (m + 1)), F i =
        ∑ s : Fin (2 * h), F (2 * h * m + s.1) := by
      have hsub := Finset.sum_Ico_add' F 0 (2 * h) (2 * h * m)
      rw [zero_add, show 2 * h + 2 * h * m = 2 * h * (m + 1) by ring, ← Finset.range_eq_Ico,
        ← Fin.sum_univ_eq_sum_range] at hsub
      simpa [Nat.add_comm] using hsub.symm
    rw [← Finset.sum_Ico_consecutive F (Nat.mul_le_mul_left (2 * h) hm)
        (Nat.mul_le_mul_left (2 * h) (Nat.le_succ m)),
      ih, htail, Finset.sum_Icc_succ_top (by omega : r₀ + 1 ≤ m + 1), Nat.add_sub_cancel]

private lemma paMiniToVertex_block_step {h m : ℕ} (hh : 1 ≤ h) (s : Fin (2 * h)) :
    paMiniToVertex h (2 * h * m + s.1 + 1) = if s.1 < h then 2 * m + 1 else 2 * m + 2 := by
  have hs2 := s.2
  have hmem : ∀ v, 1 ≤ v → v ≤ 2 * m + 2 → h * (v - 1) + 1 ≤ 2 * h * m + s.1 + 1 →
      2 * h * m + s.1 + 1 ≤ h * v → paMiniToVertex h (2 * h * m + s.1 + 1) = v :=
    fun v hv1 hv2 hl hr ↦ ((mem_paMiniVertices_iff h (2 * m + 2) {v} _).mp
      ((paMiniVertices_singleton hh ⟨hv1, hv2⟩).symm ▸ ⟨hl, hr⟩)).2
  split_ifs with hs
  · exact hmem (2 * m + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; nlinarith) (by nlinarith)
  · exact hmem (2 * m + 2) (by omega) le_rfl
      (by rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega]; nlinarith) (by nlinarith)

/-- Deterministic cut-edge lower bound along the sequential pair-greedy partition. -/
theorem edgesBetween_pairGreedyPartition_lower {h n : ℕ} (hh : 1 ≤ h) {r₀ : ℕ}
    (hr₀ : 2 * r₀ ≤ n) (A₀ : Set ℕ) (ω : PATrajectory (h * n)) :
    let A := pairGreedyPartition r₀ A₀ ω
    let B := Set.Icc 1 n \ A
    let hM₁ : h * (2 * r₀) ≤ h * n := Nat.mul_le_mul_left h hr₀
    let A₁ := A₀ ∩ Set.Icc 1 (2 * r₀)
    let B₁ := Set.Icc 1 (2 * r₀) \ A₁
    ((2 * h * r₀ : ℕ) : ℝ) -
        2 * ((paGraph h (2 * r₀) (paPrefixProj (h * (2 * r₀)) hM₁ ω)).edgesBetween A₁ B₁ : ℝ) +
        ∑ k ∈ Finset.Icc (r₀ + 1) (n / 2),
          (|pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) - (h : ℝ) ≤
      ((h * n : ℕ) : ℝ) - 2 * ((paGraph h n ω).edgesBetween A B : ℝ) := by
  classical
  intro A B hM₁ A₁ B₁
  let mA := paMiniVertices h n A
  let χ : ℕ → ℝ := fun u ↦ if u ∈ mA then 1 else -1
  let F : ℕ → ℝ := fun i ↦ if hi : i < h * n then χ (i + 1) * χ ((ω ⟨i, hi⟩).1 + 1) else 0
  rw [two_mul_edgesBetween_paGraph_eq_sum hh ω A]
  have hF_sum : (∑ t : Fin (h * n),
        (@ite ℝ (t.1 + 1 ∈ mA) (Classical.propDecidable _) 1 (-1)) *
        (@ite ℝ ((ω t).1 + 1 ∈ mA) (Classical.propDecidable _) 1 (-1))) =
      ∑ i ∈ Finset.range (h * n), F i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [F, t.2, ↓reduceDIte, χ]
  have hle1 : 2 * h * (n / 2) ≤ h * n := by nlinarith [Nat.mul_div_le n 2]
  have hle0 : 2 * h * r₀ ≤ 2 * h * (n / 2) := Nat.mul_le_mul_left (2 * h) (by omega)
  rw [hF_sum, ← Finset.sum_range_add_sum_Ico F hle1, ← Finset.sum_range_add_sum_Ico F hle0]
  have hpiece1 : ∑ i ∈ Finset.range (2 * h * r₀), F i =
      ((2 * h * r₀ : ℕ) : ℝ) -
        2 * ((paGraph h (2 * r₀) (paPrefixProj (h * (2 * r₀)) hM₁ ω)).edgesBetween A₁ B₁ : ℝ) := by
    let ω₁ := paPrefixProj (h * (2 * r₀)) hM₁ ω
    have hmem_iff : ∀ u ∈ Set.Icc 1 (h * (2 * r₀)),
        u ∈ mA ↔ u ∈ paMiniVertices h (2 * r₀) A₁ := fun u hu ↦ by
      have huv := paMiniToVertex_mem_Icc hh hu
      have hpref := mem_pairGreedyPrefix_iff_of_le (h := h) (n := n) (r₀ := r₀) (j := r₀)
        (k := n / 2) le_rfl (by omega) (by omega) A₀ ω huv.2
      rw [pairGreedyPrefix_of_le le_rfl] at hpref
      simp only [mA, A, A₁, mem_paMiniVertices_iff, Set.mem_Icc, pairGreedyPartition_def, hpref,
        Set.mem_inter_iff]
      exact ⟨fun ⟨_, hA, _⟩ ↦ ⟨hu, hA, huv⟩, fun ⟨_, hA, _⟩ ↦ ⟨⟨hu.1, hu.2.trans hM₁⟩, hA, huv⟩⟩
    rw [show B₁ = Set.Icc 1 (2 * r₀) \ A₁ from rfl, show 2 * h * r₀ = h * (2 * r₀) by ring]
    change ∑ i ∈ Finset.range (h * (2 * r₀)), F i = _
    rw [two_mul_edgesBetween_paGraph_eq_sum hh ω₁ A₁, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htM : t.1 < h * n := lt_of_lt_of_le t.2 hM₁
    have hω₁_eq : (ω₁ t).1 = (ω ⟨t.1, htM⟩).1 := by dsimp only [ω₁]; rw [paPrefixProj_apply]
    have haI : (ω ⟨t.1, htM⟩).1 + 1 ∈ Set.Icc 1 (h * (2 * r₀)) := by
      have hlt := (ω₁ t).2; rw [← hω₁_eq]; exact ⟨by omega, by omega⟩
    simp only [F, htM, ↓reduceDIte, χ, hmem_iff _ ⟨by omega, t.2⟩, hmem_iff _ haI, hω₁_eq]
  have hpiece3 : -(h : ℝ) ≤ ∑ i ∈ Finset.Ico (2 * h * (n / 2)) (h * n), F i := by
    have hcard : (Finset.Ico (2 * h * (n / 2)) (h * n)).card ≤ h := by
      rw [Nat.card_Ico, show h * n = 2 * h * (n / 2) + h * (n % 2) by
        calc h * n = h * (2 * (n / 2) + n % 2) := by rw [Nat.div_add_mod n 2]
          _ = 2 * h * (n / 2) + h * (n % 2) := by ring]
      have := Nat.mul_le_mul_left h (by have := Nat.mod_lt n two_pos; omega : n % 2 ≤ 1); omega
    calc -(h : ℝ) ≤ -((Finset.Ico (2 * h * (n / 2)) (h * n)).card : ℝ) := by
          have : ((Finset.Ico (2 * h * (n / 2)) (h * n)).card : ℝ) ≤ h := by exact_mod_cast hcard
          linarith
      _ = ∑ _i ∈ Finset.Ico (2 * h * (n / 2)) (h * n), (-1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.Ico (2 * h * (n / 2)) (h * n), F i := Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Ico] at hi; simp only [F, hi.2, ↓reduceDIte, χ]; split_ifs <;> norm_num
  have hpiece2 : ∑ k ∈ Finset.Icc (r₀ + 1) (n / 2),
        (|pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) ≤
      ∑ i ∈ Finset.Ico (2 * h * r₀) (2 * h * (n / 2)), F i := by
    rw [sum_Ico_two_mul_h h (by omega : r₀ ≤ n / 2) F]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_ge : r₀ ≤ m := by omega
    have hkn : 2 * (m + 1) ≤ n := by omega
    let M₀ := 2 * h * m
    have hM₀_le : M₀ + 2 * h ≤ h * n := block_le_mul (Nat.succ_pos m) hkn
    let Aprev := pairGreedyPrefix r₀ A₀ ω m; let Bprev := Set.Icc 1 (2 * m) \ Aprev
    let mAp := paMiniVertices h (2 * m) Aprev; let mBp := paMiniVertices h (2 * m) Bprev
    let L := pairGreedyBlockImb M₀ hM₀_le mAp mBp ω
    let σ : ℝ := if 0 ≤ L then 1 else -1
    have hL_abs : |L| = σ * L := by
      dsimp only [σ]; split_ifs with hL <;> [rw [abs_of_nonneg hL, one_mul];
        (rw [abs_of_neg (lt_of_not_ge hL)]; ring)]
    have hχ_step : ∀ s : Fin (2 * h), χ (M₀ + s.1 + 1) = σ * pairGreedySign h s := fun s ↦ by
      have hm_le : M₀ + s.1 + 1 ∈ Set.Icc 1 (h * n) := ⟨by omega, by have := s.2; omega⟩
      have hv_eq := paMiniToVertex_block_step (m := m) hh s
      have hv_A := mem_pairGreedyPrefix_iff_of_le (by omega : r₀ ≤ m + 1) hk_hi (by omega) A₀ ω
        (x := paMiniToVertex h (M₀ + s.1 + 1))
        (by dsimp [M₀]; split_ifs at hv_eq <;> rw [hv_eq] <;> omega)
      have hsub := pairGreedyPrefix_subset_Icc_of_ge hm_ge (by omega : 2 * m ≤ n) A₀ ω
      have hn1 : 2 * m + 1 ∉ Aprev := fun hm ↦ by have := (hsub hm).2; omega
      have hn2 : 2 * m + 2 ∉ Aprev := fun hm ↦ by have := (hsub hm).2; omega
      have hmemA : M₀ + s.1 + 1 ∈ mA ↔ (if s.1 < h then 0 ≤ L else L < 0) := by
        rw [mem_paMiniVertices_iff, and_iff_right hm_le]
        change paMiniToVertex h (M₀ + s.1 + 1) ∈ pairGreedyPrefix r₀ A₀ ω (n / 2) ↔ _
        rw [hv_A, pairGreedyPrefix_succ hm_ge hkn]; dsimp only [M₀] at hv_eq ⊢; rw [hv_eq]
        change (if s.1 < h then 2 * m + 1 else 2 * m + 2) ∈
            (if 0 ≤ L then insert (2 * m + 1) Aprev else insert (2 * m + 2) Aprev) ↔ _
        by_cases hs : s.1 < h <;> by_cases hL : 0 ≤ L
        · simp [hs, hL]
        · simp [hs, hL, hn1]
        · simp [hs, hL, not_lt_of_ge, hn2]
        · simp [hs, hL, lt_of_not_ge]
      dsimp only [χ, σ, pairGreedySign]
      by_cases hs : s.1 < h <;> by_cases hL : 0 ≤ L <;> simp [hmemA, hs, hL]
    have hstep_le : ∀ s : Fin (2 * h),
        σ * pairGreedySign h s * pairGreedyEta M₀ hM₀_le mAp mBp ω s -
          2 * (if M₀ < (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀_le⟩).1 + 1
            then (1 : ℝ) else 0) ≤ F (M₀ + s.1) := fun s ↦ by
      have htM : M₀ + s.1 < h * n := lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀_le
      set a := (ω ⟨M₀ + s.1, htM⟩).1 + 1
      rw [show F (M₀ + s.1) = χ (M₀ + s.1 + 1) * χ a by simp [F, htM, a], hχ_step s]
      change σ * pairGreedySign h s * (mAp.indicator (fun _ ↦ 1) a - mBp.indicator (fun _ ↦ 1) a) -
        2 * (if M₀ < a then (1 : ℝ) else 0) ≤ σ * pairGreedySign h s * χ a
      by_cases ha_old : a ≤ M₀
      · have ha_mem : a ∈ Set.Icc 1 (h * (2 * m)) := ⟨by omega, by dsimp [M₀] at ha_old; linarith⟩
        have ha_v : paMiniToVertex h a ≤ 2 * m := (paMiniToVertex_mem_Icc hh ha_mem).2
        have ha_A_iff : a ∈ mA ↔ a ∈ mAp := by
          have hpref := mem_pairGreedyPrefix_iff_of_le (h := h) (n := n) (r₀ := r₀)
            (k := n / 2) hm_ge (by omega) (by omega) A₀ ω ha_v
          simp only [mA, A, mAp, mem_paMiniVertices_iff, Set.mem_Icc, pairGreedyPartition_def,
            ha_mem.1, ha_mem.2, ha_mem.2.trans (by nlinarith : h * (2 * m) ≤ h * n),
            true_and, hpref]; rfl
        have ha_B_iff : a ∈ mBp ↔ a ∉ mAp := by
          simp only [mBp, mAp, mem_paMiniVertices_iff, ha_mem, true_and, Bprev, Set.mem_sdiff,
            Set.mem_Icc, (paMiniToVertex_mem_Icc hh ha_mem).1, ha_v]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, sub_zero]
        by_cases haA : a ∈ mAp
        · rw [Set.indicator_of_mem haA, Set.indicator_of_notMem (mt ha_B_iff.mp (not_not.mpr haA))]
          dsimp only [χ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha_A_iff.mpr haA) h]; ring_nf; rfl
        · rw [Set.indicator_of_notMem haA, Set.indicator_of_mem (ha_B_iff.mpr haA)]
          dsimp only [χ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (ha_A_iff.mp h) haA]; ring_nf; rfl
      · have hgt : M₀ < a := lt_of_not_ge ha_old
        have ha_nA : a ∉ mAp := fun hm ↦ by
          have := ((mem_paMiniVertices_iff _ _ _ _).mp hm).1.2; dsimp [M₀] at hgt; linarith
        have ha_nB : a ∉ mBp := fun hm ↦ by
          have := ((mem_paMiniVertices_iff _ _ _ _).mp hm).1.2; dsimp [M₀] at hgt; linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, Set.indicator_of_notMem ha_nA,
          Set.indicator_of_notMem ha_nB, sub_self, mul_zero, zero_sub, mul_one]
        dsimp only [σ, pairGreedySign, χ]; split_ifs <;> norm_num
    have hsum_step := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hstep_le s
    rw [Finset.sum_sub_distrib] at hsum_step
    have hsum_L : ∑ s : Fin (2 * h), σ * pairGreedySign h s * pairGreedyEta M₀ hM₀_le mAp mBp ω s =
        |L| := by
      rw [hL_abs]; dsimp only [L]; rw [pairGreedyBlockImb_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_rec : ∑ s : Fin (2 * h), 2 *
        (if M₀ < (ω ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀_le⟩).1 + 1
          then (1 : ℝ) else 0) = 2 * (pairGreedyBlockRecent M₀ hM₀_le ω : ℝ) := by
      rw [← Finset.mul_sum, pairGreedyBlockRecent_def, Finset.sum_boole]
    have hL_eq : pairGreedyStepImb r₀ A₀ ω (m + 1) = L := by
      simp only [pairGreedyStepImb, Nat.add_sub_cancel]
      exact dite_eq_left_of_eq_true (eq_true ⟨hkn, Nat.succ_pos m⟩)
    have hrec_eq : pairGreedyRecentCount ω (m + 1) = pairGreedyBlockRecent M₀ hM₀_le ω := by
      simp only [pairGreedyRecentCount, Nat.add_sub_cancel]
      exact dite_eq_left_of_eq_true (eq_true ⟨hkn, Nat.succ_pos m⟩)
    rw [Nat.add_sub_cancel, hL_eq, hrec_eq, ← hsum_L, ← hsum_rec]; exact hsum_step
  rw [← hpiece1]; linarith [hpiece2, hpiece3]

end CutAccounting

/-! ### Conditional fourth-moment anti-concentration and pair-level Azuma–Hoeffding bound -/

section BlockAntiConcentration

private noncomputable def stepWeightSum (t : ℕ) (ω₀ : PATrajectory t) (U : Set ℕ) : ℝ :=
  ∑ a : Fin (t + 1), U.indicator (fun _ ↦ (paStepWeight t ω₀ a : ℝ)) (a.1 + 1)

private lemma paley_sq_le_abs_add_fourth {x t : ℝ} (ht : 0 < t) :
    x ^ 2 ≤ t * |x| + x ^ 4 / t ^ 2 := by
  by_cases hxt : |x| ≤ t
  · nlinarith [sq_abs x, mul_le_mul_of_nonneg_left hxt (abs_nonneg x),
      show 0 ≤ x ^ 4 / t ^ 2 by positivity]
  · have h2 : t ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ht.le (le_of_not_ge hxt) 2
    have hdiv : x ^ 2 ≤ x ^ 4 / t ^ 2 := (le_div_iff₀ (sq_pos_of_pos ht)).mpr
      (by rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg x))
    linarith [mul_nonneg ht.le (abs_nonneg x)]

private lemma abs_indicator_sub_le_one {α : Type*} (A B : Set α) (hAB : Disjoint A B) (x : α) :
    |A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hA : x ∈ A
  · simp [hA, Set.disjoint_left.mp hAB hA]
  · by_cases hB : x ∈ B <;> simp [hA, hB]

private lemma stepWeightSum_bounds {M₀ M : ℕ} (hM₀ : M₀ ≤ M) {U : Set ℕ}
    (hU : U ⊆ Set.Icc 1 M₀) (ω₀ : PATrajectory M) :
    ((paTree M₀ (paPrefixProj M₀ hM₀ ω₀)).volume U : ℝ) ≤ stepWeightSum M ω₀ U ∧
      stepWeightSum M ω₀ U ≤
        ((paTree M₀ (paPrefixProj M₀ hM₀ ω₀)).volume U : ℝ) + ((M - M₀ : ℕ) : ℝ) := by
  classical
  have hsum_eq : ∀ (m : ℕ) (hm : M₀ ≤ m) (ω : PATrajectory m),
      stepWeightSum m ω U = ((paTree m ω).volume U : ℝ) := fun m hm ω ↦ by
    have h1 := sum_paStepWeight_indicator_prefixSet m ω U
    rwa [prefixSet_eq_self_of_subset (hU.trans (Set.Icc_subset_Icc_right hm))] at h1
  rw [hsum_eq M hM₀ ω₀]
  induction M, hM₀ using Nat.le_induction with
  | base => rw [paPrefixProj_refl, Nat.sub_self]; simp
  | succ m hm ih =>
    obtain ⟨ih1, ih2⟩ := ih (paPrefixProj m (Nat.le_succ m) ω₀)
    rw [paPrefixProj_trans hm (Nat.le_succ m) ω₀] at ih1 ih2
    have hU' : U = U ∩ Set.Icc 1 (m + 1) :=
      (Set.inter_eq_left.mpr (hU.trans (Set.Icc_subset_Icc_right (by omega)))).symm
    have hU'' : U = U ∩ Set.Icc 1 m :=
      (Set.inter_eq_left.mpr (hU.trans (Set.Icc_subset_Icc_right hm))).symm
    have hnot : m + 1 ∉ U := fun h ↦ by have := (hU h).2; omega
    have hstep : ((paTree (m + 1) ω₀).volume U : ℝ) =
        ((paTree m (paPrefixProj m (Nat.le_succ m) ω₀)).volume U : ℝ) +
          if (ω₀ ⟨m, Nat.lt_succ_self m⟩).1 + 1 ∈ U then 1 else 0 := by
      conv_lhs => rw [← paTrajectoryExtend_prefixProj_last ω₀, hU']
      rw [volume_paTree_extend, ← hU'']
      by_cases h : (ω₀ ⟨m, Nat.lt_succ_self m⟩).1 + 1 ∈ U
      · simp [hnot, h, show (ω₀ ⟨m, Nat.lt_succ_self m⟩).1 + 1 ∈ U ∩ Set.Icc 1 (m + 1) from
          ⟨h, by omega, by have := (ω₀ ⟨m, Nat.lt_succ_self m⟩).2; omega⟩]
      · simp [hnot, h, show (ω₀ ⟨m, Nat.lt_succ_self m⟩).1 + 1 ∉ U ∩ Set.Icc 1 (m + 1) from
          fun hm ↦ h hm.1]
    rw [hstep, show m + 1 - M₀ = m - M₀ + 1 by omega, Nat.cast_add, Nat.cast_one]
    split_ifs <;> constructor <;> linarith

private lemma sum_paStepWeight_gt_le {M₀ M : ℕ} (hM₀ : M₀ ≤ M) (ω₀ : PATrajectory M) :
    ∑ a : Fin (M + 1), (if M₀ < a.1 + 1 then (paStepWeight M ω₀ a : ℝ) else 0) ≤
      2 * ((M - M₀ : ℕ) : ℝ) + 1 := by
  have hcompl : stepWeightSum M ω₀ (Set.Icc 1 M₀) +
      ∑ a : Fin (M + 1), (if M₀ < a.1 + 1 then (paStepWeight M ω₀ a : ℝ) else 0) =
      2 * (M : ℝ) + 1 := by
    dsimp only [stepWeightSum]
    rw [← Finset.sum_add_distrib, ← show ∑ a : Fin (M + 1), (paStepWeight M ω₀ a : ℝ) =
      2 * (M : ℝ) + 1 from by exact_mod_cast sum_paStepWeight M ω₀]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha := a.2; by_cases h : a.1 + 1 ≤ M₀
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by omega, h⟩),
        ite_eq_right_iff.mpr fun hlt ↦ by omega, add_zero]
    · rw [Set.indicator_of_notMem fun hm ↦ h (Set.mem_Icc.mp hm).2,
        ite_eq_left_iff.mpr fun hlt ↦ absurd (by omega) hlt, zero_add]
  have hvol_le :
      ((paTree M₀ (paPrefixProj M₀ hM₀ ω₀)).volume (Set.Icc 1 M₀) : ℝ) = 2 * (M₀ : ℝ) := by
    rw [← vertexSet_paTree M₀ _, ← Graph.graphVolume_def, graphVolume_paTree]; push_cast; rfl
  have h1 := (stepWeightSum_bounds hM₀ (Set.Subset.refl _) ω₀).1
  rw [hvol_le] at h1; rw [Nat.cast_sub hM₀]; linarith

private lemma pa_ce_add {M t : ℕ} (f g : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ f ω + g ω | paFiltration M t] =
      fun ω ↦ (paTreeMeasure M)[f | paFiltration M t] ω +
        (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_add Integrable.of_finite Integrable.of_finite _)

private lemma pa_ce_sub {M t : ℕ} (f g : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ f ω - g ω | paFiltration M t] =
      fun ω ↦ (paTreeMeasure M)[f | paFiltration M t] ω -
        (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_sub Integrable.of_finite Integrable.of_finite _)

private lemma pa_ce_smul {M t : ℕ} (c : ℝ) (f : PATrajectory M → ℝ) :
    (paTreeMeasure M)[fun ω ↦ c * f ω | paFiltration M t] =
      fun ω ↦ c * (paTreeMeasure M)[f | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp (condExp_smul c f _)

private lemma pa_ce_mono {M t : ℕ} {f g : PATrajectory M → ℝ} (hfg : ∀ ω, f ω ≤ g ω) (ω) :
    (paTreeMeasure M)[f | paFiltration M t] ω ≤ (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyLE_paTreeMeasure_iff.mp
    (condExp_mono Integrable.of_finite Integrable.of_finite (Eventually.of_forall hfg)) ω

private lemma pa_ce_abs_le {M : ℕ} {m : MeasurableSpace (PATrajectory M)}
    (hm : m ≤ MeasurableSpace.pi) {f : PATrajectory M → ℝ} {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) (ω : PATrajectory M) : |(paTreeMeasure M)[f | m] ω| ≤ B :=
  abs_le.mpr ⟨(congrFun (condExp_const hm (-B)) ω).symm.trans_le
      ((eventuallyLE_paTreeMeasure_iff.mp (condExp_mono (m := m) Integrable.of_finite
        Integrable.of_finite (Eventually.of_forall fun ω' ↦ (abs_le.mp (hB ω')).1))) ω),
    ((eventuallyLE_paTreeMeasure_iff.mp (condExp_mono (m := m) Integrable.of_finite
      Integrable.of_finite (Eventually.of_forall fun ω' ↦ (abs_le.mp (hB ω')).2))) ω).trans_eq
      (congrFun (condExp_const hm B) ω)⟩

private lemma pa_ce_pull_mul {M t : ℕ} {f g : PATrajectory M → ℝ}
    (hf : StronglyMeasurable[paFiltration M t] f) :
    (paTreeMeasure M)[fun ω ↦ f ω * g ω | paFiltration M t] =
      fun ω ↦ f ω * (paTreeMeasure M)[g | paFiltration M t] ω :=
  eventuallyEq_paTreeMeasure_iff.mp <|
    condExp_mul_of_stronglyMeasurable_left hf Integrable.of_finite Integrable.of_finite

private lemma pa_ce_nest {M t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (f : PATrajectory M → ℝ) :
    (paTreeMeasure M)[(paTreeMeasure M)[f | paFiltration M t₂] | paFiltration M t₁] =
      (paTreeMeasure M)[f | paFiltration M t₁] :=
  eventuallyEq_paTreeMeasure_iff.mp <|
    condExp_condExp_of_le ((paFiltration M).mono h) ((paFiltration M).le _)

/-- One-step Markov conditional expectation for an observable depending on the `t`-prefix and the
`(t + 1)`-st attachment target. -/
theorem condExp_step_target {M t : ℕ} (ht : t + 1 ≤ M) (f : PATrajectory t → ℕ → ℝ) :
    (paTreeMeasure M)[fun ω ↦ f (paPrefixProj t (Nat.le_of_succ_le ht) ω)
        ((ω ⟨t, ht⟩).1 + 1) | paFiltration M t] = fun ω ↦
      let ω₀ := paPrefixProj t (Nat.le_of_succ_le ht) ω
      ∑ a : Fin (t + 1), ((paStepWeight t ω₀ a : ℝ) / (2 * (t : ℝ) + 1)) * f ω₀ (a.1 + 1) := by
  let g₁ : PATrajectory (t + 1) → ℝ := fun ω₁ ↦
    f (paPrefixProj t (Nat.le_succ t) ω₁) ((ω₁ ⟨t, Nat.lt_succ_self t⟩).1 + 1)
  have hfn : (fun ω ↦ f (paPrefixProj t (Nat.le_of_succ_le ht) ω) ((ω ⟨t, ht⟩).1 + 1)) =
      fun ω ↦ g₁ (paPrefixProj (t + 1) ht ω) := by
    ext ω; simp [g₁, paPrefixProj_trans (Nat.le_succ t) ht ω, paPrefixProj_apply]
  rw [hfn, condExp_paFiltration_succ ht g₁]; ext ω
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp [g₁, paPrefixProj_paTrajectoryExtend, paTrajectoryExtend_last]

/-- Any real-valued observable determined by `paPrefixProj t ht` is strongly measurable with
respect to `paFiltration M t`. -/
theorem stronglyMeasurable_paFiltration_of_prefixProj {M t : ℕ} (ht : t ≤ M)
    {f : PATrajectory M → ℝ}
    (hf : ∀ ω₁ ω₂, paPrefixProj t ht ω₁ = paPrefixProj t ht ω₂ → f ω₁ = f ω₂) :
    StronglyMeasurable[paFiltration M t] f := by
  let lift : PATrajectory t → PATrajectory M := fun ω₀ i ↦
    if hi : i.1 < t then ω₀ ⟨i.1, hi⟩ else ⟨0, Nat.succ_pos i.1⟩
  have hfn : f = fun ω ↦ f (lift (paPrefixProj t ht ω)) := by
    ext ω; refine hf _ _ (funext fun i ↦ Fin.ext ?_); simp [lift, paPrefixProj_apply, i.2]
  rw [hfn]; exact stronglyMeasurable_paFiltration_comp_prefixProj ht (fun ω₀ ↦ f (lift ω₀))

private lemma condExp_block_fourth_moment_bound {M₀ M h : ℕ} (hh : 1 ≤ h)
    (X : Fin (2 * h) → PATrajectory M → ℝ)
    (hmeas : ∀ s : Fin (2 * h), StronglyMeasurable[paFiltration M (M₀ + s.1 + 1)] (X s))
    (hm_zero : ∀ s : Fin (2 * h), (paTreeMeasure M)[X s | paFiltration M (M₀ + s.1)] = 0)
    (hbd : ∀ s : Fin (2 * h), ∀ ω, |X s ω| ≤ 2) :
    ∀ ω, (paTreeMeasure M)[fun ω' ↦ (∑ s : Fin (2 * h), X s ω') ^ 2 | paFiltration M M₀] ω =
        ∑ s : Fin (2 * h), (paTreeMeasure M)[fun ω' ↦ X s ω' ^ 2 | paFiltration M M₀] ω ∧
      (paTreeMeasure M)[fun ω' ↦ (∑ s : Fin (2 * h), X s ω') ^ 4 | paFiltration M M₀] ω ≤
        944 * (h : ℝ) ^ 2 := by
  let X' : ℕ → PATrajectory M → ℝ := fun j ω ↦ if hj : j < 2 * h then X ⟨j, hj⟩ ω else 0
  let S : ℕ → PATrajectory M → ℝ := fun j ω ↦ ∑ i ∈ Finset.range j, X' i ω
  have hS_full : S (2 * h) = fun ω ↦ ∑ s : Fin (2 * h), X s ω := by
    ext ω; simp only [S, ← Fin.sum_univ_eq_sum_range, X', Fin.isLt, ↓reduceDIte]
  have hS_succ : ∀ (j : ℕ) (hj : j < 2 * h), S (j + 1) = fun ω ↦ S j ω + X ⟨j, hj⟩ ω := by
    intro j hj; ext ω; simp [S, Finset.sum_range_succ, X', hj]
  have hS_meas : ∀ j, StronglyMeasurable[paFiltration M (M₀ + j)] (S j) := fun j ↦ by
    rw [show S j = ∑ i ∈ Finset.range j, X' i by ext; simp [S]]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    by_cases hlt : i < 2 * h
    · simp only [X', hlt, ↓reduceDIte]
      have hile : M₀ + i + 1 ≤ M₀ + j := by have := Finset.mem_range.mp hi; omega
      exact (hmeas ⟨i, hlt⟩).mono ((paFiltration M).mono hile)
    · simp only [X', hlt, ↓reduceDIte]; exact stronglyMeasurable_zero
  have hS_pull : ∀ (j : ℕ) (hj : j < 2 * h) (p : ℕ) (c : ℝ),
      (paTreeMeasure M)[fun ω ↦ c * (S j ω ^ p * X ⟨j, hj⟩ ω) | paFiltration M M₀] = 0 := by
    intro j hj p c
    have h0 : (paTreeMeasure M)[fun ω ↦ S j ω ^ p * X ⟨j, hj⟩ ω | paFiltration M (M₀ + j)] = 0 := by
      change (paTreeMeasure M)[fun ω ↦ (S j ^ p) ω * X ⟨j, hj⟩ ω | paFiltration M (M₀ + j)] = 0
      rw [pa_ce_pull_mul ((hS_meas j).pow p), hm_zero ⟨j, hj⟩]; ext ω; simp
    rw [← pa_ce_nest (Nat.le_add_right M₀ j), pa_ce_smul, h0]; ext ω; simp
  have hS_sq_sum : ∀ j ≤ 2 * h,
      (paTreeMeasure M)[fun ω ↦ S j ω ^ 2 | paFiltration M M₀] = fun ω ↦
        ∑ i ∈ Finset.range j, (paTreeMeasure M)[fun ω' ↦ X' i ω' ^ 2 | paFiltration M M₀] ω := by
    intro j hj; induction j with
    | zero => ext ω; simp [S]
    | succ j ih =>
      rw [show (fun ω ↦ S (j + 1) ω ^ 2) = fun ω ↦
          (S j ω ^ 2 + 2 * (S j ω ^ 1 * X ⟨j, hj⟩ ω)) + X ⟨j, hj⟩ ω ^ 2 by
        ext ω; rw [hS_succ j hj]; ring, pa_ce_add, pa_ce_add, hS_pull j hj 1 2, ih (by omega)]
      ext ω; simp only [Pi.zero_apply, add_zero, Finset.sum_range_succ]
      congr 1
      have hX_eq : (fun ω' ↦ X ⟨j, hj⟩ ω' ^ 2) = fun ω' ↦ X' j ω' ^ 2 := by
        ext ω'; dsimp only [X']; rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_of_succ_le hj))]
      rw [hX_eq]
  have hS_sq_le : ∀ j ≤ 2 * h, ∀ ω,
      (paTreeMeasure M)[fun ω' ↦ S j ω' ^ 2 | paFiltration M M₀] ω ≤ 8 * (h : ℝ) := fun j hj ω ↦ by
    rw [hS_sq_sum j hj]
    calc ∑ i ∈ Finset.range j, (paTreeMeasure M)[fun ω' ↦ X' i ω' ^ 2 | paFiltration M M₀] ω
        ≤ ∑ _i ∈ Finset.range j, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ (pa_ce_mono (fun ω' ↦ by
          by_cases hi : i < 2 * h
          · have hbi := hbd ⟨i, hi⟩ ω'; rw [abs_le] at hbi
            simp only [X', hi, ↓reduceDIte]; nlinarith
          · simp [X', hi]) ω).trans_eq (congrFun (condExp_const ((paFiltration M).le M₀) 4) ω)
      _ ≤ 8 * (h : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          nlinarith [show (j : ℝ) ≤ 2 * (h : ℝ) by exact_mod_cast hj]
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hS_fourth_le : ∀ j ≤ 2 * h, ∀ ω,
      (paTreeMeasure M)[fun ω' ↦ S j ω' ^ 4 | paFiltration M M₀] ω ≤
        472 * (j : ℝ) * (h : ℝ) := fun j hj ω ↦ by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have h4_le : ∀ ω', S (j + 1) ω' ^ 4 ≤ ((S j ω' ^ 4 + 4 * (S j ω' ^ 3 * X ⟨j, hj⟩ ω')) +
          (24 + 1 / (h : ℝ)) * S j ω' ^ 2) + (256 * (h : ℝ) + 16) := fun ω' ↦ by
        rw [hS_succ j hj]; dsimp only
        have hx := hbd ⟨j, hj⟩ ω'
        have hx2 : X ⟨j, hj⟩ ω' ^ 2 ≤ 4 := by rw [abs_le] at hx; nlinarith
        have hx3 : |X ⟨j, hj⟩ ω' ^ 3| ≤ 8 := by
          rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans_eq (by norm_num)
        have hx4 : X ⟨j, hj⟩ ω' ^ 4 ≤ 16 := by nlinarith [sq_nonneg (X ⟨j, hj⟩ ω' ^ 2)]
        have ham : 4 * S j ω' * X ⟨j, hj⟩ ω' ^ 3 ≤ S j ω' ^ 2 / (h : ℝ) + 256 * (h : ℝ) := by
          have h1 : 4 * S j ω' * X ⟨j, hj⟩ ω' ^ 3 ≤ 32 * |S j ω'| := by
            have := mul_le_mul_of_nonneg_left hx3 (by positivity : 0 ≤ 4 * |S j ω'|)
            linarith [le_abs_self (4 * S j ω' * X ⟨j, hj⟩ ω' ^ 3),
              show |4 * S j ω' * X ⟨j, hj⟩ ω' ^ 3| = 4 * |S j ω'| * |X ⟨j, hj⟩ ω' ^ 3| by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]]
          rw [show S j ω' ^ 2 / (h : ℝ) + 256 * (h : ℝ) = (S j ω' ^ 2 + 256 * (h : ℝ) ^ 2) / h by
            field_simp [hh_pos.ne']]
          exact h1.trans ((le_div_iff₀ hh_pos).mpr
            (by nlinarith [sq_nonneg (|S j ω'| - 16 * (h : ℝ)), sq_abs (S j ω')]))
        nlinarith [sq_nonneg (S j ω'), show (S j ω' + X ⟨j, hj⟩ ω') ^ 4 =
          S j ω' ^ 4 + 4 * (S j ω' ^ 3 * X ⟨j, hj⟩ ω') + 6 * S j ω' ^ 2 * X ⟨j, hj⟩ ω' ^ 2 +
            4 * S j ω' * X ⟨j, hj⟩ ω' ^ 3 + X ⟨j, hj⟩ ω' ^ 4 by ring,
          show (24 + 1 / (h : ℝ)) * S j ω' ^ 2 = 24 * S j ω' ^ 2 + S j ω' ^ 2 / (h : ℝ) by ring]
      have hce := pa_ce_mono (t := M₀) h4_le ω
      rw [pa_ce_add, pa_ce_add, pa_ce_add, hS_pull j hj 3 4, pa_ce_smul,
        condExp_const ((paFiltration M).le M₀)] at hce
      have hprod_le : (24 + 1 / (h : ℝ)) *
          (paTreeMeasure M)[fun ω' ↦ S j ω' ^ 2 | paFiltration M M₀] ω ≤ 192 * (h : ℝ) + 8 :=
        (mul_le_mul_of_nonneg_left (hS_sq_le j (Nat.le_of_succ_le hj) ω) (by positivity)).trans_eq
          (by field_simp [hh_pos.ne']; ring)
      have ih' := ih (by omega); have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
      simp only [Pi.zero_apply, add_zero] at hce; push_cast; linarith
  intro ω; refine ⟨?_, ?_⟩
  · have heq := congrArg (fun f ↦ f ω) (hS_sq_sum (2 * h) le_rfl)
    rw [hS_full] at heq; dsimp only at heq; rw [heq, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [X']
  · have h4 := hS_fourth_le (2 * h) le_rfl ω; rw [hS_full] at h4; push_cast at h4; linarith

private lemma block_eta_condExp {h M M₀ : ℕ} (hM₀ : M₀ + 2 * h ≤ M)
    (mA mB : PATrajectory M₀ → Set ℕ) (s : Fin (2 * h)) :
    let hM₀M : M₀ ≤ M := by omega
    let η : PATrajectory M → ℝ := fun ω' ↦
      pairGreedyEta M₀ hM₀ (mA (paPrefixProj M₀ hM₀M ω')) (mB (paPrefixProj M₀ hM₀M ω')) ω' s
    StronglyMeasurable[paFiltration M (M₀ + s.1 + 1)] η ∧
      (paTreeMeasure M)[η | paFiltration M (M₀ + s.1)] = fun ω' ↦
        (stepWeightSum (M₀ + s.1) (paPrefixProj (M₀ + s.1) (by omega) ω')
            (mA (paPrefixProj M₀ hM₀M ω')) -
          stepWeightSum (M₀ + s.1) (paPrefixProj (M₀ + s.1) (by omega) ω')
            (mB (paPrefixProj M₀ hM₀M ω'))) /
          (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) := by
  intro hM₀M η
  have hs1 : M₀ + s.1 + 1 ≤ M := by omega
  let f₀ : PATrajectory (M₀ + s.1) → ℕ → ℝ := fun ω₀ x ↦
    (mA (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀)).indicator (fun _ ↦ (1 : ℝ)) x -
      (mB (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀)).indicator (fun _ ↦ (1 : ℝ)) x
  have hfn : η = fun ω' ↦
      f₀ (paPrefixProj (M₀ + s.1) (Nat.le_of_succ_le hs1) ω') ((ω' ⟨M₀ + s.1, hs1⟩).1 + 1) := by
    ext ω'; simp only [η, f₀, pairGreedyEta_def, paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω']
  refine ⟨stronglyMeasurable_paFiltration_of_prefixProj hs1 (fun ω₁ ω₂ hpref ↦ ?_), ?_⟩
  · have ha : (ω₁ ⟨M₀ + s.1, hs1⟩).1 = (ω₂ ⟨M₀ + s.1, hs1⟩).1 := by
      simpa only [paPrefixProj_apply] using
        congrArg Fin.val (congrFun hpref ⟨M₀ + s.1, Nat.lt_succ_self (M₀ + s.1)⟩)
    have h0 : paPrefixProj M₀ hM₀M ω₁ = paPrefixProj M₀ hM₀M ω₂ := by
      rw [← paPrefixProj_trans (by omega : M₀ ≤ M₀ + s.1 + 1) hs1 ω₁,
        ← paPrefixProj_trans (by omega : M₀ ≤ M₀ + s.1 + 1) hs1 ω₂, hpref]
    simp [η, pairGreedyEta_def, ha, h0]
  · rw [hfn, condExp_step_target hs1 f₀]; ext ω'
    simp only [f₀, stepWeightSum, paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω',
      sub_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    classical
    by_cases hA : a.1 + 1 ∈ mA (paPrefixProj M₀ hM₀M ω') <;>
      by_cases hB : a.1 + 1 ∈ mB (paPrefixProj M₀ hM₀M ω') <;>
      simp [hA, hB, div_eq_mul_inv]

private lemma block_step_sq_lower {h M M₀ : ℕ} (hh : 1 ≤ h) (hM₀ : M₀ + 2 * h ≤ M)
    (hM₀_big : 6400 * h ^ 2 ≤ M₀) (mA mB : PATrajectory M₀ → Set ℕ)
    (hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀) (hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀)
    (hdisj : ∀ ω₀, Disjoint (mA ω₀) (mB ω₀)) (s : Fin (2 * h)) (ω' : PATrajectory M)
    (hvolA : (M₀ : ℝ) / 3 ≤ ((paTree M₀ (paPrefixProj M₀ (by omega) ω')).volume
      (mA (paPrefixProj M₀ (by omega) ω')) : ℝ))
    (hvolB : (M₀ : ℝ) / 3 ≤ ((paTree M₀ (paPrefixProj M₀ (by omega) ω')).volume
      (mB (paPrefixProj M₀ (by omega) ω')) : ℝ)) :
    let hM₀M : M₀ ≤ M := by omega
    let η : PATrajectory M → ℝ := fun ω'' ↦
      pairGreedyEta M₀ hM₀ (mA (paPrefixProj M₀ hM₀M ω'')) (mB (paPrefixProj M₀ hM₀M ω'')) ω'' s
    let m : PATrajectory M → ℝ :=
      fun ω'' ↦ pairGreedySign h s * (paTreeMeasure M)[η | paFiltration M (M₀ + s.1)] ω''
    1 / 4 ≤ (paTreeMeasure M)[fun ω'' ↦ (pairGreedySign h s * η ω'' - m ω'') ^ 2 |
      paFiltration M (M₀ + s.1)] ω' := by
  intro hM₀M η m
  have hs1 : M₀ + s.1 + 1 ≤ M := by omega
  let ms_fun : PATrajectory (M₀ + s.1) → ℝ := fun ω₀ ↦ pairGreedySign h s *
    ((stepWeightSum (M₀ + s.1) ω₀ (mA (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀)) -
      stepWeightSum (M₀ + s.1) ω₀ (mB (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀))) /
      (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1))
  have hm_eq : ∀ ω'', m ω'' = ms_fun (paPrefixProj (M₀ + s.1) (Nat.le_of_succ_le hs1) ω'') := by
    intro ω''; dsimp only [m, ms_fun]; rw [(block_eta_condExp hM₀ mA mB s).2]
    simp only [paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω'']
  let g₀ : PATrajectory (M₀ + s.1) → ℕ → ℝ := fun ω₀ x ↦ (pairGreedySign h s *
    ((mA (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀)).indicator (fun _ ↦ (1 : ℝ)) x -
      (mB (paPrefixProj M₀ (Nat.le_add_right M₀ s.1) ω₀)).indicator (fun _ ↦ (1 : ℝ)) x) -
    ms_fun ω₀) ^ 2
  have hsq_fn : (fun ω'' ↦ (pairGreedySign h s * η ω'' - m ω'') ^ 2) = fun ω'' ↦
      g₀ (paPrefixProj (M₀ + s.1) (Nat.le_of_succ_le hs1) ω'') ((ω'' ⟨M₀ + s.1, hs1⟩).1 + 1) := by
    ext ω''; rw [hm_eq]; simp only [g₀, η, pairGreedyEta_def, paPrefixProj_trans]
  rw [hsq_fn, condExp_step_target hs1 g₀]
  set ω₁ := paPrefixProj (M₀ + s.1) (Nat.le_of_succ_le hs1) ω'
  let mA' := mA (paPrefixProj M₀ hM₀M ω'); let mB' := mB (paPrefixProj M₀ hM₀M ω')
  have hden_pos : (0 : ℝ) < 2 * ((M₀ + s.1 : ℕ) : ℝ) + 1 := by positivity
  have hden_le : 2 * ((M₀ + s.1 : ℕ) : ℝ) + 1 ≤ 8 / 3 * (M₀ : ℝ) := by
    have : (s.1 : ℝ) < 2 * (h : ℝ) := by exact_mod_cast s.2
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have : (6400 : ℝ) * (h : ℝ) ^ 2 ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_big
    push_cast; nlinarith
  have hvolA' := (stepWeightSum_bounds (Nat.le_add_right M₀ s.1) (hmA_sub (paPrefixProj M₀ hM₀M ω'))
    ω₁).1
  have hvolB' := (stepWeightSum_bounds (Nat.le_add_right M₀ s.1) (hmB_sub (paPrefixProj M₀ hM₀M ω'))
    ω₁).1
  rw [paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω'] at hvolA' hvolB'
  have hpA : 1 / 8 ≤ stepWeightSum (M₀ + s.1) ω₁ mA' / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  have hpB : 1 / 8 ≤ stepWeightSum (M₀ + s.1) ω₁ mB' / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  have hsum_lower :
      (stepWeightSum (M₀ + s.1) ω₁ mA' / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)) *
        (pairGreedySign h s - m ω') ^ 2 +
      (stepWeightSum (M₀ + s.1) ω₁ mB' / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)) *
        (-pairGreedySign h s - m ω') ^ 2 ≤
      ∑ a : Fin (M₀ + s.1 + 1),
        ((paStepWeight (M₀ + s.1) ω₁ a : ℝ) / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)) *
          g₀ ω₁ (a.1 + 1) := by
    dsimp only [stepWeightSum]
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    dsimp only [g₀]; rw [paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω', ← hm_eq ω']
    classical
    by_cases haA : a.1 + 1 ∈ mA'
    · simp only [mA', mB', Set.indicator_of_mem haA,
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj _) haA), sub_zero, zero_div,
        zero_mul, add_zero, mul_one]; rfl
    · by_cases haB : a.1 + 1 ∈ mB'
      · simp only [mA', mB', Set.indicator_of_notMem haA, Set.indicator_of_mem haB,
          zero_div, zero_mul, zero_add, zero_sub, mul_neg, mul_one]; rfl
      · simp only [mA', mB', Set.indicator_of_notMem haA, Set.indicator_of_notMem haB,
          zero_div, zero_mul, add_zero, sub_zero, mul_zero]; positivity
  have hsign_sq : pairGreedySign h s ^ 2 = 1 := by
    dsimp only [pairGreedySign]; split_ifs <;> norm_num
  exact (by nlinarith [sq_nonneg (m ω')] : 1 / 4 ≤ (1 / 8 : ℝ) * (pairGreedySign h s - m ω') ^ 2 +
      (1 / 8 : ℝ) * (-pairGreedySign h s - m ω') ^ 2).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hpA (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hpB (sq_nonneg _))).trans hsum_lower)

private lemma block_drift_sum_le {h M M₀ : ℕ} (hM₀ : M₀ + 2 * h ≤ M) (hM₀_pos : 0 < M₀)
    (mA mB : PATrajectory M₀ → Set ℕ)
    (hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀) (hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀)
    (ω' : PATrajectory M) :
    let hM₀M : M₀ ≤ M := by omega
    |∑ s : Fin (2 * h), pairGreedySign h s *
        (paTreeMeasure M)[fun ω'' ↦ pairGreedyEta M₀ hM₀ (mA (paPrefixProj M₀ hM₀M ω''))
          (mB (paPrefixProj M₀ hM₀M ω'')) ω'' s | paFiltration M (M₀ + s.1)] ω'| ≤
      6 * (h : ℝ) ^ 2 / (M₀ : ℝ) := by
  intro hM₀M
  have hM₀_real : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
  let mA' := mA (paPrefixProj M₀ hM₀M ω'); let mB' := mB (paPrefixProj M₀ hM₀M ω')
  let VA₀ : ℝ := ((paTree M₀ (paPrefixProj M₀ hM₀M ω')).volume mA' : ℝ)
  let VB₀ : ℝ := ((paTree M₀ (paPrefixProj M₀ hM₀M ω')).volume mB' : ℝ)
  let D₀ : ℝ := (VA₀ - VB₀) / (2 * (M₀ : ℝ) + 1)
  have hzero : ∑ s : Fin (2 * h), pairGreedySign h s * D₀ = 0 := by
    rw [← Finset.sum_mul, sum_pairGreedySign, zero_mul]
  let m : Fin (2 * h) → ℝ := fun s ↦ pairGreedySign h s *
    (paTreeMeasure M)[fun ω'' ↦ pairGreedyEta M₀ hM₀ (mA (paPrefixProj M₀ hM₀M ω''))
      (mB (paPrefixProj M₀ hM₀M ω'')) ω'' s | paFiltration M (M₀ + s.1)] ω'
  have hterm : ∀ s : Fin (2 * h), |m s - pairGreedySign h s * D₀| ≤ 3 * (h : ℝ) / (M₀ : ℝ) := by
    intro s; dsimp only [m]
    rw [← mul_sub, abs_mul,
      show |pairGreedySign h s| = 1 by dsimp [pairGreedySign]; split_ifs <;> norm_num,
      one_mul, (block_eta_condExp hM₀ mA mB s).2]; dsimp only
    set ω₁ := paPrefixProj (M₀ + s.1) (by omega) ω'
    have hden_pos : (0 : ℝ) < 2 * ((M₀ + s.1 : ℕ) : ℝ) + 1 := by positivity
    have hden₀_pos : (0 : ℝ) < 2 * (M₀ : ℝ) + 1 := by positivity
    let VA := stepWeightSum (M₀ + s.1) ω₁ mA'; let VB := stepWeightSum (M₀ + s.1) ω₁ mB'
    obtain ⟨hA_lo, hA_hi⟩ := stepWeightSum_bounds (Nat.le_add_right M₀ s.1) (hmA_sub _) ω₁
    obtain ⟨hB_lo, hB_hi⟩ := stepWeightSum_bounds (Nat.le_add_right M₀ s.1) (hmB_sub _) ω₁
    rw [paPrefixProj_trans (Nat.le_add_right M₀ s.1) _ ω'] at hA_lo hA_hi hB_lo hB_hi
    have hs_le : ((M₀ + s.1 - M₀ : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
      rw [Nat.add_sub_cancel_left]; exact_mod_cast s.2.le
    have hdiff_num : |VA - VB - (VA₀ - VB₀)| ≤ 2 * (h : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hnum0_bd : |VA₀ - VB₀| ≤ 2 * (M₀ : ℝ) := by
      have hA0 : VA₀ ≤ 2 * (M₀ : ℝ) := (Nat.cast_le.mpr (((paTree M₀ _).volume_le_graphVolume
        mA').trans_eq (graphVolume_paTree M₀ _))).trans_eq (by push_cast; rfl)
      have hB0 : VB₀ ≤ 2 * (M₀ : ℝ) := (Nat.cast_le.mpr (((paTree M₀ _).volume_le_graphVolume
        mB').trans_eq (graphVolume_paTree M₀ _))).trans_eq (by push_cast; rfl)
      exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ VB₀ by positivity],
        by linarith [show 0 ≤ VA₀ by positivity]⟩
    have hinv_bd : |(2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)⁻¹ - (2 * (M₀ : ℝ) + 1)⁻¹| ≤
        4 * (h : ℝ) / (2 * (M₀ : ℝ) + 1) ^ 2 := by
      rw [inv_sub_inv hden_pos.ne' hden₀_pos.ne', abs_div,
        abs_of_pos (mul_pos hden_pos hden₀_pos)]; push_cast
      have hs_num : |2 * (M₀ : ℝ) + 1 - (2 * ((M₀ : ℝ) + (s.1 : ℝ)) + 1)| ≤ 4 * (h : ℝ) := by
        rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ s.1 by positivity])]
        linarith [show (s.1 : ℝ) ≤ 2 * (h : ℝ) by exact_mod_cast s.2.le]
      exact div_le_div₀ (by positivity) hs_num (by positivity)
        (by nlinarith [show (0 : ℝ) ≤ s.1 by positivity])
    calc |(VA - VB) / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) - D₀|
        = |(VA - VB - (VA₀ - VB₀)) / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) +
            (VA₀ - VB₀) * ((2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)⁻¹ - (2 * (M₀ : ℝ) + 1)⁻¹)| := by
          congr 1; dsimp only [D₀]; ring
      _ ≤ |(VA - VB - (VA₀ - VB₀)) / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)| +
            |VA₀ - VB₀| * |(2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)⁻¹ - (2 * (M₀ : ℝ) + 1)⁻¹| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (h : ℝ) / (M₀ : ℝ) + 2 * (h : ℝ) / (M₀ : ℝ) := by
          refine add_le_add ?_
            ((mul_le_mul hnum0_bd hinv_bd (abs_nonneg _) (by positivity)).trans ?_)
          · rw [abs_div, abs_of_pos hden_pos]
            exact (div_le_div₀ (by positivity) hdiff_num (by positivity)
              (by push_cast; linarith)).trans_eq (mul_div_mul_left (h : ℝ) (M₀ : ℝ) two_ne_zero)
          · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hM₀_real]; nlinarith
      _ = 3 * (h : ℝ) / (M₀ : ℝ) := by ring
  rw [show ∑ s : Fin (2 * h), m s = ∑ s : Fin (2 * h), (m s - pairGreedySign h s * D₀) by
    rw [Finset.sum_sub_distrib, hzero, sub_zero]]
  calc |∑ s : Fin (2 * h), (m s - pairGreedySign h s * D₀)|
      ≤ ∑ s : Fin (2 * h), |m s - pairGreedySign h s * D₀| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (2 * h), 3 * (h : ℝ) / (M₀ : ℝ) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 6 * (h : ℝ) ^ 2 / (M₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Conditional expectation bound `E[pairGreedyBlockRecent M₀ hM₀ | ℱ_{M₀}](ω) ≤ 4 h^2 / M₀`
for `0 < M₀` and `M₀ + 2 * h ≤ M`. -/
theorem block_recent_condExp_le {h M M₀ : ℕ} (hM₀ : M₀ + 2 * h ≤ M) (hM₀_pos : 0 < M₀)
    (ω : PATrajectory M) :
    (paTreeMeasure M)[fun ω' ↦ (pairGreedyBlockRecent M₀ hM₀ ω' : ℝ) | paFiltration M M₀] ω ≤
      4 * (h : ℝ) ^ 2 / (M₀ : ℝ) := by
  have hM₀_real : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
  let recInd : Fin (2 * h) → PATrajectory M → ℝ := fun s ω' ↦
    if M₀ < (ω' ⟨M₀ + s.1, lt_of_lt_of_le (Nat.add_lt_add_left s.2 M₀) hM₀⟩).1 + 1 then 1 else 0
  have hsum_ce : ∀ u : Finset (Fin (2 * h)),
      (paTreeMeasure M)[fun ω' ↦ ∑ s ∈ u, recInd s ω' | paFiltration M M₀] =
        fun ω' ↦ ∑ s ∈ u, (paTreeMeasure M)[recInd s | paFiltration M M₀] ω' := fun u ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => ext ω'; simp
    | insert a u ha ih =>
      rw [show (fun ω' ↦ ∑ s ∈ insert a u, recInd s ω') =
          fun ω' ↦ recInd a ω' + ∑ s ∈ u, recInd s ω' from funext fun _ ↦ Finset.sum_insert ha,
        pa_ce_add, ih]
      ext ω'; rw [Finset.sum_insert ha]
  rw [show (fun ω' : PATrajectory M ↦ (pairGreedyBlockRecent M₀ hM₀ ω' : ℝ)) =
    fun ω' ↦ ∑ s : Fin (2 * h), recInd s ω' from funext fun ω' ↦ by
      rw [pairGreedyBlockRecent_def, Finset.sum_boole], hsum_ce Finset.univ]
  have hterm : ∀ s : Fin (2 * h),
      (paTreeMeasure M)[recInd s | paFiltration M M₀] ω ≤ 2 * (h : ℝ) / (M₀ : ℝ) := fun s ↦ by
    have hstep : ∀ ω', (paTreeMeasure M)[recInd s | paFiltration M (M₀ + s.1)] ω' ≤
        2 * (h : ℝ) / (M₀ : ℝ) := fun ω' ↦ by
      let f₀ : PATrajectory (M₀ + s.1) → ℕ → ℝ := fun _ x ↦ if M₀ < x then (1 : ℝ) else 0
      have hfn : recInd s = fun ω'' ↦ f₀ (paPrefixProj (M₀ + s.1) (by omega) ω'')
          ((ω'' ⟨M₀ + s.1, by omega⟩).1 + 1) := rfl
      rw [hfn, condExp_step_target (by omega : M₀ + s.1 + 1 ≤ M) f₀]
      set ω₁ := paPrefixProj (M₀ + s.1) (by omega) ω'
      have hden_pos : (0 : ℝ) < 2 * ((M₀ + s.1 : ℕ) : ℝ) + 1 := by positivity
      calc ∑ a : Fin (M₀ + s.1 + 1), ((paStepWeight (M₀ + s.1) ω₁ a : ℝ) /
            (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1)) * f₀ ω₁ (a.1 + 1)
          = (∑ a : Fin (M₀ + s.1 + 1), if M₀ < a.1 + 1
              then (paStepWeight (M₀ + s.1) ω₁ a : ℝ) else 0) /
              (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by
              dsimp only [f₀]; split_ifs <;> ring
        _ ≤ (2 * ((M₀ + s.1 - M₀ : ℕ) : ℝ) + 1) / (2 * ((M₀ + s.1 : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right (sum_paStepWeight_gt_le (by omega) ω₁) hden_pos.le
        _ ≤ 2 * (h : ℝ) / (M₀ : ℝ) := by
            rw [show 2 * (h : ℝ) / (M₀ : ℝ) = (4 * (h : ℝ)) / (2 * (M₀ : ℝ)) by
              field_simp [hM₀_real.ne']; ring]
            exact div_le_div₀ (by positivity)
              (by rw [Nat.add_sub_cancel_left]; norm_cast; omega) (by positivity)
              (by push_cast; linarith)
    rw [← pa_ce_nest (Nat.le_add_right M₀ s.1)]
    exact (pa_ce_mono hstep ω).trans_eq (congrFun (condExp_const ((paFiltration M).le _) _) ω)
  calc ∑ s : Fin (2 * h), _ ≤ ∑ _s : Fin (2 * h), (2 * (h : ℝ) / (M₀ : ℝ)) :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 4 * (h : ℝ) ^ 2 / (M₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Conditional anti-concentration lower bound on a single `2 * h`-step pair block starting at
`M₀`: if `6400 * h ^ 2 ≤ M₀` and both `vol_{T_{M₀}}(mA), vol_{T_{M₀}}(mB) ≥ M₀ / 3` at `ω`,
then `E[|pairGreedyBlockImb| - 2 * pairGreedyBlockRecent | ℱ_{M₀}](ω) ≥ √h / 800`. -/
theorem pairGreedy_condExp_gain_ge {h M : ℕ} (hh : 1 ≤ h) {M₀ : ℕ} (hM₀ : M₀ + 2 * h ≤ M)
    (hM₀_big : 6400 * h ^ 2 ≤ M₀) (mA mB : PATrajectory M₀ → Set ℕ)
    (hmA_sub : ∀ ω₀, mA ω₀ ⊆ Set.Icc 1 M₀) (hmB_sub : ∀ ω₀, mB ω₀ ⊆ Set.Icc 1 M₀)
    (hdisj : ∀ ω₀, Disjoint (mA ω₀) (mB ω₀)) (ω : PATrajectory M)
    (hvolA : (M₀ : ℝ) / 3 ≤ ((paTree M₀ (paPrefixProj M₀ (by omega) ω)).volume
      (mA (paPrefixProj M₀ (by omega) ω)) : ℝ))
    (hvolB : (M₀ : ℝ) / 3 ≤ ((paTree M₀ (paPrefixProj M₀ (by omega) ω)).volume
      (mB (paPrefixProj M₀ (by omega) ω)) : ℝ)) :
    Real.sqrt h / 800 ≤ (paTreeMeasure M)[fun ω' ↦
      |pairGreedyBlockImb M₀ hM₀ (mA (paPrefixProj M₀ (by omega) ω'))
          (mB (paPrefixProj M₀ (by omega) ω')) ω'| -
        2 * (pairGreedyBlockRecent M₀ hM₀ ω' : ℝ) | paFiltration M M₀] ω := by
  have hM₀M : M₀ ≤ M := by omega
  have hM₀_pos_nat : 0 < M₀ := by nlinarith
  have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos_nat
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  let ωpref : PATrajectory M → PATrajectory M₀ := paPrefixProj M₀ hM₀M
  let mA' : PATrajectory M → Set ℕ := fun ω' ↦ mA (ωpref ω')
  let mB' : PATrajectory M → Set ℕ := fun ω' ↦ mB (ωpref ω')
  let η : Fin (2 * h) → PATrajectory M → ℝ :=
    fun s ω' ↦ pairGreedyEta M₀ hM₀ (mA' ω') (mB' ω') ω' s
  let m : Fin (2 * h) → PATrajectory M → ℝ :=
    fun s ω' ↦ pairGreedySign h s * (paTreeMeasure M)[η s | paFiltration M (M₀ + s.1)] ω'
  let X : Fin (2 * h) → PATrajectory M → ℝ := fun s ω' ↦ pairGreedySign h s * η s ω' - m s ω'
  have hη_abs : ∀ s ω', |η s ω'| ≤ 1 := fun s ω' ↦ abs_indicator_sub_le_one _ _ (hdisj _) _
  have hX_meas : ∀ s, StronglyMeasurable[paFiltration M (M₀ + s.1 + 1)] (X s) := fun s ↦
    (stronglyMeasurable_const.mul (block_eta_condExp hM₀ mA mB s).1).sub
      (stronglyMeasurable_const.mul
        (stronglyMeasurable_condExp.mono ((paFiltration M).mono (by omega))))
  have hX_zero : ∀ s, (paTreeMeasure M)[X s | paFiltration M (M₀ + s.1)] = 0 := fun s ↦ by
    have hm_ce : (paTreeMeasure M)[m s | paFiltration M (M₀ + s.1)] = m s :=
      condExp_of_stronglyMeasurable ((paFiltration M).le _)
        (stronglyMeasurable_const.mul stronglyMeasurable_condExp) Integrable.of_finite
    change (paTreeMeasure M)[fun ω' ↦ pairGreedySign h s * η s ω' - m s ω' |
      paFiltration M (M₀ + s.1)] = 0
    rw [pa_ce_sub, pa_ce_smul, hm_ce]; ext ω'; simp only [m, Pi.zero_apply, sub_self]
  have hX_bd : ∀ s ω', |X s ω'| ≤ 2 := fun s ω' ↦ by
    have h1 : |pairGreedySign h s| = 1 := by dsimp [pairGreedySign]; split_ifs <;> norm_num
    have h2 := hη_abs s ω'
    have h3 : |(paTreeMeasure M)[η s | paFiltration M (M₀ + s.1)] ω'| ≤ 1 :=
      pa_ce_abs_le ((paFiltration M).le _) (hη_abs s) ω'
    exact (abs_sub _ _).trans (by simp only [m, abs_mul, h1, one_mul]; linarith)
  obtain ⟨hsq_sum, h4_le⟩ := condExp_block_fourth_moment_bound hh X hX_meas hX_zero hX_bd ω
  let ind₀ : PATrajectory M → ℝ := fun ω' ↦
    @ite ℝ (ωpref ω' = ωpref ω) (Classical.propDecidable _) 1 0
  have hind_meas : StronglyMeasurable[paFiltration M M₀] ind₀ :=
    stronglyMeasurable_paFiltration_comp_prefixProj hM₀M
      fun ω₀ ↦ @ite ℝ (ω₀ = ωpref ω) (Classical.propDecidable _) 1 0
  have hstep_sq_ge : ∀ s : Fin (2 * h),
      1 / 4 ≤ (paTreeMeasure M)[fun ω' ↦ X s ω' ^ 2 | paFiltration M M₀] ω := fun s ↦ by
    have hpt_le : ∀ ω', (1 / 4 : ℝ) * ind₀ ω' ≤
        (paTreeMeasure M)[fun ω'' ↦ ind₀ ω'' * X s ω'' ^ 2 | paFiltration M (M₀ + s.1)] ω' := by
      intro ω'; rw [pa_ce_pull_mul (hind_meas.mono ((paFiltration M).mono (by omega)))]
      by_cases hG : ωpref ω' = ωpref ω
      · have h1 : ind₀ ω' = 1 := by simp [ind₀, hG]
        change (1 / 4 : ℝ) * ind₀ ω' ≤
          ind₀ ω' * (paTreeMeasure M)[fun ω'' ↦ X s ω'' ^ 2 | paFiltration M (M₀ + s.1)] ω'
        rw [h1, mul_one, one_mul]
        exact block_step_sq_lower hh hM₀ hM₀_big mA mB hmA_sub hmB_sub hdisj s ω'
          (by simpa [ωpref, hG] using hvolA) (by simpa [ωpref, hG] using hvolB)
      · have h0 : ind₀ ω' = 0 := by simp [ind₀, hG]
        change (1 / 4 : ℝ) * ind₀ ω' ≤
          ind₀ ω' * (paTreeMeasure M)[fun ω'' ↦ X s ω'' ^ 2 | paFiltration M (M₀ + s.1)] ω'
        rw [h0, mul_zero, zero_mul]
    have hce := pa_ce_mono (t := M₀) hpt_le ω
    rw [pa_ce_smul, condExp_of_stronglyMeasurable ((paFiltration M).le _) hind_meas
        Integrable.of_finite,
      pa_ce_nest (Nat.le_add_right M₀ s.1), pa_ce_pull_mul hind_meas] at hce
    dsimp only at hce
    have hindω : ind₀ ω = 1 := by simp [ind₀]
    rwa [hindω, mul_one, one_mul] at hce
  have hS_sq_ge : (h : ℝ) / 2 ≤
      (paTreeMeasure M)[fun ω' ↦ (∑ s : Fin (2 * h), X s ω') ^ 2 | paFiltration M M₀] ω := by
    rw [hsq_sum]
    calc (h : ℝ) / 2 = ∑ _s : Fin (2 * h), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ hstep_sq_ge s
  have hpaley := pa_ce_mono (t := M₀)
    (fun ω' ↦ paley_sq_le_abs_add_fourth (x := ∑ s : Fin (2 * h), X s ω')
      (t := 64 * Real.sqrt h) (by positivity)) ω
  rw [pa_ce_add, pa_ce_smul, show (fun ω' ↦ (∑ s : Fin (2 * h), X s ω') ^ 4 /
      (64 * Real.sqrt h) ^ 2) = fun ω' ↦ (1 / (64 * Real.sqrt h) ^ 2) *
        (∑ s : Fin (2 * h), X s ω') ^ 4 by ext; ring, pa_ce_smul] at hpaley
  have h4_term : (1 / (64 * Real.sqrt h) ^ 2) *
      (paTreeMeasure M)[fun ω' ↦ (∑ s : Fin (2 * h), X s ω') ^ 4 | paFiltration M M₀] ω ≤
      (h : ℝ) / 4 := by
    rw [show (64 * Real.sqrt h) ^ 2 = 4096 * (h : ℝ) by rw [mul_pow, Real.sq_sqrt hh_pos.le]; ring]
    calc _ ≤ (1 / (4096 * (h : ℝ))) * (944 * (h : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4_le (by positivity)
      _ ≤ (h : ℝ) / 4 := by field_simp [hh_pos.ne']; linarith
  have hS_abs_ge : Real.sqrt h / 256 ≤
      (paTreeMeasure M)[fun ω' ↦ |∑ s : Fin (2 * h), X s ω'| | paFiltration M M₀] ω := by
    have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    have hcomb : (h : ℝ) / 4 ≤ 64 * Real.sqrt h *
        (paTreeMeasure M)[fun ω' ↦ |∑ s : Fin (2 * h), X s ω'| | paFiltration M M₀] ω := by
      dsimp only at hpaley; linarith
    rw [div_le_iff₀ (by norm_num), show Real.sqrt h = (h : ℝ) / Real.sqrt h by
      rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hh_pos.le], div_le_iff₀ hsqrt_pos]
    linarith
  have hS_to_L : ∀ ω', |∑ s : Fin (2 * h), X s ω'| - 6 * (h : ℝ) ^ 2 / (M₀ : ℝ) ≤
      |pairGreedyBlockImb M₀ hM₀ (mA' ω') (mB' ω') ω'| := fun ω' ↦ by
    have hsum_X : ∑ s : Fin (2 * h), X s ω' =
        pairGreedyBlockImb M₀ hM₀ (mA' ω') (mB' ω') ω' - ∑ s : Fin (2 * h), m s ω' := by
      rw [pairGreedyBlockImb_def, ← Finset.sum_sub_distrib]
    rw [hsum_X]; linarith [abs_sub (pairGreedyBlockImb M₀ hM₀ (mA' ω') (mB' ω') ω')
      (∑ s : Fin (2 * h), m s ω'), block_drift_sum_le hM₀ hM₀_pos_nat mA mB hmA_sub hmB_sub ω']
  have hce_L := pa_ce_mono (t := M₀) hS_to_L ω
  rw [pa_ce_sub, condExp_const ((paFiltration M).le M₀)] at hce_L
  rw [pa_ce_sub, pa_ce_smul]
  have h14_le : 14 * (h : ℝ) ^ 2 / (M₀ : ℝ) ≤ Real.sqrt h / 400 := by
    have h64 : (6400 : ℝ) * (h : ℝ) ^ 2 ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_big
    have hinv : 14 * (h : ℝ) ^ 2 / (M₀ : ℝ) ≤ 14 / 6400 := by
      rw [div_le_div_iff₀ hM₀_pos (by norm_num)]; linarith
    have h1sh : (1 : ℝ) ≤ Real.sqrt h := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
    linarith
  have hrec_ce := block_recent_condExp_le hM₀ hM₀_pos_nat ω
  calc Real.sqrt h / 800
      ≤ Real.sqrt h / 256 - Real.sqrt h / 400 := by linarith [Real.sqrt_nonneg h]
    _ ≤ (paTreeMeasure M)[fun ω' ↦ |∑ s : Fin (2 * h), X s ω'| | paFiltration M M₀] ω -
          14 * (h : ℝ) ^ 2 / (M₀ : ℝ) := by linarith
    _ = ((paTreeMeasure M)[fun ω' ↦ |∑ s : Fin (2 * h), X s ω'| | paFiltration M M₀] ω -
          6 * (h : ℝ) ^ 2 / (M₀ : ℝ)) - 2 * (4 * (h : ℝ) ^ 2 / (M₀ : ℝ)) := by ring
    _ ≤ _ := sub_le_sub hce_L (mul_le_mul_of_nonneg_left hrec_ce zero_le_two)

/-- Pair-level Azuma–Hoeffding concentration for the greedy edge-gain sum. -/
theorem pairGreedy_gain_sum_prob_ge {h n : ℕ} (hh : 1 ≤ h) {r₀ k₀ : ℕ}
    (hk₀_le : k₀ ≤ n / 2) (hk₀_big : 3200 * h ≤ k₀) (A₀ : Set ℕ)
    (hvols : ∀ (k : ℕ) (hk : k ∈ Set.Icc (k₀ + 1) (n / 2)), ∀ (ω : PATrajectory (h * n)),
      let Aprev := pairGreedyPrefix r₀ A₀ ω (k - 1)
      let Bprev := Set.Icc 1 (2 * (k - 1)) \ Aprev
      let M₀ := 2 * h * (k - 1)
      let hM₀ : M₀ ≤ h * n := by
        have hk2 := hk.2; dsimp [M₀]; calc 2 * h * (k - 1) = h * (2 * (k - 1)) := by ring
          _ ≤ h * n := Nat.mul_le_mul_left h (by omega)
      (M₀ : ℝ) / 3 ≤
        ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume (paMiniVertices h (2 * (k - 1)) Aprev) : ℝ) ∧
      (M₀ : ℝ) / 3 ≤
        ((paTree M₀ (paPrefixProj M₀ hM₀ ω)).volume (paMiniVertices h (2 * (k - 1)) Bprev) : ℝ))
    {t : ℝ} (ht : 0 < t) :
    (paTreeMeasure (h * n)).real {ω |
      ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
          (|pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) ≤
        ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 800) - t} ≤
      Real.exp (-t ^ 2 / (128 * (h : ℝ) ^ 2 * (((n / 2 - k₀ : ℕ) : ℝ) + 1))) := by
  have hkn : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (PATrajectory (h * n))) :=
    { seq := fun j ↦ paFiltration (h * n) (2 * h * j)
      mono' := fun _ _ hij ↦ (paFiltration (h * n)).mono (Nat.mul_le_mul_left (2 * h) hij)
      le' := fun j ↦ (paFiltration (h * n)).le (2 * h * j) }
  let g : ℕ → PATrajectory (h * n) → ℝ := fun k ω ↦
    if k ∈ Set.Icc (k₀ + 1) (n / 2) then
      |pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)
    else 0
  let d : ℕ → PATrajectory (h * n) → ℝ := fun k ω ↦
    (paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω - g k ω
  let X : ℕ → PATrajectory (h * n) → ℝ := fun m ω ↦ ∑ k ∈ Finset.Icc 1 m, d k ω
  have hg_meas : ∀ k, StronglyMeasurable[𝒢 k] (g k) := fun k ↦ by
    by_cases hk : k ∈ Set.Icc (k₀ + 1) (n / 2)
    · have hk_rng : 2 * k ≤ n ∧ 1 ≤ k :=
        ⟨(Nat.mul_le_mul_left 2 hk.2).trans hkn, by have := hk.1; omega⟩
      have hkM : 2 * h * k ≤ h * n :=
        calc 2 * h * k = h * (2 * k) := by ring
          _ ≤ h * n := Nat.mul_le_mul_left h hk_rng.1
      refine stronglyMeasurable_paFiltration_of_prefixProj hkM fun ω₁ ω₂ hpref ↦ ?_
      have hkm1 : 2 * h * (k - 1) ≤ 2 * h * k := Nat.mul_le_mul_left (2 * h) (Nat.sub_le k 1)
      have hpref1 : paPrefixProj (2 * h * (k - 1)) (hkm1.trans hkM) ω₁ =
          paPrefixProj (2 * h * (k - 1)) (hkm1.trans hkM) ω₂ := by
        rw [← paPrefixProj_trans hkm1 hkM ω₁, ← paPrefixProj_trans hkm1 hkM ω₂]
        exact congrArg _ hpref
      have hAeq : pairGreedyPrefix r₀ A₀ ω₁ (k - 1) = pairGreedyPrefix r₀ A₀ ω₂ (k - 1) :=
        pairGreedyPrefix_depends_on_prefix (by omega : 2 * (k - 1) ≤ n) A₀ hpref1
      have hblk : 2 * h * (k - 1) + 2 * h = 2 * h * k := by
        calc 2 * h * (k - 1) + 2 * h = 2 * h * (k - 1 + 1) := by ring
          _ = 2 * h * k := by rw [Nat.sub_add_cancel hk_rng.2]
      have hs_eq : ∀ s : Fin (2 * h),
          (ω₁ ⟨2 * h * (k - 1) + s.1, by omega⟩).1 =
          (ω₂ ⟨2 * h * (k - 1) + s.1, by omega⟩).1 := fun s ↦ by
        simpa only [paPrefixProj_apply] using congrArg Fin.val (congrFun hpref ⟨_, by omega⟩)
      have h1 : pairGreedyStepImb r₀ A₀ ω₁ k = pairGreedyStepImb r₀ A₀ ω₂ k := by
        simp only [pairGreedyStepImb, hk_rng, pairGreedyBlockImb_def]
        exact congrArg Finset.univ.sum (funext fun s ↦ by
          simp [pairGreedyEta_def, hAeq, hs_eq s])
      have h2 : pairGreedyRecentCount ω₁ k = pairGreedyRecentCount ω₂ k := by
        simp only [pairGreedyRecentCount, hk_rng, pairGreedyBlockRecent_def]
        exact congrArg Finset.card (Finset.filter_congr fun s _ ↦ by rw [hs_eq s])
      simp only [g, hk, ↓reduceIte, h1, h2]
    · rw [show g k = 0 by ext ω; simp only [g, hk, ↓reduceIte]; rfl]; exact stronglyMeasurable_zero
  have hd_meas : ∀ k, StronglyMeasurable[𝒢 k] (d k) := fun k ↦
    (stronglyMeasurable_condExp.mono (𝒢.mono (Nat.sub_le k 1))).sub (hg_meas k)
  have hX_mg : Martingale X 𝒢 (paTreeMeasure (h * n)) := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun m ↦ by
      rw [show X m = ∑ k ∈ Finset.Icc 1 m, d k by ext; simp [X]]
      exact Finset.stronglyMeasurable_sum _ fun k hk ↦
        (hd_meas k).mono (𝒢.mono (Finset.mem_Icc.mp hk).2))
      (fun _ ↦ Integrable.of_finite) fun m ↦ ?_
    rw [show X (m + 1) - X m = d (m + 1) by
      ext ω; simp [X, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]]
    have h1 := eventuallyEq_paTreeMeasure_iff.mp <|
      condExp_sub (μ := paTreeMeasure (h * n)) (m := 𝒢 m)
        (f := fun ω ↦ (paTreeMeasure (h * n))[g (m + 1) | 𝒢 m] ω) (g := g (m + 1))
        Integrable.of_finite Integrable.of_finite
    have h2 : (paTreeMeasure (h * n))[fun ω ↦ (paTreeMeasure (h * n))[g (m + 1) | 𝒢 m] ω | 𝒢 m] =
        (paTreeMeasure (h * n))[g (m + 1) | 𝒢 m] :=
      condExp_of_stronglyMeasurable (𝒢.le m) stronglyMeasurable_condExp Integrable.of_finite
    change (paTreeMeasure (h * n))[(fun ω ↦ (paTreeMeasure (h * n))[g (m + 1) | 𝒢 m] ω) -
      g (m + 1) | 𝒢 m] =ᵐ[paTreeMeasure (h * n)] 0
    rw [h1, h2]; exact Filter.EventuallyEq.of_eq (by ext ω; simp)
  have hg_bd : ∀ k ω, |g k ω| ≤ 4 * (h : ℝ) := fun k ω ↦ by
    by_cases hk : k ∈ Set.Icc (k₀ + 1) (n / 2)
    · have hk_rng : 2 * k ≤ n ∧ 1 ≤ k :=
        ⟨(Nat.mul_le_mul_left 2 hk.2).trans hkn, by have := hk.1; omega⟩
      have hL : |pairGreedyStepImb r₀ A₀ ω k| ≤ 2 * (h : ℝ) := by
        simp only [pairGreedyStepImb, hk_rng, pairGreedyBlockImb_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : Fin (2 * h), |pairGreedySign h s * pairGreedyEta _ _ _ _ ω s|
            ≤ ∑ _s : Fin (2 * h), (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul, show |pairGreedySign h s| = 1 by
                  dsimp [pairGreedySign]; split_ifs <;> norm_num, one_mul, pairGreedyEta_def]
              exact abs_indicator_sub_le_one _ _ (Set.disjoint_left.mpr fun u h1 h2 ↦
                Set.disjoint_left.mp disjoint_sdiff_self_right
                  ((mem_paMiniVertices_iff _ _ _ _).mp h1).2
                  ((mem_paMiniVertices_iff _ _ _ _).mp h2).2) _
          _ = 2 * (h : ℝ) := by simp
      have hR_le : (pairGreedyRecentCount ω k : ℝ) ≤ 2 * (h : ℝ) := by
        exact_mod_cast pairGreedyRecentCount_le ω k
      simp only [g, hk, ↓reduceIte]; rw [abs_le]
      constructor <;> linarith [abs_nonneg (pairGreedyStepImb r₀ A₀ ω k),
        show 0 ≤ (pairGreedyRecentCount ω k : ℝ) by positivity]
    · simp only [g, hk, ↓reduceIte, abs_zero]; positivity
  have hd_bd : ∀ k ∈ Set.Icc (k₀ + 1) (n / 2), ∀ᵐ ω ∂(paTreeMeasure (h * n)),
      |X k ω - X (k - 1) ω| ≤ 8 * (h : ℝ) := fun k hk ↦ Filter.Eventually.of_forall fun ω ↦ by
    have hsub : X k ω - X (k - 1) ω = d k ω := by
      have hk1 : 1 ≤ k := by have := hk.1; omega
      rw [show k = k - 1 + 1 from (Nat.sub_add_cancel hk1).symm]
      simp [X, Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
    rw [hsub]; refine (abs_sub _ _).trans ?_
    have hce_le : |(paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω| ≤ 4 * (h : ℝ) :=
      pa_ce_abs_le (𝒢.le (k - 1)) (hg_bd k) ω
    linarith [hg_bd k ω]
  have hsum_bd : ∑ _k ∈ Finset.Icc (k₀ + 1) (n / 2), (8 * (h : ℝ)) ^ 2 ≤
      64 * (h : ℝ) ^ 2 * (((n / 2 - k₀ : ℕ) : ℝ) + 1) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show n / 2 + 1 - (k₀ + 1) = n / 2 - k₀ by omega]
    nlinarith [sq_nonneg (h : ℝ)]
  have haz := azuma_hoeffding_inequality_Icc_of_le hX_mg hk₀_le hd_bd
    (show 0 < 64 * (h : ℝ) ^ 2 * (((n / 2 - k₀ : ℕ) : ℝ) + 1) by positivity) hsum_bd ht
  have hgain_ce : ∀ k ∈ Set.Icc (k₀ + 1) (n / 2), ∀ ω,
      Real.sqrt h / 800 ≤ (paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω := fun k hk ω ↦ by
    let M₀ := 2 * h * (k - 1)
    have hk1 : 1 ≤ k := by have := hk.1; omega
    have hk_le : 2 * k ≤ n := (Nat.mul_le_mul_left 2 hk.2).trans hkn
    have hM₀_le : M₀ + 2 * h ≤ h * n := block_le_mul hk1 hk_le
    have hM₀_big : 6400 * h ^ 2 ≤ M₀ :=
      calc 6400 * h ^ 2 = 2 * h * (3200 * h) := by ring
        _ ≤ 2 * h * (k - 1) := Nat.mul_le_mul_left _ (by have := hk.1; omega)
    let liftM₀ : PATrajectory M₀ → PATrajectory (h * n) := fun ω₀ i ↦
      if hi : i.1 < M₀ then ω₀ ⟨i.1, hi⟩ else ⟨0, Nat.succ_pos i.1⟩
    let mA : PATrajectory M₀ → Set ℕ := fun ω₀ ↦ paMiniVertices h (2 * (k - 1))
      (pairGreedyPrefix r₀ A₀ (liftM₀ ω₀) (k - 1))
    let mB : PATrajectory M₀ → Set ℕ := fun ω₀ ↦ paMiniVertices h (2 * (k - 1))
      (Set.Icc 1 (2 * (k - 1)) \ pairGreedyPrefix r₀ A₀ (liftM₀ ω₀) (k - 1))
    have hM₀_eq : h * (2 * (k - 1)) = M₀ := by ring
    have hm_sub : ∀ (S : PATrajectory M₀ → Set ℕ) (ω₀),
        paMiniVertices h (2 * (k - 1)) (S ω₀) ⊆ Set.Icc 1 M₀ := fun S ω₀ u hu ↦ by
      have := ((mem_paMiniVertices_iff _ _ _ _).mp hu).1; exact ⟨this.1, hM₀_eq ▸ this.2⟩
    have hdisj : ∀ ω₀, Disjoint (mA ω₀) (mB ω₀) := fun ω₀ ↦ Set.disjoint_left.mpr fun u h1 h2 ↦
      Set.disjoint_left.mp disjoint_sdiff_self_right
        ((mem_paMiniVertices_iff _ _ _ _).mp h1).2 ((mem_paMiniVertices_iff _ _ _ _).mp h2).2
    have hpref_lift : ∀ ω' : PATrajectory (h * n),
        pairGreedyPrefix r₀ A₀ (liftM₀ (paPrefixProj M₀ (by omega) ω')) (k - 1) =
        pairGreedyPrefix r₀ A₀ ω' (k - 1) := fun ω' ↦
      pairGreedyPrefix_depends_on_prefix (by omega : 2 * (k - 1) ≤ n) A₀ (funext fun i ↦ Fin.ext
        (by have hi : i.1 < M₀ := by dsimp [M₀]; exact i.2
            simp [liftM₀, paPrefixProj_apply, hi]))
    have hfn_eq : g k = fun ω' ↦
        |pairGreedyBlockImb M₀ hM₀_le (mA (paPrefixProj M₀ (by omega) ω'))
            (mB (paPrefixProj M₀ (by omega) ω')) ω'| -
          2 * (pairGreedyBlockRecent M₀ hM₀_le ω' : ℝ) := by
      ext ω'; have hk_rng : 2 * k ≤ n ∧ 1 ≤ k := ⟨hk_le, hk1⟩
      simp only [g, hk, ↓reduceIte, pairGreedyStepImb, pairGreedyRecentCount, hk_rng,
        mA, mB, hpref_lift ω']; rfl
    obtain ⟨hA_lo, hB_lo⟩ := hvols k hk ω
    have hce_g := pairGreedy_condExp_gain_ge hh hM₀_le hM₀_big mA mB (hm_sub _) (hm_sub _) hdisj ω
      (by simpa only [mA, hpref_lift ω] using hA_lo)
      (by simpa only [mB, hpref_lift ω] using hB_lo)
    change Real.sqrt h / 800 ≤ (paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω
    rwa [hfn_eq]
  have hsub_ev : {ω | ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
        (|pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) ≤
      ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 800) - t} ⊆
      {ω | X k₀ ω + t ≤ X (n / 2) ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htel : X (n / 2) ω - X k₀ ω = ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), d k ω := by
      dsimp only [X]
      have hdisj_Icc : Disjoint (Finset.Icc 1 k₀) (Finset.Icc (k₀ + 1) (n / 2)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hunion_Icc : Finset.Icc 1 k₀ ∪ Finset.Icc (k₀ + 1) (n / 2) = Finset.Icc 1 (n / 2) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hunion_Icc, Finset.sum_union hdisj_Icc, add_sub_cancel_left]
    have hsum_ce : ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 800) ≤
        ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), (paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω := by
      calc ((n / 2 - k₀ : ℕ) : ℝ) * (Real.sqrt h / 800)
          = ∑ _k ∈ Finset.Icc (k₀ + 1) (n / 2), Real.sqrt h / 800 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              show n / 2 + 1 - (k₀ + 1) = n / 2 - k₀ by omega]
        _ ≤ _ := Finset.sum_le_sum fun k hk ↦ hgain_ce k (Finset.mem_Icc.mp hk) ω
    have hsum_g : ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), g k ω =
        ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2),
          (|pairGreedyStepImb r₀ A₀ ω k| - 2 * (pairGreedyRecentCount ω k : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk) h
    have hd_sum : ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), d k ω =
        ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), (paTreeMeasure (h * n))[g k | 𝒢 (k - 1)] ω -
          ∑ k ∈ Finset.Icc (k₀ + 1) (n / 2), g k ω := by simp only [d, Finset.sum_sub_distrib]
    linarith
  exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
    (haz.trans_eq (congrArg Real.exp (by ring)))

end BlockAntiConcentration

end Papers.arxiv_2501_06771

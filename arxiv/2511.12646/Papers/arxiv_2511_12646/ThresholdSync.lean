module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import Papers.arxiv_2511_12646.SyncPrimitives
public import Papers.arxiv_2511_12646.ThresholdGraphs

import Mathlib.Tactic.FinCases

/-!
# Second-Order Global Synchronization of Connected Threshold Graphs

This module formalizes Section 6 (`06_main_proof.tex`) and the second-order synchronization part
of Theorem `\label{main}` (`01_introduction.tex:209-211`) of Wu–Brandes (`arXiv:2511.12646`):

1. **Prototype Example `01010101` (`06_main_proof.tex:3-348`)**:
   - `prototype01010101Seq` (`[false, false, true, false, true, false, true, false, true]`) and
     `prototype01010101Graph` on `Fin 9` (corresponding to vertices `A..I`).
   - `prototype01010101Graph_isThresholdGraph` and `prototype01010101Graph_connected`.
   - `isSecondOrderGloballySynchronizing_prototype01010101`, proved explicitly via Steps (1)–(8)
     alternating `stable_eq_of_neighbors_sync` and `pendant_sync`.
2. **General Induction Theorem (`\label{main}`, `06_main_proof.tex:350-399`)**:
   - `isClosedTwins_creationThresholdGraph_of_true_between` and
     `phasor_eq_of_isSOSP_creationThresholdGraph_of_true_between`: closed twins within any
     contiguous `1`-block synchronize at every second-order stationary point via `cor_twins_sync`.
   - `isSecondOrderGloballySynchronizing_creationThresholdGraph_of_last` and
     `isSecondOrderGloballySynchronizing_creationThresholdGraph`: downward induction on the
     creation-sequence suffix combining `stable_eq_of_neighbors_sync` at isolated (`0`) bits and
     `pendant_sync` at dominating (`1`) bits.
   - `isSecondOrderGloballySynchronizing_blockBinaryString`: block-run normal-form form.
   - `isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected`,
     `isSecondOrderGloballySynchronizing_of_isThresholdConstructible_of_connected`,
     `isSecondOrderGloballySynchronizing_of_isEmpty_forbidden_of_connected`,
     `isSecondOrderGloballySynchronizing_of_hasNonstrictThresholdWeights_of_connected`, and
     `isSecondOrderGloballySynchronizing_of_hasNestedNeighborhoods_of_connected`.

## Main declarations

- `Papers.arxiv_2511_12646.prototype01010101Seq`,
  `Papers.arxiv_2511_12646.prototype01010101Graph`,
  `Papers.arxiv_2511_12646.prototype01010101Graph_isThresholdGraph`,
  `Papers.arxiv_2511_12646.prototype01010101Graph_connected`,
  `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_prototype01010101`.
- `Papers.arxiv_2511_12646.isClosedTwins_creationThresholdGraph_of_true_between`,
  `Papers.arxiv_2511_12646.phasor_eq_of_isSOSP_creationThresholdGraph_of_true_between`,
  `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_creationThresholdGraph`,
  `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_blockBinaryString`.
- `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected`,
  `Papers.arxiv_2511_12646
    .isSecondOrderGloballySynchronizing_of_isThresholdConstructible_of_connected`,
  `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_of_isEmpty_forbidden_of_connected`.

## Source correspondence

- `01_introduction.tex`: Theorem `\label{main}` (`01_introduction.tex:209-211`,
  second-order part).
- `02_threshold_graphs.tex`: Theorem `\label{characterization}` and Remark
  (`02_threshold_graphs.tex:22-43`).
- `06_main_proof.tex`: Section 6.1 prototype `01010101` (`06_main_proof.tex:3-348`) and
  Section 6.2 general induction proof (`06_main_proof.tex:350-399`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_12646

/-! ### Prototype Example `01010101` -/

section PrototypeExample

/-- Creation sequence of length `9` corresponding to the prototype `01010101` on vertices
`A..I` (`06_main_proof.tex:3-41`), starting with an initial isolated vertex `A = 0`. -/
def prototype01010101Seq : List Bool :=
  [false, false, true, false, true, false, true, false, true]

/-- Definitional unfolding of `prototype01010101Seq`. -/
theorem prototype01010101Seq_def :
    prototype01010101Seq = [false, false, true, false, true, false, true, false, true] := by
  rw [prototype01010101Seq]

/-- Length of `prototype01010101Seq`. -/
@[simp]
theorem prototype01010101Seq_length : prototype01010101Seq.length = 9 := by
  rw [prototype01010101Seq_def]
  rfl

/-- The prototype threshold graph on `Fin 9` (`A=0, B=1, ..., I=8`) associated with `01010101`. -/
def prototype01010101Graph : SimpleGraph (Fin 9) :=
  SimpleGraph.creationThresholdGraph prototype01010101Seq

/-- Definitional unfolding of `prototype01010101Graph`. -/
theorem prototype01010101Graph_def :
    prototype01010101Graph =
      SimpleGraph.creationThresholdGraph
        [false, false, true, false, true, false, true, false, true] := by
  ext u v
  rw [prototype01010101Graph]
  simp only [SimpleGraph.creationThresholdGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  have hlen : max u.1 v.1 < prototype01010101Seq.length := by
    rw [prototype01010101Seq_length]
    exact max_lt u.isLt v.isLt
  have h1 : prototype01010101Seq[max u.1 v.1]'hlen =
      [false, false, true, false, true, false, true, false, true][max u.1 v.1]'(
        max_lt u.isLt v.isLt) := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
      prototype01010101Seq_def]
  exact iff_of_eq (congrArg (· = true) h1)

/-- Adjacency characterization of `prototype01010101Graph`. -/
@[simp]
theorem prototype01010101Graph_adj (u v : Fin 9) :
    prototype01010101Graph.Adj u v ↔
      u ≠ v ∧
        [false, false, true, false, true, false, true, false, true][max u.1 v.1]'(
          max_lt u.isLt v.isLt) = true := by
  rw [prototype01010101Graph_def, SimpleGraph.creationThresholdGraph_adj]

/-- Computable decidability of adjacency for `prototype01010101Graph`. -/
instance instDecidableRelPrototype01010101Graph :
    DecidableRel prototype01010101Graph.Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧
      [false, false, true, false, true, false, true, false, true][max u.1 v.1]'(
        max_lt u.isLt v.isLt) = true)
    (prototype01010101Graph_adj u v).symm

/-- `prototype01010101Graph` is a threshold graph. -/
theorem prototype01010101Graph_isThresholdGraph :
    prototype01010101Graph.IsThresholdGraph := by
  rw [prototype01010101Graph_def]
  exact SimpleGraph.isThresholdGraph_creationThresholdGraph _

/-- `prototype01010101Graph` is connected. -/
theorem prototype01010101Graph_connected :
    prototype01010101Graph.Connected := by
  rw [prototype01010101Graph_def]
  exact (SimpleGraph.connected_creationThresholdGraph_iff (by decide)).mpr (.inr rfl)

private lemma prototype_step_neighbors {θ : EuclideanSpace ℝ (Fin 9)}
    (hθ : IsSOSP prototype01010101Graph θ) (i : Fin 9) (N : Finset (Fin 9))
    (hne : (prototype01010101Graph.neighborFinset i).Nonempty)
    (hsub : prototype01010101Graph.neighborFinset i ⊆ N)
    (v : EuclideanSpace ℝ (Fin 2)) (hsync : ∀ j ∈ N, phasor (θ j) = v) :
    phasor (θ i) = v :=
  stable_eq_of_neighbors_sync hθ hne fun j hj ↦ hsync j (hsub hj)

private lemma prototype_step_pendant {θ : EuclideanSpace ℝ (Fin 9)}
    (hθ : IsSOSP prototype01010101Graph θ) (Q S₁ S₂ P : Finset (Fin 9))
    (hdisj : Disjoint Q S₁ ∧ Disjoint Q S₂ ∧ Disjoint Q P ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ P ∧ Disjoint S₂ P)
    (hs₁ : S₁.Nonempty)
    (hQ_sub : ∀ i ∈ Q, ∀ j : Fin 9, prototype01010101Graph.Adj i j → j ∈ S₁)
    (hS_nbhd : ∀ i ∈ S₁ ∪ S₂, ∀ j : Fin 9, prototype01010101Graph.Adj i j ↔
      j ∈ P ∨ (prototype01010101Graph.Adj i j ∧ j ∈ Q) ∨ ((j ∈ S₁ ∨ j ∈ S₂) ∧ j ≠ i))
    (v : EuclideanSpace ℝ (Fin 2)) (hsync : ∀ x ∈ Q ∪ S₁, phasor (θ x) = v) :
    ∀ x ∈ S₁ ∪ S₂, phasor (θ x) = v := by
  have hQ_sub' : ∀ i ∈ Q, prototype01010101Graph.neighborSet i ⊆ (S₁ : Set (Fin 9)) :=
    fun i hi j hj ↦ hQ_sub i hi j hj
  have hS_nbhd' : ∀ i ∈ (S₁ : Set (Fin 9)) ∪ (S₂ : Set (Fin 9)),
      prototype01010101Graph.neighborSet i =
        (P : Set (Fin 9)) ∪ (prototype01010101Graph.neighborSet i ∩ (Q : Set (Fin 9))) ∪
          (((S₁ : Set (Fin 9)) ∪ (S₂ : Set (Fin 9))) \ {i}) := by
    intro i hi
    have hi' : i ∈ S₁ ∪ S₂ := by simpa [Finset.mem_coe] using hi
    ext j
    simpa [SimpleGraph.mem_neighborSet, Finset.mem_coe, Set.mem_union, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, or_assoc] using hS_nbhd i hi' j
  have hsync' : ∀ a ∈ (Q : Set (Fin 9)) ∪ (S₁ : Set (Fin 9)),
      ∀ b ∈ (Q : Set (Fin 9)) ∪ (S₁ : Set (Fin 9)), phasor (θ a) = phasor (θ b) := by
    intro a ha b hb
    have ha' : a ∈ Q ∪ S₁ := by simpa using ha
    have hb' : b ∈ Q ∪ S₁ := by simpa using hb
    rw [hsync a ha', hsync b hb']
  have hres := pendant_sync hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.1
    hdisj.2.2.2.2.2 hQ_sub' hS_nbhd' hθ hsync'
  rcases hs₁ with ⟨s₀, hs₀⟩
  have hs₀_sync : phasor (θ s₀) = v := hsync s₀ (Finset.mem_union_right Q hs₀)
  intro x hx
  have hx' : x ∈ (S₁ : Set (Fin 9)) ∪ (S₂ : Set (Fin 9)) := by simpa using hx
  rw [hres x hx' s₀ (Set.mem_union_left _ hs₀), hs₀_sync]

/-- Prototype synchronization result (`06_main_proof.tex:317-348`): the `9`-vertex threshold graph
`01010101` (`prototype01010101Graph`) is second-order globally synchronizing, proved explicitly
via Steps (1)–(8) alternating `stable_eq_of_neighbors_sync` and `pendant_sync`. -/
theorem isSecondOrderGloballySynchronizing_prototype01010101 :
    IsSecondOrderGloballySynchronizing prototype01010101Graph := by
  rw [isSecondOrderGloballySynchronizing_iff]
  intro θ hθ
  rw [isFullySynchronized_iff_phasor_eq]
  let v : EuclideanSpace ℝ (Fin 2) := phasor (θ 8)
  have h8 : phasor (θ 8) = v := rfl
  -- Step (1): H = 7 has N(7) = {8}.
  have h7 : phasor (θ 7) = v :=
    prototype_step_neighbors hθ 7 {8} (by decide) (by decide) v fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact h8
  -- Step (2): pendant extension with Q = {7}, S₁ = {8}, S₂ = {6}, P = {0,1,2,3,4,5}.
  have h6 : phasor (θ 6) = v := by
    have hs := prototype_step_pendant hθ {7} {8} {6} {0, 1, 2, 3, 4, 5}
      (by decide) (by decide) (by decide) (by decide) v fun x hx ↦ by
        fin_cases x <;> first | exact absurd hx (by decide) | exact h7 | exact h8
    exact hs 6 (by decide)
  -- Step (3): F = 5 has N(5) = {6, 8}.
  have h5 : phasor (θ 5) = v :=
    prototype_step_neighbors hθ 5 {6, 8} (by decide) (by decide) v fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact h6 | exact h8
  -- Step (4): pendant extension with Q = {5, 7}, S₁ = {6, 8}, S₂ = {4}, P = {0,1,2,3}.
  have h4 : phasor (θ 4) = v := by
    have hs := prototype_step_pendant hθ {5, 7} {6, 8} {4} {0, 1, 2, 3}
      (by decide) (by decide) (by decide) (by decide) v fun x hx ↦ by
        fin_cases x <;>
          first | exact absurd hx (by decide) | exact h5 | exact h6 | exact h7 | exact h8
    exact hs 4 (by decide)
  -- Step (5): D = 3 has N(3) = {4, 6, 8}.
  have h3 : phasor (θ 3) = v :=
    prototype_step_neighbors hθ 3 {4, 6, 8} (by decide) (by decide) v fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | exact h4 | exact h6 | exact h8
  -- Step (6): pendant extension with Q = {3, 5, 7}, S₁ = {4, 6, 8}, S₂ = {2}, P = {0, 1}.
  have h2 : phasor (θ 2) = v := by
    have hs := prototype_step_pendant hθ {3, 5, 7} {4, 6, 8} {2} {0, 1}
      (by decide) (by decide) (by decide) (by decide) v fun x hx ↦ by
        fin_cases x <;>
          first
          | exact absurd hx (by decide)
          | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
    exact hs 2 (by decide)
  -- Step (7): B = 1 has N(1) = {2, 4, 6, 8}.
  have h1 : phasor (θ 1) = v :=
    prototype_step_neighbors hθ 1 {2, 4, 6, 8} (by decide) (by decide) v fun j hj ↦ by
      fin_cases j <;>
        first | exact absurd hj (by decide) | exact h2 | exact h4 | exact h6 | exact h8
  -- Step (8): A = 0 has N(0) = {2, 4, 6, 8}.
  have h0 : phasor (θ 0) = v :=
    prototype_step_neighbors hθ 0 {2, 4, 6, 8} (by decide) (by decide) v fun j hj ↦ by
      fin_cases j <;>
        first | exact absurd hj (by decide) | exact h2 | exact h4 | exact h6 | exact h8
  have hall : ∀ i : Fin 9, phasor (θ i) = v := fun i ↦ by
    fin_cases i <;> assumption
  intro i j
  rw [hall i, hall j]

end PrototypeExample

/-! ### General Induction Proof -/

section GeneralThresholdSync

/-- Any two vertices `i ≤ j` belonging to a contiguous block of `true` bits in a creation
sequence `b` are closed twins in `SimpleGraph.creationThresholdGraph b`. -/
theorem isClosedTwins_creationThresholdGraph_of_true_between {b : List Bool}
    {i j : Fin b.length} (hij : i ≤ j)
    (htrue : ∀ k : Fin b.length, i ≤ k → k ≤ j → b[k.1] = true) :
    IsClosedTwins (SimpleGraph.creationThresholdGraph b) i j := by
  rw [isClosedTwins_iff]
  have hi_true : b[i.1] = true := htrue i le_rfl hij
  have hj_true : b[j.1] = true := htrue j hij le_rfl
  ext z
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    SimpleGraph.creationThresholdGraph_adj]
  rcases lt_trichotomy z i with hzi | rfl | hiz
  · have hzj : z < j := lt_of_lt_of_le hzi hij
    have hmax_i : max i.1 z.1 = i.1 := max_eq_left (le_of_lt (Fin.lt_def.mp hzi))
    have hmax_j : max j.1 z.1 = j.1 := max_eq_left (le_of_lt (Fin.lt_def.mp hzj))
    have hni : i ≠ z := ne_of_gt hzi
    have hnj : j ≠ z := ne_of_gt hzj
    have hbi : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = true := by
      have hget : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = b[i.1] := by congr 1
      exact hget.trans hi_true
    have hbj : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = true := by
      have hget : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = b[j.1] := by congr 1
      exact hget.trans hj_true
    simp [hni, hni.symm, hnj, hnj.symm, hbi, hbj]
  · by_cases hij_eq : z = j
    · subst hij_eq; simp
    · have hzj : z < j := lt_of_le_of_ne hij hij_eq
      have hmax_j : max j.1 z.1 = j.1 := max_eq_left (le_of_lt (Fin.lt_def.mp hzj))
      have hbj : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = true := by
        have hget : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = b[j.1] := by congr 1
        exact hget.trans hj_true
      simp [hij_eq, Ne.symm hij_eq, hbj]
  · rcases lt_trichotomy z j with hzj | rfl | hjz
    · have hmax_i : max i.1 z.1 = z.1 := max_eq_right (le_of_lt (Fin.lt_def.mp hiz))
      have hmax_j : max j.1 z.1 = j.1 := max_eq_left (le_of_lt (Fin.lt_def.mp hzj))
      have hz_true : b[z.1] = true := htrue z (le_of_lt hiz) (le_of_lt hzj)
      have hbi : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = true := by
        have hget : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = b[z.1] := by congr 1
        exact hget.trans hz_true
      have hbj : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = true := by
        have hget : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = b[j.1] := by congr 1
        exact hget.trans hj_true
      simp [ne_of_gt hiz, ne_of_lt hiz, ne_of_lt hzj, ne_of_gt hzj, hbi, hbj]
    · have hmax_i : max i.1 z.1 = z.1 := max_eq_right (le_of_lt (Fin.lt_def.mp hiz))
      have hbi : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = true := by
        have hget : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = b[z.1] := by congr 1
        exact hget.trans hj_true
      simp [ne_of_gt hiz, ne_of_lt hiz, hbi]
    · have hiz' : i < z := lt_of_le_of_lt hij hjz
      have hmax_i : max i.1 z.1 = z.1 := max_eq_right (le_of_lt (Fin.lt_def.mp hiz'))
      have hmax_j : max j.1 z.1 = z.1 := max_eq_right (le_of_lt (Fin.lt_def.mp hjz))
      have hbi : b[max i.1 z.1]'(max_lt i.isLt z.isLt) = b[z.1] := by congr 1
      have hbj : b[max j.1 z.1]'(max_lt j.isLt z.isLt) = b[z.1] := by congr 1
      simp [ne_of_gt hiz', ne_of_lt hiz', ne_of_gt hjz, ne_of_lt hjz, hbi, hbj]

/-- At any second-order stationary point of `SimpleGraph.creationThresholdGraph b`, vertices in
any contiguous `true` block (in particular, the final dominating block `U_k`) synchronize via
`cor_twins_sync`. -/
theorem phasor_eq_of_isSOSP_creationThresholdGraph_of_true_between {b : List Bool}
    {θ : EuclideanSpace ℝ (Fin b.length)}
    (hθ : IsSOSP (SimpleGraph.creationThresholdGraph b) θ)
    {i j : Fin b.length} (hij : i ≤ j)
    (htrue : ∀ k : Fin b.length, i ≤ k → k ≤ j → b[k.1] = true) :
    phasor (θ i) = phasor (θ j) :=
  cor_twins_sync hθ (isClosedTwins_creationThresholdGraph_of_true_between hij htrue)

private lemma creationThresholdGraph_sync_step {b : List Bool} (hb : 0 < b.length)
    (hlast : b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) = true)
    {θ : EuclideanSpace ℝ (Fin b.length)}
    (hθ : IsSOSP (SimpleGraph.creationThresholdGraph b) θ)
    {c : ℕ} (hc_pos : 0 < c) (hc_le : c ≤ b.length - 1)
    (ih : ∀ j : Fin b.length, c ≤ j.1 →
      phasor (θ j) = phasor (θ ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩)) :
    ∀ j : Fin b.length, c - 1 ≤ j.1 →
      phasor (θ j) = phasor (θ ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) := by
  classical
  let G := SimpleGraph.creationThresholdGraph b
  let vLast : Fin b.length := ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  let v : EuclideanSpace ℝ (Fin 2) := phasor (θ vLast)
  have hc1_lt : c - 1 < b.length := by omega
  let i₀ : Fin b.length := ⟨c - 1, hc1_lt⟩
  suffices hi₀ : phasor (θ i₀) = v by
    intro j hj
    rcases Nat.lt_or_ge j.1 c with hj_lt | hj_ge
    · have hj_eq : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
      rw [hj_eq, hi₀]
    · exact ih j hj_ge
  cases hbit : b[c - 1]'hc1_lt
  · have hne : (G.neighborFinset i₀).Nonempty := by
      refine ⟨vLast, (G.mem_neighborFinset i₀ vLast).mpr ?_⟩
      rw [SimpleGraph.creationThresholdGraph_adj]
      have hne' : i₀ ≠ vLast := Fin.ne_of_val_ne (by dsimp [i₀, vLast]; omega)
      have hmax : max i₀.1 vLast.1 = b.length - 1 := by
        dsimp [i₀, vLast]; exact max_eq_right (by omega)
      have hget : b[max i₀.1 vLast.1]'(max_lt i₀.isLt vLast.isLt) =
          b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) := by congr 1
      exact ⟨hne', hget.trans hlast⟩
    refine stable_eq_of_neighbors_sync hθ hne fun z hz ↦ ?_
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.creationThresholdGraph_adj] at hz
    refine ih z ?_
    by_contra hlt
    have hz_lt : z.1 < c := Nat.lt_of_not_ge hlt
    have hz_ne : z.1 ≠ c - 1 := fun h ↦ hz.1 (Fin.ext (by dsimp [i₀]; exact h.symm))
    have hmax : max i₀.1 z.1 = c - 1 := by dsimp [i₀]; omega
    have hget : b[max i₀.1 z.1]'(max_lt i₀.isLt z.isLt) = b[c - 1]'hc1_lt := by congr 1
    have htrue := hget.symm.trans hz.2
    rw [hbit] at htrue
    exact Bool.false_ne_true htrue
  · let Q : Finset (Fin b.length) := Finset.univ.filter fun u ↦ c ≤ u.1 ∧ b[u.1] = false
    let S₁ : Finset (Fin b.length) := Finset.univ.filter fun u ↦ c ≤ u.1 ∧ b[u.1] = true
    let S₂ : Finset (Fin b.length) := {i₀}
    let P : Finset (Fin b.length) := Finset.univ.filter fun u ↦ u.1 < c - 1
    have hQS₁ : Disjoint Q S₁ := Finset.disjoint_left.mpr fun u huQ huS₁ ↦ by
      simp only [Q, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at huQ huS₁
      rw [huQ.2] at huS₁
      exact Bool.false_ne_true huS₁.2
    have hQS₂ : Disjoint Q S₂ := Finset.disjoint_left.mpr fun u huQ huS₂ ↦ by
      simp only [Q, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at huQ huS₂
      subst huS₂; dsimp [i₀] at huQ; omega
    have hQP : Disjoint Q P := Finset.disjoint_left.mpr fun u huQ huP ↦ by
      simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and] at huQ huP
      omega
    have hS₁S₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u huS₁ huS₂ ↦ by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at huS₁ huS₂
      subst huS₂; dsimp [i₀] at huS₁; omega
    have hS₁P : Disjoint S₁ P := Finset.disjoint_left.mpr fun u huS₁ huP ↦ by
      simp only [S₁, P, Finset.mem_filter, Finset.mem_univ, true_and] at huS₁ huP
      omega
    have hS₂P : Disjoint S₂ P := Finset.disjoint_left.mpr fun u huS₂ huP ↦ by
      simp only [S₂, P, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at huS₂ huP
      subst huS₂; dsimp [i₀] at huP; omega
    have hQ_sub : ∀ u ∈ Q, G.neighborSet u ⊆ (S₁ : Set (Fin b.length)) := by
      intro u huQ z hz
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at huQ
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.creationThresholdGraph_adj] at hz
      have huz : u.1 < z.1 := by
        by_contra hle
        have hle' : z.1 ≤ u.1 := Nat.le_of_not_gt hle
        have hmax : max u.1 z.1 = u.1 := max_eq_left hle'
        have hget : b[max u.1 z.1]'(max_lt u.isLt z.isLt) = b[u.1] := by congr 1
        have htrue := hget.symm.trans hz.2
        rw [huQ.2] at htrue
        exact Bool.false_ne_true htrue
      have hmax : max u.1 z.1 = z.1 := max_eq_right (le_of_lt huz)
      have hget : b[max u.1 z.1]'(max_lt u.isLt z.isLt) = b[z.1] := by congr 1
      simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hget.symm.trans hz.2⟩
    have hS_nbhd : ∀ u ∈ (S₁ : Set (Fin b.length)) ∪ (S₂ : Set (Fin b.length)),
        G.neighborSet u =
          (P : Set (Fin b.length)) ∪ (G.neighborSet u ∩ (Q : Set (Fin b.length))) ∪
            (((S₁ : Set (Fin b.length)) ∪ (S₂ : Set (Fin b.length))) \ {u}) := by
      intro u hu
      have hu_prop : c - 1 ≤ u.1 ∧ b[u.1] = true := by
        rcases hu with hu1 | hu2
        · simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
          exact ⟨by omega, hu1.2⟩
        · simp only [Finset.mem_coe, S₂, Finset.mem_singleton] at hu2
          subst hu2
          exact ⟨le_rfl, hbit⟩
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        SimpleGraph.mem_neighborSet, G, SimpleGraph.creationThresholdGraph_adj, P, Q, S₁, S₂]
      constructor
      · rintro ⟨huz, hadj⟩
        by_cases hzP : z.1 < c - 1
        · exact .inl (.inl hzP)
        · by_cases hzi : z = i₀
          · exact .inr ⟨.inr hzi, huz.symm⟩
          · have hz_ne : z.1 ≠ c - 1 := fun h ↦ hzi (Fin.ext h)
            have hzc : c ≤ z.1 := by omega
            cases hzb : b[z.1]
            · exact .inl (.inr ⟨⟨huz, hadj⟩, hzc, rfl⟩)
            · exact .inr ⟨.inl ⟨hzc, rfl⟩, huz.symm⟩
      · rintro ((hzP | ⟨hzadj, _⟩) | ⟨hzS, hzu⟩)
        · have hzu_lt : z.1 < u.1 := lt_of_lt_of_le hzP hu_prop.1
          have hmax : max u.1 z.1 = u.1 := max_eq_left (le_of_lt hzu_lt)
          have hget : b[max u.1 z.1]'(max_lt u.isLt z.isLt) = b[u.1] := by congr 1
          exact ⟨Fin.ne_of_val_ne (by omega), hget.trans hu_prop.2⟩
        · exact hzadj
        · have hz_true : b[z.1] = true := by
            rcases hzS with ⟨_, hzt⟩ | rfl
            · exact hzt
            · exact hbit
          refine ⟨Ne.symm hzu, ?_⟩
          rcases le_total u.1 z.1 with hle | hle
          · have hmax : max u.1 z.1 = z.1 := max_eq_right hle
            have hget : b[max u.1 z.1]'(max_lt u.isLt z.isLt) = b[z.1] := by congr 1
            exact hget.trans hz_true
          · have hmax : max u.1 z.1 = u.1 := max_eq_left hle
            have hget : b[max u.1 z.1]'(max_lt u.isLt z.isLt) = b[u.1] := by congr 1
            exact hget.trans hu_prop.2
    have hsync : ∀ a ∈ (Q : Set (Fin b.length)) ∪ (S₁ : Set (Fin b.length)),
        ∀ d ∈ (Q : Set (Fin b.length)) ∪ (S₁ : Set (Fin b.length)),
          phasor (θ a) = phasor (θ d) := by
      have hval : ∀ x ∈ (Q : Set (Fin b.length)) ∪ (S₁ : Set (Fin b.length)),
          phasor (θ x) = v := fun x hx ↦ by
        rcases hx with hxQ | hxS₁
        · simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hxQ
          exact ih x hxQ.1
        · simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hxS₁
          exact ih x hxS₁.1
      intro a ha d hd
      rw [hval a ha, hval d hd]
    have hp := pendant_sync hQS₁ hQS₂ hQP hS₁S₂ hS₁P hS₂P hQ_sub hS_nbhd hθ hsync
    have hi₀_mem : i₀ ∈ (S₁ : Set (Fin b.length)) ∪ (S₂ : Set (Fin b.length)) :=
      Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_singleton_self i₀))
    have hvLast_mem : vLast ∈ (S₁ : Set (Fin b.length)) ∪ (S₂ : Set (Fin b.length)) := by
      refine Set.mem_union_left _ (Finset.mem_coe.mpr ?_)
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc_le, hlast⟩
    exact hp i₀ hi₀_mem vLast hvLast_mem

/-- General induction theorem (`06_main_proof.tex:350-399`) for creation threshold graphs whose
final bit is `true`: every second-order stationary point is fully synchronized. -/
theorem isSecondOrderGloballySynchronizing_creationThresholdGraph_of_last {b : List Bool}
    (hb : 0 < b.length) (hlast : b[b.length - 1]'(Nat.sub_lt hb Nat.zero_lt_one) = true) :
    IsSecondOrderGloballySynchronizing (SimpleGraph.creationThresholdGraph b) := by
  rw [isSecondOrderGloballySynchronizing_iff]
  intro θ hθ
  rw [isFullySynchronized_iff_phasor_eq]
  let vLast : Fin b.length := ⟨b.length - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  let v : EuclideanSpace ℝ (Fin 2) := phasor (θ vLast)
  have hdown : ∀ d : ℕ, d ≤ b.length - 1 →
      ∀ j : Fin b.length, b.length - 1 - d ≤ j.1 → phasor (θ j) = v := by
    intro d
    induction d with
    | zero =>
      intro _ j hj
      have hj_eq : j = vLast := Fin.ext (by have := j.isLt; dsimp [vLast]; omega)
      rw [hj_eq]
    | succ d ih =>
      intro hd j hj
      have hstep := creationThresholdGraph_sync_step hb hlast hθ (c := b.length - 1 - d)
        (by omega) (by omega) (ih (by omega))
      exact hstep j (by omega)
  have hall : ∀ j : Fin b.length, phasor (θ j) = v := fun j ↦
    hdown (b.length - 1) le_rfl j (by omega)
  intro i j
  rw [hall i, hall j]

/-- **Main Theorem (Creation Sequence Form)**: every nonempty connected creation threshold graph
is second-order globally synchronizing. -/
theorem isSecondOrderGloballySynchronizing_creationThresholdGraph {b : List Bool}
    (hb : 0 < b.length) (hconn : (SimpleGraph.creationThresholdGraph b).Connected) :
    IsSecondOrderGloballySynchronizing (SimpleGraph.creationThresholdGraph b) := by
  rcases (SimpleGraph.connected_creationThresholdGraph_iff hb).mp hconn with hlen1 | hlast
  · have : Subsingleton (Fin b.length) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin, hlen1])
    rw [isSecondOrderGloballySynchronizing_iff]
    intro θ _
    rw [isFullySynchronized_iff]
    intro i j
    obtain rfl := Subsingleton.elim i j
    rfl
  · exact isSecondOrderGloballySynchronizing_creationThresholdGraph_of_last hb hlast

/-- **Main Theorem (Block-Run Normal Form)**: for positive block counts `k ≥ 1` and positive block
sizes `s i, t i ≥ 1`, `creationThresholdGraph (blockBinaryString s t)` is second-order globally
synchronizing. -/
theorem isSecondOrderGloballySynchronizing_blockBinaryString {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    IsSecondOrderGloballySynchronizing
      (SimpleGraph.creationThresholdGraph (SimpleGraph.blockBinaryString s t)) := by
  have hlen : 2 ≤ (SimpleGraph.blockBinaryString s t).length :=
    SimpleGraph.length_blockBinaryString_ge_two hk hs ht
  exact isSecondOrderGloballySynchronizing_creationThresholdGraph (by omega)
    (SimpleGraph.connected_creationThresholdGraph_blockBinaryString hk hs ht)

/-- **Main Theorem (`\label{main}`, second-order global synchronization)**: every finite connected
threshold graph is second-order globally synchronizing (`01_introduction.tex:209-211`). -/
theorem isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G := by
  obtain ⟨b, _, ⟨e⟩⟩ := SimpleGraph.isThresholdGraph_iff_exists_creationThresholdGraph.mp hG
  obtain ⟨v₀⟩ := hconn.nonempty
  have hb : 0 < b.length := Fin.pos (e v₀)
  exact (Iso.isSecondOrderGloballySynchronizing_iff e).mpr
    (isSecondOrderGloballySynchronizing_creationThresholdGraph hb (e.connected_iff.mp hconn))

/-- Every finite connected inductively constructible threshold graph
(`IsThresholdConstructible G`) is second-order globally synchronizing. -/
theorem isSecondOrderGloballySynchronizing_of_isThresholdConstructible_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : IsThresholdConstructible G) (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G := by
  have : Nonempty V := hconn.nonempty
  exact isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected
    (isThresholdGraph_iff_isThresholdConstructible.mpr hG) hconn

/-- Forbidden-subgraph form of Theorem `\label{main}` (`02_threshold_graphs.tex:41-43`): every
finite connected `{P₄, C₄, 2K₂}`-free graph is second-order globally synchronizing. -/
theorem isSecondOrderGloballySynchronizing_of_isEmpty_forbidden_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V}
    (hforb : IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G))
    (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G :=
  isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected
    (SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden.mpr hforb) hconn

/-- Nonstrict threshold-weight form of Theorem `\label{main}`: every finite connected graph
admitting nonstrict threshold weights is second-order globally synchronizing. -/
theorem isSecondOrderGloballySynchronizing_of_hasNonstrictThresholdWeights_of_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNonstrictThresholdWeights G) (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G :=
  isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected
    (isThresholdGraph_iff_hasNonstrictThresholdWeights.mpr hG) hconn

/-- Nested-neighborhood form of Theorem `\label{main}`: every finite connected graph with nested
neighborhoods is second-order globally synchronizing. -/
theorem isSecondOrderGloballySynchronizing_of_hasNestedNeighborhoods_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : HasNestedNeighborhoods G) (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G :=
  isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected
    (isThresholdGraph_iff_hasNestedNeighborhoods.mpr hG) hconn

end GeneralThresholdSync

end Papers.arxiv_2511_12646

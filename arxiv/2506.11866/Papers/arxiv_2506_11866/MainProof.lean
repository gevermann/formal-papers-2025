module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.AnticycleExtension
public import Papers.arxiv_2506_11866.EndpointExpansion
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Proof of Theorem 3 (`arXiv:2506.11866`)

This module formalizes Section 3 ("Main proof") of `arXiv:2506.11866` ("Antidirected paths in
oriented graphs") under standard Lean axioms:

1. **Candidate replacement set (`candidateFirstSet`)**: given an odd-length longest antipath
   `A : AntipathSeq G m` (`1 ≤ m`) with many in-neighbors of `v_1 = A 1` outside `V(A)`,
   `F := candidateFirstSet hm A` is the set of in-neighbors `w` of `A 1` avoiding
   `{A 2, ..., A m}`, so each `w ∈ F` replaces `A 0` to form an antipath `w v_1 ... v_m` of
   length `m`, forbids arcs from `F` outside `V(A)` as well as arcs to `A 0` or `A m`, and
   satisfies `|F| ≥ 2` and `|F| ≥ pd(G) - k / 2 + 1`.
2. **Claim 12**: `forbidden_pairs_of_mem_candidateFirstSet` shows
   that for distinct `v, w ∈ F` and `1 ≤ i` with `2 * i < m`, `G.Adj v (A (2i))` and
   `G.Adj w (A (2i + 1))` forbid both `G.Adj w (A (2i - 1))` and `G.Adj w (A (2i))`.
3. **Claim 13**: `card_edges_candidateFirstSet_block_le` proves that
   at most `2 * |F| + 1` arcs go from `F` into `{A (4i), A (4i + 1), A (4i + 2), A (4i + 3)}`
   for `4 * i + 3 ≤ m`, and at most `2 * |F|` arcs go into `{A 0, A 1, A 2, A 3}`.
4. **Theorem 3**: `containsEachAntipathOfLength_of_lt_minPseudoSemidegree`
   proves that for any integer `k ≥ 4`, every finite oriented digraph `G` with
   `((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < minPseudoSemidegree G` contains each antipath
   of length `k`.

## Main declarations

- `Papers.arxiv_2506_11866.candidateFirstSet`
- `Papers.arxiv_2506_11866.forbidden_pairs_of_mem_candidateFirstSet`
- `Papers.arxiv_2506_11866.card_edges_candidateFirstSet_block_le`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_of_lt_minPseudoSemidegree`

## Source correspondence

- `new_main.tex`:
  - Section 3, set `F` (line 205): `candidateFirstSet`.
  - Section 3, Claim 12 (`\label{cla:forbiddenpairs}`, lines 207–214):
    `forbidden_pairs_of_mem_candidateFirstSet`.
  - Section 3, Claim 13 (`\label{cla:edgesfromF}`, lines 334–342):
    `card_edges_candidateFirstSet_block_le`.
  - Section 1 & Section 3, Theorem 3 (`\label{maintheorem}`, lines 86–88, 202–357):
    `containsEachAntipathOfLength_of_lt_minPseudoSemidegree`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section MainProof

/-- Candidate replacement set `F` of in-neighbors of `v_1 = A 1` avoiding `{A 2, ..., A m}`. -/
noncomputable def candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (hm : 1 ≤ m) (A : AntipathSeq G m) : Finset V :=
  @Finset.filter V
    (fun w ↦ G.Adj w (A ⟨1, Nat.succ_lt_succ hm⟩) ∧ ∀ r : Fin (m + 1), 2 ≤ r.val → w ≠ A r)
    (Classical.decPred _) Finset.univ

@[simp]
private theorem mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    {hm : 1 ≤ m} {A : AntipathSeq G m} {w : V} :
    w ∈ candidateFirstSet hm A ↔
      G.Adj w (A ⟨1, Nat.succ_lt_succ hm⟩) ∧ ∀ r : Fin (m + 1), 2 ≤ r.val → w ≠ A r := by
  simp [candidateFirstSet]

/-- Replacing `A 0` by any `w ∈ candidateFirstSet hm A` produces an antipath of length `m`. -/
private def replaceStartSeq {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (hG : G.IsOriented) (hm : 1 ≤ m) (A : AntipathSeq G m) {w : V}
    (hw : w ∈ candidateFirstSet hm A) : AntipathSeq G m :=
  have hw' := mem_candidateFirstSet.mp hw
  { toFun := fun r ↦ if r.val = 0 then w else A r
    inj := fun r₁ r₂ hr ↦ by
      dsimp only at hr
      by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
      · ext; omega
      · simp only [h1, h2, ↓reduceIte] at hr
        exfalso
        rcases eq_or_ne r₂.val 1 with h21 | h2ge
        · have hA1 : A r₂ = A ⟨1, Nat.succ_lt_succ hm⟩ := congrArg A (Fin.ext h21)
          rw [hr, hA1] at hw'
          exact hG.isLoopless (A ⟨1, Nat.succ_lt_succ hm⟩) hw'.1
        · exact hw'.2 r₂ (by omega) hr
      · simp only [h1, h2, ↓reduceIte] at hr
        exfalso
        rcases eq_or_ne r₁.val 1 with h11 | h1ge
        · have hA1 : A r₁ = A ⟨1, Nat.succ_lt_succ hm⟩ := congrArg A (Fin.ext h11)
          rw [← hr, hA1] at hw'
          exact hG.isLoopless (A ⟨1, Nat.succ_lt_succ hm⟩) hw'.1
        · exact hw'.2 r₁ (by omega) hr.symm
      · simp only [h1, h2, ↓reduceIte] at hr
        exact A.inj hr
    adj_step := fun i ↦ by
      by_cases hi0 : i.val = 0
      · have hev : i.val % 2 = 0 := by omega
        have h1 : i.castSucc.val = 0 := by simp [hi0]
        have h2 : i.succ.val ≠ 0 := by simp
        simp only [hev, ↓reduceIte, h1, h2]
        have hA1 : A i.succ = A ⟨1, Nat.succ_lt_succ hm⟩ := by
          congr 1; ext; simp [hi0]
        rw [hA1]
        exact hw'.1
      · have h1 : i.castSucc.val ≠ 0 := by simp [hi0]
        have h2 : i.succ.val ≠ 0 := by simp
        simp only [h1, h2, ↓reduceIte]
        exact A.adj_step i }

private lemma zero_mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (hm : 1 ≤ m) (A : AntipathSeq G m) : A 0 ∈ candidateFirstSet hm A := by
  rw [mem_candidateFirstSet]
  refine ⟨?_, fun r hr heq ↦ ?_⟩
  · have hstep := A.adj_step ⟨0, hm⟩
    have h0 : (⟨0, hm⟩ : Fin m).val % 2 = 0 := rfl
    simp only [h0, ↓reduceIte] at hstep
    exact hstep
  · have := congrArg Fin.val (A.inj heq)
    simp at this
    omega

private lemma no_adj_zero_of_mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V}
    {m : ℕ} (hG : G.IsOriented) (hm : 1 ≤ m) (hlong : HasLongestAntipathOfLength G m)
    (A : AntipathSeq G m) {w : V} (hw : w ∈ candidateFirstSet hm A) : ¬ G.Adj w (A 0) := by
  intro hadj
  let B := replaceStartSeq hG hm A hw
  have hB0 : B 0 = w := rfl
  have hnot_mem : A 0 ∉ Set.range B := by
    rintro ⟨r, hr⟩
    by_cases hr0 : r.val = 0
    · have hBr : B r = w := by dsimp [B, replaceStartSeq]; simp [hr0]
      rw [hBr] at hr
      rw [hr] at hadj
      exact hG.isLoopless (A 0) hadj
    · have hBr : B r = A r := by dsimp [B, replaceStartSeq]; simp [hr0]
      rw [hBr] at hr
      have := congrArg Fin.val (A.inj hr)
      simp only [Fin.val_zero] at this
      omega
  exact hlong.2 (m + 1) (Nat.lt_succ_self m)
    (B.containsSome_succ_of_adj_zero hnot_mem (hB0 ▸ hadj))

private lemma adj_mem_range_of_mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V}
    {m : ℕ} (hG : G.IsOriented) (hm : 1 ≤ m) (hlong : HasLongestAntipathOfLength G m)
    (A : AntipathSeq G m) {w u : V} (hw : w ∈ candidateFirstSet hm A) (hadj : G.Adj w u) :
    u ∈ Set.range A := by
  by_contra hu
  let B := replaceStartSeq hG hm A hw
  have hB0 : B 0 = w := rfl
  have hnot_mem : u ∉ Set.range B := by
    rintro ⟨r, hr⟩
    by_cases hr0 : r.val = 0
    · have hBr : B r = w := by dsimp [B, replaceStartSeq]; simp [hr0]
      rw [← hr, hBr] at hadj
      exact hG.isLoopless w hadj
    · have hBr : B r = A r := by dsimp [B, replaceStartSeq]; simp [hr0]
      rw [hBr] at hr
      exact hu ⟨r, hr⟩
  exact hlong.2 (m + 1) (Nat.lt_succ_self m)
    (B.containsSome_succ_of_adj_zero hnot_mem (hB0 ▸ hadj))

private lemma antipathSeq_adj_last_containsAnticycle {V : Type*} {G : Digraph V} {m : ℕ}
    (hm3 : 3 ≤ m) (hm_odd : Odd m) (B : AntipathSeq G m)
    (hadj : G.Adj (B 0) (B ⟨m, Nat.lt_succ_self m⟩)) :
    ContainsAnticycleOfLength G (m + 1) := by
  have heven : Even (m + 1) := hm_odd.add_one
  let f : (anticycle m).Copy G :=
    { toHom :=
        { toFun := fun i ↦ B ⟨i.val, ZMod.val_lt i⟩
          map_rel' := fun {i j} hij ↦ by
            rw [anticycle_def, Digraph.orientedCycle_adj] at hij
            rcases hij with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
            · simp only [decide_eq_true_eq] at hd
              have hilt : i.val < m := by
                have hlt : i.val < m + 1 := ZMod.val_lt i
                obtain ⟨s, rfl⟩ := hm_odd
                omega
              have hi1 : (i + 1).val = i.val + 1 := by
                rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
                  Nat.mod_eq_of_lt (by omega)]
              have hstep := B.adj_step ⟨i.val, hilt⟩
              have hev : (⟨i.val, hilt⟩ : Fin m).val % 2 = 0 := hd
              simp only [hev, ↓reduceIte] at hstep
              have hc : (⟨i.val, hilt⟩ : Fin m).castSucc = ⟨i.val, ZMod.val_lt i⟩ := by
                ext; rfl
              have hs : (⟨i.val, hilt⟩ : Fin m).succ = ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩ := by
                ext; simp [hi1]
              rwa [hc, hs] at hstep
            · simp only [decide_eq_false_iff_not] at hd
              have hjlt : j.val < m + 1 := ZMod.val_lt j
              by_cases hj_last : j.val = m
              · have hj1 : j + 1 = 0 := by
                  apply ZMod.val_injective (m + 1)
                  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, hj_last, Nat.mod_self,
                    ZMod.val_zero]
                have hidx0 : (⟨(j + 1).val, ZMod.val_lt (j + 1)⟩ : Fin (m + 1)) = 0 := by
                  ext; simp [hj1]
                have hidxm : (⟨j.val, ZMod.val_lt j⟩ : Fin (m + 1)) =
                    ⟨m, Nat.lt_succ_self m⟩ := by
                  ext; exact hj_last
                rw [hidx0, hidxm]
                exact hadj
              · have hj_ltm : j.val < m := by omega
                have hj1 : (j + 1).val = j.val + 1 := by
                  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
                    Nat.mod_eq_of_lt (by omega)]
                have hstep := B.adj_step ⟨j.val, hj_ltm⟩
                have hodd : ¬ (⟨j.val, hj_ltm⟩ : Fin m).val % 2 = 0 := hd
                simp only [hodd, ↓reduceIte] at hstep
                have hc : (⟨j.val, hj_ltm⟩ : Fin m).castSucc = ⟨j.val, ZMod.val_lt j⟩ := by
                  ext; rfl
                have hs : (⟨j.val, hj_ltm⟩ : Fin m).succ =
                    ⟨(j + 1).val, ZMod.val_lt (j + 1)⟩ := by
                  ext; simp [hj1]
                rwa [hc, hs] at hstep }
      injective' := fun i j hij ↦ by
        have hfin : i.val = j.val := congrArg Fin.val (B.inj hij)
        exact ZMod.val_injective (m + 1) hfin }
  have hm_sub : m + 1 - 1 = m := by omega
  exact containsAnticycleOfLength_iff.mpr ⟨by omega, heven, ⟨hm_sub ▸ f⟩⟩

private lemma no_adj_last_of_mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V}
    {k m : ℕ} (hG : G.IsOriented) (hpd : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ))
    (hm3 : 3 ≤ m) (hm_odd : Odd m) (hmk : m < k) (hlong : HasLongestAntipathOfLength G m)
    (A : AntipathSeq G m) {w : V} (hw : w ∈ candidateFirstSet (by omega) A) :
    ¬ G.Adj w (A ⟨m, Nat.lt_succ_self m⟩) := by
  intro hadj
  let B := replaceStartSeq hG (by omega) A hw
  have hB_adj : G.Adj (B 0) (B ⟨m, Nat.lt_succ_self m⟩) := by
    have h0 : B 0 = w := rfl
    have hm_eq : B ⟨m, Nat.lt_succ_self m⟩ = A ⟨m, Nat.lt_succ_self m⟩ := by
      dsimp [B, replaceStartSeq]
      simp [show m ≠ 0 by omega]
    rwa [h0, hm_eq]
  have hcyc := antipathSeq_adj_last_containsAnticycle hm3 hm_odd B hB_adj
  exact hlong.2 (m + 1) (Nat.lt_succ_self m)
    (containsSomeAntipathOfLength_succ_of_containsAnticycleOfLength hG hpd hcyc hmk)

/-- **Claim 12**: for any distinct vertices `v, w ∈ F` and any
positive integer `i` with `2 * i < m`, if `G.Adj v (A (2i))` and `G.Adj w (A (2i + 1))`, then
`¬ G.Adj w (A (2i - 1))` and `¬ G.Adj w (A (2i))`. -/
theorem forbidden_pairs_of_mem_candidateFirstSet {V : Type*} [Fintype V] {G : Digraph V}
    {m : ℕ} (hG : G.IsOriented) (hm1 : 1 ≤ m) (hlong : HasLongestAntipathOfLength G m)
    (A : AntipathSeq G m) {v w : V}
    (hv : v ∈ candidateFirstSet hm1 A) (hw : w ∈ candidateFirstSet hm1 A) (hvw : v ≠ w)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : 2 * i < m)
    (hvi : G.Adj v (A ⟨2 * i, by omega⟩))
    (hwi1 : G.Adj w (A ⟨2 * i + 1, by omega⟩)) :
    ¬ G.Adj w (A ⟨2 * i - 1, by omega⟩) ∧ ¬ G.Adj w (A ⟨2 * i, by omega⟩) := by
  have hv' := mem_candidateFirstSet.mp hv
  have hw' := mem_candidateFirstSet.mp hw
  have hv_ne1 : v ≠ A ⟨1, Nat.succ_lt_succ hm1⟩ := by
    intro heq
    rw [heq] at hv'
    exact hG.isLoopless _ hv'.1
  have hw_ne1 : w ≠ A ⟨1, Nat.succ_lt_succ hm1⟩ := by
    intro heq
    rw [heq] at hw'
    exact hG.isLoopless _ hw'.1
  have hv_notin : ∀ r : Fin (m + 1), 1 ≤ r.val → v ≠ A r := by
    intro r hr heq
    rcases eq_or_ne r.val 1 with hr1 | hr2
    · exact hv_ne1 (heq.trans (congrArg A (Fin.ext hr1)))
    · exact hv'.2 r (by omega) heq
  have hw_notin : ∀ r : Fin (m + 1), 1 ≤ r.val → w ≠ A r := by
    intro r hr heq
    rcases eq_or_ne r.val 1 with hr1 | hr2
    · exact hw_ne1 (heq.trans (congrArg A (Fin.ext hr1)))
    · exact hw'.2 r (by omega) heq
  have hA_step_fwd : ∀ (r : ℕ) (hr : r < m), r % 2 = 0 →
      G.Adj (A ⟨r, by omega⟩) (A ⟨r + 1, by omega⟩) := by
    intro r hr hev
    have hstep := A.adj_step ⟨r, hr⟩
    have hmod : (⟨r, hr⟩ : Fin m).val % 2 = 0 := hev
    simp only [hmod, ↓reduceIte] at hstep
    exact hstep
  have hA_step_bwd : ∀ (r : ℕ) (hr : r < m), r % 2 ≠ 0 →
      G.Adj (A ⟨r + 1, by omega⟩) (A ⟨r, by omega⟩) := by
    intro r hr hodd
    have hstep := A.adj_step ⟨r, hr⟩
    have hmod : ¬ (⟨r, hr⟩ : Fin m).val % 2 = 0 := hodd
    simp only [hmod, ↓reduceIte] at hstep
    exact hstep
  constructor
  · intro hwi_pred
    let g : Fin (m + 2) → V := fun r ↦
      if h0 : r.val = 0 then A ⟨2 * i, by omega⟩
      else if h1 : r.val = 1 then v
      else if h2 : r.val = 2 * i + 1 then w
      else A ⟨r.val - 1, by have := r.isLt; omega⟩
    have hg_inj : Injective g := by
      intro r₁ r₂ hr
      dsimp only [g] at hr
      split_ifs at hr with h10 h20 h21 h22 h11 h20' h21' h22' h12 h20'' h21'' h22''
      all_goals
        first
        | (ext; omega)
        | (exfalso; exact hvw hr)
        | (exfalso; exact hvw hr.symm)
        | (exfalso; exact hv_notin _ (by dsimp; omega) hr)
        | (exfalso; exact hv_notin _ (by dsimp; omega) hr.symm)
        | (exfalso; exact hw_notin _ (by dsimp; omega) hr)
        | (exfalso; exact hw_notin _ (by dsimp; omega) hr.symm)
        | (have heq := congrArg Fin.val (A.inj hr); dsimp at heq; ext; omega)
    have hg0 : g 0 = A ⟨2 * i, by omega⟩ := by simp [g]
    have hg1_pt : g ⟨1, by omega⟩ = v := by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_left rfl]
    have hg2i1 : g ⟨2 * i + 1, by omega⟩ = w := by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
    have hg_other : ∀ r : Fin (m + 2), r.val ≠ 0 → r.val ≠ 1 → r.val ≠ 2 * i + 1 →
        g r = A ⟨r.val - 1, by have := r.isLt; omega⟩ := by
      intro r h0 h1 h2
      dsimp only [g]
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
    let B : AntipathSeq G.reverse (m + 1) :=
      { toFun := g
        inj := hg_inj
        adj_step := fun r ↦ by
          have hr_lt := r.isLt
          by_cases hr0 : r.val = 0
          · have hev : r.val % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]
            change G.Adj (g r.succ) (g r.castSucc)
            have hc : r.castSucc = 0 := Fin.ext (by simp [hr0])
            have hs : r.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hr0])
            rw [hc, hs, hg0, hg1_pt]; exact hvi
          · by_cases hr1 : r.val = 1
            · have hodd : ¬ r.val % 2 = 0 := by omega
              simp only [hodd, ↓reduceIte]
              change G.Adj (g r.castSucc) (g r.succ)
              have hc : r.castSucc = ⟨1, by omega⟩ := Fin.ext (by simp [hr1])
              have hs_val : g r.succ = A ⟨1, Nat.succ_lt_succ hm1⟩ := by
                rw [hg_other _ (by simp) (by simp [hr1]) (by simp [hr1])]
                exact congrArg A (Fin.ext (by simp [hr1]))
              rw [hc, hg1_pt, hs_val]; exact hv'.1
            · by_cases hr2i : r.val = 2 * i
              · have hev : r.val % 2 = 0 := by omega
                simp only [hev, ↓reduceIte]
                change G.Adj (g r.succ) (g r.castSucc)
                have hc_val : g r.castSucc = A ⟨2 * i - 1, by omega⟩ := by
                  rw [hg_other _ (by simp [hr0]) (by simp [hr1]) (by simp [hr2i])]
                  exact congrArg A (Fin.ext (by simp [hr2i]))
                have hs : r.succ = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [hr2i])
                rw [hc_val, hs, hg2i1]; exact hwi_pred
              · by_cases hr2i1 : r.val = 2 * i + 1
                · have hodd : ¬ r.val % 2 = 0 := by omega
                  simp only [hodd, ↓reduceIte]
                  change G.Adj (g r.castSucc) (g r.succ)
                  have hc : r.castSucc = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [hr2i1])
                  have hs_val : g r.succ = A ⟨2 * i + 1, by omega⟩ := by
                    rw [hg_other _ (by simp) (by simp [hr2i1]) (by simp [hr2i1])]
                    exact congrArg A (Fin.ext (by simp [hr2i1]))
                  rw [hc, hg2i1, hs_val]; exact hwi1
                · have hr_ge2 : 2 ≤ r.val := by omega
                  have hc_val : g r.castSucc = A ⟨r.val - 1, by omega⟩ := by
                    rw [hg_other _ (by simp [hr0]) (by simp [hr1]) (by simp [hr2i1])]
                    exact congrArg A (Fin.ext (by simp))
                  have hs_val : g r.succ = A ⟨r.val, by omega⟩ := by
                    rw [hg_other _ (by rw [Fin.val_succ]; omega)
                      (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)]
                    exact congrArg A (Fin.ext (by simp))
                  by_cases hev : r.val % 2 = 0
                  · simp only [hev, ↓reduceIte]
                    change G.Adj (g r.succ) (g r.castSucc)
                    rw [hc_val, hs_val]
                    have hstep := hA_step_bwd (r.val - 1) (by omega) (by omega)
                    have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r.val, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hidx] at hstep
                  · simp only [hev, ↓reduceIte]
                    change G.Adj (g r.castSucc) (g r.succ)
                    rw [hc_val, hs_val]
                    have hstep := hA_step_fwd (r.val - 1) (by omega) (by omega)
                    have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r.val, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hidx] at hstep }
    exact hlong.2 (m + 1) (Nat.lt_succ_self m)
      (containsSomeAntipathOfLength_reverse_iff.mp ⟨true, ⟨B.toCopy⟩⟩)
  · intro hwi
    let g : Fin (m + 2) → V := fun r ↦
      if hlt : r.val < 2 * i - 1 then A ⟨2 * i - 1 - r.val, by omega⟩
      else if h1 : r.val = 2 * i - 1 then v
      else if h2 : r.val = 2 * i then A ⟨2 * i, by omega⟩
      else if h3 : r.val = 2 * i + 1 then w
      else A ⟨r.val - 1, by have := r.isLt; omega⟩
    have hg_inj : Injective g := by
      intro r₁ r₂ hr
      dsimp only [g] at hr
      split_ifs at hr with h1a h2a h2b h2c h2d h1b h2a' h2b' h2c' h2d'
        h1c h2a'' h2b'' h2c'' h2d'' h1d h2a3 h2b3 h2c3 h2d3
      all_goals
        first
        | (ext; omega)
        | (exfalso; exact hvw hr)
        | (exfalso; exact hvw hr.symm)
        | (exfalso; exact hv_notin _ (by dsimp; omega) hr)
        | (exfalso; exact hv_notin _ (by dsimp; omega) hr.symm)
        | (exfalso; exact hw_notin _ (by dsimp; omega) hr)
        | (exfalso; exact hw_notin _ (by dsimp; omega) hr.symm)
        | (have heq := congrArg Fin.val (A.inj hr); dsimp at heq; ext; omega)
    have hg_lt : ∀ r : Fin (m + 2), r.val < 2 * i - 1 →
        g r = A ⟨2 * i - 1 - r.val, by omega⟩ := fun r hr ↦ by
      dsimp only [g]; rw [dite_eq_left hr]
    have hg_v : g ⟨2 * i - 1, by omega⟩ = v := by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_left rfl]
    have hg_2i : g ⟨2 * i, by omega⟩ = A ⟨2 * i, by omega⟩ := by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
    have hg_w : g ⟨2 * i + 1, by omega⟩ = w := by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left rfl]
    have hg_ge : ∀ r : Fin (m + 2), 2 * i + 2 ≤ r.val →
        g r = A ⟨r.val - 1, by have := r.isLt; omega⟩ := fun r hr ↦ by
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
    let B : AntipathSeq G.reverse (m + 1) :=
      { toFun := g
        inj := hg_inj
        adj_step := fun r ↦ by
          have hr_lt := r.isLt
          by_cases hlt2 : r.val + 1 < 2 * i - 1
          · have hc_val : g r.castSucc = A ⟨2 * i - 2 - r.val + 1, by omega⟩ := by
              rw [hg_lt _ (by simp; omega)]
              exact congrArg A (Fin.ext (by simp; omega))
            have hs_val : g r.succ = A ⟨2 * i - 2 - r.val, by omega⟩ := by
              rw [hg_lt _ (by simp; omega)]
              exact congrArg A (Fin.ext (by simp; omega))
            by_cases hev : r.val % 2 = 0
            · simp only [hev, ↓reduceIte]
              change G.Adj (g r.succ) (g r.castSucc)
              rw [hc_val, hs_val]
              exact hA_step_fwd (2 * i - 2 - r.val) (by omega) (by omega)
            · simp only [hev, ↓reduceIte]
              change G.Adj (g r.castSucc) (g r.succ)
              rw [hc_val, hs_val]
              exact hA_step_bwd (2 * i - 2 - r.val) (by omega) (by omega)
          · by_cases heq_pre : r.val = 2 * i - 2
            · have hev : r.val % 2 = 0 := by omega
              simp only [hev, ↓reduceIte]
              change G.Adj (g r.succ) (g r.castSucc)
              have hc_val : g r.castSucc = A ⟨1, Nat.succ_lt_succ hm1⟩ := by
                rw [hg_lt _ (by simp [heq_pre]; omega)]
                exact congrArg A (Fin.ext (by simp [heq_pre]; omega))
              have hs : r.succ = ⟨2 * i - 1, by omega⟩ := Fin.ext (by simp [heq_pre]; omega)
              rw [hc_val, hs, hg_v]; exact hv'.1
            · by_cases heq1 : r.val = 2 * i - 1
              · have hodd : ¬ r.val % 2 = 0 := by omega
                simp only [hodd, ↓reduceIte]
                change G.Adj (g r.castSucc) (g r.succ)
                have hc : r.castSucc = ⟨2 * i - 1, by omega⟩ := Fin.ext (by simp [heq1])
                have hs : r.succ = ⟨2 * i, by omega⟩ := Fin.ext (by simp [heq1]; omega)
                rw [hc, hs, hg_v, hg_2i]; exact hvi
              · by_cases heq2i : r.val = 2 * i
                · have hev : r.val % 2 = 0 := by omega
                  simp only [hev, ↓reduceIte]
                  change G.Adj (g r.succ) (g r.castSucc)
                  have hc : r.castSucc = ⟨2 * i, by omega⟩ := Fin.ext (by simp [heq2i])
                  have hs : r.succ = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [heq2i])
                  rw [hc, hs, hg_2i, hg_w]; exact hwi
                · by_cases heq2i1 : r.val = 2 * i + 1
                  · have hodd : ¬ r.val % 2 = 0 := by omega
                    simp only [hodd, ↓reduceIte]
                    change G.Adj (g r.castSucc) (g r.succ)
                    have hc : r.castSucc = ⟨2 * i + 1, by omega⟩ := Fin.ext (by simp [heq2i1])
                    have hs_val : g r.succ = A ⟨2 * i + 1, by omega⟩ := by
                      rw [hg_ge _ (by simp [heq2i1])]
                      exact congrArg A (Fin.ext (by simp [heq2i1]))
                    rw [hc, hg_w, hs_val]; exact hwi1
                  · have hr_ge : 2 * i + 2 ≤ r.val := by omega
                    have hc_val : g r.castSucc = A ⟨r.val - 1, by omega⟩ := by
                      rw [hg_ge _ (by simp; omega)]
                      exact congrArg A (Fin.ext (by simp))
                    have hs_val : g r.succ = A ⟨r.val, by omega⟩ := by
                      rw [hg_ge _ (by simp; omega)]
                      exact congrArg A (Fin.ext (by simp))
                    by_cases hev : r.val % 2 = 0
                    · simp only [hev, ↓reduceIte]
                      change G.Adj (g r.succ) (g r.castSucc)
                      rw [hc_val, hs_val]
                      have hstep := hA_step_bwd (r.val - 1) (by omega) (by omega)
                      have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r.val, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      rwa [hidx] at hstep
                    · simp only [hev, ↓reduceIte]
                      change G.Adj (g r.castSucc) (g r.succ)
                      rw [hc_val, hs_val]
                      have hstep := hA_step_fwd (r.val - 1) (by omega) (by omega)
                      have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r.val, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      rwa [hidx] at hstep }
    exact hlong.2 (m + 1) (Nat.lt_succ_self m)
      (containsSomeAntipathOfLength_reverse_iff.mp ⟨true, ⟨B.toCopy⟩⟩)

/-- Number of out-neighbors of `v` in `G` lying inside the finite vertex set `Q`. -/
noncomputable def outAdjCount {V : Type*} (G : Digraph V) (Q : Finset V) (v : V) : ℕ :=
  (@Finset.filter V (fun u ↦ G.Adj v u) (Classical.decPred _) Q).card

private lemma outAdjCount_le_card {V : Type*} {G : Digraph V} (Q : Finset V) (v : V) :
    outAdjCount G Q v ≤ Q.card :=
  @Finset.card_filter_le V Q (fun u ↦ G.Adj v u) (Classical.decPred _)

private lemma outAdjCount_mono {V : Type*} {G : Digraph V} {S T : Finset V} (h : S ⊆ T) (v : V) :
    outAdjCount G S v ≤ outAdjCount G T v :=
  Finset.card_le_card
    (@Finset.filter_subset_filter V (fun u ↦ G.Adj v u) (Classical.decPred _) _ _ h)

private lemma outAdjCount_union_le {V : Type*} [DecidableEq V] {G : Digraph V}
    (S T : Finset V) (v : V) :
    outAdjCount G (S ∪ T) v ≤ outAdjCount G S v + outAdjCount G T v := by
  unfold outAdjCount
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

private lemma outAdjCount_biUnion_le {V : Type*} [DecidableEq V] {ι : Type*} {G : Digraph V}
    (I : Finset ι) (B : ι → Finset V) (v : V) :
    outAdjCount G (I.biUnion B) v ≤ ∑ i ∈ I, outAdjCount G (B i) v := by
  unfold outAdjCount
  rw [Finset.filter_biUnion]
  exact Finset.card_biUnion_le

private lemma outAdjCount_eq_outDegree_of_subset {V : Type*} [Fintype V] {G : Digraph V}
    {S : Finset V} {v : V} (hsub : ∀ u, G.Adj v u → u ∈ S) :
    outAdjCount G S v = G.outDegree v := by
  classical
  rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card']
  unfold outAdjCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Set.mem_toFinset, Digraph.mem_outNeighborSet_iff]
  exact ⟨And.right, fun h ↦ ⟨hsub u h, h⟩⟩

/-- Four-vertex block `{A (4i), A (4i + 1), A (4i + 2), A (4i + 3)}` along `A : AntipathSeq G m`.
-/
noncomputable def blockSet {V : Type*} [DecidableEq V] {G : Digraph V} {m : ℕ}
    (A : AntipathSeq G m) (i : ℕ) (hi : 4 * i + 3 ≤ m) : Finset V :=
  {A ⟨4 * i, by omega⟩, A ⟨4 * i + 1, by omega⟩, A ⟨4 * i + 2, by omega⟩, A ⟨4 * i + 3, by omega⟩}

/-- **Claim 13**: if `2 ≤ #(candidateFirstSet hm1 A)`, then for every
`i` with `4 * i + 3 ≤ m` there are at most `2 * |F| + 1` arcs from `F` into `blockSet A i hi`,
and at most `2 * |F|` arcs from `F` into the initial block `blockSet A 0 h0`. -/
theorem card_edges_candidateFirstSet_block_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {m : ℕ} (hG : G.IsOriented) (hm1 : 1 ≤ m)
    (hlong : HasLongestAntipathOfLength G m) (A : AntipathSeq G m)
    (h2F : 2 ≤ (candidateFirstSet hm1 A).card) :
    (∀ (i : ℕ) (hi : 4 * i + 3 ≤ m),
      ∑ w ∈ candidateFirstSet hm1 A, outAdjCount G (blockSet A i hi) w ≤
        2 * (candidateFirstSet hm1 A).card + 1) ∧
    (∀ (h0 : 3 ≤ m),
      ∑ w ∈ candidateFirstSet hm1 A, outAdjCount G (blockSet A 0 h0) w ≤
        2 * (candidateFirstSet hm1 A).card) := by
  classical
  let F := candidateFirstSet hm1 A
  have hpart2 : ∀ (h0 : 3 ≤ m), ∑ w ∈ F, outAdjCount G (blockSet A 0 h0) w ≤ 2 * F.card := by
    intro h0
    let Q₀ := blockSet A 0 h0
    have hno0 : ∀ w ∈ F, ¬ G.Adj w (A 0) :=
      fun w hw ↦ no_adj_zero_of_mem_candidateFirstSet hG hm1 hlong A hw
    have hsub3 : ∀ w ∈ F,
        (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q₀) ⊆
          {A ⟨1, by omega⟩, A ⟨2, by omega⟩, A ⟨3, by omega⟩} := by
      intro w hw u hu
      simp only [Finset.mem_filter, Q₀, blockSet, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu.1 with rfl | rfl | rfl | rfl
      · exact absurd hu.2 (hno0 w hw)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hle3 : ∀ w ∈ F, outAdjCount G Q₀ w ≤ 3 := fun w hw ↦ by
      have hle := Finset.card_le_card (hsub3 w hw)
      have hcard3 : ({A ⟨1, by omega⟩, A ⟨2, by omega⟩, A ⟨3, by omega⟩} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
      exact hle.trans hcard3
    by_cases hex23 : ∃ v ∈ F, G.Adj v (A ⟨2, by omega⟩) ∧ G.Adj v (A ⟨3, by omega⟩)
    · obtain ⟨v, hvF, hv2, hv3⟩ := hex23
      have hother_le1 : ∀ w ∈ F.erase v, outAdjCount G Q₀ w ≤ 1 := by
        intro w hw_er
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_er).1
        have hwF : w ∈ F := (Finset.mem_erase.mp hw_er).2
        have hw1 : G.Adj w (A ⟨1, Nat.succ_lt_succ hm1⟩) := (mem_candidateFirstSet.mp hwF).1
        have hno_w2 : ¬ G.Adj w (A ⟨2, by omega⟩) := by
          intro hw2
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hwF hvF hwv
            (i := 1) (by omega) (by omega) hw2 hv3
          exact hforb.2 hv2
        have hno_w3 : ¬ G.Adj w (A ⟨3, by omega⟩) := by
          intro hw3
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hvF hwF hwv.symm
            (i := 1) (by omega) (by omega) hv2 hw3
          exact hforb.1 hw1
        have hsub1 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q₀) ⊆
            {A ⟨1, by omega⟩} := by
          intro u hu
          have hu3 := hsub3 w hwF hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 ⊢
          have hadj : G.Adj w u := (Finset.mem_filter.mp hu).2
          rcases hu3 with rfl | rfl | rfl
          · rfl
          · exact absurd hadj hno_w2
          · exact absurd hadj hno_w3
        exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
      have hsplit := Finset.add_sum_erase F (fun w ↦ outAdjCount G Q₀ w) hvF
      have hsum_er : ∑ w ∈ F.erase v, outAdjCount G Q₀ w ≤ (F.erase v).card := by
        calc
          ∑ w ∈ F.erase v, outAdjCount G Q₀ w
              ≤ ∑ _w ∈ F.erase v, 1 := Finset.sum_le_sum hother_le1
          _ = (F.erase v).card := by simp
      have hcard_er : (F.erase v).card = F.card - 1 := Finset.card_erase_of_mem hvF
      have hv_le3 : outAdjCount G Q₀ v ≤ 3 := hle3 v hvF
      change ∑ w ∈ F, outAdjCount G Q₀ w ≤ 2 * F.card
      calc
        ∑ w ∈ F, outAdjCount G Q₀ w
            = outAdjCount G Q₀ v + ∑ w ∈ F.erase v, outAdjCount G Q₀ w := hsplit.symm
        _ ≤ 3 + (F.card - 1) := Nat.add_le_add hv_le3 (hcard_er ▸ hsum_er)
        _ ≤ 2 * F.card := by have : 2 ≤ F.card := h2F; omega
    · push Not at hex23
      have hle2 : ∀ w ∈ F, outAdjCount G Q₀ w ≤ 2 := by
        intro w hwF
        have hnot_both := hex23 w hwF
        by_cases hw2 : G.Adj w (A ⟨2, by omega⟩)
        · have hw3 : ¬ G.Adj w (A ⟨3, by omega⟩) := hnot_both hw2
          have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q₀) ⊆
              {A ⟨1, by omega⟩, A ⟨2, by omega⟩} := by
            intro u hu
            have hu3 := hsub3 w hwF hu
            have hadj : G.Adj w u := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 ⊢
            rcases hu3 with rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
            · exact absurd hadj hw3
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        · have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q₀) ⊆
              {A ⟨1, by omega⟩, A ⟨3, by omega⟩} := by
            intro u hu
            have hu3 := hsub3 w hwF hu
            have hadj : G.Adj w u := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu3 ⊢
            rcases hu3 with rfl | rfl | rfl
            · exact .inl rfl
            · exact absurd hadj hw2
            · exact .inr rfl
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      calc
        ∑ w ∈ F, outAdjCount G Q₀ w ≤ ∑ _w ∈ F, 2 := Finset.sum_le_sum hle2
        _ = 2 * F.card := by simp [Nat.mul_comm]
  refine ⟨?_, hpart2⟩
  intro i hi
  rcases eq_or_ne i 0 with rfl | hi_pos
  · exact (hpart2 hi).trans (Nat.le_succ _)
  · let Q := blockSet A i hi
    have h4i0 : A ⟨4 * i, by omega⟩ = A ⟨2 * (2 * i), by omega⟩ :=
      congrArg A (Fin.ext (by dsimp; omega))
    have h4i1 : A ⟨4 * i + 1, by omega⟩ = A ⟨2 * (2 * i) + 1, by omega⟩ :=
      congrArg A (Fin.ext (by dsimp; omega))
    have h4i1' : A ⟨4 * i + 1, by omega⟩ = A ⟨2 * (2 * i + 1) - 1, by omega⟩ :=
      congrArg A (Fin.ext (by dsimp; omega))
    have h4i2 : A ⟨4 * i + 2, by omega⟩ = A ⟨2 * (2 * i + 1), by omega⟩ :=
      congrArg A (Fin.ext (by dsimp; omega))
    have h4i3 : A ⟨4 * i + 3, by omega⟩ = A ⟨2 * (2 * i + 1) + 1, by omega⟩ :=
      congrArg A (Fin.ext (by dsimp; omega))
    have hQ_le4 : ∀ w, outAdjCount G Q w ≤ 4 := fun w ↦ by
      have h1 := outAdjCount_le_card (G := G) Q w
      have hcard4 : Q.card ≤ 4 := by
        dsimp [Q, blockSet]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
      exact h1.trans hcard4
    have hadj_of_count4 : ∀ w, outAdjCount G Q w = 4 →
        G.Adj w (A ⟨4 * i, by omega⟩) ∧ G.Adj w (A ⟨4 * i + 1, by omega⟩) ∧
        G.Adj w (A ⟨4 * i + 2, by omega⟩) ∧ G.Adj w (A ⟨4 * i + 3, by omega⟩) := by
      intro w hcnt
      have hQ_eq4 : Q.card = 4 := by
        have h1 := outAdjCount_le_card (G := G) Q w
        have hcard4 : Q.card ≤ 4 := by
          dsimp [Q, blockSet]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
        omega
      have hfilt_eq : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) = Q :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          change Q.card ≤ outAdjCount G Q w; omega)
      have hmem_all : ∀ x ∈ Q, G.Adj w x := fun x hx ↦ by
        rw [← hfilt_eq] at hx
        exact (Finset.mem_filter.mp hx).2
      refine ⟨hmem_all _ ?_, hmem_all _ ?_, hmem_all _ ?_, hmem_all _ ?_⟩ <;>
        simp [Q, blockSet]
    by_cases hex4 : ∃ v ∈ F, outAdjCount G Q v = 4
    · obtain ⟨v, hvF, hv4⟩ := hex4
      obtain ⟨hv0, hv1, hv2, hv3⟩ := hadj_of_count4 v hv4
      have hother_le1 : ∀ w ∈ F.erase v, outAdjCount G Q w ≤ 1 := by
        intro w hw_er
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_er).1
        have hwF : w ∈ F := (Finset.mem_erase.mp hw_er).2
        have hno_w0 : ¬ G.Adj w (A ⟨4 * i, by omega⟩) := by
          intro hw0
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hwF hvF hwv
            (i := 2 * i) (by omega) (by omega) (h4i0 ▸ hw0) (h4i1 ▸ hv1)
          exact hforb.2 (h4i0 ▸ hv0)
        have hno_w2 : ¬ G.Adj w (A ⟨4 * i + 2, by omega⟩) := by
          intro hw2
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hwF hvF hwv
            (i := 2 * i + 1) (by omega) (by omega) (h4i2 ▸ hw2) (h4i3 ▸ hv3)
          exact hforb.2 (h4i2 ▸ hv2)
        have hno_both : ¬ (G.Adj w (A ⟨4 * i + 1, by omega⟩) ∧
            G.Adj w (A ⟨4 * i + 3, by omega⟩)) := by
          rintro ⟨hw1, hw3⟩
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hvF hwF hwv.symm
            (i := 2 * i + 1) (by omega) (by omega) (h4i2 ▸ hv2) (h4i3 ▸ hw3)
          exact hforb.1 (h4i1' ▸ hw1)
        by_cases hw1 : G.Adj w (A ⟨4 * i + 1, by omega⟩)
        · have hw3 : ¬ G.Adj w (A ⟨4 * i + 3, by omega⟩) := fun h ↦ hno_both ⟨hw1, h⟩
          have hsub1 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
              {A ⟨4 * i + 1, by omega⟩} := by
            intro u hu
            simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
              Finset.mem_singleton] at hu ⊢
            rcases hu.1 with rfl | rfl | rfl | rfl
            · exact absurd hu.2 hno_w0
            · rfl
            · exact absurd hu.2 hno_w2
            · exact absurd hu.2 hw3
          exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
        · have hsub1 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
              {A ⟨4 * i + 3, by omega⟩} := by
            intro u hu
            simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
              Finset.mem_singleton] at hu ⊢
            rcases hu.1 with rfl | rfl | rfl | rfl
            · exact absurd hu.2 hno_w0
            · exact absurd hu.2 hw1
            · exact absurd hu.2 hno_w2
            · rfl
          exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
      have hsplit := Finset.add_sum_erase F (fun w ↦ outAdjCount G Q w) hvF
      have hsum_er : ∑ w ∈ F.erase v, outAdjCount G Q w ≤ (F.erase v).card :=
        (Finset.sum_le_sum hother_le1).trans (by simp)
      have hcard_er : (F.erase v).card = F.card - 1 := Finset.card_erase_of_mem hvF
      change ∑ w ∈ F, outAdjCount G Q w ≤ 2 * F.card + 1
      calc
        ∑ w ∈ F, outAdjCount G Q w
            = outAdjCount G Q v + ∑ w ∈ F.erase v, outAdjCount G Q w := hsplit.symm
        _ ≤ 4 + (F.card - 1) := Nat.add_le_add hv4.le (hcard_er ▸ hsum_er)
        _ ≤ 2 * F.card + 1 := by have : 2 ≤ F.card := h2F; omega
    · push Not at hex4
      have hle3 : ∀ w ∈ F, outAdjCount G Q w ≤ 3 := fun w hwF ↦
        Nat.lt_succ_iff.mp (lt_of_le_of_ne (hQ_le4 w) (hex4 w hwF))
      have hno_two3 : ∀ v ∈ F, ∀ w ∈ F, v ≠ w →
          outAdjCount G Q v = 3 → outAdjCount G Q w = 3 → False := by
        intro v hvF w hwF hvw hv3 hw3
        have hno_both : ∀ x y : V, x ∈ F → y ∈ F → x ≠ y →
            outAdjCount G Q y = 3 →
            ¬ (G.Adj x (A ⟨4 * i + 2, by omega⟩) ∧ G.Adj y (A ⟨4 * i + 3, by omega⟩)) := by
          rintro x y hxF hyF hxy hy3 ⟨hx2, hy3_adj⟩
          have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hxF hyF hxy
            (i := 2 * i + 1) (by omega) (by omega) (h4i2 ▸ hx2) (h4i3 ▸ hy3_adj)
          have hsub2 : (@Finset.filter V (fun u ↦ G.Adj y u) (Classical.decPred _) Q) ⊆
              {A ⟨4 * i, by omega⟩, A ⟨4 * i + 3, by omega⟩} := by
            intro u hu
            simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
              Finset.mem_singleton] at hu ⊢
            rcases hu.1 with rfl | rfl | rfl | rfl
            · exact .inl rfl
            · exact absurd (h4i1' ▸ hu.2) hforb.1
            · exact absurd (h4i2 ▸ hu.2) hforb.2
            · exact .inr rfl
          have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
          change outAdjCount G Q y ≤ 2 at hle2
          omega
        have hv_not23 : ¬ (G.Adj v (A ⟨4 * i + 2, by omega⟩) ∧
            G.Adj v (A ⟨4 * i + 3, by omega⟩)) := by
          rintro ⟨hv2, hv3_adj⟩
          by_cases hw3_adj : G.Adj w (A ⟨4 * i + 3, by omega⟩)
          · exact hno_both v w hvF hwF hvw hw3 ⟨hv2, hw3_adj⟩
          · have hw2_adj : G.Adj w (A ⟨4 * i + 2, by omega⟩) := by
              by_contra hnot
              have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
                  {A ⟨4 * i, by omega⟩, A ⟨4 * i + 1, by omega⟩} := by
                intro u hu
                simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                  Finset.mem_singleton] at hu ⊢
                rcases hu.1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd hu.2 hnot
                · exact absurd hu.2 hw3_adj
              have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
              change outAdjCount G Q w ≤ 2 at hle2
              omega
            exact hno_both w v hwF hvF hvw.symm hv3 ⟨hw2_adj, hv3_adj⟩
        have hw_not23 : ¬ (G.Adj w (A ⟨4 * i + 2, by omega⟩) ∧
            G.Adj w (A ⟨4 * i + 3, by omega⟩)) := by
          rintro ⟨hw2, hw3_adj⟩
          by_cases hv3_adj : G.Adj v (A ⟨4 * i + 3, by omega⟩)
          · exact hno_both w v hwF hvF hvw.symm hv3 ⟨hw2, hv3_adj⟩
          · have hv2_adj : G.Adj v (A ⟨4 * i + 2, by omega⟩) := by
              by_contra hnot
              have hsub2 : (@Finset.filter V (fun u ↦ G.Adj v u) (Classical.decPred _) Q) ⊆
                  {A ⟨4 * i, by omega⟩, A ⟨4 * i + 1, by omega⟩} := by
                intro u hu
                simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                  Finset.mem_singleton] at hu ⊢
                rcases hu.1 with rfl | rfl | rfl | rfl
                · exact .inl rfl
                · exact .inr rfl
                · exact absurd hu.2 hnot
                · exact absurd hu.2 hv3_adj
              have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
              change outAdjCount G Q v ≤ 2 at hle2
              omega
            exact hno_both v w hvF hwF hvw hw3 ⟨hv2_adj, hw3_adj⟩
        have hv0 : G.Adj v (A ⟨4 * i, by omega⟩) := by
          by_contra hnot
          have hnot_all23 : ¬ (G.Adj v (A ⟨4 * i + 2, by omega⟩) ∧
              G.Adj v (A ⟨4 * i + 3, by omega⟩)) := hv_not23
          by_cases hv2 : G.Adj v (A ⟨4 * i + 2, by omega⟩)
          · have hv3_adj : ¬ G.Adj v (A ⟨4 * i + 3, by omega⟩) := fun h ↦ hnot_all23 ⟨hv2, h⟩
            have hsub2 : (@Finset.filter V (fun u ↦ G.Adj v u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i + 1, by omega⟩, A ⟨4 * i + 2, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact absurd hu.2 hnot
              · exact .inl rfl
              · exact .inr rfl
              · exact absurd hu.2 hv3_adj
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q v ≤ 2 at hle2
            omega
          · have hsub2 : (@Finset.filter V (fun u ↦ G.Adj v u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i + 1, by omega⟩, A ⟨4 * i + 3, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact absurd hu.2 hnot
              · exact .inl rfl
              · exact absurd hu.2 hv2
              · exact .inr rfl
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q v ≤ 2 at hle2
            omega
        have hw0 : G.Adj w (A ⟨4 * i, by omega⟩) := by
          by_contra hnot
          by_cases hw2 : G.Adj w (A ⟨4 * i + 2, by omega⟩)
          · have hw3_adj : ¬ G.Adj w (A ⟨4 * i + 3, by omega⟩) := fun h ↦ hw_not23 ⟨hw2, h⟩
            have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i + 1, by omega⟩, A ⟨4 * i + 2, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact absurd hu.2 hnot
              · exact .inl rfl
              · exact .inr rfl
              · exact absurd hu.2 hw3_adj
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q w ≤ 2 at hle2
            omega
          · have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i + 1, by omega⟩, A ⟨4 * i + 3, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact absurd hu.2 hnot
              · exact .inl rfl
              · exact absurd hu.2 hw2
              · exact .inr rfl
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q w ≤ 2 at hle2
            omega
        have hw1 : G.Adj w (A ⟨4 * i + 1, by omega⟩) := by
          by_contra hnot
          by_cases hw2 : G.Adj w (A ⟨4 * i + 2, by omega⟩)
          · have hw3_adj : ¬ G.Adj w (A ⟨4 * i + 3, by omega⟩) := fun h ↦ hw_not23 ⟨hw2, h⟩
            have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i, by omega⟩, A ⟨4 * i + 2, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact absurd hu.2 hnot
              · exact .inr rfl
              · exact absurd hu.2 hw3_adj
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q w ≤ 2 at hle2
            omega
          · have hsub2 : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) Q) ⊆
                {A ⟨4 * i, by omega⟩, A ⟨4 * i + 3, by omega⟩} := by
              intro u hu
              simp only [Finset.mem_filter, Q, blockSet, Finset.mem_insert,
                Finset.mem_singleton] at hu ⊢
              rcases hu.1 with rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact absurd hu.2 hnot
              · exact absurd hu.2 hw2
              · exact .inr rfl
            have hle2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
            change outAdjCount G Q w ≤ 2 at hle2
            omega
        have hforb := forbidden_pairs_of_mem_candidateFirstSet hG hm1 hlong A hvF hwF hvw
          (i := 2 * i) (by omega) (by omega) (h4i0 ▸ hv0) (h4i1 ▸ hw1)
        exact hforb.2 (h4i0 ▸ hw0)
      by_cases hex3 : ∃ v ∈ F, outAdjCount G Q v = 3
      · obtain ⟨v, hvF, hv3⟩ := hex3
        have hother_le2 : ∀ w ∈ F.erase v, outAdjCount G Q w ≤ 2 := by
          intro w hw_er
          have hwv : w ≠ v := (Finset.mem_erase.mp hw_er).1
          have hwF : w ∈ F := (Finset.mem_erase.mp hw_er).2
          have hw_le3 := hle3 w hwF
          by_contra hgt
          have hw3 : outAdjCount G Q w = 3 := by omega
          exact hno_two3 v hvF w hwF hwv.symm hv3 hw3
        have hsplit := Finset.add_sum_erase F (fun w ↦ outAdjCount G Q w) hvF
        have hsum_er : ∑ w ∈ F.erase v, outAdjCount G Q w ≤ 2 * (F.erase v).card := by
          calc
            ∑ w ∈ F.erase v, outAdjCount G Q w
                ≤ ∑ _w ∈ F.erase v, 2 := Finset.sum_le_sum hother_le2
            _ = 2 * (F.erase v).card := by simp [Nat.mul_comm]
        have hcard_er : (F.erase v).card = F.card - 1 := Finset.card_erase_of_mem hvF
        change ∑ w ∈ F, outAdjCount G Q w ≤ 2 * F.card + 1
        calc
          ∑ w ∈ F, outAdjCount G Q w
              = outAdjCount G Q v + ∑ w ∈ F.erase v, outAdjCount G Q w := hsplit.symm
          _ ≤ 3 + 2 * (F.card - 1) := Nat.add_le_add hv3.le (hcard_er ▸ hsum_er)
          _ ≤ 2 * F.card + 1 := by have : 2 ≤ F.card := h2F; omega
      · push Not at hex3
        have hle2 : ∀ w ∈ F, outAdjCount G Q w ≤ 2 := fun w hwF ↦ by
          have := hle3 w hwF
          have := hex3 w hwF
          omega
        calc
          ∑ w ∈ F, outAdjCount G Q w ≤ ∑ _w ∈ F, 2 := Finset.sum_le_sum hle2
          _ = 2 * F.card := by simp [Nat.mul_comm]
          _ ≤ 2 * F.card + 1 := Nat.le_succ _

private theorem not_hasLongestAntipathOfLength_of_inNeighbors {V : Type*} [Fintype V]
    {G : Digraph V} {k m : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hpd : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (minPseudoSemidegree G : ℝ))
    (hm3 : 3 ≤ m) (hm_odd : Odd m) (hmk : m < k)
    (hlong : HasLongestAntipathOfLength G m) (A : AntipathSeq G m)
    (hF_in : (minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 ≤
      ((G.inNeighborSet (A ⟨1, by omega⟩) \ Set.range A).ncard : ℝ)) :
    False := by
  classical
  have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_real : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ) := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) - 3) := by
      have : (1 : ℝ) ≤ (k : ℝ) - 3 := by linarith
      simpa using Real.sqrt_le_sqrt this
    linarith
  have hm1 : 1 ≤ m := by omega
  let F := candidateFirstSet hm1 A
  let extIn : Finset V := (G.inNeighborSet (A ⟨1, Nat.succ_lt_succ hm1⟩) \ Set.range A).toFinset
  have hsub_F : insert (A 0) extIn ⊆ F := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact zero_mem_candidateFirstSet hm1 A
    · rw [Set.mem_toFinset, Set.mem_sdiff, Digraph.mem_inNeighborSet_iff] at hw
      rw [mem_candidateFirstSet]
      exact ⟨hw.1, fun r _ heq ↦ hw.2 ⟨r, heq.symm⟩⟩
  have h0_notin : A 0 ∉ extIn := fun h ↦ by
    rw [Set.mem_toFinset, Set.mem_sdiff] at h
    exact h.2 ⟨0, rfl⟩
  have hcard_F : extIn.card + 1 ≤ F.card := by
    simpa [Finset.card_insert_of_notMem h0_notin] using Finset.card_le_card hsub_F
  have hext_pos_real : (0 : ℝ) < (extIn.card : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card']
    linarith
  have hext_pos : 1 ≤ extIn.card := by
    have : 0 < extIn.card := by exact_mod_cast hext_pos_real
    omega
  have h2F : 2 ≤ F.card := by omega
  have hF_real : (minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 + 1 ≤ (F.card : ℝ) := by
    have h1 : (extIn.card : ℝ) + 1 ≤ (F.card : ℝ) := by exact_mod_cast hcard_F
    rw [← Set.ncard_eq_toFinset_card'] at h1
    linarith
  have hclaim13 := card_edges_candidateFirstSet_block_le hG hm1 hlong A h2F
  let VA : Finset V := Finset.univ.image A
  have hout_VA : ∀ w ∈ F, outAdjCount G VA w = G.outDegree w := fun w hw ↦
    outAdjCount_eq_outDegree_of_subset fun u hu ↦ Finset.mem_image.mpr
      (by obtain ⟨r, rfl⟩ := adj_mem_range_of_mem_candidateFirstSet hG hm1 hlong A hw hu
          exact ⟨r, Finset.mem_univ _, rfl⟩)
  have hsum_lb : minPseudoSemidegree G * F.card ≤ ∑ w ∈ F, outAdjCount G VA w := by
    calc
      minPseudoSemidegree G * F.card
          = ∑ _w ∈ F, minPseudoSemidegree G := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ F, G.outDegree w := Finset.sum_le_sum fun w hw ↦
            minPseudoSemidegree_le_outDegree_of_adj (mem_candidateFirstSet.mp hw).1
      _ = ∑ w ∈ F, outAdjCount G VA w := Finset.sum_congr rfl fun w hw ↦ (hout_VA w hw).symm
  have hsum_ub : 4 * (∑ w ∈ F, outAdjCount G VA w) ≤ 2 * k * F.card + (k - 4) := by
    have hm_mod : m % 4 = 1 ∨ m % 4 = 3 := by
      obtain ⟨s, rfl⟩ := hm_odd
      omega
    rcases hm_mod with hm1_mod | hm3_mod
    · let q := (m - 1) / 4
      have hq1 : 1 ≤ q := by omega
      have hm_eq : m = 4 * q + 1 := by omega
      let midBlocks : Finset V := (Finset.Ico 1 q).biUnion fun i ↦
        if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅
      let tailPair : Finset V := {A ⟨m - 1, by omega⟩, A ⟨m, Nat.lt_succ_self m⟩}
      have hcov : VA ⊆ blockSet A 0 (by omega) ∪ midBlocks ∪ tailPair := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨r, _, rfl⟩ := hu
        by_cases hr4 : r.val / 4 = 0
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          have hmod4 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
          rcases hmod4 with hr0 | hr1 | hr2 | hr3
          · have : A r = A ⟨4 * 0, by omega⟩ := congrArg A (Fin.ext (by simp [hr0]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 1, by omega⟩ := congrArg A (Fin.ext (by simp [hr1]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 2, by omega⟩ := congrArg A (Fin.ext (by simp [hr2]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 3, by omega⟩ := congrArg A (Fin.ext (by simp [hr3]))
            rw [this]; simp [blockSet]
        · by_cases hrq : r.val / 4 < q
          · apply Finset.mem_union_left
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨r.val / 4, Finset.mem_Ico.mpr ⟨by omega, hrq⟩, ?_⟩
            have hi : 4 * (r.val / 4) + 3 ≤ m := by omega
            rw [dite_eq_left hi]
            have hrem : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
            rcases hrem with h0 | h1 | h2 | h3
            · have : A r = A ⟨4 * (r.val / 4), by omega⟩ := congrArg A (Fin.ext (by dsimp; omega))
              rw [this]; simp [blockSet]
            · have : A r = A ⟨4 * (r.val / 4) + 1, by omega⟩ :=
                congrArg A (Fin.ext (by dsimp; omega))
              rw [this]; simp [blockSet]
            · have : A r = A ⟨4 * (r.val / 4) + 2, by omega⟩ :=
                congrArg A (Fin.ext (by dsimp; omega))
              rw [this]; simp [blockSet]
            · have : A r = A ⟨4 * (r.val / 4) + 3, by omega⟩ :=
                congrArg A (Fin.ext (by dsimp; omega))
              rw [this]; simp [blockSet]
          · apply Finset.mem_union_right
            have hr_last : r.val = m - 1 ∨ r.val = m := by have := r.isLt; omega
            rcases hr_last with hr_p | hr_m
            · have : A r = A ⟨m - 1, by omega⟩ := congrArg A (Fin.ext hr_p)
              rw [this]; simp [tailPair]
            · have : A r = A ⟨m, Nat.lt_succ_self m⟩ := congrArg A (Fin.ext hr_m)
              rw [this]; simp [tailPair]
      have hno_last : ∀ w ∈ F, ¬ G.Adj w (A ⟨m, Nat.lt_succ_self m⟩) :=
        fun w hw ↦ no_adj_last_of_mem_candidateFirstSet hG hk_real hm3 hm_odd hmk hlong A hw
      have htail_le : ∀ w ∈ F, outAdjCount G tailPair w ≤ 1 := fun w hw ↦ by
        have hsub : (@Finset.filter V (fun u ↦ G.Adj w u) (Classical.decPred _) tailPair) ⊆
            {A ⟨m - 1, by omega⟩} := by
          intro u hu
          simp only [Finset.mem_filter, tailPair, Finset.mem_insert,
            Finset.mem_singleton] at hu ⊢
          rcases hu.1 with rfl | rfl
          · rfl
          · exact absurd hu.2 (hno_last w hw)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hmid_le : ∀ i ∈ Finset.Ico 1 q,
          ∑ w ∈ F, outAdjCount G (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w ≤
            2 * F.card + 1 := by
        intro i hi_mem
        have hi_lt : i < q := (Finset.mem_Ico.mp hi_mem).2
        have hi : 4 * i + 3 ≤ m := by omega
        simp only [hi, ↓reduceDIte]
        exact hclaim13.1 i hi
      have hsum_step : ∑ w ∈ F, outAdjCount G VA w ≤
          2 * F.card + (q - 1) * (2 * F.card + 1) + F.card := by
        calc
          ∑ w ∈ F, outAdjCount G VA w
              ≤ ∑ w ∈ F, outAdjCount G (blockSet A 0 (by omega) ∪ midBlocks ∪ tailPair) w :=
                Finset.sum_le_sum fun w _ ↦ outAdjCount_mono hcov w
          _ ≤ ∑ w ∈ F, (outAdjCount G (blockSet A 0 (by omega)) w +
                outAdjCount G midBlocks w + outAdjCount G tailPair w) :=
                Finset.sum_le_sum fun w _ ↦ (outAdjCount_union_le _ _ w).trans
                  (Nat.add_le_add_right (outAdjCount_union_le _ _ w) _)
          _ = (∑ w ∈ F, outAdjCount G (blockSet A 0 (by omega)) w) +
                (∑ w ∈ F, outAdjCount G midBlocks w) + (∑ w ∈ F, outAdjCount G tailPair w) := by
                simp only [Finset.sum_add_distrib]
          _ ≤ 2 * F.card + (∑ i ∈ Finset.Ico 1 q, ∑ w ∈ F, outAdjCount G
                (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w) + F.card := by
                refine Nat.add_le_add (Nat.add_le_add (hclaim13.2 (by omega)) ?_) ?_
                · calc
                    ∑ w ∈ F, outAdjCount G midBlocks w
                        ≤ ∑ w ∈ F, ∑ i ∈ Finset.Ico 1 q, outAdjCount G
                            (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w :=
                          Finset.sum_le_sum fun w _ ↦ outAdjCount_biUnion_le _ _ w
                    _ = ∑ i ∈ Finset.Ico 1 q, ∑ w ∈ F, outAdjCount G
                          (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w :=
                          Finset.sum_comm
                · calc
                    ∑ w ∈ F, outAdjCount G tailPair w
                        ≤ ∑ _w ∈ F, 1 := Finset.sum_le_sum htail_le
                    _ = F.card := by simp
          _ ≤ 2 * F.card + (∑ _i ∈ Finset.Ico 1 q, (2 * F.card + 1)) + F.card := by
                refine Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum hmid_le) _) _
          _ = 2 * F.card + (q - 1) * (2 * F.card + 1) + F.card := by
                simp [Nat.card_Ico]
      have hk2 : 4 * (2 * q + 1) ≤ 2 * k := by omega
      have hq4 : 4 * (q - 1) ≤ k - 4 := by omega
      obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq1
      calc
        4 * ∑ w ∈ F, outAdjCount G VA w
            ≤ 4 * (2 * F.card + (q - 1) * (2 * F.card + 1) + F.card) :=
              Nat.mul_le_mul_left 4 hsum_step
        _ = 4 * (2 * q + 1) * F.card + 4 * (q - 1) := by
              rw [hq']; simp only [Nat.add_sub_cancel]; ring
        _ ≤ 2 * k * F.card + (k - 4) := Nat.add_le_add (Nat.mul_le_mul_right _ hk2) hq4
    · let q := (m - 3) / 4
      have hm_eq : m = 4 * q + 3 := by omega
      let midBlocks : Finset V := (Finset.Ico 1 (q + 1)).biUnion fun i ↦
        if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅
      have hcov : VA ⊆ blockSet A 0 (by omega) ∪ midBlocks := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨r, _, rfl⟩ := hu
        by_cases hr4 : r.val / 4 = 0
        · apply Finset.mem_union_left
          have hmod4 : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
          rcases hmod4 with hr0 | hr1 | hr2 | hr3
          · have : A r = A ⟨4 * 0, by omega⟩ := congrArg A (Fin.ext (by simp [hr0]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 1, by omega⟩ := congrArg A (Fin.ext (by simp [hr1]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 2, by omega⟩ := congrArg A (Fin.ext (by simp [hr2]))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * 0 + 3, by omega⟩ := congrArg A (Fin.ext (by simp [hr3]))
            rw [this]; simp [blockSet]
        · apply Finset.mem_union_right
          have hrq : r.val / 4 < q + 1 := by have := r.isLt; omega
          refine Finset.mem_biUnion.mpr ⟨r.val / 4, Finset.mem_Ico.mpr ⟨by omega, hrq⟩, ?_⟩
          have hi : 4 * (r.val / 4) + 3 ≤ m := by omega
          rw [dite_eq_left hi]
          have hrem : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
          rcases hrem with h0 | h1 | h2 | h3
          · have : A r = A ⟨4 * (r.val / 4), by omega⟩ := congrArg A (Fin.ext (by dsimp; omega))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * (r.val / 4) + 1, by omega⟩ :=
              congrArg A (Fin.ext (by dsimp; omega))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * (r.val / 4) + 2, by omega⟩ :=
              congrArg A (Fin.ext (by dsimp; omega))
            rw [this]; simp [blockSet]
          · have : A r = A ⟨4 * (r.val / 4) + 3, by omega⟩ :=
              congrArg A (Fin.ext (by dsimp; omega))
            rw [this]; simp [blockSet]
      have hmid_le : ∀ i ∈ Finset.Ico 1 (q + 1),
          ∑ w ∈ F, outAdjCount G (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w ≤
            2 * F.card + 1 := by
        intro i hi_mem
        have hi_lt : i < q + 1 := (Finset.mem_Ico.mp hi_mem).2
        have hi : 4 * i + 3 ≤ m := by omega
        simp only [hi, ↓reduceDIte]
        exact hclaim13.1 i hi
      have hsum_step : ∑ w ∈ F, outAdjCount G VA w ≤
          2 * F.card + q * (2 * F.card + 1) := by
        calc
          ∑ w ∈ F, outAdjCount G VA w
              ≤ ∑ w ∈ F, outAdjCount G (blockSet A 0 (by omega) ∪ midBlocks) w :=
                Finset.sum_le_sum fun w _ ↦ outAdjCount_mono hcov w
          _ ≤ ∑ w ∈ F, (outAdjCount G (blockSet A 0 (by omega)) w + outAdjCount G midBlocks w) :=
                Finset.sum_le_sum fun w _ ↦ outAdjCount_union_le _ _ w
          _ = (∑ w ∈ F, outAdjCount G (blockSet A 0 (by omega)) w) +
                (∑ w ∈ F, outAdjCount G midBlocks w) := by
                simp only [Finset.sum_add_distrib]
          _ ≤ 2 * F.card + ∑ i ∈ Finset.Ico 1 (q + 1), ∑ w ∈ F, outAdjCount G
                (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w := by
                refine Nat.add_le_add (hclaim13.2 (by omega)) ?_
                calc
                  ∑ w ∈ F, outAdjCount G midBlocks w
                      ≤ ∑ w ∈ F, ∑ i ∈ Finset.Ico 1 (q + 1), outAdjCount G
                          (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w :=
                        Finset.sum_le_sum fun w _ ↦ outAdjCount_biUnion_le _ _ w
                  _ = ∑ i ∈ Finset.Ico 1 (q + 1), ∑ w ∈ F, outAdjCount G
                        (if hi : 4 * i + 3 ≤ m then blockSet A i hi else ∅) w :=
                        Finset.sum_comm
          _ ≤ 2 * F.card + ∑ _i ∈ Finset.Ico 1 (q + 1), (2 * F.card + 1) :=
                Nat.add_le_add_left (Finset.sum_le_sum hmid_le) _
          _ = 2 * F.card + q * (2 * F.card + 1) := by simp [Nat.card_Ico]
      have hk2 : 4 * (2 * q + 2) ≤ 2 * k := by omega
      have hq4 : 4 * q ≤ k - 4 := by omega
      calc
        4 * ∑ w ∈ F, outAdjCount G VA w
            ≤ 4 * (2 * F.card + q * (2 * F.card + 1)) := Nat.mul_le_mul_left 4 hsum_step
        _ = 4 * (2 * q + 2) * F.card + 4 * q := by ring
        _ ≤ 2 * k * F.card + (k - 4) := Nat.add_le_add (Nat.mul_le_mul_right _ hk2) hq4
  have hnat_ineq : 4 * minPseudoSemidegree G * F.card ≤ 2 * k * F.card + (k - 4) := by
    calc
      4 * minPseudoSemidegree G * F.card
          = 4 * (minPseudoSemidegree G * F.card) := by ring
      _ ≤ 4 * (∑ w ∈ F, outAdjCount G VA w) := Nat.mul_le_mul_left 4 hsum_lb
      _ ≤ 2 * k * F.card + (k - 4) := hsum_ub
  have hreal_ineq : (4 : ℝ) * (minPseudoSemidegree G : ℝ) * (F.card : ℝ) ≤
      2 * (k : ℝ) * (F.card : ℝ) + ((k : ℝ) - 4) := by
    have hcast : ((4 * minPseudoSemidegree G * F.card : ℕ) : ℝ) ≤
        ((2 * k * F.card + (k - 4) : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
    have hk4 : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := by rw [Nat.cast_sub hk]; norm_num
    push_cast at hcast
    linarith
  have hprod_ub : ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2) * (F.card : ℝ) ≤
      ((k : ℝ) - 4) / 4 := by
    linarith
  have hdiff_lt :
      (Real.sqrt ((k : ℝ) - 3) - 1) / 2 < (minPseudoSemidegree G : ℝ) - (k : ℝ) / 2 := by
    linarith
  have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdiff_nonneg : (0 : ℝ) ≤ (Real.sqrt ((k : ℝ) - 3) - 1) / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) - 3) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) - 3 := by linarith
      simpa using Real.sqrt_le_sqrt hk1
    linarith
  have hF_gt : (Real.sqrt ((k : ℝ) - 3) + 1) / 2 < (F.card : ℝ) := by linarith
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (by omega : 0 < F.card)
  have hprod_lt : ((Real.sqrt ((k : ℝ) - 3) - 1) / 2) * ((Real.sqrt ((k : ℝ) - 3) + 1) / 2) <
      ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2) * (F.card : ℝ) := by
    calc
      ((Real.sqrt ((k : ℝ) - 3) - 1) / 2) * ((Real.sqrt ((k : ℝ) - 3) + 1) / 2)
          ≤ ((Real.sqrt ((k : ℝ) - 3) - 1) / 2) * (F.card : ℝ) :=
            mul_le_mul_of_nonneg_left hF_gt.le hdiff_nonneg
      _ < ((minPseudoSemidegree G : ℝ) - (k : ℝ) / 2) * (F.card : ℝ) :=
            mul_lt_mul_of_pos_right hdiff_lt hF_pos
  have hsq : Real.sqrt ((k : ℝ) - 3) * Real.sqrt ((k : ℝ) - 3) = (k : ℝ) - 3 :=
    Real.mul_self_sqrt (by linarith)
  have hid : ((Real.sqrt ((k : ℝ) - 3) - 1) / 2) * ((Real.sqrt ((k : ℝ) - 3) + 1) / 2) =
      ((k : ℝ) - 4) / 4 := by
    calc
      ((Real.sqrt ((k : ℝ) - 3) - 1) / 2) * ((Real.sqrt ((k : ℝ) - 3) + 1) / 2)
          = (Real.sqrt ((k : ℝ) - 3) * Real.sqrt ((k : ℝ) - 3) - 1) / 4 := by ring
      _ = ((k : ℝ) - 4) / 4 := by rw [hsq]; ring
  linarith

/-- **Theorem 3**: for every integer `k ≥ 4`, every finite oriented digraph
`G` satisfying `((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < minPseudoSemidegree G` contains each
antipath of length `k` (`ContainsEachAntipathOfLength G k`). -/
theorem containsEachAntipathOfLength_of_lt_minPseudoSemidegree {V : Type*} [Fintype V]
    {G : Digraph V} {k : ℕ} (hk : 4 ≤ k) (hG : G.IsOriented)
    (hpd : ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) - 3)) / 2 < (minPseudoSemidegree G : ℝ)) :
    ContainsEachAntipathOfLength G k := by
  classical
  have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_real : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ) := by
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) - 3) := by
      have : (1 : ℝ) ≤ (k : ℝ) - 3 := by linarith
      simpa using Real.sqrt_le_sqrt this
    linarith
  have hG_ne : G ≠ ⊥ := by
    rintro rfl
    simp only [minPseudoSemidegree_bot, Nat.cast_zero] at hk_real
    have : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    linarith
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    apply hG_ne
    ext u v
    exact (IsEmpty.false u).elim
  by_contra hno
  obtain ⟨m, hlong, -⟩ := exists_hasLongestAntipathOfLength G
  have hmk : m < k := by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | hk_odd
    · have hk_eq : k = 2 * t := by omega
      have hno_succ : ¬ ContainsSomeAntipathOfLength G (k + 1) := fun hs ↦
        hno (containsEachAntipathOfLength_of_containsSomeAntipathOfLength_succ hs)
      have hm_le : m ≤ k := by
        by_contra hgt
        exact hno_succ (hlong.1.mono_length (by omega))
      have hpd_succ : ((k + 1 : ℕ) : ℝ) / 2 ≤ (minPseudoSemidegree G : ℝ) := by
        have ht_lt : (t : ℝ) < (minPseudoSemidegree G : ℝ) := by
          have hk2 : (k : ℝ) / 2 = (t : ℝ) := by rw [hk_eq]; push_cast; ring
          linarith
        have ht_nat : t + 1 ≤ minPseudoSemidegree G := by
          have : t < minPseudoSemidegree G := by exact_mod_cast ht_lt
          omega
        have hcast : (t : ℝ) + 1 ≤ (minPseudoSemidegree G : ℝ) := by exact_mod_cast ht_nat
        have h2 : ((k + 1 : ℕ) : ℝ) / 2 = (t : ℝ) + 1 / 2 := by rw [hk_eq]; push_cast; ring
        linarith
      have hm_odd := odd_length_of_hasLongestAntipathOfLength hG hpd_succ hlong (by omega)
      have hm_ne : m ≠ k := by
        rintro rfl
        obtain ⟨s, hs⟩ := hm_odd
        omega
      omega
    · have hno_some : ¬ ContainsSomeAntipathOfLength G k := fun ⟨b, hb⟩ ↦ by
        apply hno
        rw [containsEachAntipathOfLength_iff_of_odd hk_odd]
        cases b
        · obtain ⟨φ⟩ := antipath_true_iso_antipath_false_of_odd hk_odd
          exact φ.containsCopy_iff_left.mpr hb
        · exact hb
      by_contra hge
      exact hno_some (hlong.1.mono_length (by omega))
  obtain ⟨hm1, A, hbranch⟩ :=
    exists_antipathSeq_inNeighbors_or_outNeighbors_ge hG hk_real.le hlong hmk
  have hm_odd : Odd m := odd_length_of_hasLongestAntipathOfLength hG hk_real.le hlong hmk
  have hm3 : 3 ≤ m := by
    by_contra hm_lt3
    obtain ⟨s, hs⟩ := hm_odd
    have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    have hpd2 : 2 ≤ minPseudoSemidegree G := by
      have : (2 : ℝ) ≤ (k : ℝ) / 2 := by linarith
      have : (2 : ℝ) < (minPseudoSemidegree G : ℝ) := by linarith
      have : 2 < minPseudoSemidegree G := by exact_mod_cast this
      omega
    have hadj01 : G.Adj (A 0) (A ⟨1, by omega⟩) := A.adj_step ⟨0, by omega⟩
    have hout_ge : 2 ≤ G.outDegree (A 0) :=
      le_trans hpd2 (minPseudoSemidegree_le_outDegree_of_adj hadj01)
    rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at hout_ge
    have hnot : ¬ (G.outNeighborSet (A 0)).toFinset ⊆ {A ⟨1, by omega⟩} := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    rw [Finset.not_subset] at hnot
    obtain ⟨w, hw_out, hw_not⟩ := hnot
    have hw_adj : G.Adj (A 0) w := by simpa using hw_out
    have hw_range : w ∉ Set.range A := by
      rintro ⟨r, rfl⟩
      fin_cases r
      · exact hG.isLoopless (A 0) hw_adj
      · exact hw_not (Finset.mem_singleton.mpr rfl)
    exact hlong.2 2 (by omega) (A.containsSome_succ_of_adj_zero hw_range hw_adj)
  rcases hbranch with hF_in | hF_out
  · exact not_hasLongestAntipathOfLength_of_inNeighbors hk hG hpd hm3 hm_odd hmk hlong A hF_in
  · let B : AntipathSeq G.reverse m := A.reverseSeqOfOdd hm_odd
    have hB1 : B ⟨1, by omega⟩ = A ⟨m - 1, by omega⟩ := by
      change A (⟨1, by omega⟩ : Fin (m + 1)).rev = A ⟨m - 1, by omega⟩
      exact congrArg A (Fin.ext (by
        rw [Fin.val_rev]
        have h1 : (⟨1, by omega⟩ : Fin (m + 1)).val = 1 := rfl
        have hm' : (⟨m - 1, by omega⟩ : Fin (m + 1)).val = m - 1 := rfl
        rw [h1, hm']; omega))
    have hB_in : (minPseudoSemidegree G.reverse : ℝ) - (k : ℝ) / 2 ≤
        ((G.reverse.inNeighborSet (B ⟨1, by omega⟩) \ Set.range B).ncard : ℝ) := by
      rw [minPseudoSemidegree_reverse, hB1, AntipathSeq.range_reverseSeqOfOdd hm_odd]
      simpa [Digraph.inNeighborSet_reverse] using hF_out
    exact not_hasLongestAntipathOfLength_of_inNeighbors hk (Digraph.isOriented_reverse_iff.mpr hG)
      (by simpa [minPseudoSemidegree_reverse] using hpd) hm3 hm_odd hmk
      (hasLongestAntipathOfLength_reverse_iff.mpr hlong) B hB_in

end MainProof

end Papers.arxiv_2506_11866

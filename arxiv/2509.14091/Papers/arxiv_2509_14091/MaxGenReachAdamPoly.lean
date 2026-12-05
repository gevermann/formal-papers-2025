module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.SingletonsPoly
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Theorems 7(1) & 8: Polynomial-Time One-Player Adam Maximum Generalised Reachability

This module formalizes the polynomial-time algorithms in Section 5.2 of the paper:

* **Theorem 8 (`thm:maxgrprad`, `main.tex:706–722`)**: `adamMaxGenReachPromise_mem_P`
  (`AdamMaxGenReachPromise ∈ P`), counting distinct target sets whose Eve-attractor contains
  `start`.
* **Theorem 7(1) (`thm:maxgrad`, `main.tex:686, 691–696`)**: `adamMaxGenReachSingleton_mem_P`
  (`AdamMaxGenReachSingleton ∈ P`), via all-pairs shortest-weight stem-plus-cycle Bellman-Ford
  dynamic programming on singleton-target-weighted graphs.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 8: `AdamMaxGenReachPromise ∈ P` -/

/-- In a one-player Adam game, Eve wins `MaxGenReachPromise(G, k)` iff at least `k` distinct target
sets have `G.start` in their attractor (`main.tex:711–722`). -/
theorem evWinsMaxGenReachPromise_iff_of_isAdamOnly (G : GenReachGame) (hAdam : G.IsAdamOnly)
    (k : ℕ) :
    G.EvWinsMaxGenReachPromise k ↔
      k ≤ (G.targetFamily.filter fun F => G.start ∈ G.attr F).card := by
  constructor
  · rintro ⟨S, hSsub, hk, hwin⟩
    have hall := (G.evWinsGenReachFamily_iff_forall_mem_attr_of_isAdamOnly hAdam G.start S).mp hwin
    have hsub : S ⊆ G.targetFamily.filter fun F => G.start ∈ G.attr F := fun F hF =>
      Finset.mem_filter.mpr ⟨hSsub hF, hall F hF⟩
    exact hk.trans (Finset.card_le_card hsub)
  · intro hk
    refine ⟨G.targetFamily.filter fun F => G.start ∈ G.attr F, Finset.filter_subset _ _, hk, ?_⟩
    rw [G.evWinsGenReachFamily_iff_forall_mem_attr_of_isAdamOnly hAdam G.start]
    intro F hF
    exact (Finset.mem_filter.mp hF).2

/-- Executable decider for `AdamMaxGenReachPromise`. -/
private def solveAdamMaxPromiseBool (x : MaxGenReachInstance) : Bool :=
  isAdamOnlyBool x.game &&
    decide (x.threshold ≤ (distinctTargetIndices x.game).countP fun i =>
      (attrBits x.game (targetRow x.game i)).getD x.game.start.val false)

private theorem countP_distinctTargetIndices_attr_eq (G : GenReachGame) :
    ((distinctTargetIndices G).countP fun i =>
      (attrBits G (targetRow G i)).getD G.start.val false) =
      (G.targetFamily.filter fun F => G.start ∈ G.attr F).card := by
  classical
  rw [List.countP_eq_length_filter]
  have hnodup : ((distinctTargetIndices G).filter fun i =>
      (attrBits G (targetRow G i)).getD G.start.val false).Nodup :=
    (nodup_distinctTargetIndices G).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij
    (fun i hi => G.targetSet ⟨i,
      (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1).1⟩)
    (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun F hF => ?_)
  · have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt := (mem_distinctTargetIndices_iff.mp hfilt.1).1
    refine Finset.mem_filter.mpr ⟨G.mem_targetFamily.mpr ⟨⟨i, hlt⟩, rfl⟩, ?_⟩
    have hget := hfilt.2
    rw [targetRow_eq_finsetToBits G ⟨i, hlt⟩, attrBits_finsetToBits, getD_finsetToBits] at hget
    exact decide_eq_true_iff.mp hget
  · have h1 := mem_distinctTargetIndices_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp hi₁)).1
    have h2 := mem_distinctTargetIndices_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp hi₂)).1
    have hrow : targetRow G i₁ = targetRow G i₂ :=
      (targetRow_eq_iff G ⟨i₁, h1.1⟩ ⟨i₂, h2.1⟩).mpr heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 i₁ hlt hrow
    · exact h1.2 i₂ hgt hrow.symm
  · obtain ⟨hFm, hattr⟩ := Finset.mem_filter.mp hF
    obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp hFm
    have hex : ∃ j < G.numTargets, targetRow G j = targetRow G i₀.val := ⟨i₀.val, i₀.isLt, rfl⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    have hmin : ∀ r < j, targetRow G r ≠ targetRow G i₀.val := fun r hr hEq =>
      Nat.find_min hex hr ⟨hr.trans hj.1, hEq⟩
    have hset : G.targetSet ⟨j, hj.1⟩ = G.targetSet i₀ :=
      (targetRow_eq_iff G ⟨j, hj.1⟩ i₀).mp hj.2
    refine ⟨j, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨mem_distinctTargetIndices_iff.mpr ⟨hj.1, fun r hr hEq => hmin r hr (hEq.trans hj.2)⟩, ?_⟩),
      hset⟩
    rw [targetRow_eq_finsetToBits G ⟨j, hj.1⟩, hset, attrBits_finsetToBits, getD_finsetToBits]
    exact decide_eq_true hattr

/-- **Theorem 8 (`thm:maxgrprad`, `main.tex:706–722`)**: one-player Adam `MaxGenReachPromise` is in
`P`. -/
theorem adamMaxGenReachPromise_mem_P : AdamMaxGenReachPromise ∈ P encMaxGenReach := by
  refine ⟨solveAdamMaxPromiseBool, ?_, fun x => ?_⟩
  · have hG := computableInPolyTime_maxGenReach_game
    have hk := computableInPolyTime_maxGenReach_threshold
    have hcnt : ComputableInPolyTime
        (fun x : MaxGenReachInstance =>
          (distinctTargetIndices x.game).countP fun i =>
            (attrBits x.game (targetRow x.game i)).getD x.game.start.val false)
        encMaxGenReach encUnary := by
      refine countPWithInput (computableInPolyTime_distinctTargetIndices.comp hG) ?_
      have hx := fst encMaxGenReach encUnary
      have hi := snd encMaxGenReach encUnary
      have hGx := hG.comp hx
      exact bitsGetDWithInput
        (computableInPolyTime_attrBits.comp
          (hGx.prod (computableInPolyTime_targetRow.comp (hGx.prod hi))))
        (computableInPolyTime_startVal.comp hGx) false
    exact bool_and.comp
      ((computableInPolyTime_isAdamOnlyBool.comp hG).prod
        (binary_le' hk (unary_to_binary.comp hcnt)))
  · simp only [solveAdamMaxPromiseBool, mem_AdamMaxGenReachPromise_iff,
      Bool.and_eq_true, isAdamOnlyBool_eq_true_iff, decide_eq_true_eq,
      countP_distinctTargetIndices_attr_eq]
    exact and_congr_right fun hAdam =>
      evWinsMaxGenReachPromise_iff_of_isAdamOnly x.game hAdam x.threshold

/-! ### Theorem 7(1): `AdamMaxGenReachSingleton ∈ P` -/

/-- Downward-closed counting lemma: if `P : ℕ → Bool` is antitone, then `M = countP P (range N)`
satisfies `M ≤ N` and `P m = true ↔ m < M` for every `m < N`. -/
private theorem countP_range_antitone (N : ℕ) (P : ℕ → Bool)
    (hanti : ∀ a b, a ≤ b → P b = true → P a = true) :
    (List.range N).countP P ≤ N ∧
      ∀ m < N, P m = true ↔ m < (List.range N).countP P := by
  induction N with
  | zero => exact ⟨le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨hle, hiff⟩ := ih
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    cases hPk : P k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨Nat.le_succ_of_le hle, fun m hm => ?_⟩
      by_cases hmk : m < k
      · exact hiff m hmk
      · have hmeq : m = k := by omega
        subst hmeq
        simp only [hPk, Bool.false_eq_true, false_iff, not_lt]
        exact hle
    · have hall : ∀ m < k, P m = true := fun m hm => hanti m k (Nat.le_of_lt hm) hPk
      have hfull : (List.range k).countP P = k := by
        rw [List.countP_eq_length.mpr (fun x hx => hall x (List.mem_range.mp hx)),
          List.length_range]
      rw [hfull]
      simp only [↓reduceIte, Nat.zero_add]
      refine ⟨le_rfl, fun m hm => ?_⟩
      by_cases hmk : m < k
      · simp only [hall m hmk, true_iff]; omega
      · have hmeq : m = k := by omega
        subst hmeq
        simp only [hPk, true_iff]; exact Nat.lt_succ_self m

/-- Vertex weight `1` if `{v}` is a singleton target of `G`, else `0`. -/
private def singWt (G : GenReachGame) (v : Fin G.numVerts) : ℕ :=
  if v ∈ G.singletonTargetVerts then 1 else 0

/-- Executable Boolean test for `{v} ∈ G.targetFamily`. -/
private def singWtBool (G : GenReachGame) (v : ℕ) : Bool :=
  (List.range G.numTargets).any fun i => decide (targetRow G i = singletonBits G.numVerts v)

/-- Executable vertex weight `singWtNat G v ∈ {0, 1}`. -/
private def singWtNat (G : GenReachGame) (v : ℕ) : ℕ :=
  if singWtBool G v then 1 else 0

private theorem singWtBool_eq_true_iff (G : GenReachGame) (v : Fin G.numVerts) :
    singWtBool G v.val = true ↔ v ∈ G.singletonTargetVerts := by
  have h := mem_singletonVertsList_iff G v.val
  rw [mem_singletonVertsList_iff_any] at h
  exact ⟨fun hb => (h.mp ⟨v.isLt, hb⟩).2, fun hv => (h.mpr ⟨v.isLt, hv⟩).2⟩

private theorem singWtNat_eq (G : GenReachGame) (v : Fin G.numVerts) :
    singWtNat G v.val = singWt G v := by
  simp only [singWtNat, singWt]
  by_cases hv : v ∈ G.singletonTargetVerts
  · simp [(singWtBool_eq_true_iff G v).mpr hv, hv]
  · have hf : singWtBool G v.val = false :=
      Bool.eq_false_iff.mpr (mt (singWtBool_eq_true_iff G v).mp hv)
    simp [hf, hv]

/-- A finite directed walk of length `m` from `u` to `v` in `G`. -/
private def IsWalk (G : GenReachGame) (m : ℕ) (u v : Fin G.numVerts)
    (f : Fin (m + 1) → Fin G.numVerts) : Prop :=
  f ⟨0, Nat.zero_lt_succ _⟩ = u ∧
  f ⟨m, Nat.lt_succ_self _⟩ = v ∧
  ∀ j (hj : j < m), G.adj (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) = true

/-- Sum of target weights of the entered vertices `f 1, …, f m` along a walk `f`. -/
private def walkWeight (G : GenReachGame) {m : ℕ} (f : Fin (m + 1) → Fin G.numVerts) : ℕ :=
  ∑ j : Fin m, singWt G (f ⟨j.val + 1, by omega⟩)

private theorem walkWeight_le_len (G : GenReachGame) {m : ℕ}
    (f : Fin (m + 1) → Fin G.numVerts) : walkWeight G f ≤ m := by
  unfold walkWeight
  calc ∑ j : Fin m, singWt G (f ⟨j.val + 1, by omega⟩)
      ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => by unfold singWt; split_ifs <;> omega
    _ = m := by simp

private theorem exists_short_walk (G : GenReachGame) (u v : Fin G.numVerts) :
    ∀ (m : ℕ) (f : Fin (m + 1) → Fin G.numVerts),
      IsWalk G m u v f →
      ∃ m' < G.numVerts, ∃ g : Fin (m' + 1) → Fin G.numVerts,
        IsWalk G m' u v g ∧ walkWeight G g ≤ walkWeight G f := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f hf
    by_cases hm : m < G.numVerts
    · exact ⟨m, hm, f, hf, le_rfl⟩
    · have hcard : Fintype.card (Fin G.numVerts) < Fintype.card (Fin (m + 1)) := by
        simp; omega
      obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hex : ∃ p q : Fin (m + 1), p.val < q.val ∧ f p = f q := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨a, b, hlt, hab⟩
        · exact ⟨b, a, hgt, hab.symm⟩
      obtain ⟨p, q, hpq, hfpq⟩ := hex
      let d := q.val - p.val
      have hd_pos : 0 < d := by omega
      have hd_le : d ≤ m := by omega
      let m₁ := m - d
      have hm₁_lt : m₁ < m := by omega
      let g : Fin (m₁ + 1) → Fin G.numVerts := fun i =>
        if hi : i.val ≤ p.val then f ⟨i.val, by omega⟩
        else f ⟨i.val + d, by omega⟩
      have hg_walk : IsWalk G m₁ u v g := by
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · dsimp only [g]
          simp only [Nat.zero_le, ↓reduceDIte]
          exact hf.1
        · dsimp only [g]
          split_ifs with hle
          · have hqm : q.val = m := by omega
            have hpm : m₁ = p.val := by omega
            have h1 : (⟨m₁, by omega⟩ : Fin (m + 1)) = p := Fin.ext (by dsimp; omega)
            have h2 : q = ⟨m, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
            rw [h1, hfpq, h2, hf.2.1]
          · have : (⟨m₁ + d, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self _⟩ :=
              Fin.ext (by dsimp [m₁, d]; omega)
            rw [this, hf.2.1]
        · dsimp only [g]
          by_cases hj1 : j + 1 ≤ p.val
          · have hj0 : j ≤ p.val := by omega
            simp only [hj0, hj1, ↓reduceDIte]
            exact hf.2.2 j (by omega)
          · by_cases hj0 : j ≤ p.val
            · have hjp : j = p.val := by omega
              simp only [hj0, hj1, ↓reduceDIte]
              have h1 : (⟨j, by omega⟩ : Fin (m + 1)) = p := Fin.ext (by dsimp; omega)
              have h2 : (⟨j + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨q.val + 1, by omega⟩ :=
                Fin.ext (by dsimp [d]; omega)
              rw [h1, hfpq, h2]
              exact hf.2.2 q.val (by omega)
            · simp only [hj0, hj1, ↓reduceDIte]
              have h2 : (⟨j + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨j + d + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [h2]
              exact hf.2.2 (j + d) (by omega)
      have hg_wt : walkWeight G g ≤ walkWeight G f := by
        unfold walkWeight
        let emb : Fin m₁ → Fin m := fun j =>
          if h : j.val < p.val then ⟨j.val, by omega⟩
          else ⟨j.val + d, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro j₁ j₂ h
          dsimp only [emb] at h
          split_ifs at h with h1 h2 h2
          · have hv := congrArg Fin.val h; exact Fin.ext hv
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        have hterm : ∀ j : Fin m₁,
            singWt G (g ⟨j.val + 1, by omega⟩) = singWt G (f ⟨(emb j).val + 1, by omega⟩) := by
          intro j
          dsimp only [g, emb]
          by_cases h : j.val < p.val
          · have hle : j.val + 1 ≤ p.val := by omega
            simp [h, hle]
          · have hnot : ¬ j.val + 1 ≤ p.val := by omega
            simp only [h, hnot, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
        calc ∑ j : Fin m₁, singWt G (g ⟨j.val + 1, by omega⟩)
            = ∑ j : Fin m₁, singWt G (f ⟨(emb j).val + 1, by omega⟩) :=
              Finset.sum_congr rfl fun j _ => hterm j
          _ = ∑ x ∈ Finset.univ.image emb, singWt G (f ⟨x.val + 1, by omega⟩) :=
              (Finset.sum_image (f := fun x : Fin m => singWt G (f ⟨x.val + 1, by omega⟩))
                fun a _ b _ h => hemb_inj h).symm
          _ ≤ ∑ x : Fin m, singWt G (f ⟨x.val + 1, by omega⟩) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      obtain ⟨m', hm', g', hg'_walk, hg'_wt⟩ := ih m₁ hm₁_lt g hg_walk
      exact ⟨m', hm', g', hg'_walk, hg'_wt.trans hg_wt⟩

/-- Initial all-pairs distance table (`0` on diagonal, `n + 1` off diagonal). -/
private def bfInit (G : GenReachGame) : List ℕ :=
  let n := G.numVerts
  (List.range (n * n)).map fun idx => if idx / n == idx % n then 0 else n + 1

/-- One Bellman-Ford relaxation step on the flat `n × n` distance table. All accesses are in-bounds
for length-`n * n` tables. -/
private def bfStep (G : GenReachGame) (dist : List ℕ) : List ℕ :=
  let n := G.numVerts
  (List.range (n * n)).map fun idx =>
    let u := idx / n
    let v := idx % n
    let cur := dist.getD idx 0
    let wv := singWtNat G v
    (List.range (n + 1)).countP fun m =>
      decide (m < cur) &&
        (List.range n).all fun x =>
          !(adjAt G x v && decide (dist.getD (u * n + x) 0 + wv ≤ m))

/-- `r` Bellman-Ford relaxation steps starting from `bfInit G`. -/
private def bfTableIter (G : GenReachGame) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun dist _ => bfStep G dist) (bfInit G)

/-- Full Bellman-Ford all-pairs shortest-target-weight table (`n` rounds). -/
private def bfTable (G : GenReachGame) : List ℕ :=
  bfTableIter G G.numVerts

/-- Minimum weight of a nonempty closed walk `t →⁺ t`, capped at `n + 1`. -/
private def bfCycVal (G : GenReachGame) (dist : List ℕ) (t : ℕ) : ℕ :=
  let n := G.numVerts
  let wt := singWtNat G t
  (List.range (n + 1)).countP fun m =>
    (List.range n).all fun x =>
      !(adjAt G x t && decide (dist.getD (t * n + x) 0 + wt ≤ m))

/-- Executable polynomial-time decider for `AdamMaxGenReachSingleton` (Theorem 7(1)). -/
private def solveAdamMaxSingBool (x : MaxGenReachInstance) : Bool :=
  let G := x.game
  let n := G.numVerts
  let dist := bfTable G
  let ws := singWtNat G G.start.val
  isAdamOnlyBool G && allTargetsCardBool 1 G &&
    (List.range n).all fun t =>
      let d1 := dist.getD (G.start.val * n + t) 0
      let d2 := bfCycVal G dist t
      !(decide (d1 ≤ n) && decide (d2 ≤ n)) ||
        decide (x.threshold ≤ ws + d1 + d2 - singWtNat G t)

private theorem bfStep_length_and_le (G : GenReachGame) (dist : List ℕ) :
    (bfStep G dist).length = G.numVerts * G.numVerts ∧
      ∀ v ∈ bfStep G dist, v ≤ G.numVerts + 1 := by
  refine ⟨by simp [bfStep], fun v hv => ?_⟩
  simp only [bfStep, List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact List.countP_le_length.trans (by simp)

private theorem bfTableIter_spec (G : GenReachGame) :
    ∀ r,
      (bfTableIter G r).length = G.numVerts * G.numVerts ∧
      (∀ u v : Fin G.numVerts,
        let d := (bfTableIter G r).getD (u.val * G.numVerts + v.val) 0
        d ≤ G.numVerts + 1 ∧
        (d ≤ G.numVerts → ∃ m ≤ r, ∃ f : Fin (m + 1) → Fin G.numVerts,
          IsWalk G m u v f ∧ walkWeight G f ≤ d) ∧
        (∀ m ≤ r, ∀ f : Fin (m + 1) → Fin G.numVerts, IsWalk G m u v f → d ≤ walkWeight G f)) := by
  intro r
  induction r with
  | zero =>
    refine ⟨by simp [bfTableIter, bfInit], fun u v => ?_⟩
    have hidx : u.val * G.numVerts + v.val < G.numVerts * G.numVerts := by
      have hu := u.isLt; have hv := v.isLt; nlinarith
    have hget : (bfTableIter G 0).getD (u.val * G.numVerts + v.val) 0 =
        if u = v then 0 else G.numVerts + 1 := by
      simp only [bfTableIter, List.range_zero, List.foldl_nil, bfInit]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      have hdiv : (u.val * G.numVerts + v.val) / G.numVerts = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div G.numVerts_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (u.val * G.numVerts + v.val) % G.numVerts = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      rw [hdiv, hmod]
      by_cases huv : u = v
      · simp [huv]
      · have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
        simp [huv, hne]
    dsimp only
    rw [hget]
    split_ifs with huv
    · subst huv
      exact ⟨by omega,
        fun _ => ⟨0, le_rfl, fun _ => u,
          ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by simp [walkWeight]⟩,
        fun _ _ _ _ => Nat.zero_le _⟩
    · refine ⟨le_rfl, fun h => by omega, fun m hm f hf => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact absurd (hf.1.symm.trans hf.2.1) huv
  | succ r ih =>
    obtain ⟨hlen, hspec⟩ := ih
    have hiter : bfTableIter G (r + 1) = bfStep G (bfTableIter G r) := by
      simp [bfTableIter, List.range_succ]
    rw [hiter]
    refine ⟨(bfStep_length_and_le G _).1, fun u v => ?_⟩
    dsimp only
    have hidx : u.val * G.numVerts + v.val < G.numVerts * G.numVerts := by
      have hu := u.isLt; have hv := v.isLt; nlinarith
    have hdiv : (u.val * G.numVerts + v.val) / G.numVerts = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div G.numVerts_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (u.val * G.numVerts + v.val) % G.numVerts = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    let P : ℕ → Bool := fun m =>
      decide (m < (bfTableIter G r).getD (u.val * G.numVerts + v.val) 0) &&
        (List.range G.numVerts).all fun x =>
          !(adjAt G x v.val &&
            decide ((bfTableIter G r).getD (u.val * G.numVerts + x) 0 + singWtNat G v.val ≤ m))
    have hget : (bfStep G (bfTableIter G r)).getD (u.val * G.numVerts + v.val) 0 =
        (List.range (G.numVerts + 1)).countP P := by
      rw [List.getD_eq_getElem _ _ (by rw [(bfStep_length_and_le G _).1]; exact hidx)]
      simp only [bfStep, List.getElem_map, List.getElem_range]
      simp only [hdiv, hmod, P]
    rw [hget]
    have hanti : ∀ a b, a ≤ b → P b = true → P a = true := by
      intro a b hab hPb
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hPb ⊢
      refine ⟨by omega, fun x hx => (hPb.2 x hx).imp_right fun h => by omega⟩
    obtain ⟨hleN, hiff⟩ := countP_range_antitone (G.numVerts + 1) P hanti
    set d := (List.range (G.numVerts + 1)).countP P
    refine ⟨hleN, fun hd_le => ?_, fun m hm f hf => ?_⟩
    · have hPd : ¬ P d = true := fun h => by
        have := (hiff d (by omega)).mp h; omega
      simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hPd
      by_cases hcur : d < (bfTableIter G r).getD (u.val * G.numVerts + v.val) 0
      · have hex : ∃ x < G.numVerts,
            adjAt G x v.val = true ∧
              (bfTableIter G r).getD (u.val * G.numVerts + x) 0 + singWtNat G v.val ≤ d := by
          by_contra hnone
          apply hPd
          refine ⟨hcur, fun x hx => ?_⟩
          by_cases hadj : adjAt G x v.val = true
          · right
            by_contra hle
            exact hnone ⟨x, hx, hadj, Nat.le_of_not_lt hle⟩
          · left; exact Bool.eq_false_iff.mpr hadj
        obtain ⟨x, hx, hadj, hstep_le⟩ := hex
        let xF : Fin G.numVerts := ⟨x, hx⟩
        have hadj' : G.adj xF v = true := by rwa [adjAt_eq G xF v] at hadj
        rw [singWtNat_eq G v] at hstep_le
        have hstep_le' : (bfTableIter G r).getD (u.val * G.numVerts + xF.val) 0 + singWt G v ≤ d :=
          hstep_le
        obtain ⟨m, hm, f, hf, hwt⟩ := (hspec u xF).2.1 (by omega)
        let f' : Fin (m + 1 + 1) → Fin G.numVerts := fun i =>
          if hi : i.val ≤ m then f ⟨i.val, by omega⟩ else v
        have hf'_walk : IsWalk G (m + 1) u v f' := by
          refine ⟨by dsimp only [f']; simp only [Nat.zero_le, ↓reduceDIte]; exact hf.1,
            by simp [f'], fun j hj => ?_⟩
          by_cases hjm : j < m
          · have hj1 : j + 1 ≤ m := by omega
            have hj0 : j ≤ m := by omega
            simp only [f', hj0, hj1, ↓reduceDIte]
            exact hf.2.2 j hjm
          · have hjeq : j = m := by omega
            have hj0 : j ≤ m := by omega
            have hj1 : ¬ j + 1 ≤ m := by omega
            simp only [f', hj0, hj1, ↓reduceDIte]
            have : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self _⟩ :=
              Fin.ext (by dsimp; omega)
            rw [this, hf.2.1]; exact hadj'
        have hf'_wt : walkWeight G f' = walkWeight G f + singWt G v := by
          unfold walkWeight
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hle : j.val + 1 ≤ m := by omega
            simp [f', hle]
          · simp [f']
        exact ⟨m + 1, Nat.succ_le_succ hm, f', hf'_walk, by rw [hf'_wt]; omega⟩
      · have hcur_le : (bfTableIter G r).getD (u.val * G.numVerts + v.val) 0 ≤ d := by omega
        obtain ⟨m, hm, f, hf, hwt⟩ := (hspec u v).2.1 (hcur_le.trans hd_le)
        exact ⟨m, Nat.le_succ_of_le hm, f, hf, hwt.trans hcur_le⟩
    · by_cases hd0 : d = 0
      · rw [hd0]; exact Nat.zero_le _
      · have hPpred : P (d - 1) = true := (hiff (d - 1) (by omega)).mpr (by omega)
        simp only [P, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hPpred
        by_cases hmr : m ≤ r
        · have := (hspec u v).2.2 m hmr f hf; omega
        · have hmpos : 0 < m := by omega
          let m₀ := m - 1
          have hm₀ : m₀ ≤ r := by omega
          let xF := f ⟨m₀, by omega⟩
          let f₀ : Fin (m₀ + 1) → Fin G.numVerts := fun i => f ⟨i.val, by omega⟩
          have hf₀ : IsWalk G m₀ u xF f₀ :=
            ⟨hf.1, rfl, fun j hj => hf.2.2 j (by omega)⟩
          have hadj : G.adj xF v = true := by
            have h := hf.2.2 m₀ (by omega)
            have heq : (⟨m₀ + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self _⟩ :=
              Fin.ext (by dsimp [m₀]; omega)
            rw [heq, hf.2.1] at h; exact h
          have hwt_eq : walkWeight G f = walkWeight G f₀ + singWt G v := by
            have hm_eq : m = m₀ + 1 := by omega
            unfold walkWeight
            have hsum := Fintype.sum_equiv (finCongr hm_eq)
              (fun j : Fin m => singWt G (f ⟨j.val + 1, by omega⟩))
              (fun j : Fin (m₀ + 1) => singWt G (f ⟨j.val + 1, by omega⟩))
              (fun _ => rfl)
            rw [hsum, Fin.sum_univ_castSucc]
            simp only [Fin.val_last]
            congr 1
            have : (⟨m₀ + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self _⟩ :=
              Fin.ext (by dsimp [m₀]; omega)
            rw [this, hf.2.1]
          have hprev_le := (hspec u xF).2.2 m₀ hm₀ f₀ hf₀
          have hrx := hPpred.2 xF.val xF.isLt
          rw [adjAt_eq G xF v, hadj, singWtNat_eq G v] at hrx
          rcases hrx with h | h
          · exact Bool.noConfusion h
          · omega

private theorem bfCycVal_spec (G : GenReachGame) (t : Fin G.numVerts) :
    bfCycVal G (bfTable G) t.val ≤ G.numVerts + 1 ∧
    singWt G t ≤ bfCycVal G (bfTable G) t.val ∧
    (bfCycVal G (bfTable G) t.val ≤ G.numVerts → ∃ q > 0, ∃ f : Fin (q + 1) → Fin G.numVerts,
      IsWalk G q t t f ∧ walkWeight G f ≤ bfCycVal G (bfTable G) t.val) ∧
    (∀ q > 0, ∀ f : Fin (q + 1) → Fin G.numVerts, IsWalk G q t t f →
      bfCycVal G (bfTable G) t.val ≤ walkWeight G f) := by
  let P : ℕ → Bool := fun m =>
    (List.range G.numVerts).all fun x =>
      !(adjAt G x t.val &&
        decide ((bfTable G).getD (t.val * G.numVerts + x) 0 + singWtNat G t.val ≤ m))
  have hanti : ∀ a b, a ≤ b → P b = true → P a = true := by
    intro a b hab hPb
    simp only [P, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_le] at hPb ⊢
    exact fun x hx => (hPb x hx).imp_right fun h => by omega
  obtain ⟨hleN, hiff⟩ := countP_range_antitone (G.numVerts + 1) P hanti
  have hc_eq : bfCycVal G (bfTable G) t.val = (List.range (G.numVerts + 1)).countP P := rfl
  rw [hc_eq]
  set c := (List.range (G.numVerts + 1)).countP P
  refine ⟨hleN, ?_, fun hc_le => ?_, fun q hq f hf => ?_⟩
  · by_cases ht : t ∈ G.singletonTargetVerts
    · have hwt1 : singWt G t = 1 := by simp [singWt, ht]
      rw [hwt1]
      have hP0 : P 0 = true := by
        simp only [P, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, not_le]
        intro x _
        right; rw [singWtNat_eq G t, hwt1]; omega
      exact (hiff 0 (Nat.zero_lt_succ _)).mp hP0
    · simp [singWt, ht]
  · have hPc : ¬ P c = true := fun h => by
      have := (hiff c (by omega)).mp h; omega
    simp only [P, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_le] at hPc
    have hex : ∃ x < G.numVerts,
        adjAt G x t.val = true ∧
          (bfTable G).getD (t.val * G.numVerts + x) 0 + singWtNat G t.val ≤ c := by
      by_contra hnone
      apply hPc
      intro x hx
      by_cases hadj : adjAt G x t.val = true
      · right
        by_contra hle
        exact hnone ⟨x, hx, hadj, Nat.le_of_not_lt hle⟩
      · left; exact Bool.eq_false_iff.mpr hadj
    obtain ⟨x, hx, hadj, hle⟩ := hex
    let xF : Fin G.numVerts := ⟨x, hx⟩
    have hadj' : G.adj xF t = true := by rwa [adjAt_eq G xF t] at hadj
    rw [singWtNat_eq G t] at hle
    have hle' : (bfTableIter G G.numVerts).getD (t.val * G.numVerts + xF.val) 0 + singWt G t ≤ c :=
      hle
    obtain ⟨m, _, f, hf, hwt⟩ := ((bfTableIter_spec G G.numVerts).2 t xF).2.1 (by omega)
    let f' : Fin (m + 1 + 1) → Fin G.numVerts := fun i =>
      if hi : i.val ≤ m then f ⟨i.val, by omega⟩ else t
    have hf'_walk : IsWalk G (m + 1) t t f' := by
      refine ⟨by dsimp only [f']; simp only [Nat.zero_le, ↓reduceDIte]; exact hf.1,
        by simp [f'], fun j hj => ?_⟩
      by_cases hjm : j < m
      · have hj0 : j ≤ m := by omega
        have hj1 : j + 1 ≤ m := by omega
        simp only [f', hj0, hj1, ↓reduceDIte]
        exact hf.2.2 j hjm
      · have hjeq : j = m := by omega
        have hj0 : j ≤ m := by omega
        have hj1 : ¬ j + 1 ≤ m := by omega
        simp only [f', hj0, hj1, ↓reduceDIte]
        have : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [this, hf.2.1]; exact hadj'
    have hf'_wt : walkWeight G f' = walkWeight G f + singWt G t := by
      unfold walkWeight
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hle' : j.val + 1 ≤ m := by omega
        simp [f', hle']
      · simp [f']
    exact ⟨m + 1, Nat.succ_pos _, f', hf'_walk, by rw [hf'_wt]; omega⟩
  · by_cases hc0 : c = 0
    · rw [hc0]; exact Nat.zero_le _
    · have hPpred : P (c - 1) = true := (hiff (c - 1) (by omega)).mpr (by omega)
      simp only [P, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, not_le] at hPpred
      let q₀ := q - 1
      let xF := f ⟨q₀, by omega⟩
      let f₀ : Fin (q₀ + 1) → Fin G.numVerts := fun i => f ⟨i.val, by omega⟩
      have hf₀ : IsWalk G q₀ t xF f₀ := ⟨hf.1, rfl, fun j hj => hf.2.2 j (by omega)⟩
      have hadj : G.adj xF t = true := by
        have h := hf.2.2 q₀ (by omega)
        have heq : (⟨q₀ + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp [q₀]; omega)
        rw [heq, hf.2.1] at h; exact h
      obtain ⟨m', hm', g, hg_walk, hg_wt⟩ := exists_short_walk G t xF q₀ f₀ hf₀
      have hdist_le : (bfTable G).getD (t.val * G.numVerts + xF.val) 0 ≤ walkWeight G g :=
        ((bfTableIter_spec G G.numVerts).2 t xF).2.2 m' (Nat.le_of_lt hm') g hg_walk
      have hwt_eq : walkWeight G f = walkWeight G f₀ + singWt G t := by
        have hq_eq : q = q₀ + 1 := by omega
        unfold walkWeight
        have hsum := Fintype.sum_equiv (finCongr hq_eq)
          (fun j : Fin q => singWt G (f ⟨j.val + 1, by omega⟩))
          (fun j : Fin (q₀ + 1) => singWt G (f ⟨j.val + 1, by omega⟩))
          (fun _ => rfl)
        rw [hsum, Fin.sum_univ_castSucc]
        simp only [Fin.val_last]
        congr 1
        have : (⟨q₀ + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp [q₀]; omega)
        rw [this, hf.2.1]
      have hrx := hPpred xF.val xF.isLt
      rw [adjAt_eq G xF t, hadj, singWtNat_eq G t] at hrx
      rcases hrx with h | h
      · exact Bool.noConfusion h
      · omega

private theorem visitedTargets_card_of_allTargetsSingleton (G : GenReachGame)
    (hSing : G.AllTargetsSingleton) (π : ℕ → Fin G.numVerts)
    [DecidablePred fun v : Fin G.numVerts => v ∈ G.singletonTargetVerts ∧ ∃ j, π j = v] :
    (G.visitedTargets π).card =
      (Finset.univ.filter fun v : Fin G.numVerts =>
        v ∈ G.singletonTargetVerts ∧ ∃ j, π j = v).card := by
  classical
  refine Finset.card_bij
    (fun F hF => (Finset.card_eq_one.mp (hSing F (G.mem_visitedTargets.mp hF).1)).choose)
    (fun F hF => ?_) (fun F₁ hF₁ F₂ hF₂ heq => ?_) (fun v hv => ?_)
  · obtain ⟨hFm, j, hj⟩ := G.mem_visitedTargets.mp hF
    set v := (Finset.card_eq_one.mp (hSing F hFm)).choose
    have hFv : F = {v} := (Finset.card_eq_one.mp (hSing F hFm)).choose_spec
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, j, ?_⟩
    · rw [G.mem_singletonTargetVerts, ← hFv]; exact hFm
    · rw [hFv, Finset.mem_singleton] at hj; exact hj
  · have h1 := (Finset.card_eq_one.mp (hSing F₁ (G.mem_visitedTargets.mp hF₁).1)).choose_spec
    have h2 := (Finset.card_eq_one.mp (hSing F₂ (G.mem_visitedTargets.mp hF₂).1)).choose_spec
    rw [h1, h2, heq]
  · obtain ⟨-, hvs, j, hj⟩ := Finset.mem_filter.mp hv
    refine ⟨{v}, G.mem_visitedTargets.mpr ⟨(G.mem_singletonTargetVerts).mp hvs, j, by simp [hj]⟩,
      ?_⟩
    have hspec :=
      (Finset.card_eq_one.mp (hSing {v} ((G.mem_singletonTargetVerts).mp hvs))).choose_spec
    exact (Finset.singleton_injective hspec).symm

/-- Build an infinite path by following stem `f : s →* t` and then repeating cycle `c : t →⁺ t`. -/
private def stemCyclePath {G : GenReachGame} {p q : ℕ} (hq : 0 < q)
    (f : Fin (p + 1) → Fin G.numVerts) (c : Fin (q + 1) → Fin G.numVerts) (k : ℕ) :
    Fin G.numVerts :=
  if hk : k < p then f ⟨k, by omega⟩
  else c ⟨(k - p) % q, by have := Nat.mod_lt (k - p) hq; omega⟩

private theorem isPathFrom_stemCyclePath {G : GenReachGame} {s t : Fin G.numVerts} {p q : ℕ}
    (hq : 0 < q) {f : Fin (p + 1) → Fin G.numVerts} {c : Fin (q + 1) → Fin G.numVerts}
    (hf : IsWalk G p s t f) (hc : IsWalk G q t t c) :
    G.IsPathFrom s (stemCyclePath hq f c) := by
  constructor
  · unfold stemCyclePath
    split_ifs with h0
    · exact hf.1
    · have hp0 : p = 0 := by omega
      subst hp0
      have hst : s = t := hf.1.symm.trans hf.2.1
      simpa [hst] using hc.1
  · intro k
    unfold stemCyclePath
    by_cases hk1 : k + 1 < p
    · have hk0 : k < p := by omega
      simp only [hk0, hk1, ↓reduceDIte]
      exact hf.2.2 k hk0
    · by_cases hk0 : k < p
      · have hkp : k + 1 = p := by omega
        simp only [hk0, hk1, ↓reduceDIte]
        have hstep := hf.2.2 k hk0
        have heq1 : (⟨k + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨(k + 1 - p) % q, by have := Nat.mod_lt (k + 1 - p) hq; omega⟩ :
            Fin (q + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simp [hkp])
        rw [heq2, hc.1, ← hf.2.1, ← heq1]; exact hstep
      · simp only [hk0, hk1, ↓reduceDIte]
        set r := (k - p) % q
        have hr : r < q := Nat.mod_lt _ hq
        have hstep := hc.2.2 r hr
        by_cases hwrap : r + 1 < q
        · have hmod : (k + 1 - p) % q = r + 1 := by
            have h1 : k + 1 - p = (k - p) + 1 := by omega
            rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega)]
            exact Nat.mod_eq_of_lt hwrap
          have heq : (⟨(k + 1 - p) % q, by have := Nat.mod_lt (k + 1 - p) hq; omega⟩ :
              Fin (q + 1)) = ⟨r + 1, by omega⟩ := Fin.ext hmod
          rw [heq]; exact hstep
        · have hreq : r + 1 = q := by omega
          have hmod : (k + 1 - p) % q = 0 := by
            have h1 : k + 1 - p = (k - p) + 1 := by omega
            rw [h1, Nat.add_mod]
            by_cases hq1 : q = 1
            · simp [hq1, Nat.mod_one]
            · rw [Nat.mod_eq_of_lt (show 1 < q by omega)]
              change (r + 1) % q = 0
              rw [hreq, Nat.mod_self]
          have hlast : (⟨r + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
            Fin.ext hreq
          have hnext : (⟨(k + 1 - p) % q, by have := Nat.mod_lt (k + 1 - p) hq; omega⟩ :
              Fin (q + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hmod
          rw [hnext, hc.1, ← hc.2.1, ← hlast]; exact hstep

private theorem visited_card_stemCyclePath_le {G : GenReachGame} (hSing : G.AllTargetsSingleton)
    {s t : Fin G.numVerts} {p q : ℕ} (hq : 0 < q)
    {f : Fin (p + 1) → Fin G.numVerts} {c : Fin (q + 1) → Fin G.numVerts}
    (hf : IsWalk G p s t f) (hc : IsWalk G q t t c) :
    (G.visitedTargets (stemCyclePath hq f c)).card ≤
      singWt G s + walkWeight G f + walkWeight G c - singWt G t := by
  classical
  rw [visitedTargets_card_of_allTargetsSingleton G hSing]
  set S_cyc : Finset (Fin G.numVerts) :=
    (Finset.univ : Finset (Fin q)).image fun r => c ⟨r.val + 1, by omega⟩
  have hcyc_card : (S_cyc.filter (· ∈ G.singletonTargetVerts)).card ≤ walkWeight G c := by
    have h1 : (S_cyc.filter (· ∈ G.singletonTargetVerts)).card = ∑ v ∈ S_cyc, singWt G v := by
      rw [Finset.card_filter]; rfl
    rw [h1, walkWeight]
    exact Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have hmem_cyc : ∀ r : Fin q, c ⟨r.val, by omega⟩ ∈ S_cyc := by
    intro r
    by_cases hr0 : r.val = 0
    · refine Finset.mem_image.mpr ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have h1 : (⟨q - 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨r.val, by omega⟩ : Fin (q + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, hc.2.1, hc.1]
    · refine Finset.mem_image.mpr ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      congr 1; exact Fin.ext (by dsimp; omega)
  by_cases hp0 : p = 0
  · subst hp0
    have hst : s = t := hf.1.symm.trans hf.2.1
    have hwf0 : walkWeight G f = 0 := by simp [walkWeight]
    have hsub : (Finset.univ.filter fun v : Fin G.numVerts =>
        v ∈ G.singletonTargetVerts ∧ ∃ j, stemCyclePath hq f c j = v) ⊆
        S_cyc.filter (· ∈ G.singletonTargetVerts) := by
      intro v hv
      obtain ⟨-, hvs, j, hj⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨?_, hvs⟩
      have hnot : ¬ j < 0 := Nat.not_lt_zero _
      simp only [stemCyclePath, hnot, ↓reduceDIte] at hj
      rw [← hj]
      exact hmem_cyc ⟨(j - 0) % q, Nat.mod_lt _ hq⟩
    calc _ ≤ (S_cyc.filter (· ∈ G.singletonTargetVerts)).card := Finset.card_le_card hsub
      _ ≤ walkWeight G c := hcyc_card
      _ = singWt G s + walkWeight G f + walkWeight G c - singWt G t := by
        rw [hst, hwf0]; omega
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    set S_stem : Finset (Fin G.numVerts) :=
      (Finset.univ : Finset (Fin (p - 1))).image fun j => f ⟨j.val + 1, by omega⟩
    have hwf_split : walkWeight G f =
        (∑ j : Fin (p - 1), singWt G (f ⟨j.val + 1, by omega⟩)) + singWt G t := by
      have hp_eq : p = (p - 1) + 1 := by omega
      unfold walkWeight
      have hsum : (∑ j : Fin p, singWt G (f ⟨j.val + 1, by omega⟩)) =
          ∑ j : Fin ((p - 1) + 1), singWt G (f ⟨j.val + 1, by omega⟩) :=
        Fintype.sum_equiv (finCongr hp_eq) _ _ fun _ => rfl
      rw [hsum, Fin.sum_univ_castSucc]
      simp only [Fin.val_last]
      congr 1
      have hlast : (⟨(p - 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self _⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hlast, hf.2.1]
    have hstem_card : (S_stem.filter (· ∈ G.singletonTargetVerts)).card ≤
        walkWeight G f - singWt G t := by
      have h1 : (S_stem.filter (· ∈ G.singletonTargetVerts)).card = ∑ v ∈ S_stem, singWt G v := by
        rw [Finset.card_filter]; rfl
      rw [h1, hwf_split, Nat.add_sub_cancel]
      exact Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    have hsub : (Finset.univ.filter fun v : Fin G.numVerts =>
        v ∈ G.singletonTargetVerts ∧ ∃ j, stemCyclePath hq f c j = v) ⊆
        (({s} : Finset (Fin G.numVerts)).filter (· ∈ G.singletonTargetVerts)) ∪
          (S_stem.filter (· ∈ G.singletonTargetVerts)) ∪
          (S_cyc.filter (· ∈ G.singletonTargetVerts)) := by
      intro v hv
      obtain ⟨-, hvs, j, hj⟩ := Finset.mem_filter.mp hv
      unfold stemCyclePath at hj
      split_ifs at hj with hjp
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hf.1] at hj
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr hj.symm, hvs⟩))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩,
              hvs⟩))
          rw [← hj]; congr 1; exact Fin.ext (by dsimp; omega)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hvs⟩)
        rw [← hj]
        exact hmem_cyc ⟨(j - p) % q, Nat.mod_lt _ hq⟩
    have hs_card : (({s} : Finset (Fin G.numVerts)).filter (· ∈ G.singletonTargetVerts)).card =
        singWt G s := by
      rw [Finset.card_filter, Finset.sum_singleton]; rfl
    calc _ ≤ (({s} : Finset _).filter (· ∈ G.singletonTargetVerts) ∪
              S_stem.filter (· ∈ G.singletonTargetVerts) ∪
              S_cyc.filter (· ∈ G.singletonTargetVerts)).card := Finset.card_le_card hsub
      _ ≤ (({s} : Finset _).filter (· ∈ G.singletonTargetVerts) ∪
              S_stem.filter (· ∈ G.singletonTargetVerts)).card +
            (S_cyc.filter (· ∈ G.singletonTargetVerts)).card := Finset.card_union_le _ _
      _ ≤ (({s} : Finset _).filter (· ∈ G.singletonTargetVerts)).card +
            (S_stem.filter (· ∈ G.singletonTargetVerts)).card +
            (S_cyc.filter (· ∈ G.singletonTargetVerts)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ singWt G s + (walkWeight G f - singWt G t) + walkWeight G c := by
          rw [hs_card]; omega
      _ = singWt G s + walkWeight G f + walkWeight G c - singWt G t := by
          rw [hwf_split]; omega

private theorem solveAdamMaxSingBool_eq_true_iff (x : MaxGenReachInstance) :
    solveAdamMaxSingBool x = true ↔ x ∈ AdamMaxGenReachSingleton := by
  classical
  obtain ⟨G, k⟩ := x
  simp only [solveAdamMaxSingBool, mem_AdamMaxGenReachSingleton_iff,
    Bool.and_eq_true, isAdamOnlyBool_eq_true_iff, allTargetsCardBool_eq_true_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_le]
  rw [and_assoc]
  refine and_congr_right fun hAdam => and_congr_right fun hSing => ?_
  rw [GenReachGame.evWinsMaxGenReach_iff,
    G.evWinsMaxGenReach_iff_forall_path_of_isAdamOnly hAdam G.start k]
  constructor
  · intro hcheck π hπ
    obtain ⟨L, hinj, hsub_unroll⟩ := G.exists_simple_lasso_of_isPathFrom hπ
    have hvis_sub : G.visitedTargets L.unroll ⊆ G.visitedTargets π := by
      intro F hF
      obtain ⟨hFm, j, hj⟩ := G.mem_visitedTargets.mp hF
      obtain ⟨t, -, ht⟩ := hsub_unroll j
      exact G.mem_visitedTargets.mpr ⟨hFm, t, ht ▸ hj⟩
    let t : Fin G.numVerts := L.vert ⟨L.loopIdx, by have := L.loopIdx_lt; omega⟩
    let p := L.loopIdx
    let q := L.len - L.loopIdx
    have hq : 0 < q := Nat.sub_pos_of_lt L.loopIdx_lt
    let f : Fin (p + 1) → Fin G.numVerts := fun j => L.vert ⟨j.val, by have := L.loopIdx_lt; omega⟩
    let c : Fin (q + 1) → Fin G.numVerts := fun r => L.vert ⟨L.loopIdx + r.val, by omega⟩
    have hf : IsWalk G p G.start t f :=
      ⟨L.start_eq, rfl, fun j hj => L.step_adj j (by have := L.loopIdx_lt; omega)⟩
    have hc : IsWalk G q t t c := by
      refine ⟨by dsimp [c, t], ?_, fun j hj => ?_⟩
      · have h1 : (⟨L.loopIdx + q, by omega⟩ : Fin (L.len + 1)) = ⟨L.len, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp [q]; omega)
        dsimp [c]; rw [h1, ← L.loop_eq]
      · have h2 : (⟨L.loopIdx + (j + 1), by omega⟩ : Fin (L.len + 1)) =
            ⟨(L.loopIdx + j) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp [c]; rw [h2]; exact L.step_adj (L.loopIdx + j) (by omega)
    have hwf_le : walkWeight G f ≤ G.numVerts :=
      (walkWeight_le_len G f).trans (by have := L.loopIdx_lt; have := L.len_le; omega)
    have hwc_le : walkWeight G c ≤ G.numVerts :=
      (walkWeight_le_len G c).trans (by have := L.len_le; omega)
    have hd1_le : (bfTable G).getD (G.start.val * G.numVerts + t.val) 0 ≤ walkWeight G f :=
      ((bfTableIter_spec G G.numVerts).2 G.start t).2.2 p
        (by have := L.loopIdx_lt; have := L.len_le; omega) f hf
    have hd2_le : bfCycVal G (bfTable G) t.val ≤ walkWeight G c :=
      (bfCycVal_spec G t).2.2.2 q hq c hc
    have hwt_t_le_d2 : singWt G t ≤ bfCycVal G (bfTable G) t.val := (bfCycVal_spec G t).2.1
    have hcheck_t := hcheck t.val t.isLt
    rcases hcheck_t with (h | h) | hk_le
    · omega
    · omega
    · rw [singWtNat_eq G G.start, singWtNat_eq G t] at hk_le
      have hcard_L : (G.visitedTargets L.unroll).card =
          singWt G G.start + walkWeight G f + walkWeight G c - singWt G t := by
        rw [visitedTargets_card_of_allTargetsSingleton G hSing]
        have hbij : (Finset.univ.filter fun v : Fin G.numVerts =>
            v ∈ G.singletonTargetVerts ∧ ∃ j, L.unroll j = v) =
            ((Finset.univ : Finset (Fin L.len)).image fun j => L.vert ⟨j.val, by omega⟩).filter
              (· ∈ G.singletonTargetVerts) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rw [L.mem_range_unroll_iff]
          tauto
        rw [hbij, Finset.card_filter]
        have hsum_L : ∑ v ∈ (Finset.univ : Finset (Fin L.len)).image
              (fun j => L.vert ⟨j.val, by omega⟩),
              (if v ∈ G.singletonTargetVerts then 1 else 0) =
            ∑ j : Fin L.len, singWt G (L.vert ⟨j.val, by omega⟩) :=
          Finset.sum_image fun a _ b _ h => hinj a b h
        rw [hsum_L]
        have hsplit : singWt G G.start + walkWeight G f + walkWeight G c =
            (∑ j : Fin L.len, singWt G (L.vert ⟨j.val, by omega⟩)) + singWt G t := by
          have hstem : singWt G G.start + walkWeight G f =
              ∑ j : Fin (p + 1), singWt G (L.vert ⟨j.val, by omega⟩) := by
            rw [Fin.sum_univ_succ]
            congr 1
            exact congrArg (singWt G) L.start_eq.symm
          have hcyc : walkWeight G c =
              (∑ r : Fin (q - 1), singWt G (L.vert ⟨p + 1 + r.val, by omega⟩)) + singWt G t := by
            have hq_eq : q = (q - 1) + 1 := by omega
            unfold walkWeight
            have hsum : (∑ r : Fin q, singWt G (c ⟨r.val + 1, by omega⟩)) =
                ∑ r : Fin ((q - 1) + 1), singWt G (c ⟨r.val + 1, by omega⟩) :=
              Fintype.sum_equiv (finCongr hq_eq) _ _ fun _ => rfl
            rw [hsum, Fin.sum_univ_castSucc]
            simp only [Fin.val_last]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              dsimp [c]; congr 2; exact Fin.ext (by dsimp [p]; omega)
            · have hlast : (⟨(q - 1) + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hlast, hc.2.1]
          have hlen_eq : L.len = (p + 1) + (q - 1) := by dsimp [p, q]; omega
          have htotal : (∑ j : Fin L.len, singWt G (L.vert ⟨j.val, by omega⟩)) =
              (∑ j : Fin (p + 1), singWt G (L.vert ⟨j.val, by omega⟩)) +
              (∑ r : Fin (q - 1), singWt G (L.vert ⟨p + 1 + r.val, by omega⟩)) := by
            have h1 := Fintype.sum_equiv (finCongr hlen_eq)
              (fun j : Fin L.len => singWt G (L.vert ⟨j.val, by omega⟩))
              (fun j : Fin ((p + 1) + (q - 1)) => singWt G (L.vert ⟨j.val, by omega⟩))
              (fun _ => rfl)
            rw [h1, Fin.sum_univ_add]
            congr 1
          rw [hstem, hcyc, htotal]; omega
        omega
      calc k ≤ singWt G G.start +
              (bfTable G).getD (G.start.val * G.numVerts + t.val) 0 +
              bfCycVal G (bfTable G) t.val - singWt G t := hk_le
        _ ≤ singWt G G.start + walkWeight G f + walkWeight G c - singWt G t := by omega
        _ = (G.visitedTargets L.unroll).card := hcard_L.symm
        _ ≤ (G.visitedTargets π).card := Finset.card_le_card hvis_sub
  · intro hall t ht
    by_cases hreach : (bfTable G).getD (G.start.val * G.numVerts + t) 0 ≤ G.numVerts ∧
        bfCycVal G (bfTable G) t ≤ G.numVerts
    · right
      let tF : Fin G.numVerts := ⟨t, ht⟩
      obtain ⟨p, _, f, hf, hwf⟩ := ((bfTableIter_spec G G.numVerts).2 G.start tF).2.1 hreach.1
      obtain ⟨q, hq, c, hc, hwc⟩ := (bfCycVal_spec G tF).2.2.1 hreach.2
      have hpath := isPathFrom_stemCyclePath hq hf hc
      have hcard := hall (stemCyclePath hq f c) hpath
      have hle := visited_card_stemCyclePath_le hSing hq hf hc
      have hwt_t_le : singWt G tF ≤ walkWeight G c := by
        have hq_eq : q = (q - 1) + 1 := by omega
        unfold walkWeight
        have hsum := Fintype.sum_equiv (finCongr hq_eq)
          (fun r : Fin q => singWt G (c ⟨r.val + 1, by omega⟩))
          (fun r : Fin ((q - 1) + 1) => singWt G (c ⟨r.val + 1, by omega⟩)) (fun _ => rfl)
        rw [hsum, Fin.sum_univ_castSucc]
        simp only [Fin.val_last]
        have hlast : (⟨(q - 1) + 1, by omega⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self _⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hlast, hc.2.1]; omega
      rw [singWtNat_eq G G.start, singWtNat_eq G tF]
      change k ≤ singWt G G.start +
        (bfTableIter G G.numVerts).getD (G.start.val * G.numVerts + tF.val) 0 +
        bfCycVal G (bfTable G) tF.val - singWt G tF
      omega
    · left
      by_cases h1 : (bfTable G).getD (G.start.val * G.numVerts + t) 0 ≤ G.numVerts
      · right; omega
      · left; omega

private theorem length_encList_encUnary_le (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) →
      (encList encUnary l).length ≤ l.length * (2 * B + 4) + 2
  | [], _ => by enc_len
  | a :: tl, h => by
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have htl := length_encList_encUnary_le B tl fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : (encList encUnary (a :: tl)).length ≤
        (encList encUnary tl).length + (2 * a + 4) := by enc_len
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem computableInPolyTime_singWtNat :
    ComputableInPolyTime (fun p : GenReachGame × ℕ => singWtNat p.1 p.2)
      (encPair encGame encUnary) encUnary := by
  have hG := fst encGame encUnary
  have hv := snd encGame encUnary
  have hbool : ComputableInPolyTime (fun p : GenReachGame × ℕ => singWtBool p.1 p.2)
      (encPair encGame encUnary) encBool := by
    refine anyWithInput (range.comp (computableInPolyTime_numTargets.comp hG)) ?_
    have hp := fst (encPair encGame encUnary) encUnary
    have hi := snd (encPair encGame encUnary) encUnary
    have hGp := hG.comp hp
    exact decide_eq' (encB := encBits)
      (computableInPolyTime_targetRow.comp (hGp.prod hi))
      (computableInPolyTime_singletonBits.comp
        ((computableInPolyTime_numVerts.comp hGp).prod (hv.comp hp)))
  exact ite hbool (const 1) (const 0)

private theorem computableInPolyTime_bfTable :
    ComputableInPolyTime bfTable encGame (encList encUnary) := by
  have hN := computableInPolyTime_numVerts
  have hNN := unary_mul.comp (hN.prod hN)
  have hN1 := unary_add.comp (hN.prod (const 1))
  have hinit : ComputableInPolyTime bfInit encGame (encList encUnary) := by
    refine mapWithInput (range.comp hNN) ?_
    have hG1 := fst encGame encUnary
    have hidx := snd encGame encUnary
    have hN' := hN.comp hG1
    exact ite (unary_eq' (unary_div' hidx hN') (unary_mod' hidx hN'))
      (const 0) (hN1.comp hG1)
  let encStep := encPair (encPair encGame (encList encUnary)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (GenReachGame × List ℕ) × ℕ => bfStep q.1.1 q.1.2)
      encStep (encList encUnary) := by
    have hG :=
      (fst encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
    have hdist :=
      (snd encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
    have hNs := hN.comp hG
    have hNNs := unary_mul.comp (hNs.prod hNs)
    have hN1s := unary_add.comp (hNs.prod (const 1))
    refine mapWithInput (range.comp hNNs) ?_
    let encIdx := encPair encStep encUnary
    have hq := fst encStep encUnary
    have hidx := snd encStep encUnary
    have hGi := hG.comp hq
    have hdi := hdist.comp hq
    have hNi := hNs.comp hq
    have hN1i := hN1s.comp hq
    have hu := unary_div' hidx hNi
    have hv := unary_mod' hidx hNi
    have hcur := listGetDWithInput hdi hidx 0
    have hwv := computableInPolyTime_singWtNat.comp (hGi.prod hv)
    refine countPWithInput (range.comp hN1i) ?_
    let encM := encPair encIdx encUnary
    have hp := fst encIdx encUnary
    have hm := snd encIdx encUnary
    have hall : ComputableInPolyTime
        (fun r : (((GenReachGame × List ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.1.numVerts).all fun x =>
            !(adjAt r.1.1.1.1 x (r.1.2 % r.1.1.1.1.numVerts) &&
              decide (r.1.1.1.2.getD
                (r.1.2 / r.1.1.1.1.numVerts * r.1.1.1.1.numVerts + x) 0 +
                singWtNat r.1.1.1.1 (r.1.2 % r.1.1.1.1.numVerts) ≤ r.2)))
        encM encBool := by
      refine allWithInput (range.comp (hNi.comp hp)) ?_
      have hr := fst encM encUnary
      have hx := snd encM encUnary
      have hG2 := (hGi.comp hp).comp hr
      have hd2 := (hdi.comp hp).comp hr
      have hN2 := (hNi.comp hp).comp hr
      have hu2 := (hu.comp hp).comp hr
      have hv2 := (hv.comp hp).comp hr
      have hwv2 := (hwv.comp hp).comp hr
      have hm2 := hm.comp hr
      have hpos := unary_add.comp ((unary_mul.comp (hu2.prod hN2)).prod hx)
      have hadj := computableInPolyTime_adjAt.comp ((hG2.prod hx).prod hv2)
      have hval := unary_add.comp ((listGetDWithInput hd2 hpos 0).prod hwv2)
      exact bool_not.comp (bool_and.comp (hadj.prod (unary_le' hval hm2)))
    exact bool_and.comp ((unary_lt' hm (hcur.comp hp)).prod hall)
  exact foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun G dist _ => bfStep G dist) hinit
    ⟨range.comp hN, hstep, inferInstance, inferInstance⟩
    (growth := fun G => (encGame G).length * (encGame G).length * (2 * (encGame G).length + 6) + 2)
    ⟨((PolyBounded.self.mul .self).mul (((PolyBounded.const 2).mul .self).add (.const 6))).add
      (.const 2),
      fun G dist _ _ => by
        obtain ⟨hlen, hle⟩ := bfStep_length_and_le G dist
        have h1 := length_encList_encUnary_le (G.numVerts + 1) (bfStep G dist) hle
        rw [hlen] at h1
        have hV : G.numVerts ≤ (encGame G).length := G.numVerts_le_length_encode
        have hmul : G.numVerts * G.numVerts * (2 * (G.numVerts + 1) + 4) ≤
            (encGame G).length * (encGame G).length * (2 * (encGame G).length + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul hV hV) (by omega)
        omega⟩

private theorem computableInPolyTime_bfCycVal :
    ComputableInPolyTime (fun p : (GenReachGame × List ℕ) × ℕ => bfCycVal p.1.1 p.1.2 p.2)
      (encPair (encPair encGame (encList encUnary)) encUnary) encUnary := by
  let encP := encPair (encPair encGame (encList encUnary)) encUnary
  have h1 := fst (encPair encGame (encList encUnary)) encUnary
  have ht := snd (encPair encGame (encList encUnary)) encUnary
  have hG := (fst encGame (encList encUnary)).comp h1
  have hdist := (snd encGame (encList encUnary)).comp h1
  have hN := computableInPolyTime_numVerts.comp hG
  have hN1 := unary_add.comp (hN.prod (const 1))
  have hwt := computableInPolyTime_singWtNat.comp (hG.prod ht)
  refine countPWithInput (range.comp hN1) ?_
  let encM := encPair encP encUnary
  have hp := fst encP encUnary
  have hm := snd encP encUnary
  refine allWithInput (range.comp (hN.comp hp)) ?_
  have hr := fst encM encUnary
  have hx := snd encM encUnary
  have hG2 := (hG.comp hp).comp hr
  have hd2 := (hdist.comp hp).comp hr
  have hN2 := (hN.comp hp).comp hr
  have ht2 := (ht.comp hp).comp hr
  have hwt2 := (hwt.comp hp).comp hr
  have hm2 := hm.comp hr
  have hpos := unary_add.comp ((unary_mul.comp (ht2.prod hN2)).prod hx)
  have hadj := computableInPolyTime_adjAt.comp ((hG2.prod hx).prod ht2)
  have hval := unary_add.comp ((listGetDWithInput hd2 hpos 0).prod hwt2)
  exact bool_not.comp (bool_and.comp (hadj.prod (unary_le' hval hm2)))

/-- **Theorem 7(1) (`thm:maxgrad`, `main.tex:686, 691–696`)**: one-player Adam `MaxGenReach` with
singleton target sets is in `P`. -/
theorem adamMaxGenReachSingleton_mem_P : AdamMaxGenReachSingleton ∈ P encMaxGenReach := by
  refine ⟨solveAdamMaxSingBool, ?_, fun x => (solveAdamMaxSingBool_eq_true_iff x).symm⟩
  have hG := computableInPolyTime_maxGenReach_game
  have hk := computableInPolyTime_maxGenReach_threshold
  have hN := computableInPolyTime_numVerts.comp hG
  have hdist := computableInPolyTime_bfTable.comp hG
  have hst := computableInPolyTime_startVal.comp hG
  have hws := computableInPolyTime_singWtNat.comp (hG.prod hst)
  have hall : ComputableInPolyTime
      (fun x : MaxGenReachInstance =>
        (List.range x.game.numVerts).all fun t =>
          let d1 := (bfTable x.game).getD (x.game.start.val * x.game.numVerts + t) 0
          let d2 := bfCycVal x.game (bfTable x.game) t
          !(decide (d1 ≤ x.game.numVerts) && decide (d2 ≤ x.game.numVerts)) ||
            decide (x.threshold ≤ singWtNat x.game x.game.start.val + d1 + d2 -
              singWtNat x.game t))
      encMaxGenReach encBool := by
    refine allWithInput (range.comp hN) ?_
    have hx := fst encMaxGenReach encUnary
    have ht := snd encMaxGenReach encUnary
    have hGx := hG.comp hx
    have hkx := hk.comp hx
    have hNx := hN.comp hx
    have hdx := hdist.comp hx
    have hstx := hst.comp hx
    have hwsx := hws.comp hx
    have hpos := unary_add.comp ((unary_mul.comp (hstx.prod hNx)).prod ht)
    have hd1 := listGetDWithInput hdx hpos 0
    have hd2 := computableInPolyTime_bfCycVal.comp ((hGx.prod hdx).prod ht)
    have hwt := computableInPolyTime_singWtNat.comp (hGx.prod ht)
    have hcond := bool_not.comp (bool_and.comp ((unary_le' hd1 hNx).prod (unary_le' hd2 hNx)))
    have hrhs := unary_sub.comp ((unary_add.comp ((unary_add.comp (hwsx.prod hd1)).prod hd2)).prod
      hwt)
    exact bool_or.comp (hcond.prod (binary_le' hkx (unary_to_binary.comp hrhs)))
  exact bool_and.comp
    ((bool_and.comp
      ((computableInPolyTime_isAdamOnlyBool.comp hG).prod
        ((computableInPolyTime_allTargetsCardBool 1).comp hG))).prod hall)

end Papers.arxiv_2509_14091

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.List.Perm.Basic
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical 3-Dimensional Matching: Definitions and NP Membership

Formal definition of unary-encoded **Numerical 3-Dimensional Matching** (`Numerical3DM`, Garey &
Johnson 1979) and its polynomial-time verifier establishing membership in `NP`. The reduction from
`ThreeDimMatching` establishing strong NP-completeness lives in `Numerical3DM.lean`.

## Main definitions

* `Papers.arxiv_2506_21175.Numerical3DMInstance`: instance `(xs, ys, zs, bound)` of `N3DM`.
* `Papers.arxiv_2506_21175.encNumerical3DMUnary`: unary encoding of `Numerical3DMInstance`.
* `Papers.arxiv_2506_21175.Numerical3DM`: the `N3DM` decision language (strictly positive
  entries `< bound`).

## Main results

* `Papers.arxiv_2506_21175.numerical3DM_noInstance`: concrete negative witness
  `⟨[1], [1], [1], 4⟩ ∉ Numerical3DM`.
* `Papers.arxiv_2506_21175.numerical3DM_mem_NP`: unary `Numerical3DM` belongs to `NP`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of **Numerical 3-Dimensional Matching (`N3DM`)**: three lists `xs`, `ys`, `zs` of
natural numbers and a target sum `bound` (`main.tex:469-473`). -/
@[ext]
structure Numerical3DMInstance where
  /-- First list of integers. -/
  xs : List ℕ
  /-- Second list of integers. -/
  ys : List ℕ
  /-- Third list of integers. -/
  zs : List ℕ
  /-- Target triple sum `b`. -/
  bound : ℕ

/-- Unary encoding of `Numerical3DMInstance` (captures strong NP-completeness). -/
def encNumerical3DMUnary : Numerical3DMInstance ↪ List Bool :=
  ⟨fun inst =>
      encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) encUnary) ((inst.xs, inst.ys), (inst.zs, inst.bound)),
    fun a b h => by
      have hp := (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) encUnary)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl⟩

/-- Unfolding equation for `encNumerical3DMUnary`. -/
theorem encNumerical3DMUnary_apply (inst : Numerical3DMInstance) :
    encNumerical3DMUnary inst =
      encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) encUnary) ((inst.xs, inst.ys), (inst.zs, inst.bound)) := by
  rfl

/-- **Numerical 3-Dimensional Matching (`N3DM`)**: `xs`, `ys`, `zs` have equal length `n`, every
entry is strictly positive and `< bound`, and there exist permutations `πY, πZ` of `Fin n` such
that `xs[i] + ys[πY i] + zs[πZ i] = bound` for every `i : Fin n` (`main.tex:469-473`). -/
def Numerical3DM : Set Numerical3DMInstance :=
  {inst |
    inst.xs.length = inst.ys.length ∧
    inst.xs.length = inst.zs.length ∧
    (∀ x ∈ inst.xs, 0 < x ∧ x < inst.bound) ∧
    (∀ y ∈ inst.ys, 0 < y ∧ y < inst.bound) ∧
    (∀ z ∈ inst.zs, 0 < z ∧ z < inst.bound) ∧
    ∃ (πY πZ : Equiv.Perm (Fin inst.xs.length)),
      ∀ i : Fin inst.xs.length,
        inst.xs.getD i.val 0 + inst.ys.getD (πY i).val 0 + inst.zs.getD (πZ i).val 0 =
          inst.bound}

/-- Membership characterization for `Numerical3DM`. -/
theorem mem_numerical3DM_iff {inst : Numerical3DMInstance} :
    inst ∈ Numerical3DM ↔
      inst.xs.length = inst.ys.length ∧
      inst.xs.length = inst.zs.length ∧
      (∀ x ∈ inst.xs, 0 < x ∧ x < inst.bound) ∧
      (∀ y ∈ inst.ys, 0 < y ∧ y < inst.bound) ∧
      (∀ z ∈ inst.zs, 0 < z ∧ z < inst.bound) ∧
      ∃ (πY πZ : Equiv.Perm (Fin inst.xs.length)),
        ∀ i : Fin inst.xs.length,
          inst.xs.getD i.val 0 + inst.ys.getD (πY i).val 0 + inst.zs.getD (πZ i).val 0 =
            inst.bound := by rfl

/-- Concrete negative witness for `Numerical3DM`. -/
theorem numerical3DM_noInstance :
    (⟨[1], [1], [1], 4⟩ : Numerical3DMInstance) ∉ Numerical3DM := by
  rintro ⟨-, -, -, -, -, πY, πZ, h⟩
  have h0 := h ⟨0, by decide⟩
  have hyLt : (πY ⟨0, by decide⟩).val < 1 := (πY ⟨0, by decide⟩).isLt
  have hzLt : (πZ ⟨0, by decide⟩).val < 1 := (πZ ⟨0, by decide⟩).isLt
  have hy : (πY ⟨0, by decide⟩).val = 0 := by omega
  have hz : (πZ ⟨0, by decide⟩).val = 0 := by omega
  rw [hy, hz] at h0
  simp at h0

private lemma n3Pair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma n3And {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (n3Pair hp hq)

private lemma n3UnaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool := by
  have hbeq := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)) hg)
    (ComputableInPolyTime.const 0)
  have hfun : (fun x => decide (f x < g x)) = (fun x => (f x + 1 - g x) == 0) := by
    funext x; by_cases h : f x < g x
    · simp [h]
    · simp [h]; omega
  rwa [hfun]

private lemma n3ListUnaryToBin {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime f encIn (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf
  have hfun : ((List.map fun n : ℕ => n) ∘ f) = f := by
    funext x; simp
  rwa [hfun] at h

private def n3dmCheck (inst : Numerical3DMInstance) (w : List Bool) : Bool :=
  let n := inst.xs.length
  let V := List.range n
  let pY := Graph.decodeVertexList V (w.take (n * n))
  let pZ := Graph.decodeVertexList V (w.drop (n * n))
  (inst.xs.length == inst.ys.length) &&
  (inst.xs.length == inst.zs.length) &&
  (inst.xs.all fun x => decide (0 < x) && decide (x < inst.bound)) &&
  (inst.ys.all fun y => decide (0 < y) && decide (y < inst.bound)) &&
  (inst.zs.all fun z => decide (0 < z) && decide (z < inst.bound)) &&
  Graph.enumeratesBool V pY &&
  Graph.enumeratesBool V pZ &&
  V.all fun i =>
    inst.xs.getD i 0 + inst.ys.getD (pY.getD i 0) 0 + inst.zs.getD (pZ.getD i 0) 0 == inst.bound

private lemma n3dm_length_xs_le_enc (inst : Numerical3DMInstance) :
    inst.xs.length ≤ (encNumerical3DMUnary inst).length := by
  have h1 : inst.xs.length ≤ (encList encUnary inst.xs).length :=
    length_le_length_encList encUnary inst.xs
  have h2 : (encList encUnary inst.xs).length ≤
      (encPair (encList encUnary) (encList encUnary) (inst.xs, inst.ys)).length :=
    length_le_encPair_left _ _ (inst.xs, inst.ys)
  have h3 : (encPair (encList encUnary) (encList encUnary) (inst.xs, inst.ys)).length ≤
      (encNumerical3DMUnary inst).length :=
    length_le_encPair_left _ _ ((inst.xs, inst.ys), (inst.zs, inst.bound))
  omega

private lemma computableInPolyTime_n3dm_xs :
    ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.xs)
      (encPair encNumerical3DMUnary encBits) (encList encUnary) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
    ((ComputableInPolyTime.of_eq (encIn := encNumerical3DMUnary)
      (f := fun inst : Numerical3DMInstance => ((inst.xs, inst.ys), (inst.zs, inst.bound)))
      (fun _ => rfl)).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_n3dm_ys :
    ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.ys)
      (encPair encNumerical3DMUnary encBits) (encList encUnary) :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
    ((ComputableInPolyTime.of_eq (encIn := encNumerical3DMUnary)
      (f := fun inst : Numerical3DMInstance => ((inst.xs, inst.ys), (inst.zs, inst.bound)))
      (fun _ => rfl)).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_n3dm_zs :
    ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.zs)
      (encPair encNumerical3DMUnary encBits) (encList encUnary) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    ((ComputableInPolyTime.of_eq (encIn := encNumerical3DMUnary)
      (f := fun inst : Numerical3DMInstance => ((inst.xs, inst.ys), (inst.zs, inst.bound)))
      (fun _ => rfl)).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_n3dm_bound :
    ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.bound)
      (encPair encNumerical3DMUnary encBits) encUnary :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    ((ComputableInPolyTime.of_eq (encIn := encNumerical3DMUnary)
      (f := fun inst : Numerical3DMInstance => ((inst.xs, inst.ys), (inst.zs, inst.bound)))
      (fun _ => rfl)).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_n3dmCheck :
    ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => n3dmCheck p.1 p.2)
      (encPair encNumerical3DMUnary encBits) encBool := by
  let encIn := encPair encNumerical3DMUnary encBits
  have hxs := computableInPolyTime_n3dm_xs
  have hys := computableInPolyTime_n3dm_ys
  have hzs := computableInPolyTime_n3dm_zs
  have hbd := computableInPolyTime_n3dm_bound
  have hw : ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.2)
      encIn encBits := ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.xs.length)
      encIn encUnary := (ComputableInPolyTime.length_list encUnary).comp hxs
  have hnY : ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.ys.length)
      encIn encUnary := (ComputableInPolyTime.length_list encUnary).comp hys
  have hnZ : ComputableInPolyTime (fun p : Numerical3DMInstance × List Bool => p.1.zs.length)
      encIn encUnary := (ComputableInPolyTime.length_list encUnary).comp hzs
  have hV_un : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool => List.range p.1.xs.length)
      encIn (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hV_bin := n3ListUnaryToBin hV_un
  have hnn : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool => p.1.xs.length * p.1.xs.length)
      encIn encUnary := ComputableInPolyTime.unary_mul' hn hn
  have hpY_bin : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool =>
        Graph.decodeVertexList (List.range p.1.xs.length)
          (p.2.take (p.1.xs.length * p.1.xs.length)))
      encIn (encList encNat) :=
    Graph.computableInPolyTime_decodeVertexList.comp
      (n3Pair hV_bin (ComputableInPolyTime.bitsTakeWithInput hw hnn))
  have hpZ_bin : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool =>
        Graph.decodeVertexList (List.range p.1.xs.length)
          (p.2.drop (p.1.xs.length * p.1.xs.length)))
      encIn (encList encNat) :=
    Graph.computableInPolyTime_decodeVertexList.comp
      (n3Pair hV_bin (ComputableInPolyTime.bitsDropWithInput hw hnn))
  have hall_range : ∀ (l : Numerical3DMInstance × List Bool → List ℕ),
      ComputableInPolyTime l encIn (encList encUnary) →
      ComputableInPolyTime
        (fun p => (l p).all fun x => decide (0 < x) && decide (x < p.1.bound)) encIn encBool := by
    intro l hl
    refine ComputableInPolyTime.allWithInput hl ?_
    exact n3And
      (n3UnaryLt (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd _ _))
      (n3UnaryLt (ComputableInPolyTime.snd _ _) (hbd.comp (ComputableInPolyTime.fst _ _)))
  have henumY : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool =>
        Graph.enumeratesBool (List.range p.1.xs.length)
          (Graph.decodeVertexList (List.range p.1.xs.length)
            (p.2.take (p.1.xs.length * p.1.xs.length))))
      encIn encBool :=
    Graph.computableInPolyTime_enumeratesBool.comp (n3Pair hV_bin hpY_bin)
  have henumZ : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool =>
        Graph.enumeratesBool (List.range p.1.xs.length)
          (Graph.decodeVertexList (List.range p.1.xs.length)
            (p.2.drop (p.1.xs.length * p.1.xs.length))))
      encIn encBool :=
    Graph.computableInPolyTime_enumeratesBool.comp (n3Pair hV_bin hpZ_bin)
  have hsums : ComputableInPolyTime
      (fun p : Numerical3DMInstance × List Bool =>
        (List.range p.1.xs.length).all fun i =>
          p.1.xs.getD i 0 +
            p.1.ys.getD ((Graph.decodeVertexList (List.range p.1.xs.length)
              (p.2.take (p.1.xs.length * p.1.xs.length))).getD i 0) 0 +
            p.1.zs.getD ((Graph.decodeVertexList (List.range p.1.xs.length)
              (p.2.drop (p.1.xs.length * p.1.xs.length))).getD i 0) 0 == p.1.bound)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hV_un ?_
    let encQ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.1)
        encQ encIn := ComputableInPolyTime.fst _ _
    have hi : ComputableInPolyTime (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.2)
        encQ encUnary := ComputableInPolyTime.snd _ _
    have hxsQ : ComputableInPolyTime (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.1.1.xs)
        encQ (encList encUnary) := hxs.comp hP
    have hysQ : ComputableInPolyTime (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.1.1.ys)
        encQ (encList encUnary) := hys.comp hP
    have hzsQ : ComputableInPolyTime (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.1.1.zs)
        encQ (encList encUnary) := hzs.comp hP
    have hx_i : ComputableInPolyTime
        (fun q : (Numerical3DMInstance × List Bool) × ℕ => q.1.1.xs.getD q.2 0) encQ encUnary :=
      ComputableInPolyTime.listGetDWithInput hxsQ hi 0
    have hy_idx_bin : ComputableInPolyTime
        (fun q : (Numerical3DMInstance × List Bool) × ℕ =>
          (Graph.decodeVertexList (List.range q.1.1.xs.length)
            (q.1.2.take (q.1.1.xs.length * q.1.1.xs.length))).getD q.2 0) encQ encNat :=
      ComputableInPolyTime.listGetDWithInput (hpY_bin.comp hP) hi 0
    have hz_idx_bin : ComputableInPolyTime
        (fun q : (Numerical3DMInstance × List Bool) × ℕ =>
          (Graph.decodeVertexList (List.range q.1.1.xs.length)
            (q.1.2.drop (q.1.1.xs.length * q.1.1.xs.length))).getD q.2 0) encQ encNat :=
      ComputableInPolyTime.listGetDWithInput (hpZ_bin.comp hP) hi 0
    have hy_idx_un := ComputableInPolyTime.binary_min_unary' (hnY.comp hP) hy_idx_bin
    have hz_idx_un := ComputableInPolyTime.binary_min_unary' (hnZ.comp hP) hz_idx_bin
    have hgetD_min : ∀ (l : List ℕ) (k : ℕ), l.getD (min l.length k) 0 = l.getD k 0 := by
      intro l k
      by_cases h : k < l.length
      · rw [Nat.min_eq_right h.le]
      · rw [Nat.min_eq_left (by omega), List.getD_eq_default _ _ le_rfl,
          List.getD_eq_default _ _ (by omega)]
    have hy_i : ComputableInPolyTime
        (fun q : (Numerical3DMInstance × List Bool) × ℕ =>
          q.1.1.ys.getD ((Graph.decodeVertexList (List.range q.1.1.xs.length)
            (q.1.2.take (q.1.1.xs.length * q.1.1.xs.length))).getD q.2 0) 0) encQ encUnary := by
      have h := ComputableInPolyTime.listGetDWithInput hysQ hy_idx_un 0
      convert h using 1
      funext q; exact (hgetD_min _ _).symm
    have hz_i : ComputableInPolyTime
        (fun q : (Numerical3DMInstance × List Bool) × ℕ =>
          q.1.1.zs.getD ((Graph.decodeVertexList (List.range q.1.1.xs.length)
            (q.1.2.drop (q.1.1.xs.length * q.1.1.xs.length))).getD q.2 0) 0) encQ encUnary := by
      have h := ComputableInPolyTime.listGetDWithInput hzsQ hz_idx_un 0
      convert h using 1
      funext q; exact (hgetD_min _ _).symm
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hx_i hy_i) hz_i)
      (hbd.comp hP)
  have heqXY := ComputableInPolyTime.unary_beq hn hnY
  have heqXZ := ComputableInPolyTime.unary_beq hn hnZ
  unfold n3dmCheck
  exact n3And (n3And (n3And (n3And (n3And (n3And (n3And heqXY heqXZ)
    (hall_range _ hxs)) (hall_range _ hys)) (hall_range _ hzs)) henumY) henumZ) hsums

/-- `Numerical3DM` (unary-encoded) belongs to `NP`. -/
theorem numerical3DM_mem_NP : Numerical3DM ∈ NP encNumerical3DMUnary := by
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2, fun p => n3dmCheck p.1 p.2,
    computableInPolyTime_n3dmCheck, ?_⟩
  refine IsVerifier.of_padding ?_ ?_
  · intro inst w _ hchk
    simp only [n3dmCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq, Graph.enumeratesBool_eq_true_iff, List.mem_range] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hxy, hxz⟩, hxs⟩, hys⟩, hzs⟩, ⟨hndY, hmemY⟩⟩, ⟨hndZ, hmemZ⟩⟩, hsum⟩ := hchk
    refine ⟨hxy, hxz, hxs, hys, hzs, ?_⟩
    set n := inst.xs.length
    set pY := Graph.decodeVertexList (List.range n) (w.take (n * n))
    set pZ := Graph.decodeVertexList (List.range n) (w.drop (n * n))
    have hlenY : pY.length = n := by
      have h1 : pY.toFinset = (List.range n).toFinset := by ext v; simp [hmemY]
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hndY, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range] at h2
      exact h2
    have hlenZ : pZ.length = n := by
      have h1 : pZ.toFinset = (List.range n).toFinset := by ext v; simp [hmemZ]
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hndZ, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range] at h2
      exact h2
    let fY : Fin n → Fin n := fun i => ⟨pY[i.val]'(by omega), (hmemY _).mp (List.getElem_mem _)⟩
    let fZ : Fin n → Fin n := fun i => ⟨pZ[i.val]'(by omega), (hmemZ _).mp (List.getElem_mem _)⟩
    have hfY_inj : Function.Injective fY := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hndY).mp (congrArg Fin.val hij))
    have hfZ_inj : Function.Injective fZ := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hndZ).mp (congrArg Fin.val hij))
    let πY := Equiv.ofBijective fY ((Fintype.bijective_iff_injective_and_card fY).mpr ⟨hfY_inj,
      rfl⟩)
    let πZ := Equiv.ofBijective fZ ((Fintype.bijective_iff_injective_and_card fZ).mpr ⟨hfZ_inj,
      rfl⟩)
    refine ⟨πY, πZ, fun i => ?_⟩
    have hi := hsum i.val i.isLt
    have hpYi : pY.getD i.val 0 = (πY i).val := by simp [List.getD, hlenY, i.isLt, πY, fY]
    have hpZi : pZ.getD i.val 0 = (πZ i).val := by simp [List.getD, hlenZ, i.isLt, πZ, fZ]
    rwa [hpYi, hpZi] at hi
  · intro inst ⟨hxy, hxz, hxs, hys, hzs, πY, πZ, hsum⟩
    let pY : List ℕ := List.ofFn fun i : Fin inst.xs.length => (πY i).val
    let pZ : List ℕ := List.ofFn fun i : Fin inst.xs.length => (πZ i).val
    have hndY : pY.Nodup := by
      rw [List.nodup_ofFn]; intro i j h; exact πY.injective (Fin.ext h)
    have hmemY : ∀ v, v ∈ pY ↔ v ∈ List.range inst.xs.length := by
      intro v; simp only [pY, List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (πY i).isLt, fun hv => ⟨πY.symm ⟨v, hv⟩, by simp⟩⟩
    have hndZ : pZ.Nodup := by
      rw [List.nodup_ofFn]; intro i j h; exact πZ.injective (Fin.ext h)
    have hmemZ : ∀ v, v ∈ pZ ↔ v ∈ List.range inst.xs.length := by
      intro v; simp only [pZ, List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (πZ i).isLt, fun hv => ⟨πZ.symm ⟨v, hv⟩, by simp⟩⟩
    obtain ⟨wY, hwY_len, hwY_dec⟩ :=
      Graph.exists_decodeVertexList_eq hndY hmemY (n := inst.xs.length) (by simp)
    obtain ⟨wZ, hwZ_len, hwZ_dec⟩ :=
      Graph.exists_decodeVertexList_eq hndZ hmemZ (n := inst.xs.length) (by simp)
    refine ⟨wY ++ wZ, ?_, fun k => ?_⟩
    · have hle := n3dm_length_xs_le_enc inst
      simp only [List.length_append, hwY_len, hwZ_len, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · have htake : ((wY ++ wZ) ++ List.replicate k false).take
          (inst.xs.length * inst.xs.length) = wY := by
        rw [List.append_assoc, List.take_left' (by rw [hwY_len]; ring)]
      have hdrop_dec :
          Graph.decodeVertexList (List.range inst.xs.length)
            (((wY ++ wZ) ++ List.replicate k false).drop (inst.xs.length * inst.xs.length)) =
              pZ := by
        rw [List.append_assoc, List.drop_left' (by rw [hwY_len]; ring)]
        have hdrop_take : ∀ (V : List ℕ) (u extra : List Bool),
            V.length ^ 2 ≤ u.length →
            Graph.decodeVertexList V (u ++ extra) = Graph.decodeVertexList V u := by
          intro V u extra hlen
          unfold Graph.decodeVertexList
          refine List.map_congr_left fun a ha => ?_
          have ha_lt : a < V.length :=
            (List.mem_range.mp ha).trans_le (List.Sublist.length_le (List.dedup_sublist V))
          congr 1
          refine List.countP_congr fun c hc => ?_
          have hc_lt : c < V.length := List.mem_range.mp hc
          have hidx_lt : V.length * a + c < u.length := by
            have h1 : V.length * (a + 1) ≤ V.length * V.length := Nat.mul_le_mul_left _ ha_lt
            have h2 : V.length * V.length = V.length ^ 2 := by ring
            nlinarith
          simp only [List.getD, List.getElem?_append_left hidx_lt]
        rw [hdrop_take (List.range inst.xs.length) wZ (List.replicate k false) (by simp [hwZ_len]),
          hwZ_dec]
      unfold n3dmCheck
      dsimp only
      rw [htake, hwY_dec, hdrop_dec]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
        Graph.enumeratesBool_eq_true_iff, List.mem_range]
      refine ⟨⟨⟨⟨⟨⟨⟨hxy, hxz⟩, hxs⟩, hys⟩, hzs⟩,
        ⟨hndY, fun v => by simpa using hmemY v⟩⟩,
        ⟨hndZ, fun v => by simpa using hmemZ v⟩⟩, fun i hi => ?_⟩
      have hpYi : pY.getD i 0 = (πY ⟨i, hi⟩).val := by simp [pY, List.getD, hi]
      have hpZi : pZ.getD i 0 = (πZ ⟨i, hi⟩).val := by simp [pZ, List.getD, hi]
      rw [hpYi, hpZi]
      exact hsum ⟨i, hi⟩

open scoped List in
/-- Equivalence between permutation-based N3DM matchings and lists of matching triples whose three
projections are permutations of `xs`, `ys`, and `zs`. -/
theorem exists_perm_triples_iff {xs ys zs : List ℕ} {b : ℕ}
    (hxy : xs.length = ys.length) (hxz : xs.length = zs.length) :
    (∃ (πY πZ : Equiv.Perm (Fin xs.length)),
      ∀ i : Fin xs.length,
        xs.getD i.val 0 + ys.getD (πY i).val 0 + zs.getD (πZ i).val 0 = b) ↔
    ∃ T : List (ℕ × ℕ × ℕ),
      (T.map Prod.fst) ~ xs ∧
      (T.map (fun t => t.2.1)) ~ ys ∧
      (T.map (fun t => t.2.2)) ~ zs ∧
      ∀ t ∈ T, t.1 + t.2.1 + t.2.2 = b := by
  constructor
  · rintro ⟨πY, πZ, hsum⟩
    let T := List.ofFn fun i : Fin xs.length =>
      (xs.getD i.val 0, ys.getD (πY i).val 0, zs.getD (πZ i).val 0)
    have hperm : ∀ (l : List ℕ) (_hl : xs.length = l.length) (π : Equiv.Perm (Fin xs.length)),
        (List.ofFn fun i : Fin xs.length => l.getD (π i).val 0) ~ l := by
      intro l hl π
      rw [List.perm_iff_count]
      intro v
      have hcount_ofFn : ∀ (g : Fin xs.length → ℕ),
          (List.ofFn g).count v = (Finset.univ.filter fun i : Fin xs.length => g i = v).card := by
        intro g
        rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp [Function.comp]
      rw [hcount_ofFn]
      have hl_eq : l = List.ofFn fun i : Fin xs.length => l.getD i.val 0 := by
        apply List.ext_getElem (by simp [hl])
        intro i hi _; simp [List.getD, hi]
      conv_rhs => rw [hl_eq]
      rw [hcount_ofFn]
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact π.injective h
      · intro j hj
        exact ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, π.apply_symm_apply j⟩
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · have h1 : T.map Prod.fst = xs := by
        apply List.ext_getElem (by simp [T])
        intro i hi _; simp [T, List.getD]
      rw [h1]
    · have hmap : T.map (fun t => t.2.1) =
          List.ofFn fun i : Fin xs.length => ys.getD (πY i).val 0 := by
        simp [T, List.map_ofFn, Function.comp_def]
      rw [hmap]; exact hperm ys hxy πY
    · have hmap : T.map (fun t => t.2.2) =
          List.ofFn fun i : Fin xs.length => zs.getD (πZ i).val 0 := by
        simp [T, List.map_ofFn, Function.comp_def]
      rw [hmap]; exact hperm zs hxz πZ
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact hsum i
  · rintro ⟨T, hpx, hpy, hpz, hsum⟩
    have hlenT : T.length = xs.length := by simpa using hpx.length_eq
    have hex_bij : ∀ {l₁ l₂ : List ℕ} (_hp : l₁ ~ l₂),
        ∃ e : Fin l₁.length ≃ Fin l₂.length,
          ∀ i : Fin l₁.length, l₁[i.val] = l₂[(e i).val] := by
      intro l₁ l₂ hp
      induction hp with
      | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
      | @cons a l₁ l₂ _ ih =>
        obtain ⟨e, he⟩ := ih
        refine ⟨{
          toFun := fun i => Fin.cases 0 (fun r => (e r).succ) i
          invFun := fun i => Fin.cases 0 (fun r => (e.symm r).succ) i
          left_inv := fun i => by cases i using Fin.cases <;> simp
          right_inv := fun i => by cases i using Fin.cases <;> simp }, fun i => ?_⟩
        cases i using Fin.cases with
        | zero => rfl
        | succ r => simpa using he r
      | @swap a b l =>
        refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i => ?_⟩
        rcases i with ⟨_ | _ | k, hk⟩
        · simp [Equiv.swap_apply_left]
        · simp [Equiv.swap_apply_right]
        · have h0 : (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length) ≠ ⟨0, by simp⟩ := by
            simp [Fin.ext_iff]
          have h1 : (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length) ≠ ⟨1, by simp⟩ := by
            simp [Fin.ext_iff]
          have hsw : ((Equiv.swap (⟨0, by simp⟩ : Fin (b :: a :: l).length)
              (⟨1, by simp⟩ : Fin (b :: a :: l).length))
              (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length)).val = k + 1 + 1 :=
            congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
          change (b :: a :: l)[k + 1 + 1] =
            (a :: b :: l)[((Equiv.swap (⟨0, by simp⟩ : Fin (b :: a :: l).length)
              (⟨1, by simp⟩ : Fin (b :: a :: l).length)) ⟨k + 1 + 1, hk⟩).val]
          simp only [hsw]; rfl
      | trans _ _ ih₁ ih₂ =>
        obtain ⟨e₁, he₁⟩ := ih₁
        obtain ⟨e₂, he₂⟩ := ih₂
        exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩
    obtain ⟨eX, heX⟩ := hex_bij hpx
    obtain ⟨eY, heY⟩ := hex_bij hpy
    obtain ⟨eZ, heZ⟩ := hex_bij hpz
    let fX : Fin xs.length ≃ Fin T.length := eX.symm.trans (finCongr (by simp))
    let πY : Equiv.Perm (Fin xs.length) :=
      fX.trans ((finCongr (by simp)).trans (eY.trans (finCongr hxy.symm)))
    let πZ : Equiv.Perm (Fin xs.length) :=
      fX.trans ((finCongr (by simp)).trans (eZ.trans (finCongr hxz.symm)))
    refine ⟨πY, πZ, fun i => ?_⟩
    let j : Fin T.length := fX i
    have hx_eq : xs.getD i.val 0 = T[j.val].1 := by
      have h := heX (eX.symm i)
      simp only [Equiv.apply_symm_apply, List.getElem_map] at h
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact h.symm
    have hy_eq : ys.getD (πY i).val 0 = T[j.val].2.1 := by
      have h := heY (finCongr (by simp) j)
      simp only [List.getElem_map] at h
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact h.symm
    have hz_eq : zs.getD (πZ i).val 0 = T[j.val].2.2 := by
      have h := heZ (finCongr (by simp) j)
      simp only [List.getElem_map] at h
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact h.symm
    rw [hx_eq, hy_eq, hz_eq]
    exact hsum T[j.val] (List.getElem_mem j.isLt)

/-- Summing fiber counts of a function `f : α → ℕ` bounded by `q` over `List.range q` recovers the
list length. -/
theorem sum_countP_eq_length {α : Type*} (W : List α) (f : α → ℕ) (q : ℕ)
    (h : ∀ t ∈ W, f t < q) :
    ((List.range q).map fun v => W.countP fun t => f t == v).sum = W.length := by
  induction W with
  | nil => simp
  | cons a l ih =>
    have ha : f a < q := h a (List.mem_cons_self ..)
    have hl : ∀ t ∈ l, f t < q := fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [List.countP_cons, List.length_cons]
    have hsplit :
        ((List.range q).map fun v =>
          l.countP (fun t => f t == v) + if (f a == v) = true then 1 else 0).sum =
        ((List.range q).map fun v => l.countP fun t => f t == v).sum +
        ((List.range q).map fun v => if (f a == v) = true then 1 else 0).sum := by
      clear ih
      induction (List.range q) with
      | nil => simp
      | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; omega
    rw [hsplit, ih hl]
    have h1 : ((List.range q).map fun v => if (f a == v) = true then 1 else 0).sum = 1 := by
      rw [← List.sum_toFinset _ List.nodup_range]
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq]
      simp [ha]
    omega

/-- Two distinct list elements sharing the same image under `f` contribute at least `2` to the
multiplicity of that image in `l.map f`. -/
theorem two_le_count_map_of_mem_ne {α β : Type*} [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) {t₁ t₂ : α}
    (h1 : t₁ ∈ l) (h2 : t₂ ∈ l) (hne : t₁ ≠ t₂) (heq : f t₁ = f t₂) :
    2 ≤ (l.map f).count (f t₁) := by
  induction l with
  | nil => simp at h1
  | cons s rest ih =>
    simp only [List.map_cons, List.count_cons, List.mem_cons] at h1 h2 ⊢
    rcases h1 with rfl | h1
    · rcases h2 with rfl | h2
      · exact absurd rfl hne
      · have hpos : 1 ≤ (rest.map f).count (f t₁) := by
          rw [heq]; exact List.count_pos_iff.mpr (List.mem_map_of_mem h2)
        simp only [beq_self_eq_true, ↓reduceIte]; omega
    · rcases h2 with rfl | h2
      · have hpos : 1 ≤ (rest.map f).count (f t₁) :=
          List.count_pos_iff.mpr (List.mem_map_of_mem h1)
        rw [heq] at hpos
        simp only [heq, beq_self_eq_true, ↓reduceIte]
        omega
      · have := ih h1 h2; omega

/-! ### 5-digit `O(q³)` packing for `3DM ≤_p N3DM` -/

/-- Mixed-radix 5-digit raw packing in base `(6, 3q+1, 2q+1, 2q+1)` used in the `3DM ≤_p N3DM`
reduction. -/
def pack5Raw (q d₄ d₃ d₂ d₁ d₀ : ℕ) : ℕ :=
  d₀ + 6 * (d₁ + (3 * q + 1) * (d₂ + (2 * q + 1) * (d₃ + (2 * q + 1) * d₄)))

/-- Strictly positive 5-digit packing `1 + pack5Raw q d₄ d₃ d₂ d₁ d₀`. -/
def pack5 (q d₄ d₃ d₂ d₁ d₀ : ℕ) : ℕ :=
  1 + pack5Raw q d₄ d₃ d₂ d₁ d₀

/-- Positivity of `pack5`. -/
theorem pack5_pos (q d₄ d₃ d₂ d₁ d₀ : ℕ) : 0 < pack5 q d₄ d₃ d₂ d₁ d₀ := by
  unfold pack5; omega

/-- Carry-free 3-way addition characterization of `pack5`. -/
theorem pack5_sum_eq_iff {q : ℕ}
    {a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ c₄ c₃ c₂ c₁ c₀ t₄ t₃ t₂ t₁ t₀ : ℕ}
    (h0 : a₀ + b₀ + c₀ < 6) (ht0 : t₀ < 6)
    (h1 : a₁ + b₁ + c₁ < 3 * q + 1) (ht1 : t₁ < 3 * q + 1)
    (h2 : a₂ + b₂ + c₂ < 2 * q + 1) (ht2 : t₂ < 2 * q + 1)
    (h3 : a₃ + b₃ + c₃ < 2 * q + 1) (ht3 : t₃ < 2 * q + 1) :
    pack5 q a₄ a₃ a₂ a₁ a₀ + pack5 q b₄ b₃ b₂ b₁ b₀ + pack5 q c₄ c₃ c₂ c₁ c₀ =
      3 + pack5Raw q t₄ t₃ t₂ t₁ t₀ ↔
      a₀ + b₀ + c₀ = t₀ ∧ a₁ + b₁ + c₁ = t₁ ∧ a₂ + b₂ + c₂ = t₂ ∧
      a₃ + b₃ + c₃ = t₃ ∧ a₄ + b₄ + c₄ = t₄ := by
  have hstep : ∀ (B x₁ y₁ x₂ y₂ : ℕ), 0 < B → x₁ < B → x₂ < B →
      (x₁ + B * y₁ = x₂ + B * y₂ ↔ x₁ = x₂ ∧ y₁ = y₂) := by
    intro B x₁ y₁ x₂ y₂ hB hx1 hx2
    constructor
    · intro heq
      have hmod := congrArg (· % B) heq
      have hdiv := congrArg (· / B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hmod
      rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hx2] at hdiv
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  have hlin :
      pack5 q a₄ a₃ a₂ a₁ a₀ + pack5 q b₄ b₃ b₂ b₁ b₀ + pack5 q c₄ c₃ c₂ c₁ c₀ =
        3 + ((a₀ + b₀ + c₀) + 6 * ((a₁ + b₁ + c₁) + (3 * q + 1) *
          ((a₂ + b₂ + c₂) + (2 * q + 1) *
            ((a₃ + b₃ + c₃) + (2 * q + 1) * (a₄ + b₄ + c₄))))) := by
    unfold pack5 pack5Raw; ring
  rw [hlin, pack5Raw]
  have hadd3 : ∀ u v : ℕ, (3 + u = 3 + v ↔ u = v) := fun _ _ => by omega
  rw [hadd3,
    hstep 6 _ _ _ _ (by omega) h0 ht0,
    hstep (3 * q + 1) _ _ _ _ (by omega) h1 ht1,
    hstep (2 * q + 1) _ _ _ _ (by omega) h2 ht2,
    hstep (2 * q + 1) _ _ _ _ (by omega) h3 ht3]

/-- Upper bound showing packed gadget values lie strictly below the target
`3 + pack5Raw q 2 q q q 2`. -/
theorem pack5_lt_target {q d₄ d₃ d₂ d₁ d₀ : ℕ}
    (hq : 1 ≤ q)
    (h_strict : d₄ < 2 ∨ (d₄ = 2 ∧ d₃ ≤ q ∧ d₂ < q))
    (h0 : d₀ ≤ 2) (h1 : d₁ ≤ q) (h2 : d₂ ≤ q) (h3 : d₃ ≤ q) :
    pack5 q d₄ d₃ d₂ d₁ d₀ < 3 + pack5Raw q 2 q q q 2 := by
  unfold pack5 pack5Raw
  rcases h_strict with h4 | ⟨rfl, hd3, hd2⟩
  · have h4le : d₄ + 1 ≤ 2 := by omega
    have hs1 : d₀ + 6 * d₁ < 6 * (3 * q + 1) := by nlinarith
    have hs2 : d₀ + 6 * (d₁ + (3 * q + 1) * d₂) < 6 * (3 * q + 1) * (2 * q + 1) := by
      have hm : (3 * q + 1) * (d₂ + 1) ≤ (3 * q + 1) * (2 * q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hs3 : d₀ + 6 * (d₁ + (3 * q + 1) * (d₂ + (2 * q + 1) * d₃)) <
        6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) := by
      have hm : 6 * (3 * q + 1) * (2 * q + 1) * (d₃ + 1) ≤
          6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hmul_le : 6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) * (d₄ + 1) ≤
        6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) * 2 :=
      Nat.mul_le_mul_left _ h4le
    have hlo : 1 + (d₀ + 6 * (d₁ + (3 * q + 1) * (d₂ + (2 * q + 1) *
        (d₃ + (2 * q + 1) * d₄)))) <
        1 + 6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) * (d₄ + 1) := by nlinarith
    have hhi : 6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) * 2 ≤
        2 + 6 * (q + (3 * q + 1) * (q + (2 * q + 1) * (q + (2 * q + 1) * 2))) := by
      have hlin : 2 + 6 * (q + (3 * q + 1) * (q + (2 * q + 1) * (q + (2 * q + 1) * 2))) =
          6 * (3 * q + 1) * (2 * q + 1) * (2 * q + 1) * 2 +
            (2 + 6 * q + 6 * (3 * q + 1) * q + 6 * (3 * q + 1) * (2 * q + 1) * q) := by ring
      omega
    omega
  · have hd2' : d₂ + 1 ≤ q := by omega
    have hs1 : d₀ + 6 * d₁ < 6 * (3 * q + 1) := by nlinarith
    have hs2 : d₀ + 6 * (d₁ + (3 * q + 1) * d₂) < 6 * (3 * q + 1) * q := by nlinarith
    have hq_step : (d₃ + (2 * q + 1) * 2) ≤ (q + (2 * q + 1) * 2) := by omega
    have hbig : 6 * (3 * q + 1) * (2 * q + 1) * (d₃ + (2 * q + 1) * 2) ≤
        6 * (3 * q + 1) * (2 * q + 1) * (q + (2 * q + 1) * 2) :=
      Nat.mul_le_mul_left _ hq_step
    nlinarith

/-- Injectivity of `pack5` on in-range digits. -/
theorem pack5_inj_aux {q a₄ a₃ a₂ a₁ a₀ b₄ b₃ b₂ b₁ b₀ : ℕ}
    (ha0 : a₀ < 6) (hb0 : b₀ < 6) (ha1 : a₁ < 3 * q + 1) (hb1 : b₁ < 3 * q + 1)
    (ha2 : a₂ < 2 * q + 1) (hb2 : b₂ < 2 * q + 1) (ha3 : a₃ < 2 * q + 1) (hb3 : b₃ < 2 * q + 1)
    (heq : pack5 q a₄ a₃ a₂ a₁ a₀ = pack5 q b₄ b₃ b₂ b₁ b₀) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have h := (pack5_sum_eq_iff (q := q)
    (a₄ := a₄) (a₃ := a₃) (a₂ := a₂) (a₁ := a₁) (a₀ := a₀)
    (b₄ := 0) (b₃ := 0) (b₂ := 0) (b₁ := 0) (b₀ := 0)
    (c₄ := 0) (c₃ := 0) (c₂ := 0) (c₁ := 0) (c₀ := 0)
    (t₄ := b₄) (t₃ := b₃) (t₂ := b₂) (t₁ := b₁) (t₀ := b₀)
    (by omega) hb0 (by omega) hb1 (by omega) hb2 (by omega) hb3).mp
  have h0 : pack5 q 0 0 0 0 0 = 1 := by simp [pack5, pack5Raw]
  have heq' : pack5 q a₄ a₃ a₂ a₁ a₀ + pack5 q 0 0 0 0 0 + pack5 q 0 0 0 0 0 =
      3 + pack5Raw q b₄ b₃ b₂ b₁ b₀ := by
    rw [heq, h0]; unfold pack5; omega
  simpa using h heq'

/-- Polynomial-time computability of `pack5Raw` in unary. -/
theorem computableInPolyTime_pack5Raw {α : Type} {enc : α ↪ List Bool}
    {q d₄ d₃ d₂ d₁ d₀ : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (h4 : ComputableInPolyTime d₄ enc encUnary)
    (h3 : ComputableInPolyTime d₃ enc encUnary)
    (h2 : ComputableInPolyTime d₂ enc encUnary)
    (h1 : ComputableInPolyTime d₁ enc encUnary)
    (h0 : ComputableInPolyTime d₀ enc encUnary) :
    ComputableInPolyTime (fun a => pack5Raw (q a) (d₄ a) (d₃ a) (d₂ a) (d₁ a) (d₀ a))
      enc encUnary := by
  unfold pack5Raw
  have h2q1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hq)
    (ComputableInPolyTime.const 1)
  have h3q1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hq)
    (ComputableInPolyTime.const 1)
  have s3 := ComputableInPolyTime.unary_add' h3 (ComputableInPolyTime.unary_mul' h2q1 h4)
  have s2 := ComputableInPolyTime.unary_add' h2 (ComputableInPolyTime.unary_mul' h2q1 s3)
  have s1 := ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.unary_mul' h3q1 s2)
  exact ComputableInPolyTime.unary_add' h0
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) s1)

/-- Polynomial-time computability of `pack5` in unary. -/
theorem computableInPolyTime_pack5 {α : Type} {enc : α ↪ List Bool}
    {q d₄ d₃ d₂ d₁ d₀ : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (h4 : ComputableInPolyTime d₄ enc encUnary)
    (h3 : ComputableInPolyTime d₃ enc encUnary)
    (h2 : ComputableInPolyTime d₂ enc encUnary)
    (h1 : ComputableInPolyTime d₁ enc encUnary)
    (h0 : ComputableInPolyTime d₀ enc encUnary) :
    ComputableInPolyTime (fun a => pack5 (q a) (d₄ a) (d₃ a) (d₂ a) (d₁ a) (d₀ a))
      enc encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
    (computableInPolyTime_pack5Raw hq h4 h3 h2 h1 h0)

end Papers.arxiv_2506_21175

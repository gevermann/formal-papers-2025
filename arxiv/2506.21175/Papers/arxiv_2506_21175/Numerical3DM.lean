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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2506_21175.Numerical3DMDefs
public import Papers.arxiv_2506_21175.ThreeDimMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong NP-Completeness of Numerical 3-Dimensional Matching

Self-contained proof that unary-encoded **Numerical 3-Dimensional Matching** (`Numerical3DM`,
Garey & Johnson 1979) is NP-complete, via a 5-digit `O(q³)` polynomial-time reduction from
`ThreeDimMatching` (`ThreeDimMatching.lean`). This provides the strongly NP-complete source
problem for Section 3.1 Theorem 3.7 (`main.tex:466-502`) of `arXiv:2506.21175`.

## Main definitions

* `Papers.arxiv_2506_21175.threeDMToN3DM`: polynomial-time reduction `3DM ≤_p N3DM` (unary).

## Main results

* `Papers.arxiv_2506_21175.polyTimeReducible_threeDimMatching_numerical3DM`:
  `PolyTimeReducible encThreeDimMatching encNumerical3DMUnary ThreeDimMatching Numerical3DM`.
* `Papers.arxiv_2506_21175.numerical3DM_strongly_npComplete`: unary-encoded `Numerical3DM` is
  NP-complete (strongly NP-complete).
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

private lemma ptPair' {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma ptAppend' {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l r : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hr : ComputableInPolyTime r encIn (encList encA)) :
    ComputableInPolyTime (fun x => l x ++ r x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (ptPair' hl hr)

private lemma ptAnd' {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (ptPair' hp hq)

private lemma ptNot' {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) :
    ComputableInPolyTime (fun x => !p x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool => !b)).comp hp

private lemma ptUnaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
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

/-! ### 5-digit `O(q³)` reduction from `ThreeDimMatching` to unary `Numerical3DM` -/

private def validTriples (q : ℕ) (W : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  W.filter fun t => decide (t.1 < q) && decide (t.2.1 < q) && decide (t.2.2 < q)

private def cleanTriples (q : ℕ) (W : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let valid := validTriples q W
  (valid.zipIdx.filter fun p => !((valid.take p.2).any fun s => s == p.1)).map Prod.fst

private lemma mem_cleanTriples_iff {q : ℕ} {W : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} :
    t ∈ cleanTriples q W ↔ t ∈ W ∧ t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
  have hmem_valid : ∀ s, s ∈ validTriples q W ↔ s ∈ W ∧ s.1 < q ∧ s.2.1 < q ∧ s.2.2 < q := by
    intro s; simp [validTriples, and_assoc]
  rw [← hmem_valid t]
  simp only [cleanTriples, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  constructor
  · rintro ⟨⟨s, i⟩, ⟨hs, -⟩, rfl⟩
    have hi : i < (validTriples q W).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs; simp at hs
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hs
    exact hs ▸ List.getElem_mem hi
  · intro ht
    have hex : ∃ i, ∃ hi : i < (validTriples q W).length, (validTriples q W)[i] = t :=
      List.getElem_of_mem ht
    classical
    let i := Nat.find hex
    obtain ⟨hi, hvi⟩ := Nat.find_spec hex
    refine ⟨(t, i), ⟨?_, ?_⟩, rfl⟩
    · change (validTriples q W)[i]? = some t
      rw [List.getElem?_eq_getElem hi, hvi]
    intro s hs heq
    subst heq
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hs
    have hj_lt : j < i := by simp only [List.length_take] at hj; omega
    have hj_val : (validTriples q W)[j]'(by omega) = s := by simpa [List.getElem_take] using hvj
    exact Nat.find_min hex hj_lt ⟨by omega, hj_val⟩

private lemma nodup_cleanTriples (q : ℕ) (W : List (ℕ × ℕ × ℕ)) : (cleanTriples q W).Nodup := by
  have hnd_zip : (validTriples q W).zipIdx.Nodup :=
    List.Nodup.of_map Prod.snd (by
      have h : (validTriples q W).zipIdx.map Prod.snd = List.range (validTriples q W).length := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      rw [h]; exact List.nodup_range)
  rw [cleanTriples, List.nodup_map_iff_inj_on (hnd_zip.filter _)]
  intro ⟨s₁, i₁⟩ h₁ ⟨s₂, i₂⟩ h₂ heq
  dsimp at heq
  subst heq
  simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq] at h₁ h₂
  obtain ⟨hs₁, hnot₁⟩ := h₁
  obtain ⟨hs₂, hnot₂⟩ := h₂
  have hi₁ : i₁ < (validTriples q W).length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs₁; simp at hs₁
  have hi₂ : i₂ < (validTriples q W).length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs₂; simp at hs₂
  rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hs₁
  rw [List.getElem?_eq_getElem hi₂, Option.some.injEq] at hs₂
  by_contra hne
  have hne_i : i₁ ≠ i₂ := fun h => hne (by rw [h])
  rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
  · exact hnot₂ s₁ (List.mem_iff_getElem.mpr
      ⟨i₁, by simp only [List.length_take]; omega, by simp only [List.getElem_take, hs₁]⟩) rfl
  · exact hnot₁ s₁ (List.mem_iff_getElem.mpr
      ⟨i₂, by simp only [List.length_take]; omega, by simp only [List.getElem_take, hs₂]⟩) rfl

private def degA (W : List (ℕ × ℕ × ℕ)) (a : ℕ) : ℕ := W.countP fun t => t.1 == a
private def degB (W : List (ℕ × ℕ × ℕ)) (b : ℕ) : ℕ := W.countP fun t => t.2.1 == b
private def degC (W : List (ℕ × ℕ × ℕ)) (c : ℕ) : ℕ := W.countP fun t => t.2.2 == c

private def valid3DMForN3DM (x : ThreeDimMatchingInstance) : Bool :=
  let W := cleanTriples x.size x.triples
  decide (1 ≤ x.size) &&
    (List.range x.size).all fun v =>
      (degA W v != 0) && (degB W v != 0) && (degC W v != 0)

private def n3dmXs (x : ThreeDimMatchingInstance) : List ℕ :=
  let q := x.size
  let W := cleanTriples q x.triples
  (List.range q).map (fun a => pack5 q 1 q a 0 1) ++
  ((List.range q).flatMap fun a => List.replicate (degA W a - 1) (pack5 q 1 q a 0 0)) ++
  W.map (fun t => pack5 q 2 (q - t.2.2) t.1 t.2.1 0)

private def n3dmYs (x : ThreeDimMatchingInstance) : List ℕ :=
  let q := x.size
  let W := cleanTriples q x.triples
  (List.range q).map (fun b => pack5 q 1 0 0 b 1) ++
  ((List.range q).flatMap fun b => List.replicate (degB W b - 1) (pack5 q 1 0 0 b 0)) ++
  (List.range q).map (fun c => pack5 q 0 c 0 0 0) ++
  ((List.range q).flatMap fun c => List.replicate (degC W c - 1) (pack5 q 0 c 0 0 2))

private def n3dmZs (x : ThreeDimMatchingInstance) : List ℕ :=
  let q := x.size
  let W := cleanTriples q x.triples
  W.map (fun t => pack5 q 0 0 (q - t.1) (q - t.2.1) 0) ++
  W.map (fun t => pack5 q 0 0 (q - t.1) (q - t.2.1) 2)

/-- Polynomial-time reduction from unary `ThreeDimMatching` to unary `Numerical3DM`. -/
def threeDMToN3DM (x : ThreeDimMatchingInstance) : Numerical3DMInstance :=
  if x.size == 0 then ⟨[], [], [], 0⟩
  else if valid3DMForN3DM x then
    ⟨n3dmXs x, n3dmYs x, n3dmZs x, 3 + pack5Raw x.size 2 x.size x.size x.size 2⟩
  else ⟨[1], [1], [1], 4⟩

private lemma computableInPolyTime_3dm_size :
    ComputableInPolyTime (fun x : ThreeDimMatchingInstance => x.size)
      encThreeDimMatching encUnary :=
  (ComputableInPolyTime.fst encUnary
    (encList (encPair encUnary (encPair encUnary encUnary)))).comp
    (ComputableInPolyTime.of_eq (encIn := encThreeDimMatching)
      (encOut := encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))))
      (f := fun x : ThreeDimMatchingInstance => (x.size, x.triples))
      (fun x => (encThreeDimMatching_apply x).symm))

private lemma computableInPolyTime_3dm_triples :
    ComputableInPolyTime (fun x : ThreeDimMatchingInstance => x.triples)
      encThreeDimMatching (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (ComputableInPolyTime.snd encUnary
    (encList (encPair encUnary (encPair encUnary encUnary)))).comp
    (ComputableInPolyTime.of_eq (encIn := encThreeDimMatching)
      (encOut := encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))))
      (f := fun x : ThreeDimMatchingInstance => (x.size, x.triples))
      (fun x => (encThreeDimMatching_apply x).symm))

private lemma computableInPolyTime_tdm_t1 :
    ComputableInPolyTime (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encUnary :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)

private lemma computableInPolyTime_tdm_t2 :
    ComputableInPolyTime (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encUnary :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

private lemma computableInPolyTime_tdm_t3 :
    ComputableInPolyTime (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair encThreeDimMatching (encPair encUnary (encPair encUnary encUnary))) encUnary :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

private lemma computableInPolyTime_cleanTriples :
    ComputableInPolyTime (fun x : ThreeDimMatchingInstance => cleanTriples x.size x.triples)
      encThreeDimMatching (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encT := encPair encUnary (encPair encUnary encUnary)
  have hq := computableInPolyTime_3dm_size
  have hW := computableInPolyTime_3dm_triples
  have hvalid : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        x.triples.filter fun t =>
          decide (t.1 < x.size) && decide (t.2.1 < x.size) && decide (t.2.2 < x.size))
      encThreeDimMatching (encList encT) := by
    refine ComputableInPolyTime.filterWithInput hW ?_
    have hq' := hq.comp (ComputableInPolyTime.fst encThreeDimMatching encT)
    exact ptAnd' (ptAnd' (ptUnaryLt computableInPolyTime_tdm_t1 hq')
      (ptUnaryLt computableInPolyTime_tdm_t2 hq'))
      (ptUnaryLt computableInPolyTime_tdm_t3 hq')
  have hzip := (ComputableInPolyTime.zipIdx encT).comp hvalid
  have hfilt : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        let valid := x.triples.filter fun t =>
          decide (t.1 < x.size) && decide (t.2.1 < x.size) && decide (t.2.2 < x.size)
        valid.zipIdx.filter fun p => !((valid.take p.2).any fun s => s == p.1))
      encThreeDimMatching (encList (encPair encT encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    let encQ := encPair encThreeDimMatching (encPair encT encUnary)
    have htake : ComputableInPolyTime
        (fun q : ThreeDimMatchingInstance × ((ℕ × ℕ × ℕ) × ℕ) =>
          (q.1.triples.filter fun t =>
            decide (t.1 < q.1.size) && decide (t.2.1 < q.1.size) &&
              decide (t.2.2 < q.1.size)).take q.2.2)
        encQ (encList encT) :=
      ComputableInPolyTime.listTakeWithInput
        (hvalid.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have helem : ComputableInPolyTime
        (fun q : ThreeDimMatchingInstance × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1)
        encQ encT :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    refine ptNot' (ComputableInPolyTime.anyWithInput htake ?_)
    exact ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
      (helem.comp (ComputableInPolyTime.fst _ _))
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encT encUnary)).comp hfilt

private lemma computableInPolyTime_degA :
    ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => degA (cleanTriples p.1.size p.1.triples) p.2)
      (encPair encThreeDimMatching encUnary) encUnary := by
  unfold degA
  refine ComputableInPolyTime.countPWithInput
    (computableInPolyTime_cleanTriples.comp (ComputableInPolyTime.fst _ _)) ?_
  exact ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_degB :
    ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => degB (cleanTriples p.1.size p.1.triples) p.2)
      (encPair encThreeDimMatching encUnary) encUnary := by
  unfold degB
  refine ComputableInPolyTime.countPWithInput
    (computableInPolyTime_cleanTriples.comp (ComputableInPolyTime.fst _ _)) ?_
  exact ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_degC :
    ComputableInPolyTime
      (fun p : ThreeDimMatchingInstance × ℕ => degC (cleanTriples p.1.size p.1.triples) p.2)
      (encPair encThreeDimMatching encUnary) encUnary := by
  unfold degC
  refine ComputableInPolyTime.countPWithInput
    (computableInPolyTime_cleanTriples.comp (ComputableInPolyTime.fst _ _)) ?_
  exact ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

private lemma computableInPolyTime_valid3DMForN3DM :
    ComputableInPolyTime valid3DMForN3DM encThreeDimMatching encBool := by
  unfold valid3DMForN3DM
  have hq := computableInPolyTime_3dm_size
  have hrng := ComputableInPolyTime.range.comp hq
  have hge1 : ComputableInPolyTime (fun x : ThreeDimMatchingInstance => decide (1 ≤ x.size))
      encThreeDimMatching encBool := by
    have hne := ComputableInPolyTime.bne hq (ComputableInPolyTime.const 0)
    have hfun : (fun x : ThreeDimMatchingInstance => decide (1 ≤ x.size)) =
        (fun x => x.size != 0) := by funext x; cases x.size <;> simp
    rwa [hfun]
  have hall : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).all fun v =>
          (degA (cleanTriples x.size x.triples) v != 0) &&
          (degB (cleanTriples x.size x.triples) v != 0) &&
          (degC (cleanTriples x.size x.triples) v != 0))
      encThreeDimMatching encBool :=
    ComputableInPolyTime.allWithInput hrng
      (ptAnd'
        (ptAnd'
          (ComputableInPolyTime.bne computableInPolyTime_degA (ComputableInPolyTime.const 0))
          (ComputableInPolyTime.bne computableInPolyTime_degB (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.bne computableInPolyTime_degC (ComputableInPolyTime.const 0)))
  exact ptAnd' hge1 hall

private lemma computableInPolyTime_n3dmXs :
    ComputableInPolyTime n3dmXs encThreeDimMatching (encList encUnary) := by
  unfold n3dmXs
  let encT := encPair encUnary (encPair encUnary encUnary)
  have hq := computableInPolyTime_3dm_size
  have hW := computableInPolyTime_cleanTriples
  have hrng := ComputableInPolyTime.range.comp hq
  have hqN : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × ℕ => p.1.size)
      (encPair encThreeDimMatching encUnary) encUnary :=
    hq.comp (ComputableInPolyTime.fst encThreeDimMatching encUnary)
  have hp1 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).map fun a => pack5 x.size 1 x.size a 0 1)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hrng
      (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 1) hqN
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 1))
  have hp2 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).flatMap fun a =>
          List.replicate (degA (cleanTriples x.size x.triples) a - 1)
            (pack5 x.size 1 x.size a 0 0))
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hrng
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_sub' computableInPolyTime_degA (ComputableInPolyTime.const 1))
        (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 1) hqN
          (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 0)))
  have hqT : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.1.size)
      (encPair encThreeDimMatching encT) encUnary :=
    hq.comp (ComputableInPolyTime.fst encThreeDimMatching encT)
  have hp3 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (cleanTriples x.size x.triples).map fun t => pack5 x.size 2 (x.size - t.2.2) t.1 t.2.1 0)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hW
      (computableInPolyTime_pack5 hqT (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_sub' hqT computableInPolyTime_tdm_t3)
        computableInPolyTime_tdm_t1 computableInPolyTime_tdm_t2 (ComputableInPolyTime.const 0))
  exact ptAppend' (ptAppend' hp1 hp2) hp3

private lemma computableInPolyTime_n3dmYs :
    ComputableInPolyTime n3dmYs encThreeDimMatching (encList encUnary) := by
  unfold n3dmYs
  have hq := computableInPolyTime_3dm_size
  have hrng := ComputableInPolyTime.range.comp hq
  have hqN : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × ℕ => p.1.size)
      (encPair encThreeDimMatching encUnary) encUnary :=
    hq.comp (ComputableInPolyTime.fst encThreeDimMatching encUnary)
  have hp1 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance => (List.range x.size).map fun b => pack5 x.size 1 0 0 b 1)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hrng
      (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 1))
  have hp2 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).flatMap fun b =>
          List.replicate (degB (cleanTriples x.size x.triples) b - 1) (pack5 x.size 1 0 0 b 0))
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hrng
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_sub' computableInPolyTime_degB (ComputableInPolyTime.const 1))
        (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 1)
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)))
  have hp3 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance => (List.range x.size).map fun c => pack5 x.size 0 c 0 0 0)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hrng
      (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0))
  have hp4 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (List.range x.size).flatMap fun c =>
          List.replicate (degC (cleanTriples x.size x.triples) c - 1) (pack5 x.size 0 c 0 0 2))
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hrng
      (ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_sub' computableInPolyTime_degC (ComputableInPolyTime.const 1))
        (computableInPolyTime_pack5 hqN (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)
          (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 2)))
  exact ptAppend' (ptAppend' (ptAppend' hp1 hp2) hp3) hp4

private lemma computableInPolyTime_n3dmZs :
    ComputableInPolyTime n3dmZs encThreeDimMatching (encList encUnary) := by
  unfold n3dmZs
  let encT := encPair encUnary (encPair encUnary encUnary)
  have hq := computableInPolyTime_3dm_size
  have hW := computableInPolyTime_cleanTriples
  have hq' : ComputableInPolyTime (fun p : ThreeDimMatchingInstance × (ℕ × ℕ × ℕ) => p.1.size)
      (encPair encThreeDimMatching encT) encUnary :=
    hq.comp (ComputableInPolyTime.fst encThreeDimMatching encT)
  have ht1 := computableInPolyTime_tdm_t1
  have ht2 := computableInPolyTime_tdm_t2
  have hp1 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (cleanTriples x.size x.triples).map fun t => pack5 x.size 0 0 (x.size - t.1) (x.size -
          t.2.1) 0)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hW
      (computableInPolyTime_pack5 hq' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0) (ComputableInPolyTime.unary_sub' hq' ht1)
        (ComputableInPolyTime.unary_sub' hq' ht2) (ComputableInPolyTime.const 0))
  have hp2 : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance =>
        (cleanTriples x.size x.triples).map fun t => pack5 x.size 0 0 (x.size - t.1) (x.size -
          t.2.1) 2)
      encThreeDimMatching (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hW
      (computableInPolyTime_pack5 hq' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.const 0) (ComputableInPolyTime.unary_sub' hq' ht1)
        (ComputableInPolyTime.unary_sub' hq' ht2) (ComputableInPolyTime.const 2))
  exact ptAppend' hp1 hp2

private lemma computableInPolyTime_threeDMToN3DM :
    ComputableInPolyTime threeDMToN3DM encThreeDimMatching encNumerical3DMUnary := by
  have hq := computableInPolyTime_3dm_size
  have hbd : ComputableInPolyTime
      (fun x : ThreeDimMatchingInstance => 3 + pack5Raw x.size 2 x.size x.size x.size 2)
      encThreeDimMatching encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (computableInPolyTime_pack5Raw hq (ComputableInPolyTime.const 2) hq hq hq
        (ComputableInPolyTime.const 2))
  have hmk : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × (List ℕ × ℕ) =>
        (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Numerical3DMInstance))
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) encUnary)) encNumerical3DMUnary :=
    ComputableInPolyTime.of_eq fun p => encNumerical3DMUnary_apply ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  have hbody := hmk.comp (ptPair' (ptPair' computableInPolyTime_n3dmXs computableInPolyTime_n3dmYs)
    (ptPair' computableInPolyTime_n3dmZs hbd))
  have hq0 := ComputableInPolyTime.unary_beq hq (ComputableInPolyTime.const 0)
  unfold threeDMToN3DM
  exact ComputableInPolyTime.ite' hq0
    (ComputableInPolyTime.const (⟨[], [], [], 0⟩ : Numerical3DMInstance))
    (ComputableInPolyTime.ite' computableInPolyTime_valid3DMForN3DM hbody
      (ComputableInPolyTime.const (⟨[1], [1], [1], 4⟩ : Numerical3DMInstance)))

private lemma threeDMToN3DM_mem_iff (x : ThreeDimMatchingInstance) :
    threeDMToN3DM x ∈ Numerical3DM ↔ x ∈ ThreeDimMatching := by
  by_cases hq0 : x.size = 0
  · simp only [threeDMToN3DM, hq0, beq_self_eq_true, ↓reduceIte,
      mem_numerical3DM_iff, mem_threeDimMatching_iff]
    constructor
    · intro _; refine ⟨Equiv.refl _, Equiv.refl _, fun a => by have := a.isLt; omega⟩
    · intro _
      exact ⟨trivial, trivial, by simp, by simp, by simp, Equiv.refl _, Equiv.refl _,
        fun i => Fin.elim0 i⟩
  · have hq0_b : (x.size == 0) = false := beq_eq_false_iff_ne.mpr hq0
    simp only [threeDMToN3DM, hq0_b, Bool.false_eq_true, ↓reduceIte]
    set q := x.size
    set W := cleanTriples q x.triples
    have hW_valid : ∀ t ∈ W, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q :=
      fun t ht => (mem_cleanTriples_iff.mp ht).2
    have hW_nd : W.Nodup := nodup_cleanTriples q x.triples
    by_cases hval : valid3DMForN3DM x = true
    · simp only [hval, ↓reduceIte, mem_numerical3DM_iff, mem_threeDimMatching_iff]
      have hval' := hval
      simp only [valid3DMForN3DM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, bne_iff_ne] at hval'
      obtain ⟨hq1, hdegs⟩ := hval'
      set xs := n3dmXs x
      set ys := n3dmYs x
      set zs := n3dmZs x
      set target := 3 + pack5Raw q 2 q q q 2
      have hsum_sub : ∀ (d : ℕ → ℕ), (∀ v < q, d v ≠ 0) →
          ((List.range q).map d).sum = W.length →
          ((List.range q).map fun v => d v - 1).sum + q = W.length := by
        intro d hnz hsum
        have hstep : ∀ l : List ℕ, (∀ v ∈ l, d v ≠ 0) →
            (l.map fun v => d v - 1).sum + l.length = (l.map d).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t iht =>
            have ha := hl a (List.mem_cons_self ..)
            have ht := iht fun v hv => hl v (List.mem_cons_of_mem _ hv)
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
        have := hstep (List.range q) (fun v hv => hnz v (List.mem_range.mp hv))
        simpa [List.length_range, hsum] using this
      have hlen_xs : xs.length = 2 * W.length := by
        have hA := hsum_sub (degA W) (fun v hv => (hdegs v hv).1.1)
          (sum_countP_eq_length W Prod.fst q (fun t ht => (hW_valid t ht).1))
        simp only [xs, n3dmXs, List.length_append, List.length_map, List.length_range,
          List.length_flatMap, List.length_replicate]
        change q + ((List.range q).map fun v => degA W v - 1).sum + W.length = 2 * W.length
        omega
      have hlen_ys : ys.length = 2 * W.length := by
        have hB := hsum_sub (degB W) (fun v hv => (hdegs v hv).1.2)
          (sum_countP_eq_length W (fun t => t.2.1) q (fun t ht => (hW_valid t ht).2.1))
        have hC := hsum_sub (degC W) (fun v hv => (hdegs v hv).2)
          (sum_countP_eq_length W (fun t => t.2.2) q (fun t ht => (hW_valid t ht).2.2))
        simp only [ys, n3dmYs, List.length_append, List.length_map, List.length_range,
          List.length_flatMap, List.length_replicate]
        change q + ((List.range q).map fun v => degB W v - 1).sum + q +
          ((List.range q).map fun v => degC W v - 1).sum = 2 * W.length
        omega
      have hlen_zs : zs.length = 2 * W.length := by
        simp only [zs, n3dmZs, List.length_append, List.length_map]
        change W.length + W.length = 2 * W.length
        omega
      have hxy : xs.length = ys.length := by omega
      have hxz : xs.length = zs.length := by omega
      have hxs_bd : ∀ v ∈ xs, 0 < v ∧ v < target := by
        intro v hv
        simp only [xs, n3dmXs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_replicate] at hv
        rcases hv with (⟨a, ha, rfl⟩ | ⟨a, ha, -, rfl⟩) | ⟨t, ht, rfl⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) le_rfl⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) le_rfl⟩
        · have hv' := hW_valid t ht
          exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inr ⟨rfl, by omega, hv'.1⟩) (by omega)
            (by omega) (by omega) (by omega)⟩
      have hys_bd : ∀ v ∈ ys, 0 < v ∧ v < target := by
        intro v hv
        simp only [ys, n3dmYs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_replicate] at hv
        rcases hv with ((⟨b, hb, rfl⟩ | ⟨b, hb, -, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, -, rfl⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
        · exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
      have hzs_bd : ∀ v ∈ zs, 0 < v ∧ v < target := by
        intro v hv
        simp only [zs, n3dmZs, List.mem_append, List.mem_map] at hv
        rcases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · have hv' := hW_valid t ht
          exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
        · have hv' := hW_valid t ht
          exact ⟨pack5_pos .., pack5_lt_target hq1 (Or.inl (by omega)) (by omega) (by omega)
            (by omega) (by omega)⟩
      constructor
      · intro hmem
        obtain ⟨-, -, -, -, -, hsol⟩ := hmem
        obtain ⟨T, hpx, hpy, hpz, hsumT⟩ := (exists_perm_triples_iff hxy hxz).mp hsol
        have hclass : ∀ t ∈ T,
            (∃ a < q, ∃ b < q,
              t = (pack5 q 1 q a 0 1, pack5 q 1 0 0 b 1, pack5 q 0 0 (q - a) (q - b) 0)) ∨
            (∃ a < q, ∃ b < q,
              t = (pack5 q 1 q a 0 0, pack5 q 1 0 0 b 0, pack5 q 0 0 (q - a) (q - b) 2)) ∨
            (∃ w ∈ W,
              t = (pack5 q 2 (q - w.2.2) w.1 w.2.1 0, pack5 q 0 w.2.2 0 0 0,
                pack5 q 0 0 (q - w.1) (q - w.2.1) 2)) ∨
            (∃ w ∈ W,
              t = (pack5 q 2 (q - w.2.2) w.1 w.2.1 0, pack5 q 0 w.2.2 0 0 2,
                pack5 q 0 0 (q - w.1) (q - w.2.1) 0)) := by
          intro ⟨vx, vy, vz⟩ ht
          have hsum := hsumT (vx, vy, vz) ht
          have hvx : vx ∈ xs := hpx.subset (List.mem_map_of_mem ht)
          have hvy : vy ∈ ys := hpy.subset (List.mem_map_of_mem ht)
          have hvz : vz ∈ zs := hpz.subset (List.mem_map_of_mem ht)
          simp only [xs, n3dmXs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
            List.mem_replicate] at hvx
          simp only [ys, n3dmYs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
            List.mem_replicate] at hvy
          simp only [zs, n3dmZs, List.mem_append, List.mem_map] at hvz
          rcases hvx with (⟨a, ha, rfl⟩ | ⟨a, ha, -, rfl⟩) | ⟨w, hw, rfl⟩ <;>
          rcases hvy with ((⟨b, hb, rfl⟩ | ⟨b, hb, -, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, -, rfl⟩ <;>
          rcases hvz with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
          all_goals
            have hw'_v := hW_valid w' hw'
            try (have hw_v := hW_valid w hw)
            rw [pack5_sum_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)] at hsum
            obtain ⟨h0, h1, h2, h3, h4⟩ := hsum
          all_goals try omega
          · have hwa : w'.1 = a := by omega
            have hwb : w'.2.1 = b := by omega
            exact Or.inl ⟨a, ha, b, hb, by rw [hwa, hwb]⟩
          · have hwa : w'.1 = a := by omega
            have hwb : w'.2.1 = b := by omega
            exact Or.inr (Or.inl ⟨a, ha, b, hb, by rw [hwa, hwb]⟩)
          · have hwa : w'.1 = w.1 := by omega
            have hwb : w'.2.1 = w.2.1 := by omega
            have hwc : c = w.2.2 := by omega
            exact Or.inr (Or.inr (Or.inl ⟨w, hw, by rw [hwa, hwb, hwc]⟩))
          · have hwa : w'.1 = w.1 := by omega
            have hwb : w'.2.1 = w.2.1 := by omega
            have hwc : c = w.2.2 := by omega
            exact Or.inr (Or.inr (Or.inr ⟨w, hw, by rw [hwa, hwb, hwc]⟩))
        let isS1 (a b : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
          (t.1 == pack5 q 1 q a 0 1) && (t.2.1 == pack5 q 1 0 0 b 1) &&
            (t.2.2 == pack5 q 0 0 (q - a) (q - b) 0)
        let isD2 (a b : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
          !(t.1 == pack5 q 1 q a 0 1) && (t.2.2 == pack5 q 0 0 (q - a) (q - b) 0)
        let isS2 (a b : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
          (W.any fun w => (w.1 == a) && (w.2.1 == b) &&
            (t.1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) &&
          (t.2.2 == pack5 q 0 0 (q - a) (q - b) 2)
        have hcount_Z0 : ∀ a < q, ∀ b < q,
            T.countP (fun t => t.2.2 == pack5 q 0 0 (q - a) (q - b) 0) =
              W.countP (fun w => (w.1 == a) && (w.2.1 == b)) := by
          intro a ha b hb
          have h1 : T.countP (fun t => t.2.2 == pack5 q 0 0 (q - a) (q - b) 0) =
              (T.map fun t => t.2.2).count (pack5 q 0 0 (q - a) (q - b) 0) := by
            rw [List.count_eq_countP, List.countP_map]; rfl
          rw [h1, hpz.count_eq]
          simp only [zs, n3dmZs, List.count_eq_countP, List.countP_append, List.countP_map]
          have hzero : W.countP (fun w =>
              (pack5 q 0 0 (q - w.1) (q - w.2.1) 2 == pack5 q 0 0 (q - a) (q - b) 0)) = 0 := by
            rw [List.countP_eq_zero]
            intro w hw
            have hv := hW_valid w hw
            simp only [beq_iff_eq]
            intro heq
            obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) heq
            omega
          have heq1 : W.countP (fun w =>
              (pack5 q 0 0 (q - w.1) (q - w.2.1) 0 == pack5 q 0 0 (q - a) (q - b) 0)) =
              W.countP (fun w => (w.1 == a) && (w.2.1 == b)) := by
            refine List.countP_congr fun w hw => ?_
            have hv := hW_valid w hw
            simp only [beq_iff_eq, Bool.and_eq_true]
            constructor
            · intro heq
              obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq
              omega
            · rintro ⟨rfl, rfl⟩; rfl
          change W.countP (fun w =>
              pack5 q 0 0 (q - w.1) (q - w.2.1) 0 == pack5 q 0 0 (q - a) (q - b) 0) +
            W.countP (fun w =>
              pack5 q 0 0 (q - w.1) (q - w.2.1) 2 == pack5 q 0 0 (q - a) (q - b) 0) = _
          rw [heq1, hzero, add_zero]
        have hcount_U : ∀ a < q, ∀ b < q,
            T.countP (fun t => W.any fun w => (w.1 == a) && (w.2.1 == b) &&
              (t.1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) =
              W.countP (fun w => (w.1 == a) && (w.2.1 == b)) := by
          intro a ha b hb
          let pred (v : ℕ) : Bool :=
            W.any fun w => (w.1 == a) && (w.2.1 == b) && (v == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)
          have h1 : T.countP (fun t => pred t.1) = (T.map Prod.fst).countP pred := by
            rw [List.countP_map]; rfl
          rw [h1, hpx.countP_eq]
          simp only [xs, n3dmXs, List.countP_append]
          have hz1 : ((List.range q).map fun a' => pack5 q 1 q a' 0 1).countP pred = 0 := by
            rw [List.countP_eq_zero]
            intro v hv
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hv
            have ha'q : a' < q := List.mem_range.mp ha'
            simp only [pred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
            rintro w hw ⟨-, -⟩ heq
            have hv' := hW_valid w hw
            obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) heq
            omega
          have hz2 : ((List.range q).flatMap fun a' =>
              List.replicate (degA W a' - 1) (pack5 q 1 q a' 0 0)).countP pred = 0 := by
            rw [List.countP_eq_zero]
            intro v hv
            obtain ⟨a', ha', hv'⟩ := List.mem_flatMap.mp hv
            have ha'q : a' < q := List.mem_range.mp ha'
            obtain ⟨-, rfl⟩ := List.mem_replicate.mp hv'
            simp only [pred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
            rintro w hw ⟨-, -⟩ heq
            have hvw := hW_valid w hw
            obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) heq
            omega
          have h3 : (W.map fun w => pack5 q 2 (q - w.2.2) w.1 w.2.1 0).countP pred =
              W.countP (fun w => (w.1 == a) && (w.2.1 == b)) := by
            rw [List.countP_map]
            refine List.countP_congr fun w hw => ?_
            have hvw := hW_valid w hw
            simp only [Function.comp_def, pred, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨w', hw', ⟨rfl, rfl⟩, heq⟩
              have hvw' := hW_valid w' hw'
              obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq
              exact ⟨h2, h1⟩
            · rintro ⟨h1, h2⟩
              exact ⟨w, hw, ⟨h1, h2⟩, rfl⟩
          rw [hz1, hz2, h3]; omega
        have hmarg : ∀ a < q, ∀ b < q, T.countP (isS2 a b) = T.countP (isS1 a b) := by
          intro a ha b hb
          have hZ_split : T.countP (fun t => t.2.2 == pack5 q 0 0 (q - a) (q - b) 0) =
              T.countP (isS1 a b) + T.countP (isD2 a b) := by
            have hpart : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, t ∈ T) →
                l.countP (fun t => t.2.2 == pack5 q 0 0 (q - a) (q - b) 0) =
                l.countP (isS1 a b) + l.countP (isD2 a b) := by
              intro l hl
              induction l with
              | nil => simp
              | cons t rest ih =>
                have ht := hclass t (hl t (List.mem_cons_self ..))
                have hrest := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
                simp only [List.countP_cons]
                suffices h1 :
                    (if (t.2.2 == pack5 q 0 0 (q - a) (q - b) 0) = true then 1 else 0) =
                    (if isS1 a b t = true then 1 else 0) + (if isD2 a b t = true then 1 else 0) by
                  omega
                rcases ht with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩ |
                  ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
                · by_cases hab : a' = a ∧ b' = b
                  · obtain ⟨rfl, rfl⟩ := hab
                    simp [isS1, isD2]
                  · have hne : pack5 q 0 0 (q - a') (q - b') 0 ≠ pack5 q 0 0 (q - a) (q - b) 0 := by
                      intro heq
                      obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) heq
                      exact hab ⟨by omega, by omega⟩
                    simp [isS1, isD2, hne]
                · have hne : pack5 q 0 0 (q - a') (q - b') 2 ≠ pack5 q 0 0 (q - a) (q - b) 0 := by
                    intro heq
                    obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  simp [isS1, isD2, hne]
                · have hvw := hW_valid w hw
                  have hne : pack5 q 0 0 (q - w.1) (q - w.2.1) 2 ≠
                    pack5 q 0 0 (q - a) (q - b) 0 := by
                    intro heq
                    obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  simp [isS1, isD2, hne]
                · have hvw := hW_valid w hw
                  have hne1 : pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ≠ pack5 q 1 q a 0 1 := by
                    intro heq
                    obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  by_cases hzeq : pack5 q 0 0 (q - w.1) (q - w.2.1) 0 =
                    pack5 q 0 0 (q - a) (q - b) 0
                  · simp [isS1, isD2, hne1, hzeq]
                  · simp [isS1, isD2, hne1, hzeq]
            exact hpart T fun _ h => h
          have hU_split : T.countP (fun t => W.any fun w => (w.1 == a) && (w.2.1 == b) &&
                (t.1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) =
              T.countP (isS2 a b) + T.countP (isD2 a b) := by
            have hpart : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, t ∈ T) →
                l.countP (fun t => W.any fun w => (w.1 == a) && (w.2.1 == b) &&
                  (t.1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) =
                l.countP (isS2 a b) + l.countP (isD2 a b) := by
              intro l hl
              induction l with
              | nil => simp
              | cons t rest ih =>
                have ht := hclass t (hl t (List.mem_cons_self ..))
                have hrest := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
                simp only [List.countP_cons]
                suffices h1 :
                    (if (W.any fun w => (w.1 == a) && (w.2.1 == b) &&
                      (t.1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) = true then 1 else 0) =
                    (if isS2 a b t = true then 1 else 0) + (if isD2 a b t = true then 1 else 0) by
                  omega
                rcases ht with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩ |
                  ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
                · have hany : (W.any fun w => (w.1 == a) && (w.2.1 == b) &&
                      (pack5 q 1 q a' 0 1 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) = false := by
                    rw [Bool.eq_false_iff]; intro h
                    obtain ⟨w, hw, h'⟩ := List.any_eq_true.mp h
                    simp only [Bool.and_eq_true, beq_iff_eq] at h'
                    have hvw := hW_valid w hw
                    obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) (by omega) h'.2
                    omega
                  have hnotD2 : isD2 a b (pack5 q 1 q a' 0 1, pack5 q 1 0 0 b' 1,
                      pack5 q 0 0 (q - a') (q - b') 0) = false := by
                    simp only [isD2, Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
                    by_cases ha_eq : a' = a
                    · left; rw [ha_eq]
                    · right; rw [beq_eq_false_iff_ne]; intro heq
                      obtain ⟨-, -, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) heq
                      omega
                  simp [isS2, hany, hnotD2]
                · have hany : (W.any fun w => (w.1 == a) && (w.2.1 == b) &&
                      (pack5 q 1 q a' 0 0 == pack5 q 2 (q - w.2.2) w.1 w.2.1 0)) = false := by
                    rw [Bool.eq_false_iff]; intro h
                    obtain ⟨w, hw, h'⟩ := List.any_eq_true.mp h
                    simp only [Bool.and_eq_true, beq_iff_eq] at h'
                    have hvw := hW_valid w hw
                    obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) (by omega) h'.2
                    omega
                  have hneZ : pack5 q 0 0 (q - a') (q - b') 2 ≠ pack5 q 0 0 (q - a) (q - b) 0 := by
                    intro heq
                    obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  simp [isS2, isD2, hany, hneZ]
                · have hvw := hW_valid w hw
                  have hneZ0 : pack5 q 0 0 (q - w.1) (q - w.2.1) 2 ≠
                      pack5 q 0 0 (q - a) (q - b) 0 := by
                    intro heq
                    obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  by_cases hab : w.1 = a ∧ w.2.1 = b
                  · obtain ⟨h1, h2⟩ := hab
                    have hany : (W.any fun w' => (w'.1 == a) && (w'.2.1 == b) &&
                        (pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ==
                          pack5 q 2 (q - w'.2.2) w'.1 w'.2.1 0)) = true :=
                      List.any_eq_true.mpr ⟨w, hw, by simp [h1, h2]⟩
                    rw [h1, h2] at hany hneZ0
                    simp [isS2, isD2, h1, h2, hany, hneZ0]
                  · have hany : (W.any fun w' => (w'.1 == a) && (w'.2.1 == b) &&
                        (pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ==
                          pack5 q 2 (q - w'.2.2) w'.1 w'.2.1 0)) = false := by
                      rw [Bool.eq_false_iff]; intro h
                      obtain ⟨w', hw', h'⟩ := List.any_eq_true.mp h
                      simp only [Bool.and_eq_true, beq_iff_eq] at h'
                      have hvw' := hW_valid w' hw'
                      obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) h'.2
                      exact hab ⟨by omega, by omega⟩
                    simp [isS2, isD2, hneZ0, hany]
                · have hvw := hW_valid w hw
                  have hneA : pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ≠ pack5 q 1 q a 0 1 := by
                    intro heq
                    obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) (by omega) heq
                    omega
                  by_cases hab : w.1 = a ∧ w.2.1 = b
                  · obtain ⟨h1, h2⟩ := hab
                    have hany : (W.any fun w' => (w'.1 == a) && (w'.2.1 == b) &&
                        (pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ==
                          pack5 q 2 (q - w'.2.2) w'.1 w'.2.1 0)) = true :=
                      List.any_eq_true.mpr ⟨w, hw, by simp [h1, h2]⟩
                    have hneZ2' : pack5 q 0 0 (q - a) (q - b) 0 ≠
                        pack5 q 0 0 (q - a) (q - b) 2 := by
                      intro heq
                      obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) heq
                      omega
                    rw [h1, h2] at hany hneA
                    simp [isS2, isD2, h1, h2, hany, hneA, hneZ2']
                  · have hany : (W.any fun w' => (w'.1 == a) && (w'.2.1 == b) &&
                        (pack5 q 2 (q - w.2.2) w.1 w.2.1 0 ==
                          pack5 q 2 (q - w'.2.2) w'.1 w'.2.1 0)) = false := by
                      rw [Bool.eq_false_iff]; intro h
                      obtain ⟨w', hw', h'⟩ := List.any_eq_true.mp h
                      simp only [Bool.and_eq_true, beq_iff_eq] at h'
                      have hvw' := hW_valid w' hw'
                      obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) h'.2
                      exact hab ⟨by omega, by omega⟩
                    have hneZ0 : pack5 q 0 0 (q - w.1) (q - w.2.1) 0 ≠
                        pack5 q 0 0 (q - a) (q - b) 0 := by
                      intro heq
                      obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) heq
                      exact hab ⟨by omega, by omega⟩
                    simp [isS2, isD2, hneZ0, hany]
            exact hpart T fun _ h => h
          have hZ := hcount_Z0 a ha b hb
          have hU := hcount_U a ha b hb
          omega
        have hex_S1 : ∀ a : Fin q, ∃ b : Fin q, 1 ≤ T.countP (isS1 a.val b.val) := by
          intro a
          have hmemA : pack5 q 1 q a.val 0 1 ∈ T.map Prod.fst := by
            rw [hpx.mem_iff]
            simp only [xs, n3dmXs, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl ⟨a.val, a.isLt, rfl⟩)
          obtain ⟨t, ht, htx⟩ := List.mem_map.mp hmemA
          rcases hclass t ht with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩ |
            ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · obtain ⟨-, -, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) htx
            subst h2
            refine ⟨⟨b', hb'⟩, List.countP_pos_iff.mpr ⟨_, ht, by simp [isS1]⟩⟩
          · exfalso
            obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) htx
            omega
          · exfalso
            have hvw := hW_valid w hw
            obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) htx
            omega
          · exfalso
            have hvw := hW_valid w hw
            obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) htx
            omega
        choose fB hfB using hex_S1
        have hfB_inj : Function.Injective fB := by
          intro a₁ a₂ heq
          by_contra hne
          have hcnt : (T.map fun t => t.2.1).count (pack5 q 1 0 0 (fB a₁).val 1) = 1 := by
            rw [hpy.count_eq]
            simp only [ys, n3dmYs, List.count_append]
            have h1 : ((List.range q).map fun b => pack5 q 1 0 0 b 1).count
                (pack5 q 1 0 0 (fB a₁).val 1) = 1 := by
              rw [List.count_eq_countP, List.countP_map]
              have hcongr : (List.range q).countP (fun b =>
                  pack5 q 1 0 0 b 1 == pack5 q 1 0 0 (fB a₁).val 1) =
                  (List.range q).countP (fun b => b == (fB a₁).val) := by
                refine List.countP_congr fun b hb => ?_
                have hbq : b < q := List.mem_range.mp hb
                simp only [beq_iff_eq]
                exact ⟨fun h => (pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) h).2.1, fun h => by rw [h]⟩
              change (List.range q).countP (fun b =>
                  pack5 q 1 0 0 b 1 == pack5 q 1 0 0 (fB a₁).val 1) = 1
              rw [hcongr, ← List.count_eq_countP,
                List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (fB a₁).isLt)]
            have h2 : ((List.range q).flatMap fun b =>
                List.replicate (degB W b - 1) (pack5 q 1 0 0 b 0)).count
                (pack5 q 1 0 0 (fB a₁).val 1) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨b, hb, hm'⟩ := List.mem_flatMap.mp hm
              have hbq : b < q := List.mem_range.mp hb
              obtain ⟨-, heq'⟩ := List.mem_replicate.mp hm'
              obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'.symm
              omega
            have h3 : ((List.range q).map fun c => pack5 q 0 c 0 0 0).count
                (pack5 q 1 0 0 (fB a₁).val 1) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨c, hc, heq'⟩ := List.mem_map.mp hm
              have hcq : c < q := List.mem_range.mp hc
              obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'
              omega
            have h4 : ((List.range q).flatMap fun c =>
                List.replicate (degC W c - 1) (pack5 q 0 c 0 0 2)).count
                (pack5 q 1 0 0 (fB a₁).val 1) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨c, hc, hm'⟩ := List.mem_flatMap.mp hm
              have hcq : c < q := List.mem_range.mp hc
              obtain ⟨-, heq'⟩ := List.mem_replicate.mp hm'
              obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'.symm
              omega
            change ((List.range q).map fun b => pack5 q 1 0 0 b 1).count _ +
              ((List.range q).flatMap fun b =>
                List.replicate (degB W b - 1) (pack5 q 1 0 0 b 0)).count _ +
              ((List.range q).map fun c => pack5 q 0 c 0 0 0).count _ +
              ((List.range q).flatMap fun c =>
                List.replicate (degC W c - 1) (pack5 q 0 c 0 0 2)).count _ = 1
            omega
          have hge2 : 2 ≤ (T.map fun t => t.2.1).count (pack5 q 1 0 0 (fB a₁).val 1) := by
            have h1 := hfB a₁
            have h2 := hfB a₂
            rw [← heq] at h2
            rw [List.count_eq_countP, List.countP_map]
            have hsum_le : ∀ l : List (ℕ × ℕ × ℕ),
                l.countP (isS1 a₁.val (fB a₁).val) + l.countP (isS1 a₂.val (fB a₁).val) ≤
                  l.countP (fun t => t.2.1 == pack5 q 1 0 0 (fB a₁).val 1) := by
              intro l
              induction l with
              | nil => simp
              | cons t rest ih =>
                simp only [List.countP_cons]
                by_cases hp1 : isS1 a₁.val (fB a₁).val t = true
                · have hp2 : isS1 a₂.val (fB a₁).val t = false := by
                    simp only [isS1, Bool.and_eq_true, beq_iff_eq] at hp1
                    rw [Bool.eq_false_iff]; intro hp2
                    simp only [isS1, Bool.and_eq_true, beq_iff_eq] at hp2
                    have heqA := hp1.1.1.symm.trans hp2.1.1
                    obtain ⟨-, -, h2', -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega) (by omega) heqA
                    exact hne (Fin.ext h2')
                  have hpy_t : (t.2.1 == pack5 q 1 0 0 (fB a₁).val 1) = true := by
                    simp only [isS1, Bool.and_eq_true] at hp1; exact hp1.1.2
                  simp only [hp1, hp2, hpy_t, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [Bool.not_eq_true] at hp1
                  by_cases hp2 : isS1 a₂.val (fB a₁).val t = true
                  · have hpy_t : (t.2.1 == pack5 q 1 0 0 (fB a₁).val 1) = true := by
                      simp only [isS1, Bool.and_eq_true] at hp2; exact hp2.1.2
                    simp only [hp1, hp2, hpy_t, Bool.false_eq_true, ↓reduceIte]; omega
                  · simp only [Bool.not_eq_true] at hp2
                    simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]; omega
            have := hsum_le T
            change 2 ≤ T.countP (fun t => t.2.1 == pack5 q 1 0 0 (fB a₁).val 1)
            omega
          omega
        have hex_S2 : ∀ a : Fin q, ∃ c : Fin q,
            (a.val, (fB a).val, c.val) ∈ W ∧
            (pack5 q 2 (q - c.val) a.val (fB a).val 0, pack5 q 0 c.val 0 0 0,
              pack5 q 0 0 (q - a.val) (q - (fB a).val) 2) ∈ T := by
          intro a
          have hpos : 0 < T.countP (isS2 a.val (fB a).val) := by
            rw [hmarg a.val a.isLt (fB a).val (fB a).isLt]
            have := hfB a; omega
          obtain ⟨t, ht, hts2⟩ := List.countP_pos_iff.mp hpos
          rcases hclass t ht with ⟨a', ha', b', hb', rfl⟩ | ⟨a', ha', b', hb', rfl⟩ |
            ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · exfalso
            simp only [isS2, Bool.and_eq_true, beq_iff_eq] at hts2
            obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) hts2.2
            omega
          · exfalso
            simp only [isS2, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hts2
            obtain ⟨w, hw, -, heq⟩ := hts2.1
            have hvw := hW_valid w hw
            obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) heq
            omega
          · have hvw := hW_valid w hw
            simp only [isS2, Bool.and_eq_true, beq_iff_eq] at hts2
            obtain ⟨-, h1, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) hts2.2
            have hw1 : w.1 = a.val := by omega
            have hw2 : w.2.1 = (fB a).val := by omega
            refine ⟨⟨w.2.2, hvw.2.2⟩, ?_, ?_⟩
            · rwa [← hw1, ← hw2]
            · rwa [← hw1, ← hw2]
          · exfalso
            have hvw := hW_valid w hw
            simp only [isS2, Bool.and_eq_true, beq_iff_eq] at hts2
            obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) hts2.2
            omega
        choose fC hfC_mem hfC_inT using hex_S2
        have hfC_inj : Function.Injective fC := by
          intro a₁ a₂ heq
          by_contra hne
          have hcnt : (T.map fun t => t.2.1).count (pack5 q 0 (fC a₁).val 0 0 0) = 1 := by
            rw [hpy.count_eq]
            simp only [ys, n3dmYs, List.count_append]
            have h1 : ((List.range q).map fun b => pack5 q 1 0 0 b 1).count
                (pack5 q 0 (fC a₁).val 0 0 0) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨b, hb, heq'⟩ := List.mem_map.mp hm
              have hbq : b < q := List.mem_range.mp hb
              obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'
              omega
            have h2 : ((List.range q).flatMap fun b =>
                List.replicate (degB W b - 1) (pack5 q 1 0 0 b 0)).count
                (pack5 q 0 (fC a₁).val 0 0 0) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨b, hb, hm'⟩ := List.mem_flatMap.mp hm
              have hbq : b < q := List.mem_range.mp hb
              obtain ⟨-, heq'⟩ := List.mem_replicate.mp hm'
              obtain ⟨-, -, -, -, h4⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'.symm
              omega
            have h3 : ((List.range q).map fun c => pack5 q 0 c 0 0 0).count
                (pack5 q 0 (fC a₁).val 0 0 0) = 1 := by
              rw [List.count_eq_countP, List.countP_map]
              have hcongr : (List.range q).countP (fun c =>
                  pack5 q 0 c 0 0 0 == pack5 q 0 (fC a₁).val 0 0 0) =
                  (List.range q).countP (fun c => c == (fC a₁).val) := by
                refine List.countP_congr fun c hc => ?_
                have hcq : c < q := List.mem_range.mp hc
                simp only [beq_iff_eq]
                exact ⟨fun h => (pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) h).2.2.2.1, fun h => by rw [h]⟩
              change (List.range q).countP (fun c =>
                  pack5 q 0 c 0 0 0 == pack5 q 0 (fC a₁).val 0 0 0) = 1
              rw [hcongr, ← List.count_eq_countP,
                List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (fC a₁).isLt)]
            have h4 : ((List.range q).flatMap fun c =>
                List.replicate (degC W c - 1) (pack5 q 0 c 0 0 2)).count
                (pack5 q 0 (fC a₁).val 0 0 0) = 0 := by
              rw [List.count_eq_zero]; intro hm
              obtain ⟨c, hc, hm'⟩ := List.mem_flatMap.mp hm
              have hcq : c < q := List.mem_range.mp hc
              obtain ⟨-, heq'⟩ := List.mem_replicate.mp hm'
              obtain ⟨h0, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega) heq'.symm
              omega
            change ((List.range q).map fun b => pack5 q 1 0 0 b 1).count _ +
              ((List.range q).flatMap fun b =>
                List.replicate (degB W b - 1) (pack5 q 1 0 0 b 0)).count _ +
              ((List.range q).map fun c => pack5 q 0 c 0 0 0).count _ +
              ((List.range q).flatMap fun c =>
                List.replicate (degC W c - 1) (pack5 q 0 c 0 0 2)).count _ = 1
            omega
          have ht1 := hfC_inT a₁
          have ht2 := hfC_inT a₂
          rw [← heq] at ht2
          have hne_t :
              (pack5 q 2 (q - (fC a₁).val) a₁.val (fB a₁).val 0, pack5 q 0 (fC a₁).val 0 0 0,
                pack5 q 0 0 (q - a₁.val) (q - (fB a₁).val) 2) ≠
              (pack5 q 2 (q - (fC a₁).val) a₂.val (fB a₂).val 0, pack5 q 0 (fC a₁).val 0 0 0,
                pack5 q 0 0 (q - a₂.val) (q - (fB a₂).val) 2) := by
            intro h
            have h1 := congrArg Prod.fst h
            dsimp at h1
            obtain ⟨-, -, h2, -, -⟩ := pack5_inj_aux (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) h1
            exact hne (Fin.ext h2)
          have := two_le_count_map_of_mem_ne T (fun t => t.2.1) ht1 ht2 hne_t rfl
          dsimp at this
          omega
        let πB := Equiv.ofBijective fB ((Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj,
          rfl⟩)
        let πC := Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj,
          rfl⟩)
        refine ⟨πB, πC, fun a => (mem_cleanTriples_iff.mp (hfC_mem a)).1⟩
      · rintro ⟨πB, πC, hπ⟩
        refine ⟨hxy, hxz, hxs_bd, hys_bd, hzs_bd, ?_⟩
        rw [exists_perm_triples_iff hxy hxz]
        let isSel (w : ℕ × ℕ × ℕ) : Bool :=
          if h : w.1 < q then
            (w.2.1 == (πB ⟨w.1, h⟩).val) && (w.2.2 == (πC ⟨w.1, h⟩).val)
          else false
        let Wsel := W.filter isSel
        let Wskip := W.filter fun w => !isSel w
        have hW_perm : W ~ Wsel ++ Wskip := by
          have hfp : ∀ l : List (ℕ × ℕ × ℕ), l ~ l.filter isSel ++ l.filter fun w => !isSel w := by
            intro l; induction l with
            | nil => simp
            | cons a t ih =>
              cases hc : isSel a <;> simp only [List.filter_cons, hc, Bool.not_true,
                Bool.not_false, ↓reduceIte, List.cons_append]
              · exact (List.Perm.cons a ih).trans List.perm_middle.symm
              · exact List.Perm.cons a ih
          exact hfp W
        let T :=
          Wsel.map (fun w => (pack5 q 1 q w.1 0 1, pack5 q 1 0 0 w.2.1 1,
            pack5 q 0 0 (q - w.1) (q - w.2.1) 0)) ++
          Wskip.map (fun w => (pack5 q 1 q w.1 0 0, pack5 q 1 0 0 w.2.1 0,
            pack5 q 0 0 (q - w.1) (q - w.2.1) 2)) ++
          Wsel.map (fun w => (pack5 q 2 (q - w.2.2) w.1 w.2.1 0, pack5 q 0 w.2.2 0 0 0,
            pack5 q 0 0 (q - w.1) (q - w.2.1) 2)) ++
          Wskip.map (fun w => (pack5 q 2 (q - w.2.2) w.1 w.2.1 0, pack5 q 0 w.2.2 0 0 2,
            pack5 q 0 0 (q - w.1) (q - w.2.1) 0))
        have hWsel_iff : ∀ w, w ∈ Wsel ↔ ∃ a : Fin q, w = (a.val, (πB a).val, (πC a).val) := by
          intro w
          simp only [Wsel, List.mem_filter, isSel]
          constructor
          · rintro ⟨hw, hsel⟩
            have hv := hW_valid w hw
            rw [dite_eq_left hv.1] at hsel
            simp only [Bool.and_eq_true, beq_iff_eq] at hsel
            exact ⟨⟨w.1, hv.1⟩, Prod.ext rfl (Prod.ext hsel.1 hsel.2)⟩
          · rintro ⟨a, rfl⟩
            refine ⟨mem_cleanTriples_iff.mpr ⟨hπ a, a.isLt, (πB a).isLt, (πC a).isLt⟩, ?_⟩
            simp [a.isLt]
        have hWsel_nd : Wsel.Nodup := hW_nd.filter _
        have hWsel_projA : Wsel.map Prod.fst ~ List.range q := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun a => ?_
          · rw [List.nodup_map_iff_inj_on hWsel_nd]
            intro w₁ h₁ w₂ h₂ heq
            obtain ⟨a₁, rfl⟩ := (hWsel_iff w₁).mp h₁
            obtain ⟨a₂, rfl⟩ := (hWsel_iff w₂).mp h₂
            have : a₁ = a₂ := Fin.ext heq; rw [this]
          · simp only [List.mem_map, hWsel_iff, List.mem_range]
            exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => h ▸ a.isLt, fun ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩⟩
        have hWsel_projB : Wsel.map (fun w => w.2.1) ~ List.range q := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun b => ?_
          · rw [List.nodup_map_iff_inj_on hWsel_nd]
            intro w₁ h₁ w₂ h₂ heq
            obtain ⟨a₁, rfl⟩ := (hWsel_iff w₁).mp h₁
            obtain ⟨a₂, rfl⟩ := (hWsel_iff w₂).mp h₂
            have : a₁ = a₂ := πB.injective (Fin.ext heq); rw [this]
          · simp only [List.mem_map, hWsel_iff, List.mem_range]
            exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => h ▸ (πB a).isLt,
              fun hb => ⟨_, ⟨πB.symm ⟨b, hb⟩, rfl⟩, by simp⟩⟩
        have hWsel_projC : Wsel.map (fun w => w.2.2) ~ List.range q := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun c => ?_
          · rw [List.nodup_map_iff_inj_on hWsel_nd]
            intro w₁ h₁ w₂ h₂ heq
            obtain ⟨a₁, rfl⟩ := (hWsel_iff w₁).mp h₁
            obtain ⟨a₂, rfl⟩ := (hWsel_iff w₂).mp h₂
            have : a₁ = a₂ := πC.injective (Fin.ext heq); rw [this]
          · simp only [List.mem_map, hWsel_iff, List.mem_range]
            exact ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ => h ▸ (πC a).isLt,
              fun hc => ⟨_, ⟨πC.symm ⟨c, hc⟩, rfl⟩, by simp⟩⟩
        have hskip_perm : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
            (∀ w ∈ W, proj w < q) →
            Wsel.map proj ~ List.range q →
            Wskip.map proj ~
              (List.range q).flatMap fun v =>
                List.replicate ((W.countP fun w => proj w == v) - 1) v := by
          intro proj hbd hsel_p
          rw [List.perm_iff_count]
          intro v
          have hW_cnt : (W.map proj).count v = W.countP (fun w => proj w == v) := by
            rw [List.count_eq_countP, List.countP_map]; rfl
          have hsplit_cnt : (W.map proj).count v =
              (Wsel.map proj).count v + (Wskip.map proj).count v := by
            rw [(hW_perm.map proj).count_eq, List.map_append, List.count_append]
          rw [hsel_p.count_eq] at hsplit_cnt
          have hflat_cnt : ((List.range q).flatMap fun u =>
              List.replicate ((W.countP fun w => proj w == u) - 1) u).count v =
              if v < q then (W.countP fun w => proj w == v) - 1 else 0 := by
            have haux : ∀ l : List ℕ, l.Nodup → ∀ f : ℕ → ℕ,
                (l.flatMap fun u => List.replicate (f u) u).count v = if v ∈ l then f v else 0 := by
              intro l hnd f
              induction l with
              | nil => simp
              | cons a t iht =>
                obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
                simp only [List.flatMap_cons, List.count_append, List.count_replicate,
                  List.mem_cons, iht ht]
                by_cases hva : a = v
                · subst hva; simp [ha]
                · have hne : (a == v) = false := beq_eq_false_iff_ne.mpr hva
                  have hne' : v ≠ a := fun h => hva h.symm
                  simp [hne, hne']
            simpa [List.mem_range] using haux (List.range q) List.nodup_range
              (fun u => (W.countP fun w => proj w == u) - 1)
          rw [hflat_cnt]
          by_cases hv : v < q
          · have h1 : (List.range q).count v = 1 :=
              List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hv)
            simp only [hv, ↓reduceIte]; omega
          · have h0 : (List.range q).count v = 0 := List.count_eq_zero.mpr (by simp [hv])
            have h0W : W.countP (fun w => proj w == v) = 0 := by
              rw [List.countP_eq_zero]
              intro w hw; simp only [beq_iff_eq]; have := hbd w hw; omega
            simp only [hv, ↓reduceIte]; omega
        refine ⟨T, ?_, ?_, ?_, ?_⟩
        · have hT1 : T.map Prod.fst =
              Wsel.map (fun w => pack5 q 1 q w.1 0 1) ++
              Wskip.map (fun w => pack5 q 1 q w.1 0 0) ++
              (Wsel ++ Wskip).map (fun w => pack5 q 2 (q - w.2.2) w.1 w.2.1 0) := by
            simp [T, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
          rw [hT1]
          have hp1 : Wsel.map (fun w => pack5 q 1 q w.1 0 1) ~
              (List.range q).map (fun a => pack5 q 1 q a 0 1) := by
            simpa [List.map_map, Function.comp_def] using
              hWsel_projA.map (fun a => pack5 q 1 q a 0 1)
          have hp2 : Wskip.map (fun w => pack5 q 1 q w.1 0 0) ~
              (List.range q).flatMap (fun a => List.replicate (degA W a -
                1) (pack5 q 1 q a 0 0)) := by
            have h := (hskip_perm Prod.fst (fun w hw => (hW_valid w hw).1) hWsel_projA).map
              (fun a => pack5 q 1 q a 0 0)
            simpa [List.map_map, Function.comp_def, List.map_flatMap, List.map_replicate,
              degA] using h
          have hp3 : (Wsel ++ Wskip).map (fun w => pack5 q 2 (q - w.2.2) w.1 w.2.1 0) ~
              W.map (fun w => pack5 q 2 (q - w.2.2) w.1 w.2.1 0) :=
            hW_perm.symm.map _
          exact (hp1.append hp2).append hp3
        · have hT2 : T.map (fun t => t.2.1) =
              Wsel.map (fun w => pack5 q 1 0 0 w.2.1 1) ++
              Wskip.map (fun w => pack5 q 1 0 0 w.2.1 0) ++
              Wsel.map (fun w => pack5 q 0 w.2.2 0 0 0) ++
              Wskip.map (fun w => pack5 q 0 w.2.2 0 0 2) := by
            simp [T, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
          rw [hT2]
          have hp1 : Wsel.map (fun w => pack5 q 1 0 0 w.2.1 1) ~
              (List.range q).map (fun b => pack5 q 1 0 0 b 1) := by
            simpa [List.map_map, Function.comp_def] using
              hWsel_projB.map (fun b => pack5 q 1 0 0 b 1)
          have hp2 : Wskip.map (fun w => pack5 q 1 0 0 w.2.1 0) ~
              (List.range q).flatMap (fun b => List.replicate (degB W b -
                1) (pack5 q 1 0 0 b 0)) := by
            have h := (hskip_perm (fun w => w.2.1)
              (fun w hw => (hW_valid w hw).2.1) hWsel_projB).map
              (fun b => pack5 q 1 0 0 b 0)
            simpa [List.map_map, Function.comp_def, List.map_flatMap, List.map_replicate,
              degB] using h
          have hp3 : Wsel.map (fun w => pack5 q 0 w.2.2 0 0 0) ~
              (List.range q).map (fun c => pack5 q 0 c 0 0 0) := by
            simpa [List.map_map, Function.comp_def] using
              hWsel_projC.map (fun c => pack5 q 0 c 0 0 0)
          have hp4 : Wskip.map (fun w => pack5 q 0 w.2.2 0 0 2) ~
              (List.range q).flatMap (fun c => List.replicate (degC W c -
                1) (pack5 q 0 c 0 0 2)) := by
            have h := (hskip_perm (fun w => w.2.2)
              (fun w hw => (hW_valid w hw).2.2) hWsel_projC).map
              (fun c => pack5 q 0 c 0 0 2)
            simpa [List.map_map, Function.comp_def, List.map_flatMap, List.map_replicate,
              degC] using h
          exact ((hp1.append hp2).append hp3).append hp4
        · have hT3 : T.map (fun t => t.2.2) =
              (Wsel.map (fun w => pack5 q 0 0 (q - w.1) (q - w.2.1) 0) ++
               Wskip.map (fun w => pack5 q 0 0 (q - w.1) (q - w.2.1) 2)) ++
              (Wsel.map (fun w => pack5 q 0 0 (q - w.1) (q - w.2.1) 2) ++
               Wskip.map (fun w => pack5 q 0 0 (q - w.1) (q - w.2.1) 0)) := by
            simp [T, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
          rw [hT3]
          let f0 (w : ℕ × ℕ × ℕ) := pack5 q 0 0 (q - w.1) (q - w.2.1) 0
          let f2 (w : ℕ × ℕ × ℕ) := pack5 q 0 0 (q - w.1) (q - w.2.1) 2
          have hrearr :
              (Wsel.map f0 ++ Wskip.map f2) ++ (Wsel.map f2 ++ Wskip.map f0) ~
              (Wsel.map f0 ++ Wskip.map f0) ++ (Wsel.map f2 ++ Wskip.map f2) := by
            have h1 : (Wsel.map f0 ++ Wskip.map f2) ++ (Wsel.map f2 ++ Wskip.map f0) ~
                Wsel.map f0 ++ (Wskip.map f2 ++ (Wskip.map f0 ++ Wsel.map f2)) := by
              rw [List.append_assoc]
              exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
            have h2 : Wsel.map f0 ++ (Wskip.map f2 ++ (Wskip.map f0 ++ Wsel.map f2)) ~
                Wsel.map f0 ++ ((Wskip.map f0 ++ Wsel.map f2) ++ Wskip.map f2) :=
              List.Perm.append_left _ List.perm_append_comm
            have h3 : Wsel.map f0 ++ ((Wskip.map f0 ++ Wsel.map f2) ++ Wskip.map f2) ~
                (Wsel.map f0 ++ Wskip.map f0) ++ (Wsel.map f2 ++ Wskip.map f2) := by
              simp only [List.append_assoc]; exact List.Perm.refl _
            exact (h1.trans h2).trans h3
          have h0 : Wsel.map f0 ++ Wskip.map f0 ~ W.map f0 := by
            rw [← List.map_append]; exact hW_perm.symm.map f0
          have h2 : Wsel.map f2 ++ Wskip.map f2 ~ W.map f2 := by
            rw [← List.map_append]; exact hW_perm.symm.map f2
          exact hrearr.trans (h0.append h2)
        · intro t ht
          simp only [T, List.mem_append, List.mem_map] at ht
          rcases ht with ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
          all_goals
            have hv := hW_valid w (List.mem_of_mem_filter hw)
            exact (pack5_sum_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)).mpr ⟨by omega, by omega, by omega,
              by omega, by omega⟩
    · simp only [Bool.not_eq_true] at hval
      simp only [hval, Bool.false_eq_true, ↓reduceIte, mem_threeDimMatching_iff]
      constructor
      · intro h; exact absurd h numerical3DM_noInstance
      · rintro ⟨πB, πC, hπ⟩
        exfalso
        have hvalid : valid3DMForN3DM x = true := by
          simp only [valid3DMForN3DM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range, bne_iff_ne]
          refine ⟨by omega, fun v hv => ⟨⟨?_, ?_⟩, ?_⟩⟩
          · intro h0
            change degA W v = 0 at h0
            have hm : (v, (πB ⟨v, hv⟩).val, (πC ⟨v, hv⟩).val) ∈ W :=
              mem_cleanTriples_iff.mpr ⟨hπ ⟨v, hv⟩, hv, (πB ⟨v, hv⟩).isLt, (πC ⟨v, hv⟩).isLt⟩
            have hpos : 0 < degA W v := List.countP_pos_iff.mpr ⟨_, hm, by simp⟩
            omega
          · intro h0
            change degB W v = 0 at h0
            let a := πB.symm ⟨v, hv⟩
            have hm : (a.val, (πB a).val, (πC a).val) ∈ W :=
              mem_cleanTriples_iff.mpr ⟨hπ a, a.isLt, (πB a).isLt, (πC a).isLt⟩
            have hpos : 0 < degB W v := List.countP_pos_iff.mpr ⟨_, hm, by simp [a]⟩
            omega
          · intro h0
            change degC W v = 0 at h0
            let a := πC.symm ⟨v, hv⟩
            have hm : (a.val, (πB a).val, (πC a).val) ∈ W :=
              mem_cleanTriples_iff.mpr ⟨hπ a, a.isLt, (πB a).isLt, (πC a).isLt⟩
            have hpos : 0 < degC W v := List.countP_pos_iff.mpr ⟨_, hm, by simp [a]⟩
            omega
        rw [hvalid] at hval; simp at hval

/-- `ThreeDimMatching` reduces in polynomial time to unary `Numerical3DM`. -/
theorem polyTimeReducible_threeDimMatching_numerical3DM :
    PolyTimeReducible encThreeDimMatching encNumerical3DMUnary ThreeDimMatching Numerical3DM :=
  ⟨threeDMToN3DM, computableInPolyTime_threeDMToN3DM,
    fun x => (threeDMToN3DM_mem_iff x).symm⟩

/-- **Strong NP-completeness of Numerical 3-Dimensional Matching (`N3DM`)**: unary-encoded
`Numerical3DM` is NP-complete (`main.tex:469`). -/
theorem numerical3DM_strongly_npComplete : NPComplete encNumerical3DMUnary Numerical3DM :=
  ⟨numerical3DM_mem_NP,
    threeDimMatching_npHard.trans polyTimeReducible_threeDimMatching_numerical3DM⟩

end Papers.arxiv_2506_21175

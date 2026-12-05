module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17683.ThreeLetterSaturation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Letter Pattern Avoidance and Linear Saturation

Formalization of the avoidance theorem for `threeLetterSatSeq u n` and the linear upper bound
$\mathrm{Sat}(n, u) = O(n)$ for strongly unbalanced three-letter patterns in Section 4 of Shihan
Kanungo, *Upper Bounds for Sequence Saturation*
(`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.isSeqStronglyIrreducible_of_threeLetter_cyclicEnds`: strong
  irreducibility and length/threshold bounds from cyclic ends and $f_0(u) \ge f_1(u) + 5$.
* `Papers.arxiv_2512_17683.avoidsSeq_swapFirstTwo_cyclicWord`,
  `Papers.arxiv_2512_17683.avoidsSeq_swapLastTwo_cyclicWord`,
  `Papers.arxiv_2512_17683.avoidsSeq_swapBothEnds_cyclicWord`: avoidance of $u$ by
  endpoint-swapped cyclic words of length `greedyCyclicLength u`.
* `Papers.arxiv_2512_17683.avoidsSeq_threeLetterSatSeq`,
  `Papers.arxiv_2512_17683.isSeqSaturated_threeLetterSatSeqFin`,
  `Papers.arxiv_2512_17683.seqSat_isBigO_of_threeLetter_cyclicEnds`: avoidance and $u$-saturation
  of `threeLetterSatSeqFin u n`, and the linear bound $\mathrm{Sat}(n, u) = O(n)$.

## Source correspondence

* `kanungo-paper.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Strong Irreducibility and Basic Threshold Bounds -/

private lemma nodup_three_iff' {β : Type*} {a b c : β} :
    [a, b, c].Nodup ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [List.nodup_cons, and_assoc]

private lemma getElem_eq_of_eq {α : Type*} {a b : List α} (h : a = b)
    {i : ℕ} (ha : i < a.length) (hb : i < b.length) : a[i]'ha = b[i]'hb := by subst h; rfl

private lemma getElem_congr_idx {α : Type*} {s : List α} {i j : ℕ} (h : i = j)
    (hi : i < s.length) (hj : j < s.length) : s[i]'hi = s[j]'hj := by subst h; rfl

private lemma getElem_fin_val_eq {α : Type*} {s : List α} (i : Fin s.length)
    {k : ℕ} (hk : k < s.length) (hik : i.1 = k) : s[i] = s[k]'hk := by
  cases i with | mk v hv => dsimp at hik; subst hik; rfl

private lemma mem_first_three_of_dist3 {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup) {x : β} (hx : x ∈ u) :
    x = u[0]'(by omega) ∨ x = u[1]'(by omega) ∨ x = u[2]'(by omega) := by
  classical
  let S : Finset β := ([u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)] : List β).toFinset
  have hS_card : S.card = 3 := List.toFinset_card_of_nodup hnd
  have hsub : S ⊆ u.toFinset := fun w hw ↦ by
    simp only [S, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hu_card : u.toFinset.card = 3 := by rwa [← distinctLetterCount_eq_toFinset_card]
  have hS_eq : S = u.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxS : x ∈ S := hS_eq ▸ List.mem_toFinset.mpr hx
  simpa [S] using hxS

/-- Under the hypotheses of Theorem `\label{thm: 3-letter sequences}`, `u` has length at least `6`,
is strongly irreducible, and satisfies `5 ≤ greedyCyclicLength u`. -/
theorem isSeqStronglyIrreducible_of_threeLetter_cyclicEnds {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) :
    6 ≤ u.length ∧ IsSeqStronglyIrreducible u ∧ 5 ≤ greedyCyclicLength u := by
  have hsum := f0_add_f1_add_f2_eq hdist hlen hnd
  have hlen6 : 6 ≤ u.length := by omega
  have hgreedy5 : 5 ≤ greedyCyclicLength u := by
    have := length_le_greedyCyclicLength_add_one u; omega
  refine ⟨hlen6, ?_, hgreedy5⟩
  intro a ha b hb hab
  have ha_mem := mem_first_three_of_dist3 hdist hlen hnd ha
  have hb_mem := mem_first_three_of_dist3 hdist hlen hnd hb
  obtain ⟨j, hj_lt3, hbj⟩ : ∃ j : Fin u.length, j.1 < 3 ∧ u[j] = b := by
    rcases hb_mem with rfl | rfl | rfl <;> first
      | exact ⟨⟨0, by omega⟩, by dsimp; omega, rfl⟩
      | exact ⟨⟨1, by omega⟩, by dsimp; omega, rfl⟩
      | exact ⟨⟨2, by omega⟩, by dsimp; omega, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend
  rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rcases ha_mem with rfl | rfl | rfl <;> first
      | exact ⟨⟨u.length - 3, by omega⟩, j, e1, hbj, Fin.mk_lt_mk.mpr (by omega)⟩
      | exact ⟨⟨u.length - 2, by omega⟩, j, e2, hbj, Fin.mk_lt_mk.mpr (by omega)⟩
      | exact ⟨⟨u.length - 1, by omega⟩, j, e3, hbj, Fin.mk_lt_mk.mpr (by omega)⟩

/-! ### 2. Endpoint-Swapped Cyclic Avoidance Lemmas -/

private lemma ncard_fin_pred_eq_card_filter' {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    Set.ncard {i : Fin m | P i} = (Finset.univ.filter P).card := by
  have heq : ({i : Fin m | P i} : Set (Fin m)) = ↑(Finset.univ.filter P) := by ext i; simp
  rw [heq, Set.ncard_coe_finset]

private lemma ncard_fin_congr' {m n : ℕ} (hm : m = n) {P : Fin m → Prop} {Q : Fin n → Prop}
    (hPQ : ∀ i : Fin m, P i ↔ Q (finCongr hm i)) :
    Set.ncard {i : Fin m | P i} = Set.ncard {j : Fin n | Q j} := by
  subst hm; congr 1; ext i; exact hPQ i

private lemma cyclicPairCountAux_congr' {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) {i0 i1 i2 : Fin u.length} :
    cyclicPairCountAux u[i0] u[i1] u[i2] u =
      cyclicPairCountAux w[i0.cast hiso.length_eq]
        w[i1.cast hiso.length_eq] w[i2.cast hiso.length_eq] w := by
  have hlen := hiso.length_eq; rw [cyclicPairCountAux_def, cyclicPairCountAux_def]
  refine ncard_fin_congr' (by omega) fun i ↦ ?_
  have h0 := hiso.2 ⟨i.1, by omega⟩; have h1 := hiso.2 ⟨i.1 + 1, by omega⟩
  simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin] at h0 h1 ⊢
  rw [h0 i0, h0 i1, h0 i2, h1 i0, h1 i1, h1 i2]

private lemma cyclicForwardCount_congr' {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : cyclicForwardCount u = cyclicForwardCount w := by
  have hlen := hiso.length_eq; rw [cyclicForwardCount_def, cyclicForwardCount_def]
  by_cases h3 : 3 ≤ u.length
  · have h3' : 3 ≤ w.length := hlen ▸ h3; simp only [h3, h3', ↓reduceDIte]
    exact cyclicPairCountAux_congr' hiso (i0 := ⟨0, by omega⟩)
      (i1 := ⟨1, by omega⟩) (i2 := ⟨2, by omega⟩)
  · simp [h3, show ¬ 3 ≤ w.length from hlen ▸ h3]

private lemma cyclicBackwardCount_congr' {β γ : Type*} {u : List β} {w : List γ}
    (hiso : IsSeqIso u w) : cyclicBackwardCount u = cyclicBackwardCount w := by
  have hlen := hiso.length_eq; rw [cyclicBackwardCount_def, cyclicBackwardCount_def]
  by_cases h3 : 3 ≤ u.length
  · have h3' : 3 ≤ w.length := hlen ▸ h3; simp only [h3, h3', ↓reduceDIte]
    exact cyclicPairCountAux_congr' hiso (i0 := ⟨0, by omega⟩)
      (i1 := ⟨2, by omega⟩) (i2 := ⟨1, by omega⟩)
  · simp [h3, show ¬ 3 ≤ w.length from hlen ▸ h3]

private lemma exists_normFin3' {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup) :
    ∃ (w : List (Fin 3)) (hw : 3 ≤ w.length),
      IsSeqIso u w ∧ w.length = u.length ∧
      w[0]'(by omega) = 0 ∧ w[1]'(by omega) = 1 ∧ w[2]'(by omega) = 2 := by
  classical
  obtain ⟨hab, hac, hbc⟩ := nodup_three_iff'.mp hnd
  let phi : β → Fin 3 := fun x ↦
    if x = u[0]'(by omega) then 0 else if x = u[1]'(by omega) then 1 else 2
  have hval0 : phi (u[0]'(by omega)) = 0 := by simp [phi]
  have hval1 : phi (u[1]'(by omega)) = 1 := by simp [phi, Ne.symm hab]
  have hval2 : phi (u[2]'(by omega)) = 2 := by simp [phi, Ne.symm hac, Ne.symm hbc]
  have hinj : Set.InjOn phi {x | x ∈ u} := fun x hx y hy hxy ↦ by
    rcases mem_first_three_of_dist3 hdist hlen hnd hx with rfl | rfl | rfl
      <;> rcases mem_first_three_of_dist3 hdist hlen hnd hy with rfl | rfl | rfl
      <;> simp only [hval0, hval1, hval2] at hxy <;> first | rfl | nomatch hxy
  exact ⟨u.map phi, by simp [hlen], isSeqIso_of_injOn hinj, by simp,
    by simp [hval0], by simp [hval1], by simp [hval2]⟩

private lemma distinctLetterCount_fin3_eq_three {w : List (Fin 3)} (hw3 : 3 ≤ w.length)
    (hw0 : w[0]'(by omega) = 0) (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2) :
    distinctLetterCount w = 3 := by
  have hsub : {x : Fin 3 | x ∈ w} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases x <;> dsimp <;>
      first | (rw [← hw0]; exact List.getElem_mem _) | (rw [← hw1]; exact List.getElem_mem _) |
        (rw [← hw2]; exact List.getElem_mem _)
  have hnc : ({x : Fin 3 | x ∈ w}).ncard = 3 := by rw [hsub, Set.ncard_univ]; simp
  exact hnc

private def stepCost3 (x y : Fin 3) : ℕ :=
  if x = y then 3 else if (y.1 + 3 - x.1) % 3 = 1 then 1 else 2

private lemma stepCost3_le_sub {p q : ℕ} (hpq : p < q) :
    stepCost3 ⟨p % 3, Nat.mod_lt p (by omega)⟩ ⟨q % 3, Nat.mod_lt q (by omega)⟩ ≤ q - p := by
  dsimp [stepCost3]; split_ifs with h1
  · have : p % 3 = q % 3 := congrArg Fin.val h1; omega
  · omega
  · omega

private lemma sum_range_stepCost3_le {d : ℕ} (v : ℕ → Fin 3) (pos : ℕ → ℕ)
    (hmono : ∀ k < d, pos k < pos (k + 1)) (hmod : ∀ k ≤ d, pos k % 3 = (v k).1) :
    (Finset.range d).sum (fun k ↦ stepCost3 (v k) (v (k + 1))) ≤ pos d - pos 0 := by
  have hmono_le : ∀ m ≤ d, pos 0 ≤ pos m := fun m hm ↦ by
    induction m with
    | zero => exact le_rfl
    | succ t ih => exact le_trans (ih (by omega)) (le_of_lt (hmono t (by omega)))
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun k hk ↦ hmono k (by omega)) (fun k hk ↦ hmod k (by omega))
      (fun m hm ↦ hmono_le m (by omega))
    have hvd : (⟨pos d % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = v d := Fin.ext (hmod d (by omega))
    have hvd1 : (⟨pos (d + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = v (d + 1) :=
      Fin.ext (hmod (d + 1) (by omega))
    have h2 : stepCost3 (v d) (v (d + 1)) ≤ pos (d + 1) - pos d := by
      rw [← hvd, ← hvd1]; exact stepCost3_le_sub (hmono d (by omega))
    have := hmono_le d (by omega); have := hmono d (by omega); omega

private lemma stepCost3_swap01_eq (x y : Fin 3) :
    let σ : Fin 3 → Fin 3 := fun t ↦ if t = 0 then 1 else if t = 1 then 0 else 2
    stepCost3 (σ x) (σ y) =
      1 + (if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1 else 0) +
        2 * (if x = y then 1 else 0) := by fin_cases x <;> fin_cases y <;> decide

private lemma sum_stepCost3_swap01 {w : List (Fin 3)} {v : ℕ → Fin 3} (hw3 : 3 ≤ w.length)
    (hw0 : w[0]'(by omega) = 0) (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2)
    (hv_iso : ∀ i j : Fin w.length, w[i] = w[j] ↔ v i.1 = v j.1)
    (hv0 : v 0 = 1) (hv1 : v 1 = 0) :
    (Finset.range (w.length - 1)).sum (fun k ↦ stepCost3 (v k) (v (k + 1))) =
      (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w := by
  have hv2 : v 2 = 2 := by
    have h20 : v 2 ≠ v 0 := fun h ↦ by
      have h' := (hv_iso ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h
      simp only [Fin.getElem_fin] at h'; rw [hw2, hw0] at h'; exact absurd h' (by decide)
    have h21 : v 2 ≠ v 1 := fun h ↦ by
      have h' := (hv_iso ⟨2, by omega⟩ ⟨1, by omega⟩).mpr h
      simp only [Fin.getElem_fin] at h'; rw [hw2, hw1] at h'; exact absurd h' (by decide)
    rw [hv0] at h20; rw [hv1] at h21
    generalize v 2 = z at h20 h21 ⊢; fin_cases z <;> simp_all
  let σ : Fin 3 → Fin 3 := fun t ↦ if t = 0 then 1 else if t = 1 then 0 else 2
  have hv_eq : ∀ k : Fin w.length, v k.1 = σ (w[k.1]'k.isLt) := fun k ↦ by
    rcases (show w[k.1] = 0 ∨ w[k.1] = 1 ∨ w[k.1] = 2 by
      generalize w[k.1] = t; fin_cases t <;> simp) with hk | hk | hk
    · rw [hk]; exact ((hv_iso k ⟨0, by omega⟩).mp (hk.trans hw0.symm)).trans hv0
    · rw [hk]; exact ((hv_iso k ⟨1, by omega⟩).mp (hk.trans hw1.symm)).trans hv1
    · rw [hk]; exact ((hv_iso k ⟨2, by omega⟩).mp (hk.trans hw2.symm)).trans hv2
  have hcard0 : (Finset.univ.filter fun i : Fin (w.length - 1) ↦
      (w[i.1]'(by omega) = 0 ∧ w[i.1 + 1]'(by omega) = 1) ∨
        (w[i.1]'(by omega) = 1 ∧ w[i.1 + 1]'(by omega) = 2) ∨
        (w[i.1]'(by omega) = 2 ∧ w[i.1 + 1]'(by omega) = 0)).card = cyclicForwardCount w := by
    rw [cyclicForwardCount_def]
    simp only [hw3, ↓reduceDIte, hw0, hw1, hw2, cyclicPairCountAux_def,
      ncard_fin_pred_eq_card_filter']
  have hcard2 : (Finset.univ.filter fun i : Fin (w.length - 1) ↦
      w[i.1]'(by omega) = w[i.1 + 1]'(by omega)).card = equalPairCount w := by
    rw [equalPairCount_def, ncard_fin_pred_eq_card_filter']
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin (w.length - 1),
      stepCost3 (v i.1) (v (i.1 + 1)) =
        1 + (if (w[i.1]'(by omega) = 0 ∧ w[i.1 + 1]'(by omega) = 1) ∨
            (w[i.1]'(by omega) = 1 ∧ w[i.1 + 1]'(by omega) = 2) ∨
            (w[i.1]'(by omega) = 2 ∧ w[i.1 + 1]'(by omega) = 0) then 1 else 0) +
          2 * (if w[i.1]'(by omega) = w[i.1 + 1]'(by omega) then 1 else 0) := fun i ↦ by
    rw [hv_eq ⟨i.1, by omega⟩, hv_eq ⟨i.1 + 1, by omega⟩]; exact stepCost3_swap01_eq _ _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, hcard0, hcard2]

private lemma swap01_pos_bound {w s : List (Fin 3)} (hw3 : 3 ≤ w.length)
    (hw0 : w[0]'(by omega) = 0) (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2)
    (e : Fin w.length ↪o Fin s.length)
    (he : ∀ i j : Fin w.length, w[i] = w[j] ↔ s[e i] = s[e j])
    (hs0 : s[e ⟨0, by omega⟩] = 1) (hs1 : s[e ⟨1, by omega⟩] = 0)
    (pos : ℕ → ℕ) (hmono : ∀ k < w.length - 1, pos k < pos (k + 1))
    (hmod : ∀ k (hk : k < w.length), pos k % 3 = (s[e ⟨k, hk⟩]).1) :
    (w.length - 1) + cyclicForwardCount w + 2 * equalPairCount w ≤ pos (w.length - 1) - pos 0 := by
  let v : ℕ → Fin 3 := fun k ↦ if hk : k < w.length then s[e ⟨k, hk⟩] else 0
  have hv_iso : ∀ i j : Fin w.length, w[i] = w[j] ↔ v i.1 = v j.1 := fun i j ↦ by
    simp only [v, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]; exact he i j
  have hv0 : v 0 = 1 := by simpa [v, show 0 < w.length by omega] using hs0
  have hv1 : v 1 = 0 := by simpa [v, show 1 < w.length by omega] using hs1
  have htele := sum_range_stepCost3_le v pos hmono fun k hk ↦ by
    simpa [v, show k < w.length by omega] using hmod k (by omega)
  rwa [sum_stepCost3_swap01 hw3 hw0 hw1 hw2 hv_iso hv0 hv1] at htele

private def swapFront3 (L : ℕ) : List (Fin 3) := [1, 0] ++ (cyclicWord 3 L).drop 2
private def swapBack3 (L : ℕ) : List (Fin 3) :=
  (cyclicWord 3 L).take (L - 2) ++
    [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
     (⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)]
private def swapBoth3 (L : ℕ) : List (Fin 3) :=
  [1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4) ++
    [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
     (⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)]

private lemma length_swapFront3 {L : ℕ} (hL : 2 ≤ L) : (swapFront3 L).length = L := by
  simp [swapFront3]; omega
private lemma length_swapBack3 {L : ℕ} (hL : 2 ≤ L) : (swapBack3 L).length = L := by
  simp [swapBack3]; omega
private lemma length_swapBoth3 {L : ℕ} (hL : 4 ≤ L) : (swapBoth3 L).length = L := by
  simp [swapBoth3]; omega
private lemma getElem_swapFront3_zero {L : ℕ} (hL : 2 ≤ L) :
    (swapFront3 L)[0]'(by rw [length_swapFront3 hL]; omega) = 1 := rfl
private lemma getElem_swapFront3_one {L : ℕ} (hL : 2 ≤ L) :
    (swapFront3 L)[1]'(by rw [length_swapFront3 hL]; omega) = 0 := rfl

private lemma getElem_swapFront3_ge2 {L p : ℕ} (hp2 : 2 ≤ p) (hp : p < (swapFront3 L).length) :
    (swapFront3 L)[p]'hp = ⟨p % 3, Nat.mod_lt p (by omega)⟩ := by
  have hdef : swapFront3 L = [1, 0] ++ (cyclicWord 3 L).drop 2 := rfl
  rw [getElem_eq_of_eq hdef hp (hdef ▸ hp), List.getElem_append_right (by simp; omega),
    List.getElem_drop, getElem_cyclicWord]; congr 1; simp; omega

private lemma getElem_swapBack3_lt {L p : ℕ} (hL : 2 ≤ L) (hp : p < L - 2) :
    (swapBack3 L)[p]'(by rw [length_swapBack3 hL]; omega) = ⟨p % 3, Nat.mod_lt p (by omega)⟩ := by
  have h0 : p < (swapBack3 L).length := by rw [length_swapBack3 hL]; omega
  have hdef : swapBack3 L = (cyclicWord 3 L).take (L - 2) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_left (by simp; omega),
    List.getElem_take, getElem_cyclicWord]

private lemma getElem_swapBack3_sub2 {L : ℕ} (hL : 2 ≤ L) :
    (swapBack3 L)[L - 2]'(by rw [length_swapBack3 hL]; omega) =
      ⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h0 : L - 2 < (swapBack3 L).length := by rw [length_swapBack3 hL]; omega
  have htake : ((cyclicWord 3 L).take (L - 2)).length = L - 2 := by simp
  have hdef : swapBack3 L = (cyclicWord 3 L).take (L - 2) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_right (by omega),
    getElem_congr_idx (by rw [htake]; omega) _ (by simp : 0 < 2)]; rfl

private lemma getElem_swapBack3_sub1 {L : ℕ} (hL : 2 ≤ L) :
    (swapBack3 L)[L - 1]'(by rw [length_swapBack3 hL]; omega) =
      ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h0 : L - 1 < (swapBack3 L).length := by rw [length_swapBack3 hL]; omega
  have htake : ((cyclicWord 3 L).take (L - 2)).length = L - 2 := by simp
  have hdef : swapBack3 L = (cyclicWord 3 L).take (L - 2) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_right (by omega),
    getElem_congr_idx (by rw [htake]; omega) _ (by simp : 1 < 2)]; rfl

private lemma getElem_swapBoth3_zero {L : ℕ} (hL : 4 ≤ L) :
    (swapBoth3 L)[0]'(by rw [length_swapBoth3 hL]; omega) = 1 := rfl
private lemma getElem_swapBoth3_one {L : ℕ} (hL : 4 ≤ L) :
    (swapBoth3 L)[1]'(by rw [length_swapBoth3 hL]; omega) = 0 := rfl

private lemma getElem_swapBoth3_mid {L p : ℕ} (hL : 4 ≤ L) (hp2 : 2 ≤ p) (hp : p < L - 2) :
    (swapBoth3 L)[p]'(by rw [length_swapBoth3 hL]; omega) = ⟨p % 3, Nat.mod_lt p (by omega)⟩ := by
  have h0 : p < (swapBoth3 L).length := by rw [length_swapBoth3 hL]; omega
  have hpre : ([1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4)).length = L - 2 := by simp; omega
  have hdef : swapBoth3 L = [1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_left (by omega),
    List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_cyclicWord]; congr 1; simp; omega

private lemma getElem_swapBoth3_sub2 {L : ℕ} (hL : 4 ≤ L) :
    (swapBoth3 L)[L - 2]'(by rw [length_swapBoth3 hL]; omega) =
      ⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h0 : L - 2 < (swapBoth3 L).length := by rw [length_swapBoth3 hL]; omega
  have hpre : ([1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4)).length = L - 2 := by simp; omega
  have hdef : swapBoth3 L = [1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_right (by omega),
    getElem_congr_idx (by rw [hpre]; omega) _ (by simp : 0 < 2)]; rfl

private lemma getElem_swapBoth3_sub1 {L : ℕ} (hL : 4 ≤ L) :
    (swapBoth3 L)[L - 1]'(by rw [length_swapBoth3 hL]; omega) =
      ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h0 : L - 1 < (swapBoth3 L).length := by rw [length_swapBoth3 hL]; omega
  have hpre : ([1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4)).length = L - 2 := by simp; omega
  have hdef : swapBoth3 L = [1, 0] ++ ((cyclicWord 3 L).drop 2).take (L - 4) ++
      [(⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3),
       ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩] := rfl
  rw [getElem_eq_of_eq hdef h0 (hdef ▸ h0), List.getElem_append_right (by omega),
    getElem_congr_idx (by rw [hpre]; omega) _ (by simp : 1 < 2)]; rfl

private def liftFrontPos (p : ℕ) : ℕ :=
  if p = 0 then 1 else if p = 1 then 3 else p + 3
private lemma liftFrontPos_strictMono : StrictMono liftFrontPos := fun a b hab ↦ by
  dsimp [liftFrontPos]; split_ifs <;> omega

private lemma avoidsSeq_swapFirstTwo_norm {w : List (Fin 3)}
    (hw3 : 3 ≤ w.length) (hw0 : w[0]'(by omega) = 0)
    (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2)
    (hf01 : cyclicBackwardCount w + 2 ≤ cyclicForwardCount w) :
    AvoidsSeq (swapFront3 (greedyCyclicLength w)) w := by
  let L := greedyCyclicLength w
  by_cases hL3 : L < 3
  · apply avoidsSeq_of_length_lt
    have := length_le_greedyCyclicLength_add_one w; simp [swapFront3]; omega
  · have hL : 3 ≤ L := Nat.le_of_not_lt hL3
    have hdist_w := distinctLetterCount_fin3_eq_three hw3 hw0 hw1 hw2
    have hnd_w : [w[0]'(by omega), w[1]'(by omega), w[2]'(by omega)].Nodup := by
      rw [hw0, hw1, hw2]; decide
    have hL_eq : L = w.length - 1 + 2 * equalPairCount w + cyclicBackwardCount w := by
      have hg := greedyCyclicLength_threeLetter_eq hdist_w hw3 hnd_w
      change L = _ at hg; rw [hg, Nat.min_eq_right (by omega)]
    have hs₁_len : (swapFront3 L).length = L := length_swapFront3 (by omega)
    intro hcont; rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont; obtain ⟨e, he⟩ := hcont
    by_cases he1 : 2 ≤ (e ⟨1, by omega⟩).1
    · have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hav : AvoidsSeq (cyclicWord 3 L) w := by
        have h := (avoidsSeq_cyclicWordNat_iff hw_ne L).mpr le_rfl; rw [hdist_w] at h
        exact (AvoidsSeq.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 L)).mpr h
      apply hav; rw [containsSeqCopy_iff_exists_orderEmbedding]
      have h0lt_L : (e ⟨0, by omega⟩).1 < L := hs₁_len ▸ (e _).isLt
      let f : Fin w.length → Fin (cyclicWord 3 L).length := fun i ↦
        if i.1 = 0 then
          if (e ⟨0, by omega⟩).1 = 0 then ⟨1, by rw [length_cyclicWord]; omega⟩
          else if (e ⟨0, by omega⟩).1 = 1 then ⟨0, by rw [length_cyclicWord]; omega⟩
          else ⟨(e ⟨0, by omega⟩).1, by rw [length_cyclicWord]; omega⟩
        else ⟨(e i).1, by rw [length_cyclicWord]; exact hs₁_len ▸ (e i).isLt⟩
      have hf_strict : StrictMono f := fun i j hij ↦ by
        rw [Fin.lt_def]; by_cases hi0 : i.1 = 0
        · have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
          have h1le : (e ⟨1, by omega⟩).1 ≤ (e j).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
          have h0lt : (e ⟨0, by omega⟩).1 < (e j).1 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
          simp only [f, hi0, hj0, ↓reduceIte]; split_ifs <;> dsimp only <;> omega
        · have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
          simp only [f, hi0, hj0, ↓reduceIte]; exact e.strictMono hij
      refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
      have hf_eq : ∀ k : Fin w.length, (cyclicWord 3 L)[f k] = (swapFront3 L)[e k] := fun k ↦ by
        by_cases hk0 : k.1 = 0
        · have hek : (e k).1 = (e ⟨0, by omega⟩).1 := congrArg (fun x ↦ (e x).1) (Fin.ext hk0)
          by_cases h00 : (e ⟨0, by omega⟩).1 = 0
          · rw [getElem_fin_val_eq (f k) (k := 1) (by rw [length_cyclicWord]; omega)
                  (by simp [f, hk0, h00]),
                getElem_cyclicWord, getElem_fin_val_eq (e k) (k := 0) (by rw [hs₁_len]; omega)
                  (hek.trans h00), getElem_swapFront3_zero (by omega)]; rfl
          · by_cases h01 : (e ⟨0, by omega⟩).1 = 1
            · rw [getElem_fin_val_eq (f k) (k := 0) (by rw [length_cyclicWord]; omega)
                    (by simp [f, hk0, h01]),
                  getElem_cyclicWord, getElem_fin_val_eq (e k) (k := 1) (by rw [hs₁_len]; omega)
                    (hek.trans h01), getElem_swapFront3_one (by omega)]; rfl
            · have hfe : (f k).1 = (e k).1 := by simp [f, hk0, h00, h01, hek]
              rw [getElem_fin_val_eq (f k) (by rw [length_cyclicWord]; exact hs₁_len ▸ (e k).isLt)
                hfe, getElem_cyclicWord, Fin.getElem_fin]
              exact (getElem_swapFront3_ge2 (by omega) (e k).isLt).symm
        · have h1le : 2 ≤ (e k).1 :=
            le_trans he1 (e.monotone (Fin.mk_le_mk.mpr (by omega : 1 ≤ k.1)))
          have hfe : (f k).1 = (e k).1 := by simp [f, hk0]
          rw [getElem_fin_val_eq (f k) (by rw [length_cyclicWord]; exact hs₁_len ▸ (e k).isLt)
            hfe, getElem_cyclicWord, Fin.getElem_fin]
          exact (getElem_swapFront3_ge2 h1le (e k).isLt).symm
      change w[i] = w[j] ↔ (cyclicWord 3 L)[f i] = (cyclicWord 3 L)[f j]
      rw [hf_eq i, hf_eq j]; exact he i j
    · have : (e ⟨0, by omega⟩).1 < (e ⟨1, by omega⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have he0_val : (e ⟨0, by omega⟩).1 = 0 := by omega
      have he1_val : (e ⟨1, by omega⟩).1 = 1 := by omega
      have hs0 : (swapFront3 L)[e ⟨0, by omega⟩] = 1 := by
        rw [getElem_fin_val_eq _ (by omega) he0_val, getElem_swapFront3_zero (by omega)]
      have hs1 : (swapFront3 L)[e ⟨1, by omega⟩] = 0 := by
        rw [getElem_fin_val_eq _ (by omega) he1_val, getElem_swapFront3_one (by omega)]
      let pos : ℕ → ℕ := fun k ↦
        if hk : k < w.length then liftFrontPos (e ⟨k, hk⟩).1 else L + 3 + k
      have hmono : ∀ k < w.length - 1, pos k < pos (k + 1) := fun k hk ↦ by
        simp only [pos, show k < w.length by omega, show k + 1 < w.length by omega, ↓reduceDIte]
        exact liftFrontPos_strictMono (e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
      have hmod : ∀ k (hk : k < w.length),
          pos k % 3 = ((swapFront3 L)[e ⟨k, hk⟩]).1 := fun k hk ↦ by
        simp only [pos, hk, ↓reduceDIte]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [liftFrontPos, he0_val, ↓reduceIte, hs0]; rfl
        · rcases eq_or_ne k 1 with rfl | hk1
          · simp only [liftFrontPos, he1_val, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hs1]; rfl
          · have h1k : (e ⟨1, by omega⟩).1 < (e ⟨k, hk⟩).1 :=
              e.strictMono (Fin.mk_lt_mk.mpr (by omega))
            rw [Fin.getElem_fin, getElem_swapFront3_ge2 (by omega) (e _).isLt]
            dsimp only [liftFrontPos]; split_ifs <;> omega
      have htele := swap01_pos_bound hw3 hw0 hw1 hw2 e he hs0 hs1 pos hmono hmod
      have hpos0 : pos 0 = 1 := by simp [pos, show 0 < w.length by omega, liftFrontPos, he0_val]
      have hpos_last : pos (w.length - 1) ≤ L + 2 := by
        simp only [pos, show w.length - 1 < w.length by omega, ↓reduceDIte, liftFrontPos]
        have : (e ⟨w.length - 1, by omega⟩).1 < L := hs₁_len ▸ (e _).isLt
        split_ifs <;> omega
      omega

/-- Swapping the first two entries of `cyclicWord 3 (greedyCyclicLength u)` preserves avoidance
of `u` when `cyclicBackwardCount u + 2 ≤ cyclicForwardCount u`. -/
theorem avoidsSeq_swapFirstTwo_cyclicWord {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hf01 : cyclicBackwardCount u + 2 ≤ cyclicForwardCount u) :
    AvoidsSeq ([1, 0] ++ (cyclicWord 3 (greedyCyclicLength u)).drop 2) u := by
  obtain ⟨w, hw3, hiso, _, hw0, hw1, hw2⟩ := exists_normFin3' hdist hlen hnd
  rw [AvoidsSeq.congr_right hiso, greedyCyclicLength_congr hiso]
  apply avoidsSeq_swapFirstTwo_norm hw3 hw0 hw1 hw2
  rwa [cyclicBackwardCount_congr' hiso.symm, cyclicForwardCount_congr' hiso.symm]

private def revFun3 (L : ℕ) (z : Fin 3) : Fin 3 :=
  ⟨(3 - z.1 + (L - 1) % 3) % 3, Nat.mod_lt _ (by omega)⟩

private lemma revFun3_involutive (L : ℕ) : Function.Involutive (revFun3 L) := fun z ↦ by
  apply Fin.ext; change (3 - (3 - z.1 + (L - 1) % 3) % 3 + (L - 1) % 3) % 3 = z.1
  fin_cases z <;> dsimp only <;> omega

private lemma reverse_swapBack3_map_revFun3 {L : ℕ} (hL : 3 ≤ L) :
    (swapBack3 L).reverse.map (revFun3 L) = swapFront3 L := by
  have hs₂_len : (swapBack3 L).length = L := length_swapBack3 (by omega)
  have hs₁_len : (swapFront3 L).length = L := length_swapFront3 (by omega)
  refine List.ext_getElem (by simp [hs₂_len, hs₁_len]) fun i hi₁ hi₂ ↦ ?_
  have hiL : i < L := hs₁_len ▸ hi₂
  rw [List.getElem_map, List.getElem_reverse,
    getElem_congr_idx (by rw [hs₂_len] : (swapBack3 L).length - 1 - i = L - 1 - i)
      _ (by rw [hs₂_len]; omega)]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [getElem_congr_idx (show L - 1 - 0 = L - 1 by omega) _ (by rw [hs₂_len]; omega),
      getElem_swapBack3_sub1 (by omega), getElem_swapFront3_zero (by omega)]
    apply Fin.ext; dsimp [revFun3]; omega
  · rcases eq_or_ne i 1 with rfl | hi1
    · rw [getElem_congr_idx (show L - 1 - 1 = L - 2 by omega) _ (by rw [hs₂_len]; omega),
        getElem_swapBack3_sub2 (by omega), getElem_swapFront3_one (by omega)]
      apply Fin.ext; dsimp [revFun3]; omega
    · rw [getElem_swapBack3_lt (by omega) (by omega), getElem_swapFront3_ge2 (by omega) hi₂]
      apply Fin.ext; dsimp [revFun3]; omega

/-- Swapping the last two entries of `cyclicWord 3 (greedyCyclicLength u)` preserves avoidance
of `u` under the cyclic-end condition and `cyclicBackwardCount u + 2 ≤ cyclicForwardCount u`. -/
theorem avoidsSeq_swapLastTwo_cyclicWord {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 2 ≤ cyclicForwardCount u) :
    AvoidsSeq ((cyclicWord 3 (greedyCyclicLength u)).take (greedyCyclicLength u - 2) ++
      [⟨(greedyCyclicLength u - 1) % 3, Nat.mod_lt _ (by omega)⟩,
       ⟨(greedyCyclicLength u - 2) % 3, Nat.mod_lt _ (by omega)⟩]) u := by
  let L := greedyCyclicLength u
  by_cases hL3 : L < 3
  · apply avoidsSeq_of_length_lt
    have := length_le_greedyCyclicLength_add_one u; simp; omega
  · have hL : 3 ≤ L := Nat.le_of_not_lt hL3
    have hiso : IsSeqIso (swapBack3 L).reverse (swapFront3 L) := by
      rw [← reverse_swapBack3_map_revFun3 hL]
      exact isSeqIso_map_of_injective (revFun3_involutive L).injective _
    change AvoidsSeq (swapBack3 L) u
    rw [← avoidsSeq_reverse_iff, AvoidsSeq.congr_left hiso]
    have hrev_dist : distinctLetterCount u.reverse = 3 :=
      (distinctLetterCount_reverse u).trans hdist
    have hrev_len : 3 ≤ u.reverse.length := by simp; omega
    have hrev_nd :
        [u.reverse[0]'(by omega), u.reverse[1]'(by omega), u.reverse[2]'(by omega)].Nodup := by
      simp only [List.getElem_reverse, show u.length - 1 - 0 = u.length - 1 by omega,
        show u.length - 1 - 1 = u.length - 2 by omega,
        show u.length - 1 - 2 = u.length - 3 by omega]
      obtain ⟨hab, hac, hbc⟩ := nodup_three_iff'.mp hnd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend
      rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
        rw [e1, e2, e3, nodup_three_iff'] <;> exact ⟨by tauto, by tauto, by tauto⟩
    have hrev_f : cyclicBackwardCount u.reverse + 2 ≤ cyclicForwardCount u.reverse := by
      rw [cyclicBackwardCount_reverse hdist hlen hnd hend,
        cyclicForwardCount_reverse hdist hlen hnd hend]; exact hf01
    have h := avoidsSeq_swapFirstTwo_cyclicWord hrev_dist hrev_len hrev_nd hrev_f
    rwa [greedyCyclicLength_reverse u] at h

private def liftBothPos (L p : ℕ) : ℕ :=
  if p = 0 then 1 else if p = 1 then 3
  else if p = L - 2 then L + 2 else if p = L - 1 then L + 4 else p + 3

private lemma liftBothPos_strictMono {L a b : ℕ} (hL : 5 ≤ L) (hab : a < b) (hb : b < L) :
    liftBothPos L a < liftBothPos L b := by dsimp [liftBothPos]; split_ifs <;> omega

private lemma getElem_swapFront3_eq_swapBoth3 {L p : ℕ} (hL : 5 ≤ L) (hp : p < L - 2)
    (hp1 : p < (swapFront3 L).length) (hp3 : p < (swapBoth3 L).length) :
    (swapFront3 L)[p]'hp1 = (swapBoth3 L)[p]'hp3 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [getElem_swapFront3_zero (by omega), getElem_swapBoth3_zero (by omega)]
  · rcases eq_or_ne p 1 with rfl | hp1'
    · rw [getElem_swapFront3_one (by omega), getElem_swapBoth3_one (by omega)]
    · rw [getElem_swapFront3_ge2 (by omega) hp1, getElem_swapBoth3_mid (by omega) (by omega) hp]

private lemma getElem_swapBack3_eq_swapBoth3 {L p : ℕ} (hL : 5 ≤ L) (hp : 2 ≤ p)
    (hp2 : p < (swapBack3 L).length) (hp3 : p < (swapBoth3 L).length) :
    (swapBack3 L)[p]'hp2 = (swapBoth3 L)[p]'hp3 := by
  have hpL : p < L := by rw [length_swapBack3 (by omega)] at hp2; exact hp2
  by_cases hmid : p < L - 2
  · rw [getElem_swapBack3_lt (by omega) hmid, getElem_swapBoth3_mid (by omega) hp hmid]
  · rcases (by omega : p = L - 2 ∨ p = L - 1) with rfl | rfl <;> first
      | rw [getElem_swapBack3_sub2 (by omega), getElem_swapBoth3_sub2 (by omega)]
      | rw [getElem_swapBack3_sub1 (by omega), getElem_swapBoth3_sub1 (by omega)]

private lemma avoidsSeq_swapBothEnds_norm {w : List (Fin 3)}
    (hw3 : 3 ≤ w.length) (hw0 : w[0]'(by omega) = 0)
    (hw1 : w[1]'(by omega) = 1) (hw2 : w[2]'(by omega) = 2)
    (hend : (w[w.length - 3]'(by omega), w[w.length - 2]'(by omega), w[w.length - 1]'(by omega)) ∈
      ({(w[0]'(by omega), w[1]'(by omega), w[2]'(by omega)),
        (w[1]'(by omega), w[2]'(by omega), w[0]'(by omega)),
        (w[2]'(by omega), w[0]'(by omega), w[1]'(by omega))} : Set (Fin 3 × Fin 3 × Fin 3)))
    (hf01 : cyclicBackwardCount w + 5 ≤ cyclicForwardCount w) :
    AvoidsSeq (swapBoth3 (greedyCyclicLength w)) w := by
  have hdist_w := distinctLetterCount_fin3_eq_three hw3 hw0 hw1 hw2
  have hnd_w : [w[0]'(by omega), w[1]'(by omega), w[2]'(by omega)].Nodup := by
    rw [hw0, hw1, hw2]; decide
  obtain ⟨hw6, _, hL5⟩ :=
    isSeqStronglyIrreducible_of_threeLetter_cyclicEnds hdist_w hw3 hnd_w hend hf01
  let L := greedyCyclicLength w; have hL : 5 ≤ L := hL5
  have hL_eq : L = w.length - 1 + 2 * equalPairCount w + cyclicBackwardCount w := by
    have hg := greedyCyclicLength_threeLetter_eq hdist_w hw3 hnd_w
    change L = _ at hg; rw [hg, Nat.min_eq_right (by omega)]
  have hs₁_len : (swapFront3 L).length = L := length_swapFront3 (by omega)
  have hs₂_len : (swapBack3 L).length = L := length_swapBack3 (by omega)
  have hs₃_len : (swapBoth3 L).length = L := length_swapBoth3 (by omega)
  intro hcont; rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont; obtain ⟨e, he⟩ := hcont
  by_cases he1 : 2 ≤ (e ⟨1, by omega⟩).1
  · apply avoidsSeq_swapLastTwo_cyclicWord hdist_w hw3 hnd_w hend (by omega)
    rw [containsSeqCopy_iff_exists_orderEmbedding]
    have h0lt_L : (e ⟨0, by omega⟩).1 < L := hs₃_len ▸ (e _).isLt
    let f : Fin w.length → Fin (swapBack3 L).length := fun i ↦
      if i.1 = 0 then
        if (e ⟨0, by omega⟩).1 = 0 then ⟨1, by rw [hs₂_len]; omega⟩
        else if (e ⟨0, by omega⟩).1 = 1 then ⟨0, by rw [hs₂_len]; omega⟩
        else ⟨(e ⟨0, by omega⟩).1, by rw [hs₂_len]; omega⟩
      else ⟨(e i).1, by rw [hs₂_len]; exact hs₃_len ▸ (e i).isLt⟩
    have hf_strict : StrictMono f := fun i j hij ↦ by
      rw [Fin.lt_def]; by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
        have h1le : (e ⟨1, by omega⟩).1 ≤ (e j).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
        have h0lt : (e ⟨0, by omega⟩).1 < (e j).1 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        simp only [f, hi0, hj0, ↓reduceIte]; split_ifs <;> dsimp only <;> omega
      · have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
        simp only [f, hi0, hj0, ↓reduceIte]; exact e.strictMono hij
    refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
    have hf_eq : ∀ k : Fin w.length, (swapBack3 L)[f k] = (swapBoth3 L)[e k] := fun k ↦ by
      by_cases hk0 : k.1 = 0
      · have hek : (e k).1 = (e ⟨0, by omega⟩).1 := congrArg (fun x ↦ (e x).1) (Fin.ext hk0)
        by_cases h00 : (e ⟨0, by omega⟩).1 = 0
        · rw [getElem_fin_val_eq (f k) (k := 1) (by rw [hs₂_len]; omega) (by simp [f, hk0, h00]),
            getElem_fin_val_eq (e k) (k := 0) (by rw [hs₃_len]; omega) (hek.trans h00),
            getElem_swapBoth3_zero (by omega), getElem_swapBack3_lt (by omega) (by omega)]; rfl
        · by_cases h01 : (e ⟨0, by omega⟩).1 = 1
          · rw [getElem_fin_val_eq (f k) (k := 0) (by rw [hs₂_len]; omega) (by simp [f, hk0, h01]),
              getElem_fin_val_eq (e k) (k := 1) (by rw [hs₃_len]; omega) (hek.trans h01),
              getElem_swapBoth3_one (by omega), getElem_swapBack3_lt (by omega) (by omega)]; rfl
          · have hfe : (f k).1 = (e k).1 := by simp [f, hk0, h00, h01, hek]
            rw [getElem_fin_val_eq (f k) (by rw [hs₂_len]; exact hs₃_len ▸ (e k).isLt) hfe,
              Fin.getElem_fin]
            exact getElem_swapBack3_eq_swapBoth3 hL (by omega) _ _
      · have hfe : (f k).1 = (e k).1 := by simp [f, hk0]
        rw [getElem_fin_val_eq (f k) (by rw [hs₂_len]; exact hs₃_len ▸ (e k).isLt) hfe,
          Fin.getElem_fin]
        exact getElem_swapBack3_eq_swapBoth3 hL
          (le_trans he1 (e.monotone (Fin.mk_le_mk.mpr (by omega)))) _ _
    change w[i] = w[j] ↔ (swapBack3 L)[f i] = (swapBack3 L)[f j]
    rw [hf_eq i, hf_eq j]; exact he i j
  · by_cases he_last2 : (e ⟨w.length - 2, by omega⟩).1 < L - 2
    · apply avoidsSeq_swapFirstTwo_cyclicWord hdist_w hw3 hnd_w (by omega)
      rw [containsSeqCopy_iff_exists_orderEmbedding]
      have hm_lt_L : (e ⟨w.length - 1, by omega⟩).1 < L := hs₃_len ▸ (e _).isLt
      let f : Fin w.length → Fin (swapFront3 L).length := fun i ↦
        if i.1 = w.length - 1 then
          if (e ⟨w.length - 1, by omega⟩).1 = L - 2 then ⟨L - 1, by rw [hs₁_len]; omega⟩
          else if (e ⟨w.length - 1, by omega⟩).1 = L - 1 then ⟨L - 2, by rw [hs₁_len]; omega⟩
          else ⟨(e ⟨w.length - 1, by omega⟩).1, by rw [hs₁_len]; omega⟩
        else ⟨(e i).1, by rw [hs₁_len]; exact hs₃_len ▸ (e i).isLt⟩
      have hf_strict : StrictMono f := fun i j hij ↦ by
        rw [Fin.lt_def]; by_cases hj_last : j.1 = w.length - 1
        · have hi_ne : i.1 ≠ w.length - 1 := by have : i.1 < j.1 := hij; omega
          have hle2 : (e i).1 ≤ (e ⟨w.length - 2, by omega⟩).1 :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          have hlt1 : (e i).1 < (e ⟨w.length - 1, by omega⟩).1 :=
            e.strictMono (Fin.mk_lt_mk.mpr (by omega))
          simp only [f, hi_ne, hj_last, ↓reduceIte]; split_ifs <;> dsimp only <;> omega
        · have hi_ne : i.1 ≠ w.length - 1 := by have : i.1 < j.1 := hij; omega
          simp only [f, hi_ne, hj_last, ↓reduceIte]; exact e.strictMono hij
      refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun i j ↦ ?_⟩
      have hf_eq : ∀ k : Fin w.length, (swapFront3 L)[f k] = (swapBoth3 L)[e k] := fun k ↦ by
        by_cases hk_last : k.1 = w.length - 1
        · have hek : (e k).1 = (e ⟨w.length - 1, by omega⟩).1 :=
            congrArg (fun x ↦ (e x).1) (Fin.ext hk_last)
          by_cases hL2 : (e ⟨w.length - 1, by omega⟩).1 = L - 2
          · rw [getElem_fin_val_eq (f k) (k := L - 1) (by rw [hs₁_len]; omega)
                  (by simp [f, hk_last, hL2]),
                getElem_fin_val_eq (e k) (k := L - 2) (by rw [hs₃_len]; omega) (hek.trans hL2),
                getElem_swapBoth3_sub2 (by omega),
                getElem_swapFront3_ge2 (by omega) (by rw [hs₁_len]; omega)]
          · by_cases hL1 : (e ⟨w.length - 1, by omega⟩).1 = L - 1
            · rw [getElem_fin_val_eq (f k) (k := L - 2) (by rw [hs₁_len]; omega)
                    (by simp [f, hk_last, hL1, show L - 1 ≠ L - 2 by omega]),
                  getElem_fin_val_eq (e k) (k := L - 1) (by rw [hs₃_len]; omega) (hek.trans hL1),
                  getElem_swapBoth3_sub1 (by omega),
                  getElem_swapFront3_ge2 (by omega) (by rw [hs₁_len]; omega)]
            · have hfe : (f k).1 = (e k).1 := by simp [f, hk_last, hL2, hL1, hek]
              rw [getElem_fin_val_eq (f k) (by rw [hs₁_len]; exact hs₃_len ▸ (e k).isLt) hfe,
                Fin.getElem_fin]
              exact getElem_swapFront3_eq_swapBoth3 hL (by omega) _ _
        · have hk_le : (e k).1 ≤ (e ⟨w.length - 2, by omega⟩).1 :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          have hfe : (f k).1 = (e k).1 := by simp [f, hk_last]
          rw [getElem_fin_val_eq (f k) (by rw [hs₁_len]; exact hs₃_len ▸ (e k).isLt) hfe,
            Fin.getElem_fin]
          exact getElem_swapFront3_eq_swapBoth3 hL (lt_of_le_of_lt hk_le he_last2) _ _
      change w[i] = w[j] ↔ (swapFront3 L)[f i] = (swapFront3 L)[f j]
      rw [hf_eq i, hf_eq j]; exact he i j
    · have h01 : (e ⟨0, by omega⟩).1 < (e ⟨1, by omega⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h21 : (e ⟨w.length - 2, by omega⟩).1 < (e ⟨w.length - 1, by omega⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have : (e ⟨w.length - 1, by omega⟩).1 < L := hs₃_len ▸ (e _).isLt
      have he0_val : (e ⟨0, by omega⟩).1 = 0 := by omega
      have he1_val : (e ⟨1, by omega⟩).1 = 1 := by omega
      have he_m2 : (e ⟨w.length - 2, by omega⟩).1 = L - 2 := by omega
      have he_m1 : (e ⟨w.length - 1, by omega⟩).1 = L - 1 := by omega
      have hs0 : (swapBoth3 L)[e ⟨0, by omega⟩] = 1 := by
        rw [getElem_fin_val_eq _ (by omega) he0_val, getElem_swapBoth3_zero (by omega)]
      have hs1 : (swapBoth3 L)[e ⟨1, by omega⟩] = 0 := by
        rw [getElem_fin_val_eq _ (by omega) he1_val, getElem_swapBoth3_one (by omega)]
      let pos : ℕ → ℕ := fun k ↦
        if hk : k < w.length then liftBothPos L (e ⟨k, hk⟩).1 else L + 5 + k
      have hmono : ∀ k < w.length - 1, pos k < pos (k + 1) := fun k hk ↦ by
        simp only [pos, show k < w.length by omega, show k + 1 < w.length by omega, ↓reduceDIte]
        exact liftBothPos_strictMono hL
          (e.strictMono (Fin.mk_lt_mk.mpr (by omega))) (hs₃_len ▸ (e _).isLt)
      have hmod : ∀ k (hk : k < w.length),
          pos k % 3 = ((swapBoth3 L)[e ⟨k, hk⟩]).1 := fun k hk ↦ by
        simp only [pos, hk, ↓reduceDIte]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [liftBothPos, he0_val, ↓reduceIte, hs0]; rfl
        · rcases eq_or_ne k 1 with rfl | hk1
          · simp only [liftBothPos, he1_val, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hs1]; rfl
          · rcases eq_or_ne k (w.length - 2) with rfl | hk2
            · rw [getElem_fin_val_eq (e ⟨w.length - 2, hk⟩) (by omega) he_m2,
                getElem_swapBoth3_sub2 (by omega)]; dsimp only [liftBothPos]; split_ifs <;> omega
            · rcases eq_or_ne k (w.length - 1) with rfl | hk1'
              · rw [getElem_fin_val_eq (e ⟨w.length - 1, hk⟩) (by omega) he_m1,
                  getElem_swapBoth3_sub1 (by omega)]; dsimp only [liftBothPos]; split_ifs <;> omega
              · have h1k : (e ⟨1, by omega⟩).1 < (e ⟨k, hk⟩).1 :=
                  e.strictMono (Fin.mk_lt_mk.mpr (by omega))
                have hkm2 : (e ⟨k, hk⟩).1 < (e ⟨w.length - 2, by omega⟩).1 :=
                  e.strictMono (Fin.mk_lt_mk.mpr (by omega))
                rw [Fin.getElem_fin, getElem_swapBoth3_mid (by omega) (by omega) (by omega)]
                dsimp only [liftBothPos]; split_ifs <;> omega
      have htele := swap01_pos_bound hw3 hw0 hw1 hw2 e he hs0 hs1 pos hmono hmod
      have hpos0 : pos 0 = 1 := by simp [pos, show 0 < w.length by omega, liftBothPos, he0_val]
      have hpos_last : pos (w.length - 1) = L + 4 := by
        simp only [pos, show w.length - 1 < w.length by omega, ↓reduceDIte, liftBothPos]
        split_ifs <;> omega
      omega

/-- Swapping both the first two and last two entries of `cyclicWord 3 (greedyCyclicLength u)`
preserves avoidance of `u` under the hypotheses of Theorem `\label{thm: 3-letter sequences}`. -/
theorem avoidsSeq_swapBothEnds_cyclicWord {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) :
    AvoidsSeq ([1, 0] ++ ((cyclicWord 3 (greedyCyclicLength u)).drop 2).take
      (greedyCyclicLength u - 4) ++
      [⟨(greedyCyclicLength u - 1) % 3, Nat.mod_lt _ (by omega)⟩,
       ⟨(greedyCyclicLength u - 2) % 3, Nat.mod_lt _ (by omega)⟩]) u := by
  obtain ⟨w, hw3, hiso, hlen_eq, hw0, hw1, hw2⟩ := exists_normFin3' hdist hlen hnd
  rw [AvoidsSeq.congr_right hiso, greedyCyclicLength_congr hiso]
  have hs : ∀ c ≤ 3, 1 ≤ c → ∀ (k : ℕ) (hk : k < u.length)
      (hu_c : u.length - c < u.length) (hw_c : w.length - c < w.length),
      u[u.length - c]'hu_c = u[k]'hk → w[w.length - c]'hw_c = w[k]'(hlen_eq ▸ hk) :=
    fun c _ _ k hk hu_c hw_c hu ↦
      (getElem_congr_idx (congrArg (· - c) hlen_eq) hw_c (hlen_eq ▸ hu_c)).trans (by
        simpa only [Fin.getElem_fin, Fin.val_cast] using
          (hiso.2 ⟨u.length - c, hu_c⟩ ⟨k, hk⟩).mp hu)
  have hend_w : (w[w.length - 3]'(by omega), w[w.length - 2]'(by omega),
      w[w.length - 1]'(by omega)) ∈
      ({(w[0]'(by omega), w[1]'(by omega), w[2]'(by omega)),
        (w[1]'(by omega), w[2]'(by omega), w[0]'(by omega)),
        (w[2]'(by omega), w[0]'(by omega), w[1]'(by omega))} : Set (Fin 3 × Fin 3 × Fin 3)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend ⊢
    rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> [left; right; right] <;> first
      | exact ⟨hs 3 (by omega) (by omega) 0 (by omega) _ _ e1,
          hs 2 (by omega) (by omega) 1 (by omega) _ _ e2,
          hs 1 (by omega) (by omega) 2 (by omega) _ _ e3⟩
      | (left; exact ⟨hs 3 (by omega) (by omega) 1 (by omega) _ _ e1,
          hs 2 (by omega) (by omega) 2 (by omega) _ _ e2,
          hs 1 (by omega) (by omega) 0 (by omega) _ _ e3⟩)
      | (right; exact ⟨hs 3 (by omega) (by omega) 2 (by omega) _ _ e1,
          hs 2 (by omega) (by omega) 0 (by omega) _ _ e2,
          hs 1 (by omega) (by omega) 1 (by omega) _ _ e3⟩)
  apply avoidsSeq_swapBothEnds_norm hw3 hw0 hw1 hw2 hend_w
  rwa [cyclicBackwardCount_congr' hiso.symm, cyclicForwardCount_congr' hiso.symm]

/-! ### 3. Unified Three-Letter Localization and Avoidance for `threeLetterSatSeq` -/

private lemma threeLetterSatSeq_prefix_tail {β : Type*} {u : List β}
    (hL : 3 ≤ greedyCyclicLength u) {M : ℕ} (hM : 3 ≤ M) :
    ∀ d : ℕ, ∃ tail : List ℕ,
      threeLetterSatSeq u (M + d) = threeLetterSatSeq u M ++ tail ∧
      let sM := threeLetterSatSeq u M
      let a := sM[sM.length - 2]'(by rw [length_threeLetterSatSeq u hM]; omega)
      let b := sM[sM.length - 1]'(by rw [length_threeLetterSatSeq u hM]; omega)
      let s := threeLetterSatSeq u (M + d)
      (∀ z ∈ tail, z = a ∨ z = b ∨ M ≤ z) ∧
      (s[s.length - 2]'(by rw [length_threeLetterSatSeq u (by omega)]; omega) = a ∨
        s[s.length - 2]'(by rw [length_threeLetterSatSeq u (by omega)]; omega) = b ∨
        M ≤ s[s.length - 2]'(by rw [length_threeLetterSatSeq u (by omega)]; omega)) ∧
      (s[s.length - 1]'(by rw [length_threeLetterSatSeq u (by omega)]; omega) = a ∨
        s[s.length - 1]'(by rw [length_threeLetterSatSeq u (by omega)]; omega) = b ∨
        M ≤ s[s.length - 1]'(by rw [length_threeLetterSatSeq u (by omega)]; omega)) := by
  intro d; induction d with
  | zero => exact ⟨[], by simp, by simp, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  | succ d ih =>
    obtain ⟨tail, hsplit, htail, hpx, hpy⟩ := ih
    have hMd : 3 ≤ M + d := by omega
    let prev := threeLetterSatSeq u (M + d)
    have hprev_len : 3 ≤ prev.length := by rw [length_threeLetterSatSeq u hMd]; omega
    let x := (prev[prev.length - 2]?).getD 0; let y := (prev[prev.length - 1]?).getD 0
    have hx_eq : x = prev[prev.length - 2]'(by omega) := by
      simp [x, List.getElem?_eq_getElem (by omega : prev.length - 2 < prev.length)]
    have hy_eq : y = prev[prev.length - 1]'(by omega) := by
      simp [y, List.getElem?_eq_getElem (by omega : prev.length - 1 < prev.length)]
    let new := ((cyclicWord 3 (greedyCyclicLength u)).drop 2).map (threeLetterSubst x y (M + d))
    have hsucc : threeLetterSatSeq u (M + (d + 1)) = prev ++ new := by
      rw [show M + (d + 1) = (M + d) + 1 by omega, threeLetterSatSeq_succ u hMd]
    have hnew_mem : ∀ z ∈ new, z = x ∨ z = y ∨ M ≤ z := fun z hz ↦ by
      rw [List.mem_map] at hz; obtain ⟨t, _, rfl⟩ := hz; fin_cases t <;> simp
    let sM := threeLetterSatSeq u M
    have hsM : 3 ≤ sM.length := by rw [length_threeLetterSatSeq u hM]; omega
    have hgood : ∀ z, z = x ∨ z = y ∨ M ≤ z →
        z = sM[sM.length - 2]'(by omega) ∨ z = sM[sM.length - 1]'(by omega) ∨ M ≤ z :=
      fun z hz ↦ by
        rcases hz with rfl | rfl | hz <;>
          first | rwa [hx_eq] | rwa [hy_eq] | exact Or.inr (Or.inr hz)
    have hnew_pos : 1 ≤ new.length := by simp [new]; omega
    have hs_len : (threeLetterSatSeq u (M + (d + 1))).length = prev.length + new.length := by
      rw [hsucc, List.length_append]
    have hlast1 : (threeLetterSatSeq u (M + (d + 1)))[
        (threeLetterSatSeq u (M + (d + 1))).length - 1]'(by omega) ∈ new := by
      rw [getElem_eq_of_eq hsucc _ (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]; exact List.getElem_mem _
    have hlast2 : (threeLetterSatSeq u (M + (d + 1)))[
        (threeLetterSatSeq u (M + (d + 1))).length - 2]'(by omega) = y ∨
        (threeLetterSatSeq u (M + (d + 1)))[
          (threeLetterSatSeq u (M + (d + 1))).length - 2]'(by omega) ∈ new := by
      by_cases hn1 : new.length = 1
      · left; rw [getElem_eq_of_eq hsucc _ (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega), hy_eq]; congr 1; omega
      · right; rw [getElem_eq_of_eq hsucc _ (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]; exact List.getElem_mem _
    refine ⟨tail ++ new, by rw [hsucc, ← List.append_assoc, ← hsplit], fun z hz ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hz with ht | hn <;>
        first | exact htail z ht | exact hgood z (hnew_mem z hn)
    · rcases hlast2 with hy' | hn' <;>
        [exact hgood _ (Or.inr (Or.inl hy')); exact hgood _ (hnew_mem _ hn')]
    · exact hgood _ (hnew_mem _ hlast1)

private lemma strictMono_fin_of_lt_succ {m : ℕ} {g : Fin m → ℕ}
    (hsucc : ∀ k (hk : k + 1 < m), g ⟨k, by omega⟩ < g ⟨k + 1, hk⟩) : StrictMono g := by
  have hstep : ∀ d k (hk : k + d + 1 < m), g ⟨k, by omega⟩ < g ⟨k + d + 1, hk⟩ := fun d ↦ by
    induction d with
    | zero => intro k hk; exact hsucc k hk
    | succ d ih => intro k hk; exact lt_trans (ih k (by omega)) (hsucc (k + d + 1) (by omega))
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : a < b := hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab')
  have hlt : a + d + 1 < m := by omega
  have hbe : (⟨b, hb⟩ : Fin m) = ⟨a + d + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
  exact hbe ▸ hstep d a hlt

private lemma localize_front3 {m : ℕ} (hm : 3 ≤ m) {s : List ℕ} {pStart x y : ℕ}
    (hp2 : pStart + 2 ≤ s.length) (hs0 : s[pStart]'(by omega) = x)
    (hs1 : s[pStart + 1]'(by omega) = y) (e : Fin m ↪o Fin s.length)
    (h01s : s[e ⟨0, by omega⟩] ≠ s[e ⟨1, by omega⟩])
    (h02s : s[e ⟨0, by omega⟩] ≠ s[e ⟨2, by omega⟩])
    (h12s : s[e ⟨1, by omega⟩] ≠ s[e ⟨2, by omega⟩])
    (hP : ∀ i : Fin m, (e i).1 < pStart → s[e i] = x ∨ s[e i] = y) :
    ∃ (fs : Bool) (p₀ p₁ : ℕ), pStart ≤ p₀ ∧ p₀ < p₁ ∧ p₁ < (e ⟨2, by omega⟩).1 ∧
      (fs = true → p₀ = pStart ∧ p₁ = pStart + 1 ∧
        s[e ⟨0, by omega⟩] = y ∧ s[e ⟨1, by omega⟩] = x) ∧
      (fs = false → ∃ (hp₀ : p₀ < s.length) (hp₁ : p₁ < s.length),
        s[p₀]'hp₀ = s[e ⟨0, by omega⟩] ∧ s[p₁]'hp₁ = s[e ⟨1, by omega⟩]) := by
  have he01 : (e ⟨0, by omega⟩).1 < (e ⟨1, by omega⟩).1 :=
    e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have he12 : (e ⟨1, by omega⟩).1 < (e ⟨2, by omega⟩).1 :=
    e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  by_cases h0P : pStart ≤ (e ⟨0, by omega⟩).1
  · exact ⟨false, _, _, h0P, he01, he12, by simp, fun _ ↦ ⟨(e _).isLt, (e _).isLt, rfl, rfl⟩⟩
  · have h0xy := hP ⟨0, by omega⟩ (Nat.lt_of_not_ge h0P)
    by_cases h1P : pStart + 2 ≤ (e ⟨1, by omega⟩).1
    · rcases h0xy with h0 | h0
      · exact ⟨false, pStart, _, le_rfl, by omega, he12, by simp,
          fun _ ↦ ⟨by omega, (e _).isLt, hs0.trans h0.symm, rfl⟩⟩
      · exact ⟨false, pStart + 1, _, by omega, by omega, he12, by simp,
          fun _ ↦ ⟨by omega, (e _).isLt, hs1.trans h0.symm, rfl⟩⟩
    · by_cases h1_eq1 : (e ⟨1, by omega⟩).1 = pStart + 1
      · have hs_e1 : s[e ⟨1, by omega⟩] = y := (getElem_fin_val_eq _ (by omega) h1_eq1).trans hs1
        have h0x := h0xy.elim id (fun h ↦ absurd (h.trans hs_e1.symm) h01s)
        exact ⟨false, pStart, pStart + 1, le_rfl, by omega, by omega, by simp,
          fun _ ↦ ⟨by omega, by omega, hs0.trans h0x.symm, hs1.trans hs_e1.symm⟩⟩
      · by_cases h1_eq0 : (e ⟨1, by omega⟩).1 = pStart
        · have hs_e1 : s[e ⟨1, by omega⟩] = x := (getElem_fin_val_eq _ (by omega) h1_eq0).trans hs0
          have h0y := h0xy.elim (fun h ↦ absurd (h.trans hs_e1.symm) h01s) id
          have h2_ge : pStart + 2 ≤ (e ⟨2, by omega⟩).1 := by
            by_contra hlt2
            exact h02s (h0y.trans ((getElem_fin_val_eq _ (by omega) (by omega)).trans hs1).symm)
          exact ⟨true, pStart, pStart + 1, le_rfl, by omega, by omega,
            fun _ ↦ ⟨rfl, rfl, h0y, hs_e1⟩, by simp⟩
        · have h1xy := hP ⟨1, by omega⟩ (by omega)
          have h2_ne_xy : s[e ⟨2, by omega⟩] ≠ x ∧ s[e ⟨2, by omega⟩] ≠ y := by
            rcases h0xy with h0 | h0 <;> rcases h1xy with h1 | h1 <;> first
              | exact absurd (h0.trans h1.symm) h01s
              | exact ⟨fun h2 ↦ h02s (h0.trans h2.symm), fun h2 ↦ h12s (h1.trans h2.symm)⟩
              | exact ⟨fun h2 ↦ h12s (h1.trans h2.symm), fun h2 ↦ h02s (h0.trans h2.symm)⟩
          have h2_ge : pStart + 2 ≤ (e ⟨2, by omega⟩).1 := by
            by_contra hlt2; by_cases h2P : (e ⟨2, by omega⟩).1 < pStart
            · rcases hP ⟨2, by omega⟩ h2P with h | h <;> [exact h2_ne_xy.1 h; exact h2_ne_xy.2 h]
            · by_cases h20 : (e ⟨2, by omega⟩).1 = pStart
              · exact h2_ne_xy.1 ((getElem_fin_val_eq _ (by omega) h20).trans hs0)
              · exact h2_ne_xy.2 ((getElem_fin_val_eq _ (by omega) (by omega)).trans hs1)
          rcases h0xy with h0x | h0y
          · have h1y := h1xy.elim (fun h ↦ absurd (h0x.trans h.symm) h01s) id
            exact ⟨false, pStart, pStart + 1, le_rfl, by omega, by omega, by simp,
              fun _ ↦ ⟨by omega, by omega, hs0.trans h0x.symm, hs1.trans h1y.symm⟩⟩
          · have h1x := h1xy.elim id (fun h ↦ absurd (h0y.trans h.symm) h01s)
            exact ⟨true, pStart, pStart + 1, le_rfl, by omega, by omega,
              fun _ ↦ ⟨rfl, rfl, h0y, h1x⟩, by simp⟩

private lemma localize_back3 {m : ℕ} (hm : 3 ≤ m) {s : List ℕ} {pEnd aB bB : ℕ}
    (hp2 : 2 ≤ pEnd) (hpEnd : pEnd ≤ s.length) (hsL2 : s[pEnd - 2]'(by omega) = aB)
    (hsL1 : s[pEnd - 1]'(by omega) = bB) (e : Fin m ↪o Fin s.length)
    (h32s : s[e ⟨m - 3, by omega⟩] ≠ s[e ⟨m - 2, by omega⟩])
    (h31s : s[e ⟨m - 3, by omega⟩] ≠ s[e ⟨m - 1, by omega⟩])
    (h21s : s[e ⟨m - 2, by omega⟩] ≠ s[e ⟨m - 1, by omega⟩])
    (htail : ∀ i : Fin m, pEnd ≤ (e i).1 → s[e i] = aB ∨ s[e i] = bB) :
    ∃ (bs : Bool) (q₁ q₂ : ℕ), (e ⟨m - 3, by omega⟩).1 < q₁ ∧ q₁ < q₂ ∧ q₂ < pEnd ∧
      (bs = true → q₁ = pEnd - 2 ∧ q₂ = pEnd - 1 ∧
        s[e ⟨m - 2, by omega⟩] = bB ∧ s[e ⟨m - 1, by omega⟩] = aB) ∧
      (bs = false → ∃ (hq₁ : q₁ < s.length) (hq₂ : q₂ < s.length),
        s[q₁]'hq₁ = s[e ⟨m - 2, by omega⟩] ∧ s[q₂]'hq₂ = s[e ⟨m - 1, by omega⟩]) := by
  have he32 : (e ⟨m - 3, by omega⟩).1 < (e ⟨m - 2, by omega⟩).1 :=
    e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have he21 : (e ⟨m - 2, by omega⟩).1 < (e ⟨m - 1, by omega⟩).1 :=
    e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  by_cases h1lt : (e ⟨m - 1, by omega⟩).1 < pEnd
  · exact ⟨false, _, _, he32, he21, h1lt, by simp, fun _ ↦ ⟨(e _).isLt, (e _).isLt, rfl, rfl⟩⟩
  · have h1ab := htail ⟨m - 1, by omega⟩ (Nat.le_of_not_lt h1lt)
    by_cases h2lt : (e ⟨m - 2, by omega⟩).1 < pEnd - 2
    · rcases h1ab with h1 | h1
      · exact ⟨false, _, pEnd - 2, he32, by omega, by omega, by simp,
          fun _ ↦ ⟨(e _).isLt, by omega, rfl, hsL2.trans h1.symm⟩⟩
      · exact ⟨false, _, pEnd - 1, he32, by omega, by omega, by simp,
          fun _ ↦ ⟨(e _).isLt, by omega, rfl, hsL1.trans h1.symm⟩⟩
    · by_cases h2_eq2 : (e ⟨m - 2, by omega⟩).1 = pEnd - 2
      · have hs_e2 : s[e ⟨m - 2, by omega⟩] = aB :=
          (getElem_fin_val_eq _ (by omega) h2_eq2).trans hsL2
        have h1b := h1ab.elim (fun h ↦ absurd (hs_e2.trans h.symm) h21s) id
        exact ⟨false, pEnd - 2, pEnd - 1, by omega, by omega, by omega, by simp,
          fun _ ↦ ⟨by omega, by omega, hsL2.trans hs_e2.symm, hsL1.trans h1b.symm⟩⟩
      · by_cases h2_eq1 : (e ⟨m - 2, by omega⟩).1 = pEnd - 1
        · have hs_e2 : s[e ⟨m - 2, by omega⟩] = bB :=
            (getElem_fin_val_eq _ (by omega) h2_eq1).trans hsL1
          have h1a := h1ab.elim id (fun h ↦ absurd (hs_e2.trans h.symm) h21s)
          have h3_lt : (e ⟨m - 3, by omega⟩).1 < pEnd - 2 := by
            by_contra hge
            exact h31s (((getElem_fin_val_eq _ (by omega) (by omega)).trans hsL2).trans h1a.symm)
          exact ⟨true, pEnd - 2, pEnd - 1, h3_lt, by omega, by omega,
            fun _ ↦ ⟨rfl, rfl, hs_e2, h1a⟩, by simp⟩
        · have h2ab := htail ⟨m - 2, by omega⟩ (by omega)
          have h3_ne_ab : s[e ⟨m - 3, by omega⟩] ≠ aB ∧ s[e ⟨m - 3, by omega⟩] ≠ bB := by
            rcases h2ab with h2 | h2 <;> rcases h1ab with h1 | h1 <;> first
              | exact absurd (h2.trans h1.symm) h21s
              | exact ⟨fun h3 ↦ h32s (h3.trans h2.symm), fun h3 ↦ h31s (h3.trans h1.symm)⟩
              | exact ⟨fun h3 ↦ h31s (h3.trans h1.symm), fun h3 ↦ h32s (h3.trans h2.symm)⟩
          have h3_lt : (e ⟨m - 3, by omega⟩).1 < pEnd - 2 := by
            by_contra hge; by_cases h3R : pEnd ≤ (e ⟨m - 3, by omega⟩).1
            · rcases htail ⟨m - 3, by omega⟩ h3R with h | h <;>
                [exact h3_ne_ab.1 h; exact h3_ne_ab.2 h]
            · by_cases h32 : (e ⟨m - 3, by omega⟩).1 = pEnd - 2
              · exact h3_ne_ab.1 ((getElem_fin_val_eq _ (by omega) h32).trans hsL2)
              · exact h3_ne_ab.2 ((getElem_fin_val_eq _ (by omega) (by omega)).trans hsL1)
          rcases h2ab with h2a | h2b
          · have h1b := h1ab.elim (fun h ↦ absurd (h2a.trans h.symm) h21s) id
            exact ⟨false, pEnd - 2, pEnd - 1, h3_lt, by omega, by omega, by simp,
              fun _ ↦ ⟨by omega, by omega, hsL2.trans h2a.symm, hsL1.trans h1b.symm⟩⟩
          · have h1a := h1ab.elim id (fun h ↦ absurd (h2b.trans h.symm) h21s)
            exact ⟨true, pEnd - 2, pEnd - 1, h3_lt, by omega, by omega,
              fun _ ↦ ⟨rfl, rfl, h2b, h1a⟩, by simp⟩

private lemma prefix_block_suffix_contra {m L P_len : ℕ} (hm : 6 ≤ m) (hL : 5 ≤ L)
    {x y z : ℕ} {s : List ℕ} (hs_len : P_len + L ≤ s.length)
    (hB_at : ∀ i (hi : i < L), s[P_len + i]'(by omega) =
      threeLetterSubst x y z ⟨i % 3, Nat.mod_lt i (by omega)⟩)
    (e : Fin m ↪o Fin s.length) {fs bs : Bool} {p₀ p₁ q₁ q₂ : ℕ}
    (hp₀_ge : P_len ≤ p₀) (hp₀₁ : p₀ < p₁) (hp₁₂ : p₁ < (e ⟨2, by omega⟩).1)
    (hfs_true : fs = true → p₀ = P_len ∧ p₁ = P_len + 1 ∧
      s[e ⟨0, by omega⟩] = y ∧ s[e ⟨1, by omega⟩] = x)
    (hfs_false : fs = false → ∃ (hp₀ : p₀ < s.length) (hp₁ : p₁ < s.length),
      s[p₀]'hp₀ = s[e ⟨0, by omega⟩] ∧ s[p₁]'hp₁ = s[e ⟨1, by omega⟩])
    (hq₁_gt : (e ⟨m - 3, by omega⟩).1 < q₁) (hq₁₂ : q₁ < q₂) (hq₂_lt : q₂ < P_len + L)
    (hbs_true : bs = true → q₁ = P_len + L - 2 ∧ q₂ = P_len + L - 1 ∧
      s[e ⟨m - 2, by omega⟩] = threeLetterSubst x y z ⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
      s[e ⟨m - 1, by omega⟩] = threeLetterSubst x y z ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩)
    (hbs_false : bs = false → ∃ (hq₁ : q₁ < s.length) (hq₂ : q₂ < s.length),
      s[q₁]'hq₁ = s[e ⟨m - 2, by omega⟩] ∧ s[q₂]'hq₂ = s[e ⟨m - 1, by omega⟩])
    (W : List (Fin 3)) (hW_len : W.length = L)
    (hW_at : ∀ idx (hidx : idx < W.length),
      ((fs = false ∧ idx < L - 2) ∨ (bs = false ∧ 2 ≤ idx) ∨ (2 ≤ idx ∧ idx < L - 2)) →
      W[idx]'hidx = ⟨idx % 3, Nat.mod_lt idx (by omega)⟩)
    (hW_front : fs = true → 0 < W.length ∧ 1 < W.length ∧
      (∀ (h0 : 0 < W.length) (h1 : 1 < W.length), W[0]'h0 = 1 ∧ W[1]'h1 = 0))
    (hW_back : bs = true → L - 2 < W.length ∧ L - 1 < W.length ∧
      (∀ (h2 : L - 2 < W.length) (h1 : L - 1 < W.length),
        W[L - 2]'h2 = ⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
        W[L - 1]'h1 = ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩)) :
    ∃ f : Fin m ↪o Fin W.length, ∀ k : Fin m, threeLetterSubst x y z (W[f k]) = s[e k] := by
  let σ := threeLetterSubst x y z
  have h2_le_m3 : (e ⟨2, by omega⟩).1 ≤ (e ⟨m - 3, by omega⟩).1 :=
    e.monotone (Fin.mk_le_mk.mpr (by omega))
  let posFn : Fin m → ℕ := fun k ↦
    if k.1 = 0 then p₀ else if k.1 = 1 then p₁
    else if k.1 = m - 2 then q₁ else if k.1 = m - 1 then q₂ else (e k).1
  have hpos_bounds : ∀ k : Fin m, P_len ≤ posFn k ∧ posFn k < P_len + L := fun k ↦ by
    dsimp only [posFn]; split_ifs
    · exact ⟨hp₀_ge, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hq₂_lt⟩
    · have h2k : (e ⟨2, by omega⟩).1 ≤ (e k).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
      have hkm3 : (e k).1 ≤ (e ⟨m - 3, by omega⟩).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
      omega
  let f : Fin m → Fin W.length := fun k ↦
    ⟨posFn k - P_len, by rw [hW_len]; have := hpos_bounds k; omega⟩
  have hf_strict : StrictMono f := strictMono_fin_of_lt_succ fun k hk ↦ by
    change posFn ⟨k, by omega⟩ - P_len < posFn ⟨k + 1, hk⟩ - P_len
    have hlo := (hpos_bounds ⟨k, by omega⟩).1
    have hlt_pos : posFn ⟨k, by omega⟩ < posFn ⟨k + 1, hk⟩ := by
      dsimp only [posFn]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hp₀₁]
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp [show (2 : ℕ) ≠ m - 2 by omega, show (2 : ℕ) ≠ m - 1 by omega]
          have h2 : (e ⟨2, by omega⟩).1 = (e ⟨1 + 1, hk⟩).1 := by congr 1
          omega
        · rcases eq_or_ne k (m - 3) with rfl | hk3
          · have hadd : m - 3 + 1 = m - 2 := by omega
            simp [hadd, show m - 3 ≠ 0 by omega, show m - 3 ≠ 1 by omega,
              show m - 3 ≠ m - 2 by omega, show m - 3 ≠ m - 1 by omega,
              show m - 2 ≠ 0 by omega, show m - 2 ≠ 1 by omega, hq₁_gt]
          · rcases eq_or_ne k (m - 2) with rfl | hk2
            · have hadd : m - 2 + 1 = m - 1 := by omega
              simp [hadd, show m - 2 ≠ 0 by omega, show m - 2 ≠ 1 by omega,
                show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
                show m - 1 ≠ m - 2 by omega, hq₁₂]
            · simp only [hk0, hk1, hk2, show k ≠ m - 1 by omega, show k + 1 ≠ 0 by omega,
                show k + 1 ≠ 1 by omega, show k + 1 ≠ m - 2 by omega, show k + 1 ≠ m - 1 by omega,
                ↓reduceIte]
              exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    omega
  have hf_val_mod : ∀ (k : Fin m) (hcond :
      (fs = false ∧ (f k).1 < L - 2) ∨ (bs = false ∧ 2 ≤ (f k).1) ∨
      (2 ≤ (f k).1 ∧ (f k).1 < L - 2)),
      σ (W[f k]) = s[posFn k]'(by have := (hpos_bounds k).2; omega) := fun k hcond ↦ by
    rw [Fin.getElem_fin, hW_at (f k).1 (f k).isLt hcond]
    have hadd : P_len + (f k).1 = posFn k := by
      change P_len + (posFn k - P_len) = posFn k; have := (hpos_bounds k).1; omega
    exact (hB_at (f k).1 (hW_len ▸ (f k).isLt)).symm.trans (getElem_congr_idx hadd _ _)
  have hk_eq : ∀ (k : Fin m) (j : ℕ) (hj : j < m), k.1 = j → s[e ⟨j, hj⟩] = s[e k] :=
    fun k j hj hkj ↦ congrArg (fun i ↦ s[e i]) (Fin.ext hkj.symm)
  refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun k ↦ ?_⟩
  change σ (W[f k]) = s[e k]
  by_cases hk0 : k.1 = 0
  · by_cases hfs : fs = false
    · obtain ⟨hp₀, _, hsp₀, _⟩ := hfs_false hfs
      have hpos : posFn k = p₀ := by dsimp only [posFn]; split_ifs; omega
      exact (hf_val_mod k (Or.inl ⟨hfs, by simp only [f, hpos]; omega⟩)).trans
        ((getElem_congr_idx hpos _ hp₀).trans (hsp₀.trans (hk_eq k 0 _ hk0)))
    · have hfs' := Bool.eq_true_of_not_eq_false hfs
      obtain ⟨rfl, _, h0y, _⟩ := hfs_true hfs'; obtain ⟨hW0, hW1, hWf⟩ := hW_front hfs'
      rw [getElem_fin_val_eq (f k) hW0 (by dsimp only [f, posFn]; split_ifs; omega),
        (hWf hW0 hW1).1]
      dsimp only [σ]; rw [threeLetterSubst_one, ← h0y, hk_eq k 0 _ hk0]
  · by_cases hk1 : k.1 = 1
    · by_cases hfs : fs = false
      · obtain ⟨_, hp₁, _, hsp₁⟩ := hfs_false hfs
        have hpos : posFn k = p₁ := by dsimp only [posFn]; split_ifs; omega
        exact (hf_val_mod k (Or.inl ⟨hfs, by simp only [f, hpos]; omega⟩)).trans
          ((getElem_congr_idx hpos _ hp₁).trans (hsp₁.trans (hk_eq k 1 _ hk1)))
      · have hfs' := Bool.eq_true_of_not_eq_false hfs
        obtain ⟨_, rfl, _, h1x⟩ := hfs_true hfs'; obtain ⟨hW0, hW1, hWf⟩ := hW_front hfs'
        rw [getElem_fin_val_eq (f k) hW1 (by dsimp only [f, posFn]; split_ifs; omega),
          (hWf hW0 hW1).2]
        dsimp only [σ]; rw [threeLetterSubst_zero, ← h1x, hk_eq k 1 _ hk1]
    · by_cases hkm2 : k.1 = m - 2
      · by_cases hbs : bs = false
        · obtain ⟨hq₁, _, hsq₁, _⟩ := hbs_false hbs
          have hpos : posFn k = q₁ := by dsimp only [posFn]; split_ifs; omega
          exact (hf_val_mod k (Or.inr (Or.inl ⟨hbs, by simp only [f, hpos]; omega⟩))).trans
            ((getElem_congr_idx hpos _ hq₁).trans (hsq₁.trans (hk_eq k (m - 2) _ hkm2)))
        · have hbs' := Bool.eq_true_of_not_eq_false hbs
          obtain ⟨rfl, _, h2b, _⟩ := hbs_true hbs'; obtain ⟨hW2, hW1, hWb⟩ := hW_back hbs'
          rw [getElem_fin_val_eq (f k) hW2 (by dsimp only [f, posFn]; split_ifs; omega),
            (hWb hW2 hW1).1]
          exact h2b.symm.trans (hk_eq k (m - 2) _ hkm2)
      · by_cases hkm1 : k.1 = m - 1
        · by_cases hbs : bs = false
          · obtain ⟨_, hq₂, _, hsq₂⟩ := hbs_false hbs
            have hpos : posFn k = q₂ := by dsimp only [posFn]; split_ifs; omega
            exact (hf_val_mod k (Or.inr (Or.inl ⟨hbs, by simp only [f, hpos]; omega⟩))).trans
              ((getElem_congr_idx hpos _ hq₂).trans (hsq₂.trans (hk_eq k (m - 1) _ hkm1)))
          · have hbs' := Bool.eq_true_of_not_eq_false hbs
            obtain ⟨_, rfl, _, h1a⟩ := hbs_true hbs'; obtain ⟨hW2, hW1, hWb⟩ := hW_back hbs'
            rw [getElem_fin_val_eq (f k) hW1 (by dsimp only [f, posFn]; split_ifs; omega),
              (hWb hW2 hW1).2]
            exact h1a.symm.trans (hk_eq k (m - 1) _ hkm1)
        · have hpos : posFn k = (e k).1 := by dsimp only [posFn]; split_ifs; omega
          have h2k : (e ⟨2, by omega⟩).1 ≤ (e k).1 := e.monotone (Fin.mk_le_mk.mpr (by omega))
          have hkm3 : (e k).1 ≤ (e ⟨m - 3, by omega⟩).1 :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          rw [hf_val_mod k (Or.inr (Or.inr ⟨by simp only [f, hpos]; omega,
            by simp only [f, hpos]; omega⟩)), Fin.getElem_fin]
          exact getElem_congr_idx hpos _ (e k).isLt

private lemma false_of_avoids_and_embed {β : Type*} {u : List β} {W : List (Fin 3)}
    {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {s : List ℕ} (e : Fin u.length ↪o Fin s.length)
    (he : ∀ i j : Fin u.length, u[i] = u[j] ↔ s[e i] = s[e j]) (hW_av : AvoidsSeq W u)
    (hmap : ∃ f : Fin u.length ↪o Fin W.length,
      ∀ k : Fin u.length, threeLetterSubst x y z (W[f k]) = s[e k]) : False := by
  obtain ⟨f, hf_val⟩ := hmap
  apply hW_av; rw [containsSeqCopy_iff_exists_orderEmbedding]; refine ⟨f, fun i j ↦ ?_⟩
  have hσ : Function.Injective (threeLetterSubst x y z) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (by simpa using hab) hxy |
        exact absurd (by simpa using hab) hxz | exact absurd (by simpa using hab) hyz |
        exact absurd (by simpa using hab.symm) hxy | exact absurd (by simpa using hab.symm) hxz |
        exact absurd (by simpa using hab.symm) hyz
  rw [he i j, ← hf_val i, ← hf_val j]; exact ⟨fun h ↦ hσ h, fun h ↦ congrArg _ h⟩

private lemma avoidsSeq_of_copy_in_prefix_block_suffix {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u)
    {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (P tail s : List ℕ)
    (hs_eq : s = P ++ (cyclicWord 3 (greedyCyclicLength u)).map (threeLetterSubst x y z) ++ tail)
    (e : Fin u.length ↪o Fin s.length)
    (he : ∀ i j : Fin u.length, u[i] = u[j] ↔ s[e i] = s[e j])
    (hP : ∀ i : Fin u.length, (e i).1 < P.length → s[e i] = x ∨ s[e i] = y)
    (htail : ∀ i : Fin u.length, P.length + greedyCyclicLength u ≤ (e i).1 →
      s[e i] = threeLetterSubst x y z ⟨(greedyCyclicLength u - 2) % 3, Nat.mod_lt _ (by omega)⟩ ∨
      s[e i] = threeLetterSubst x y z ⟨(greedyCyclicLength u - 1) % 3, Nat.mod_lt _ (by omega)⟩) :
    False := by
  obtain ⟨hu6, _, hL5⟩ :=
    isSeqStronglyIrreducible_of_threeLetter_cyclicEnds hdist hlen hnd hend hf01
  let L := greedyCyclicLength u; let σ := threeLetterSubst x y z
  have hs_len : s.length = P.length + L + tail.length := by rw [hs_eq]; simp [L, Nat.add_assoc]
  have hB_at : ∀ i (hi : i < L),
      s[P.length + i]'(by omega) = σ ⟨i % 3, Nat.mod_lt i (by omega)⟩ := fun i hi ↦ by
    have h1 : (P ++ (cyclicWord 3 L).map σ ++ tail)[P.length + i]'(by simp; omega) =
        (P ++ (cyclicWord 3 L).map σ)[P.length + i]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    have h2 : (P ++ (cyclicWord 3 L).map σ)[P.length + i]'(by simp; omega) =
        ((cyclicWord 3 L).map σ)[i]'(by simp; omega) :=
      (List.getElem_append_right (Nat.le_add_right P.length i)).trans
        (getElem_congr_idx (Nat.add_sub_cancel_left P.length i) _ _)
    rw [getElem_eq_of_eq hs_eq (by omega) (by simp; omega), h1, h2,
      List.getElem_map, getElem_cyclicWord]
  have hs0 : s[P.length]'(by omega) = x := by simpa [σ, Nat.add_zero] using hB_at 0 (by omega)
  have hs1 : s[P.length + 1]'(by omega) = y := by simpa [σ] using hB_at 1 (by omega)
  let aB := σ ⟨(L - 2) % 3, Nat.mod_lt _ (by omega)⟩
  let bB := σ ⟨(L - 1) % 3, Nat.mod_lt _ (by omega)⟩
  have hsL2 : s[P.length + L - 2]'(by omega) = aB := by
    simpa [Nat.add_sub_assoc (by omega : 2 ≤ L)] using hB_at (L - 2) (by omega)
  have hsL1 : s[P.length + L - 1]'(by omega) = bB := by
    simpa [Nat.add_sub_assoc (by omega : 1 ≤ L)] using hB_at (L - 1) (by omega)
  have hnd_val : [s[e ⟨0, by omega⟩], s[e ⟨1, by omega⟩], s[e ⟨2, by omega⟩]].Nodup := by
    obtain ⟨h01, h02, h12⟩ := nodup_three_iff'.mp hnd; rw [nodup_three_iff']
    exact ⟨fun h ↦ h01 ((he _ _).mpr h), fun h ↦ h02 ((he _ _).mpr h), fun h ↦ h12 ((he _ _).mpr h)⟩
  have hnd_end : [s[e ⟨u.length - 3, by omega⟩], s[e ⟨u.length - 2, by omega⟩],
      s[e ⟨u.length - 1, by omega⟩]].Nodup := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hend
    have hnd_u : [u[u.length - 3]'(by omega), u[u.length - 2]'(by omega),
        u[u.length - 1]'(by omega)].Nodup := by
      obtain ⟨h01, h02, h12⟩ := nodup_three_iff'.mp hnd
      rcases hend with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
        rw [e1, e2, e3, nodup_three_iff'] <;> exact ⟨by tauto, by tauto, by tauto⟩
    obtain ⟨ha1, ha2, ha3⟩ := nodup_three_iff'.mp hnd_u; rw [nodup_three_iff']
    exact ⟨fun h ↦ ha1 ((he _ _).mpr h), fun h ↦ ha2 ((he _ _).mpr h), fun h ↦ ha3 ((he _ _).mpr h)⟩
  obtain ⟨h01s, h02s, h12s⟩ := nodup_three_iff'.mp hnd_val
  obtain ⟨h32s, h31s, h21s⟩ := nodup_three_iff'.mp hnd_end
  obtain ⟨fs, p₀, p₁, hp₀_ge, hp₀₁, hp₁₂, hfs_true, hfs_false⟩ :=
    localize_front3 (by omega) (by omega) hs0 hs1 e h01s h02s h12s hP
  obtain ⟨bs, q₁, q₂, hq₁_gt, hq₁₂, hq₂_lt, hbs_true, hbs_false⟩ :=
    localize_back3 (by omega) (by omega) (by omega) hsL2 hsL1 e h32s h31s h21s htail
  cases fs <;> cases bs
  · have h := (avoidsSeq_cyclicWordNat_iff (List.ne_nil_of_length_pos (by omega)) L).mpr le_rfl
    rw [hdist] at h
    exact false_of_avoids_and_embed hxy hxz hyz e he
      ((AvoidsSeq.congr_left (isSeqIso_cyclicWord_cyclicWordNat 3 L)).mpr h)
      (prefix_block_suffix_contra (m := u.length) (L := L) (P_len := P.length) hu6 hL5
        (by omega) hB_at e hp₀_ge hp₀₁ hp₁₂ Bool.noConfusion hfs_false
        hq₁_gt hq₁₂ hq₂_lt Bool.noConfusion hbs_false (cyclicWord 3 L)
        (length_cyclicWord 3 L) (fun idx hidx _ ↦ by simp [getElem_cyclicWord])
        Bool.noConfusion Bool.noConfusion)
  · exact false_of_avoids_and_embed hxy hxz hyz e he
      (avoidsSeq_swapLastTwo_cyclicWord hdist hlen hnd hend (by omega))
      (prefix_block_suffix_contra (m := u.length) (L := L) (P_len := P.length) hu6 hL5
        (by omega) hB_at e hp₀_ge hp₀₁ hp₁₂ Bool.noConfusion hfs_false
        hq₁_gt hq₁₂ hq₂_lt hbs_true Bool.noConfusion (swapBack3 L) (length_swapBack3 (by omega))
        (fun idx _ hc ↦ by
          rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
            first | exact getElem_swapBack3_lt (by omega) h | exact Bool.noConfusion h)
        Bool.noConfusion (fun _ ↦ ⟨by rw [length_swapBack3 (by omega)]; omega,
          by rw [length_swapBack3 (by omega)]; omega,
          fun _ _ ↦ ⟨getElem_swapBack3_sub2 (by omega), getElem_swapBack3_sub1 (by omega)⟩⟩))
  · exact false_of_avoids_and_embed hxy hxz hyz e he
      (avoidsSeq_swapFirstTwo_cyclicWord hdist hlen hnd (by omega))
      (prefix_block_suffix_contra (m := u.length) (L := L) (P_len := P.length) hu6 hL5
        (by omega) hB_at e hp₀_ge hp₀₁ hp₁₂ hfs_true Bool.noConfusion
        hq₁_gt hq₁₂ hq₂_lt Bool.noConfusion hbs_false (swapFront3 L) (length_swapFront3 (by omega))
        (fun idx hidx hc ↦ by
          rcases hc with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
            first | exact Bool.noConfusion h | exact getElem_swapFront3_ge2 h hidx)
        (fun _ ↦ ⟨by rw [length_swapFront3 (by omega)]; omega,
          by rw [length_swapFront3 (by omega)]; omega,
          fun _ _ ↦ ⟨getElem_swapFront3_zero (by omega), getElem_swapFront3_one (by omega)⟩⟩)
        Bool.noConfusion)
  · exact false_of_avoids_and_embed hxy hxz hyz e he
      (avoidsSeq_swapBothEnds_cyclicWord hdist hlen hnd hend hf01)
      (prefix_block_suffix_contra (m := u.length) (L := L) (P_len := P.length) hu6 hL5
        (by omega) hB_at e hp₀_ge hp₀₁ hp₁₂ hfs_true Bool.noConfusion
        hq₁_gt hq₁₂ hq₂_lt hbs_true Bool.noConfusion (swapBoth3 L) (length_swapBoth3 (by omega))
        (fun idx _ hc ↦ by
          rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩ <;>
            first | exact Bool.noConfusion h | exact getElem_swapBoth3_mid (by omega) h1 h2)
        (fun _ ↦ ⟨by rw [length_swapBoth3 (by omega)]; omega,
          by rw [length_swapBoth3 (by omega)]; omega,
          fun _ _ ↦ ⟨getElem_swapBoth3_zero (by omega), getElem_swapBoth3_one (by omega)⟩⟩)
        (fun _ ↦ ⟨by rw [length_swapBoth3 (by omega)]; omega,
          by rw [length_swapBoth3 (by omega)]; omega,
          fun _ _ ↦ ⟨getElem_swapBoth3_sub2 (by omega), getElem_swapBoth3_sub1 (by omega)⟩⟩))

private lemma threeLetterSubst_mem_three (x y z : ℕ) (t : Fin 3) :
    threeLetterSubst x y z t = x ∨ threeLetterSubst x y z t = y ∨
      threeLetterSubst x y z t = z := by fin_cases t <;> simp

private lemma threeLetterSatSeq_end_eq {β : Type*} {u : List β} {P B : List ℕ}
    {x y z c : ℕ} (hL : 3 ≤ greedyCyclicLength u) (hM : 3 ≤ c)
    (hsplit : threeLetterSatSeq u c = P ++ B)
    (hB : B = (cyclicWord 3 (greedyCyclicLength u)).map (threeLetterSubst x y z)) :
    (threeLetterSatSeq u c)[(threeLetterSatSeq u c).length - 2]'(by
        rw [length_threeLetterSatSeq u hM]; omega) =
      threeLetterSubst x y z ⟨(greedyCyclicLength u - 2) % 3, Nat.mod_lt _ (by omega)⟩ ∧
    (threeLetterSatSeq u c)[(threeLetterSatSeq u c).length - 1]'(by
        rw [length_threeLetterSatSeq u hM]; omega) =
      threeLetterSubst x y z ⟨(greedyCyclicLength u - 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have hB_len : B.length = greedyCyclicLength u := by rw [hB]; simp
  have hc_len : (threeLetterSatSeq u c).length = P.length + B.length := by
    rw [hsplit, List.length_append]
  have hc_ge : 2 ≤ (threeLetterSatSeq u c).length := by rw [hc_len, hB_len]; omega
  have hget : ∀ d (hd1 : 1 ≤ d) (hd2 : d ≤ 2),
      (threeLetterSatSeq u c)[(threeLetterSatSeq u c).length - d]'(by omega) =
        threeLetterSubst x y z ⟨(greedyCyclicLength u - d) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro d hd1 hd2
    have hlt_split : (threeLetterSatSeq u c).length - d < (P ++ B).length := by
      rw [← hsplit]; omega
    have hidx : (threeLetterSatSeq u c).length - d - P.length = greedyCyclicLength u - d := by
      rw [hc_len, hB_len]; omega
    rw [getElem_eq_of_eq hsplit _ hlt_split,
      List.getElem_append_right (by rw [hc_len, hB_len]; omega),
      getElem_eq_of_eq hB _ (by simp only [List.length_map, length_cyclicWord]; omega),
      getElem_congr_idx hidx _ (by simp only [List.length_map, length_cyclicWord]; omega),
      List.getElem_map, getElem_cyclicWord]
  exact ⟨hget 2 (by omega) (by omega), hget 1 (by omega) (by omega)⟩

/-- For every pattern `u` satisfying the hypotheses of Theorem `\label{thm: 3-letter sequences}`
and every `n : ℕ`, `threeLetterSatSeq u n` avoids `u`. -/
theorem avoidsSeq_threeLetterSatSeq {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) (n : ℕ) :
    AvoidsSeq (threeLetterSatSeq u n) u := by
  obtain ⟨hu6, hu_strong, hL5⟩ :=
    isSeqStronglyIrreducible_of_threeLetter_cyclicEnds hdist hlen hnd hend hf01
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · apply avoidsSeq_of_length_lt
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp <;> omega
  · generalize hs_orig : threeLetterSatSeq u n = s
    intro hcont; rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont; obtain ⟨e, he⟩ := hcont
    let c0 := s[e ⟨0, by omega⟩]; let c1 := s[e ⟨1, by omega⟩]; let c2 := s[e ⟨2, by omega⟩]
    let m := max c0 (max c1 c2)
    have hall_mem : ∀ i : Fin u.length, s[e i] = c0 ∨ s[e i] = c1 ∨ s[e i] = c2 := fun i ↦ by
      rcases mem_first_three_of_dist3 hdist hlen hnd (List.getElem_mem i.isLt) with h | h | h <;>
        first | exact Or.inl ((he i ⟨0, by omega⟩).mp h) |
          exact Or.inr (Or.inl ((he i ⟨1, by omega⟩).mp h)) |
          exact Or.inr (Or.inr ((he i ⟨2, by omega⟩).mp h))
    have hall_le_m : ∀ i : Fin u.length, s[e i] ≤ m := fun i ↦ by
      rcases hall_mem i with h | h | h <;> rw [h] <;> omega
    have hm_occ : ∃ j : Fin u.length, s[e j] = m := by
      rcases le_total c1 c2 with h12 | h12 <;> rcases le_total c0 (max c1 c2) with h0 | h0 <;>
        first
          | exact ⟨⟨2, by omega⟩, by dsimp [m]; rw [max_eq_right h0, max_eq_right h12]; rfl⟩
          | exact ⟨⟨0, by omega⟩, by dsimp [m]; rw [max_eq_left h0]; rfl⟩
          | exact ⟨⟨1, by omega⟩, by dsimp [m]; rw [max_eq_right h0, max_eq_left h12]; rfl⟩
    have hm_lt_n : m < n := by
      have h0 : c0 < n := threeLetterSatSeq_mem_lt (by rw [hs_orig]; exact List.getElem_mem _)
      have h1 : c1 < n := threeLetterSatSeq_mem_lt (by rw [hs_orig]; exact List.getElem_mem _)
      have h2 : c2 < n := threeLetterSatSeq_mem_lt (by rw [hs_orig]; exact List.getElem_mem _)
      omega
    by_cases hm3 : m < 3
    · obtain ⟨tail, hsplit, htail_prop, _, _⟩ :=
        threeLetterSatSeq_prefix_tail (u := u) (by omega) (le_refl 3) (n - 3)
      rw [Nat.add_sub_of_le hn3, hs_orig] at hsplit
      have hs3_eq : threeLetterSatSeq u 3 =
          [] ++ (cyclicWord 3 (greedyCyclicLength u)).map (threeLetterSubst 0 1 2) := by
        rw [threeLetterSatSeq_three, List.nil_append, ← map_val_cyclicWord]
        congr 1; ext t; fin_cases t <;> simp
      have hsplit' : s = [] ++ (cyclicWord 3 (greedyCyclicLength u)).map
          (threeLetterSubst 0 1 2) ++ tail := by rw [hsplit, hs3_eq]
      obtain ⟨ha_eq, hb_eq⟩ := threeLetterSatSeq_end_eq (by omega) (le_refl 3) hs3_eq rfl
      exact avoidsSeq_of_copy_in_prefix_block_suffix hdist hlen hnd hend hf01
        (by omega) (by omega) (by omega) [] tail s hsplit' e he (fun _ hi ↦ by simp at hi)
        fun i hi ↦ by
          have hs_len' : s.length = (threeLetterSatSeq u 3 ++ tail).length :=
            congrArg List.length hsplit
          have hge : (threeLetterSatSeq u 3).length ≤ (e i).1 := by
            rw [length_threeLetterSatSeq u (le_refl 3)]; simpa using hi
          have hmem : s[e i] ∈ tail := by
            rw [Fin.getElem_fin, getElem_eq_of_eq hsplit (e i).isLt (hs_len' ▸ (e i).isLt),
              List.getElem_append_right hge]; exact List.getElem_mem _
          have hle3 : s[e i] ≤ m := hall_le_m i
          rcases htail_prop _ hmem with h1 | h2 | h3 <;>
            first | exact Or.inl (h1.trans ha_eq) | exact Or.inr (h2.trans hb_eq) | omega
    · have hm_ge3 : 3 ≤ m := Nat.le_of_not_lt hm3
      obtain ⟨tail, hsplit, htail_prop, _, _⟩ :=
        threeLetterSatSeq_prefix_tail (u := u) (by omega) (by omega : 3 ≤ m + 1) (n - (m + 1))
      rw [Nat.add_sub_of_le (by omega : m + 1 ≤ n), hs_orig] at hsplit
      have hm_len : 3 ≤ (threeLetterSatSeq u m).length := by
        rw [length_threeLetterSatSeq u hm_ge3]; omega
      let x := (threeLetterSatSeq u m)[(threeLetterSatSeq u m).length - 2]'(by omega)
      let y := (threeLetterSatSeq u m)[(threeLetterSatSeq u m).length - 1]'(by omega)
      let P := (threeLetterSatSeq u m).take ((threeLetterSatSeq u m).length - 2)
      have hxy : x ≠ y := (isRSparse_iff_forall_lt.mp (isRSparse_threeLetterSatSeq u m))
        ⟨(threeLetterSatSeq u m).length - 2, by omega⟩
        ⟨(threeLetterSatSeq u m).length - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (by dsimp only; omega)
      have hxm : x ≠ m := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
      have hym : y ≠ m := ne_of_lt (threeLetterSatSeq_mem_lt (List.getElem_mem _))
      have hprev_eq : threeLetterSatSeq u m = P ++ [x, y] := by
        refine List.ext_getElem (by simp [P]; omega) fun i hi₁ hi₂ ↦ ?_
        have hP_len : P.length = (threeLetterSatSeq u m).length - 2 :=
          List.length_take_of_le (by omega)
        by_cases hlt : i < (threeLetterSatSeq u m).length - 2
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · rw [List.getElem_append_right (by omega)]
          rcases (by omega : i - P.length = 0 ∨ i - P.length = 1) with h0 | h1 <;>
            [simp [h0, x]; simp [h1, y]] <;> congr 1 <;> omega
      let B := (cyclicWord 3 (greedyCyclicLength u)).map (threeLetterSubst x y m)
      have hB_eq : [x, y] ++ ((cyclicWord 3 (greedyCyclicLength u)).drop 2).map
          (threeLetterSubst x y m) = B := by
        have htake : (cyclicWord 3 (greedyCyclicLength u)).take 2 = [0, 1] := by
          refine List.ext_getElem (by simp; omega) fun k hk1 hk2 ↦ ?_
          simp at hk2
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [getElem_cyclicWord]
        conv_rhs =>
          dsimp only [B]; rw [← List.take_append_drop 2 (cyclicWord 3 (greedyCyclicLength u))]
        rw [List.map_append, htake]; simp
      have hm1_split : threeLetterSatSeq u (m + 1) = P ++ B := by
        rw [threeLetterSatSeq_succ u hm_ge3]; dsimp only
        have hx' : ((threeLetterSatSeq u m)[(threeLetterSatSeq u m).length - 2]?).getD 0 = x := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hy' : ((threeLetterSatSeq u m)[(threeLetterSatSeq u m).length - 1]?).getD 0 = y := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hx', hy']; conv_lhs => rw [hprev_eq, List.append_assoc]
        exact congrArg (P ++ ·) hB_eq
      have hsplit' : s = P ++ B ++ tail := by rw [hsplit, hm1_split]
      have hs_len' : s.length = (P ++ B ++ tail).length := congrArg List.length hsplit'
      have hP_lt_m : ∀ w ∈ P, w < m := fun w hw ↦ threeLetterSatSeq_mem_lt (List.mem_of_mem_take hw)
      have hm_not_P : m ∉ P := fun hmP ↦ (Nat.lt_irrefl m) (hP_lt_m m hmP)
      have hB_len : B.length = greedyCyclicLength u := by simp [B]
      obtain ⟨ha_eq, hb_eq⟩ := threeLetterSatSeq_end_eq (by omega) (by omega) hm1_split rfl
      have hs_mem_P : ∀ {p : Fin s.length}, p.1 < P.length → s[p] ∈ P := fun {p} hp ↦ by
        rw [Fin.getElem_fin, getElem_eq_of_eq (hsplit'.trans (List.append_assoc P B tail))
          p.isLt (by rw [← List.append_assoc, ← hs_len']; exact p.isLt),
          List.getElem_append_left hp]; exact List.getElem_mem hp
      have hs_mem_B : ∀ {p : Fin s.length}, P.length ≤ p.1 →
          p.1 < P.length + greedyCyclicLength u → s[p] ∈ B := fun {p} hge hlt ↦ by
        rw [Fin.getElem_fin, getElem_eq_of_eq hsplit' p.isLt (hs_len' ▸ p.isLt),
          List.getElem_append_left (by rw [List.length_append, hB_len]; exact hlt),
          List.getElem_append_right hge]; exact List.getElem_mem _
      have hs_mem_tail : ∀ {p : Fin s.length}, P.length + greedyCyclicLength u ≤ p.1 →
          s[p] ∈ tail := fun {p} hge ↦ by
        rw [Fin.getElem_fin, getElem_eq_of_eq hsplit' p.isLt (hs_len' ▸ p.isLt),
          List.getElem_append_right (by rw [List.length_append, hB_len]; exact hge)]
        exact List.getElem_mem _
      have hall_xym : ∀ i : Fin u.length, s[e i] = x ∨ s[e i] = y ∨ s[e i] = m := by
        intro i; by_contra hnot; push Not at hnot; obtain ⟨hix, hiy, him⟩ := hnot
        have hlt_m : s[e i] < m := by have := hall_le_m i; omega
        have hord : ∀ p q : Fin s.length, s[p] = s[e i] → s[q] = m → p < q := by
          intro p q hp hq
          have hp_lt : p.1 < P.length := by
            by_contra hp_ge; have hgeP := Nat.le_of_not_lt hp_ge
            by_cases hpB : p.1 < P.length + greedyCyclicLength u
            · obtain ⟨t, _, ht⟩ := List.mem_map.mp (hs_mem_B hgeP hpB)
              rcases threeLetterSubst_mem_three x y m t with h | h | h <;> rw [h] at ht <;> omega
            · rcases htail_prop _ (hs_mem_tail (p := p) (Nat.le_of_not_lt hpB)) with h1 | h2 | h3
              · rw [h1, ha_eq] at hp
                rcases threeLetterSubst_mem_three x y m
                  ⟨(greedyCyclicLength u - 2) % 3, Nat.mod_lt _ (by omega)⟩ with h | h | h <;> omega
              · rw [h2, hb_eq] at hp
                rcases threeLetterSubst_mem_three x y m
                  ⟨(greedyCyclicLength u - 1) % 3, Nat.mod_lt _ (by omega)⟩ with h | h | h <;> omega
              · omega
          have hq_ge : P.length ≤ q.1 := by
            by_contra hq_lt; exact hm_not_P (hq ▸ hs_mem_P (Nat.lt_of_not_ge hq_lt))
          exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hp_lt hq_ge)
        obtain ⟨j, hj⟩ := hm_occ; exact hu_strong.not_both_mem_of_all_lt hord he rfl hj
      exact avoidsSeq_of_copy_in_prefix_block_suffix hdist hlen hnd hend hf01
        hxy hxm hym P tail s hsplit' e he
        (fun i hi ↦ by
          have hlt_m : s[e i] < m := hP_lt_m _ (hs_mem_P hi)
          rcases hall_xym i with h | h | h <;> [exact Or.inl h; exact Or.inr h; omega])
        (fun i hi ↦ by
          have hle_m : s[e i] ≤ m := hall_le_m i
          rcases htail_prop _ (hs_mem_tail hi) with h1 | h2 | h3 <;>
            first | exact Or.inl (h1.trans ha_eq) | exact Or.inr (h2.trans hb_eq) | omega)

/-! ### 4. Saturation and Linear Upper Bound (`thm: 3-letter sequences`) -/

/-- For every pattern `u` satisfying the hypotheses of Theorem `\label{thm: 3-letter sequences}`
and every `n : ℕ`, `threeLetterSatSeqFin u n` is `u`-saturated over `Fin n`. -/
theorem isSeqSaturated_threeLetterSatSeqFin {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) (n : ℕ) :
    IsSeqSaturated Set.univ u (threeLetterSatSeqFin u n) := by
  refine ⟨isSeqSemisaturated_threeLetterSatSeqFin hdist n, ?_⟩
  rw [AvoidsSeq.congr_left (isSeqIso_threeLetterSatSeqFin u n)]
  exact avoidsSeq_threeLetterSatSeq hdist hlen hnd hend hf01 n

/-- Theorem: for any three-letter pattern `u` starting with
three distinct letters whose last three letters form a cyclic shift of `(u[0], u[1], u[2])` and
satisfying `cyclicBackwardCount u + 5 ≤ cyclicForwardCount u`, $\mathrm{Sat}(n, u) = O(n)$. -/
theorem seqSat_isBigO_of_threeLetter_cyclicEnds {β : Type*} {u : List β}
    (hdist : distinctLetterCount u = 3) (hlen : 3 ≤ u.length)
    (hnd : [u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)].Nodup)
    (hend : (u[u.length - 3]'(by omega), u[u.length - 2]'(by omega), u[u.length - 1]'(by omega)) ∈
      ({(u[0]'(by omega), u[1]'(by omega), u[2]'(by omega)),
        (u[1]'(by omega), u[2]'(by omega), u[0]'(by omega)),
        (u[2]'(by omega), u[0]'(by omega), u[1]'(by omega))} : Set (β × β × β)))
    (hf01 : cyclicBackwardCount u + 5 ≤ cyclicForwardCount u) :
    (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let L := greedyCyclicLength u; let C := max L (max (seqSat 1 u) (seqSat 2 u))
  rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero u)]; refine ⟨C, fun n ↦ ?_⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · simp
  · have : seqSat 1 u ≤ C := le_trans (le_max_left _ _) (le_max_right _ _); omega
  · have : seqSat 2 u ≤ C := le_trans (le_max_right _ _) (le_max_right _ _); omega
  · have hle1 := seqSat_le_length_of_isSeqSaturated
      (isSeqSaturated_threeLetterSatSeqFin hdist hlen hnd hend hf01 n)
    rw [length_threeLetterSatSeqFin, length_threeLetterSatSeq u hn3] at hle1
    have hL_le : L ≤ C := le_max_left _ _
    have hbound : L + (n - 3) * (L - 2) ≤ L * n := by
      calc L + (n - 3) * (L - 2) ≤ L + (n - 3) * L :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le L 2)) L
        _ = (1 + (n - 3)) * L := by rw [Nat.add_mul, one_mul]
        _ = (n - 2) * L := by rw [show 1 + (n - 3) = n - 2 by omega]
        _ ≤ n * L := Nat.mul_le_mul_right L (by omega)
        _ = L * n := Nat.mul_comm n L
    exact hle1.trans (hbound.trans (Nat.mul_le_mul_right n hL_le))

end Papers.arxiv_2512_17683

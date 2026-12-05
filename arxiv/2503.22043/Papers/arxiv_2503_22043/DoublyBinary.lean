module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
public import Papers.arxiv_2503_22043.DeletionDistance

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn

/-!
# Doubly Binary Words: Thue–Morse and Kolakoski Prefixes

Formalizes Section 6.1 ("Doubly binary words") of
`Shuffle_Squares_final.tex` under standard Lean axioms, together
with a verified monotone-queue decision certificate for finite words.

## Main declarations

- `checkShuffleSquareBool`, `not_isShuffleSquare_of_check_false`,
  `isShuffleSquare_of_finset_witness`: verified monotone-queue refutation and support-witness
  certificates for shuffle squares.
- `IsDoublyBinaryWord`, `isDoublyBinaryWord_infPrefix_thueMorse`,
  `isEvenWord_infPrefix_thueMorse_iff`, `isShuffleSquare_infPrefix_thueMorse`,
  `isShuffleSquare_infPrefix_thueMorse_iff`: doubly binary words and complete characterization of
  shuffle-square prefixes of the Thue–Morse word.
- `kolakoskiRunPrefix`, `kolakoskiWord`, `kolakoskiRunPrefix_eq_infPrefix`,
  `kolakoskiRunPrefix_eq_wordOfRunLengths`, `isDoublyBinaryWord_infPrefix_kolakoskiWord`,
  `isEvenWord_infPrefix_kolakoskiWord_le_sixteen_iff`,
  `deletionDist_infPrefix_kolakoskiWord_four`, `deletionDist_infPrefix_kolakoskiWord_eight`,
  `isShuffleSquare_infPrefix_kolakoskiWord_sixteen`,
  `exists_pos_isShuffleSquare_infPrefix_kolakoskiWord`: the self-defining Kolakoski word and its
  initial even prefixes.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 6.1 (lines 2065–2085): `IsDoublyBinaryWord`, `isDoublyBinaryWord_infPrefix_thueMorse`,
    `isEvenWord_infPrefix_thueMorse_iff`, `isShuffleSquare_infPrefix_thueMorse`,
    `isShuffleSquare_infPrefix_thueMorse_iff`, `kolakoskiWord`,
    `kolakoskiRunPrefix_eq_wordOfRunLengths`, `deletionDist_infPrefix_kolakoskiWord_four`,
    `deletionDist_infPrefix_kolakoskiWord_eight`,
    `isShuffleSquare_infPrefix_kolakoskiWord_sixteen`, and
    `exists_pos_isShuffleSquare_infPrefix_kolakoskiWord`.

## Formalization notes

- Section 6.1 (lines 2075–2080 of `arXiv:2503.22043`) states that the first two even prefixes of
  $K = \mathtt{1221121221221121\dots}$ are $\mathtt{12211212}$ and $\mathtt{1221121221221121}$ and
  that neither is a shuffle square. In fact, the first two nonempty even prefixes have lengths $4$
  ($\mathtt{1221}$) and $8$ ($\mathtt{12211212}$), each with deletion distance $2$, while the third
  nonempty even prefix of length $16$ ($\mathtt{1221121221221121}$) is a shuffle square with
  perfect twins $\mathtt{12212121}$, answering Question 1 affirmatively.
-/

public section

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Verified queue-automaton refutation and support-witness certificates -/

private inductive HasMonotoneQueue {α : Type*} : List α → List α → Prop
  | nil : HasMonotoneQueue [] []
  | pop (a : α) (q rest : List α) :
      HasMonotoneQueue q rest → HasMonotoneQueue (a :: q) (a :: rest)
  | push (a : α) (q rest : List α) :
      q.length + 1 ≤ rest.length → HasMonotoneQueue (q ++ [a]) rest →
      HasMonotoneQueue q (a :: rest)

private theorem card_filter_lt_iff {n t : ℕ} (S : Finset (Fin n)) (hS : S.card = t)
    (m : ℕ) (k : Fin t) :
    k.1 < (S.filter fun x ↦ x.1 < m).card ↔ (S.orderEmbOfFin hS k).1 < m := by
  let F := S.filter fun x ↦ x.1 < m
  constructor
  · intro hk; by_contra hge
    have hsubF : F ⊆ Finset.univ.image
        (fun j : Fin k.1 ↦ S.orderEmbOfFin hS ⟨j.1, lt_trans j.2 k.2⟩) := by
      intro x hx; obtain ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      have hjk : j < k := not_le.mp fun hkj ↦
        have hle := (S.orderEmbOfFin hS).monotone hkj
        by change (S.orderEmbOfFin hS k).1 ≤ (S.orderEmbOfFin hS j).1 at hle; omega
      exact Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, rfl⟩
    have hc : F.card ≤ k.1 := (Finset.card_le_card hsubF).trans <| by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k.1)))
        (f := fun j : Fin k.1 ↦ S.orderEmbOfFin hS ⟨j.1, lt_trans j.2 k.2⟩)
    exact absurd hk (not_lt.mpr hc)
  · intro hlt
    let G := Finset.univ.image (fun j : Fin (k.1 + 1) ↦ S.orderEmbOfFin hS ⟨j.1, by omega⟩)
    have hGF : G ⊆ F := fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS _, ?_⟩
      have hle := (S.orderEmbOfFin hS).monotone (show (⟨j.1, by omega⟩ : Fin t) ≤ k by
        change j.1 ≤ k.1; omega)
      change (S.orderEmbOfFin hS ⟨j.1, _⟩).1 ≤ (S.orderEmbOfFin hS k).1 at hle; omega
    have hGcard : G.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        have hinj : (⟨j₁.1, by omega⟩ : Fin t) = ⟨j₂.1, by omega⟩ :=
          (S.orderEmbOfFin hS).injective heq
        exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) hinj)
    have hc : G.card ≤ F.card := Finset.card_le_card hGF; change k.1 < F.card; omega

private theorem card_filter_lt_succ_mem {n : ℕ} (S : Finset (Fin n)) {m : ℕ} {hm : m < n}
    (hp : (⟨m, hm⟩ : Fin n) ∈ S) :
    (S.filter fun x ↦ x.1 < m + 1).card = (S.filter fun x ↦ x.1 < m).card + 1 := by
  let p : Fin n := ⟨m, hm⟩
  have heq : (S.filter fun x ↦ x.1 < m + 1) = insert p (S.filter fun x ↦ x.1 < m) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hxS, hxm⟩ ↦ if h : x.1 < m then Or.inr ⟨hxS, h⟩
      else Or.inl (Fin.ext (by dsimp [p]; omega)), ?_⟩
    rintro (rfl | ⟨hxS, hxm⟩)
    · exact ⟨hp, by dsimp [p]; omega⟩
    · exact ⟨hxS, by omega⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [p])]

private theorem card_filter_lt_succ_notMem {n : ℕ} (S : Finset (Fin n)) {m : ℕ} (hm : m < n)
    (hp : (⟨m, hm⟩ : Fin n) ∉ S) :
    (S.filter fun x ↦ x.1 < m + 1).card = (S.filter fun x ↦ x.1 < m).card := by
  have heq : (S.filter fun x ↦ x.1 < m + 1) = S.filter fun x ↦ x.1 < m := by
    ext x; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hxS, hxm⟩ ↦ ⟨hxS, ?_⟩, fun ⟨hxS, hxm⟩ ↦ ⟨hxS, by omega⟩⟩
    by_contra hge; exact hp ((Fin.ext (show x.1 = m by omega) : x = ⟨m, hm⟩) ▸ hxS)
  rw [heq]

private theorem hasMonotoneQueue_of_isShuffleSquare {α : Type*} {w : List α}
    (hss : IsShuffleSquare w) : HasMonotoneQueue [] w := by
  obtain ⟨I₀, J₀, hperf₀⟩ := (isShuffleSquare_iff w).mp hss
  obtain ⟨htw₀, hlen₀⟩ := (isPerfectTwins_iff w I₀ J₀).mp hperf₀
  obtain ⟨I, J, hm, _, hcardI, _⟩ := exists_isMonotoneTwins_of_isTwins htw₀
  have hperf : IsPerfectTwins w I J :=
    (isPerfectTwins_iff w I J).mpr ⟨hm.isTwins, by rw [hcardI, hlen₀]⟩
  obtain ⟨_, huniv⟩ := isPerfectTwins_iff_union_eq_univ.mp hperf
  have hJI : J.card = I.card := hm.card_eq.symm
  let t := I.card; let sub := subword w I
  have hsub_len : sub.length = t := length_subword w I
  let cI : ℕ → ℕ := fun m ↦ (I.filter fun x ↦ x.1 < m).card
  let cJ : ℕ → ℕ := fun m ↦ (J.filter fun x ↦ x.1 < m).card
  have hcJ_le_cI : ∀ m : ℕ, cJ m ≤ cI m := fun m ↦ by
    by_contra hgt
    have hJt : cJ m ≤ t := by simpa [hJI, t] using Finset.card_filter_le J (fun x ↦ x.1 < m)
    let k : Fin t := ⟨cI m, by omega⟩
    have hj_lt : (J.orderEmbOfFin hJI k).1 < m :=
      (card_filter_lt_iff J hJI m k).mp (by change k.1 < cJ m; dsimp [k]; omega)
    have h1 : (I.orderEmbOfFin rfl k).1 < (J.orderEmbOfFin hJI k).1 := hm.orderEmbOfFin_lt hJI k
    have hi_lt : k.1 < cI m := (card_filter_lt_iff I rfl m k).mpr (h1.trans hj_lt)
    dsimp [k] at hi_lt; omega
  have hcI_le_t : ∀ m : ℕ, cI m ≤ t := fun m ↦ Finset.card_filter_le I _
  let qAt : ℕ → List α := fun m ↦ (sub.drop (cJ m)).take (cI m - cJ m)
  suffices ∀ d m : ℕ, m + d = w.length → HasMonotoneQueue (qAt m) (w.drop m) by
    have hcI0 : cI 0 = 0 := by simp [cI]
    have hcJ0 : cJ 0 = 0 := by simp [cJ]
    simpa [qAt, hcI0, hcJ0] using this w.length 0 (Nat.zero_add w.length)
  intro d; induction d with
  | zero =>
    intro m hm0; obtain rfl : m = w.length := by omega
    have hcIn : cI w.length = t := by simp [cI]; rfl
    have hcJn : cJ w.length = t := by simp [cJ, hJI]; rfl
    simpa [qAt, hcIn, hcJn] using HasMonotoneQueue.nil
  | succ d ih =>
    intro m hmd; have hm_lt : m < w.length := by omega
    let p : Fin w.length := ⟨m, hm_lt⟩
    rw [List.drop_eq_getElem_cons hm_lt]
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ p) with hpI | hpJ
    · have hcI_next : cI (m + 1) = cI m + 1 := card_filter_lt_succ_mem I hpI
      have hcJ_next : cJ (m + 1) = cJ m :=
        card_filter_lt_succ_notMem J hm_lt (Finset.disjoint_left.mp hm.isTwins.disjoint hpI)
      have hlt_t : cI m < t := by have := hcI_le_t (m + 1); omega
      have hle_JI : cJ m ≤ cI m := hcJ_le_cI m
      let k : Fin t := ⟨cI m, hlt_t⟩
      have hk_eq_p : I.orderEmbOfFin rfl k = p := by
        have hlt1 := (card_filter_lt_iff I rfl (m + 1) k).mp
          (by change k.1 < cI (m + 1); dsimp [k]; omega)
        have hge1 := mt (card_filter_lt_iff I rfl m k).mpr
          (by change ¬ k.1 < cI m; dsimp [k]; omega)
        exact Fin.ext (by dsimp [p]; omega)
      have hsub_k : sub[cI m]'(by rw [hsub_len]; exact hlt_t) = w[m] := by
        rw [getElem_subword]; exact congrArg (fun idx : Fin w.length ↦ w[idx.1]) hk_eq_p
      have hq_next : qAt (m + 1) = qAt m ++ [w[m]] := by
        have hdrop_len : cI m - cJ m < (sub.drop (cJ m)).length := by simp [hsub_len]; omega
        simp only [qAt, hcI_next, hcJ_next, show cI m + 1 - cJ m = (cI m - cJ m) + 1 by omega]
        rw [List.take_succ_eq_append_getElem hdrop_len, List.getElem_drop]
        congr 2; rw [← hsub_k]; congr 1; omega
      have hrem_bound : (qAt m).length + 1 ≤ (w.drop (m + 1)).length := by
        have hqlen : (qAt m).length = cI m - cJ m := by simp [qAt, hsub_len]; omega
        have hhi_card : (Finset.univ.filter fun x : Fin w.length ↦ m + 1 ≤ x.1).card =
            w.length - (m + 1) := by
          symm; rw [← Fintype.card_fin (w.length - (m + 1)), ← Finset.card_univ]
          exact Finset.card_bij (fun j _ ↦ (⟨m + 1 + j.1, by omega⟩ : Fin w.length))
            (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun x hx ↦ ⟨⟨x.1 - (m + 1), by simp at hx; omega⟩, Finset.mem_univ _,
              Fin.ext (by simp at hx; dsimp; omega)⟩)
        have hdisj_f : Disjoint (J.filter fun x ↦ x.1 < m + 1) (J.filter fun x ↦ m + 1 ≤ x.1) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion_f : (J.filter fun x ↦ x.1 < m + 1) ∪ (J.filter fun x ↦ m + 1 ≤ x.1) = J := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim (·.1) (·.1),
            fun hx ↦ if hlt : x.1 < m + 1 then Or.inl ⟨hx, hlt⟩ else Or.inr ⟨hx, by omega⟩⟩
        have hc1 := Finset.card_union_of_disjoint hdisj_f; rw [hunion_f] at hc1
        have hc2 := (Finset.card_le_card (Finset.filter_subset_filter
          (fun x : Fin w.length ↦ m + 1 ≤ x.1) (Finset.subset_univ J))).trans_eq hhi_card
        have h1 : cI m + 1 ≤ J.card := by rw [hJI, ← hcI_next]; exact hcI_le_t (m + 1)
        have h2 : (J.filter fun x ↦ x.1 < m + 1).card = cJ m := hcJ_next
        rw [hqlen, List.length_drop]; omega
      refine HasMonotoneQueue.push w[m] (qAt m) (w.drop (m + 1)) hrem_bound ?_
      rw [← hq_next]; exact ih (m + 1) (by omega)
    · have hcI_next : cI (m + 1) = cI m :=
        card_filter_lt_succ_notMem I hm_lt (Finset.disjoint_right.mp hm.isTwins.disjoint hpJ)
      have hcJ_next : cJ (m + 1) = cJ m + 1 := card_filter_lt_succ_mem J hpJ
      have hle_next : cJ m + 1 ≤ cI m := by have := hcJ_le_cI (m + 1); omega
      have hlt_t : cJ m < t := lt_of_lt_of_le (by omega) (hcI_le_t m)
      let k : Fin t := ⟨cJ m, hlt_t⟩
      have hk_eq_p : J.orderEmbOfFin hJI k = p := by
        have hlt1 := (card_filter_lt_iff J hJI (m + 1) k).mp
          (by change k.1 < cJ (m + 1); dsimp [k]; omega)
        have hge1 := mt (card_filter_lt_iff J hJI m k).mpr
          (by change ¬ k.1 < cJ m; dsimp [k]; omega)
        exact Fin.ext (by dsimp [p]; omega)
      have hsub_k : sub[cJ m]'(by rw [hsub_len]; exact hlt_t) = w[m] := by
        have hkJ : cJ m < (subword w J).length := by rw [length_subword, hJI]; exact k.2
        have hget : sub[cJ m]'(by rw [hsub_len]; exact hlt_t) = (subword w J)[cJ m]'hkJ := by
          simp [sub, hm.isTwins.subword_eq]
        rw [hget, getElem_subword]
        have heq_emb := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hJI)
          (i := ⟨cJ m, by simpa using hkJ⟩) (j := k)).mpr rfl
        exact congrArg (fun idx : Fin w.length ↦ w[idx.1]) (heq_emb.trans hk_eq_p)
      have hq_curr : qAt m = w[m] :: qAt (m + 1) := by
        simp only [qAt, hcI_next, hcJ_next]
        rw [List.drop_eq_getElem_cons (by rw [hsub_len]; exact hlt_t), hsub_k,
          show cI m - cJ m = (cI m - (cJ m + 1)) + 1 by omega, List.take_succ_cons]
      rw [hq_curr]
      exact HasMonotoneQueue.pop w[m] (qAt (m + 1)) (w.drop (m + 1)) (ih (m + 1) (by omega))

/-- Single-letter transition of the monotone-queue automaton with remaining-suffix length bound
`rem`. -/
@[expose] def stepQueues {α : Type*} [DecidableEq α] (qs : List (List α)) (a : α) (rem : ℕ) :
    List (List α) :=
  (qs.flatMap fun q ↦
    (match q with | b :: q' => if b = a then [q'] else [] | [] => []) ++
    (if q.length + 1 ≤ rem then [q ++ [a]] else [])).eraseDups

/-- Iterated monotone-queue state set reached after scanning a word from initial queue states
`qs`. -/
@[expose] def runQueues {α : Type*} [DecidableEq α] (qs : List (List α)) : List α → List (List α)
  | [] => qs
  | a :: rest => runQueues (stepQueues qs a rest.length) rest

/-- Boolean monotone-queue check returning `false` only when `w` is not a shuffle square. -/
@[expose] def checkShuffleSquareBool {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  decide ([] ∈ runQueues [[]] w)

private theorem nil_mem_runQueues_of_hasMonotoneQueue {α : Type*} [DecidableEq α]
    {q w : List α} (h : HasMonotoneQueue q w) :
    ∀ {qs : List (List α)}, q ∈ qs → [] ∈ runQueues qs w := by
  induction h with
  | nil => intro qs hmem; exact hmem
  | pop a q' rest _ ih =>
    intro qs hmem; refine ih ?_
    rw [stepQueues, List.mem_eraseDups, List.mem_flatMap]; exact ⟨a :: q', hmem, by simp⟩
  | push a q' rest hbnd _ ih =>
    intro qs hmem; refine ih ?_
    rw [stepQueues, List.mem_eraseDups, List.mem_flatMap]; exact ⟨q', hmem, by simp [hbnd]⟩

/-- Soundness of `checkShuffleSquareBool`: if `checkShuffleSquareBool w = false`, then `w` is not a
shuffle square. -/
theorem not_isShuffleSquare_of_check_false {α : Type*} [DecidableEq α] {w : List α}
    (hf : checkShuffleSquareBool w = false) : ¬ IsShuffleSquare w := fun hss ↦ by
  have hmem := nil_mem_runQueues_of_hasMonotoneQueue (hasMonotoneQueue_of_isShuffleSquare hss)
    (List.mem_singleton_self [])
  simp [checkShuffleSquareBool, hmem] at hf

/-- Sufficient certificate for `IsShuffleSquare w` from a half-length support `I`. -/
theorem isShuffleSquare_of_finset_witness {α : Type*} (w : List α)
    (I : Finset (Fin w.length)) (hcard : 2 * I.card = w.length)
    (hsub : ((List.finRange w.length).filter (· ∈ I)).map (fun j ↦ w[j.1]) =
      ((List.finRange w.length).filter (· ∈ Finset.univ \ I)).map (fun j ↦ w[j.1])) :
    IsShuffleSquare w :=
  (isShuffleSquare_iff w).mpr ⟨I, Finset.univ \ I, (isPerfectTwins_iff w _ _).mpr ⟨by
    rw [isTwins_iff, subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]
    exact ⟨disjoint_sdiff_self_right, hsub⟩, hcard⟩⟩

/-! ### Section 6.1 Doubly Binary Words and Thue–Morse Prefixes -/

/-- A binary word $w$ is doubly binary if every run of $w$ has length $1$ or $2$. -/
@[expose] def IsDoublyBinaryWord (w : List Bool) : Prop :=
  ∀ u ∈ runs w, u.length = 1 ∨ u.length = 2

theorem isDoublyBinaryWord_def (w : List Bool) :
    IsDoublyBinaryWord w ↔ ∀ u ∈ runs w, u.length = 1 ∨ u.length = 2 := by rfl

@[simp, grind =]
theorem isDoublyBinaryWord_iff (w : List Bool) :
    IsDoublyBinaryWord w ↔ ∀ u ∈ runs w, u.length = 1 ∨ u.length = 2 := by rfl

private theorem thueMorse_two_mul_ne_succ (n : ℕ) :
    TauCeti.thueMorse (2 * n) ≠ TauCeti.thueMorse (2 * n + 1) := by
  rw [TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse n <;> decide

private theorem thueMorse_three : TauCeti.thueMorse 3 = false := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_one]
  rfl

private theorem thueMorse_five : TauCeti.thueMorse 5 = false := by
  have ht2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, TauCeti.thueMorse_two_mul_add_one, ht2]
  rfl

/-- Every finite prefix of the Thue–Morse word is doubly binary. -/
theorem isDoublyBinaryWord_infPrefix_thueMorse (n : ℕ) :
    IsDoublyBinaryWord (List.infPrefix TauCeti.thueMorse n) := by
  rw [isDoublyBinaryWord_iff]; intro u hu
  obtain ⟨a, r, _, rfl⟩ := exists_replicate_of_mem_runs hu
  simp only [List.length_replicate]; by_contra hnot
  have hr3 : 3 ≤ r := by omega
  have hu_infix : List.replicate r a <:+: List.infPrefix TauCeti.thueMorse n := by
    obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp hu
    have hflat := flatten_runs (List.infPrefix TauCeti.thueMorse n)
    rw [hst, List.flatten_append, List.flatten_cons] at hflat
    exact ⟨s.flatten, t.flatten, by simpa [List.append_assoc] using hflat⟩
  have h3_infix : [a, a, a] <:+: List.replicate r a := by
    obtain ⟨d, rfl⟩ : ∃ d, r = 3 + d := ⟨r - 3, by omega⟩
    exact ⟨[], List.replicate d a, by simp [List.replicate_add]⟩
  obtain ⟨s, t, hst⟩ := h3_infix.trans hu_infix
  have hst' : List.infPrefix TauCeti.thueMorse n = s ++ ([a, a, a] ++ t) := by
    simpa [List.append_assoc] using hst.symm
  have hlen : s.length + 3 + t.length = n := by
    have h := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_infPrefix] at h
    omega
  have hget : ∀ d < 3, TauCeti.thueMorse (s.length + d) = a := fun d hd ↦ by
    have hlt : s.length + d < (List.infPrefix TauCeti.thueMorse n).length := by
      rw [List.length_infPrefix]; omega
    have h1 : (List.infPrefix TauCeti.thueMorse n)[s.length + d]'hlt =
        TauCeti.thueMorse (s.length + d) := by rw [List.getElem_infPrefix]
    have h2 : (s ++ ([a, a, a] ++ t))[s.length + d]'(by simp; omega) = a := by
      rw [List.getElem_append_right (Nat.le_add_right s.length d),
        List.getElem_append_left (by simp; omega)]
      simp only [Nat.add_sub_cancel_left]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> rfl
    exact h1.symm.trans ((List.getElem_of_eq hst' hlt).trans h2)
  rcases Nat.even_or_odd s.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : TauCeti.thueMorse (2 * m) = a := by
      rw [show 2 * m = s.length + 0 by omega]; exact hget 0 (by omega)
    have h1 : TauCeti.thueMorse (2 * m + 1) = a := by
      rw [show 2 * m + 1 = s.length + 1 by omega]; exact hget 1 (by omega)
    exact thueMorse_two_mul_ne_succ m (h0.trans h1.symm)
  · have h1 : TauCeti.thueMorse (2 * (m + 1)) = a := by
      rw [show 2 * (m + 1) = s.length + 1 by omega]; exact hget 1 (by omega)
    have h2 : TauCeti.thueMorse (2 * (m + 1) + 1) = a := by
      rw [show 2 * (m + 1) + 1 = s.length + 2 by omega]; exact hget 2 (by omega)
    exact thueMorse_two_mul_ne_succ (m + 1) (h1.trans h2.symm)

private def tmFourBlock (b : Bool) : List Bool :=
  if b then [true, false, false, true] else [false, true, true, false]

private theorem infSlice_thueMorse_four_mul (q : ℕ) :
    List.infSlice TauCeti.thueMorse (4 * q) 4 = tmFourBlock (TauCeti.thueMorse q) := by
  have h0 : TauCeti.thueMorse (4 * q + 0) = TauCeti.thueMorse q := by
    rw [Nat.add_zero, show 4 * q = 2 * (2 * q) by omega,
      TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul]
  have h1 : TauCeti.thueMorse (4 * q + 1) = !TauCeti.thueMorse q := by
    rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega,
      TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul]
  have h2 : TauCeti.thueMorse (4 * q + 2) = !TauCeti.thueMorse q := by
    rw [show 4 * q + 2 = 2 * (2 * q + 1) by omega,
      TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one]
  have h3 : TauCeti.thueMorse (4 * q + 3) = TauCeti.thueMorse q := by
    rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by omega,
      TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul_add_one]
    cases TauCeti.thueMorse q <;> rfl
  refine List.ext_getElem (by cases TauCeti.thueMorse q <;> simp [tmFourBlock]) fun j hj₁ _ ↦ ?_
  rw [List.getElem_infSlice]
  rcases (by simp at hj₁; omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [h0]; rcases Bool.eq_false_or_eq_true (TauCeti.thueMorse q) with hq | hq <;>
      simp [tmFourBlock, hq]
  · rw [h1]; rcases Bool.eq_false_or_eq_true (TauCeti.thueMorse q) with hq | hq <;>
      simp [tmFourBlock, hq]
  · rw [h2]; rcases Bool.eq_false_or_eq_true (TauCeti.thueMorse q) with hq | hq <;>
      simp [tmFourBlock, hq]
  · rw [h3]; rcases Bool.eq_false_or_eq_true (TauCeti.thueMorse q) with hq | hq <;>
      simp [tmFourBlock, hq]

private theorem count_infPrefix_thueMorse_four_mul (q : ℕ) :
    (List.infPrefix TauCeti.thueMorse (4 * q)).count true = 2 * q ∧
      (List.infPrefix TauCeti.thueMorse (4 * q)).count false = 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) = 4 * q + 4 by omega, List.infPrefix_add, infSlice_thueMorse_four_mul]
    cases TauCeti.thueMorse q <;> simp [tmFourBlock, List.count_append, ih.1, ih.2] <;> omega

/-- A prefix of length $n$ of the Thue–Morse word is an even word if and only if $4 \mid n$. -/
theorem isEvenWord_infPrefix_thueMorse_iff (n : ℕ) :
    IsEvenWord (List.infPrefix TauCeti.thueMorse n) ↔ 4 ∣ n := by
  refine ⟨fun hev ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
    · exact Nat.dvd_of_mod_eq_zero h0
    · obtain ⟨k, hk⟩ := hev.even_length; rw [List.length_infPrefix] at hk; omega
    · rw [isEvenWord_bool_iff, show n = 4 * (n / 4) + 2 by omega, List.infPrefix_add,
        List.count_append, (count_infPrefix_thueMorse_four_mul (n / 4)).1] at hev
      have hne : TauCeti.thueMorse (4 * (n / 4)) ≠ TauCeti.thueMorse (4 * (n / 4) + 1) := by
        rw [show 4 * (n / 4) = 2 * (2 * (n / 4)) by omega]
        exact thueMorse_two_mul_ne_succ _
      have hsl : List.infSlice TauCeti.thueMorse (4 * (n / 4)) 2 =
          [TauCeti.thueMorse (4 * (n / 4)), TauCeti.thueMorse (4 * (n / 4) + 1)] := by
        rw [List.infSlice_succ, List.infSlice_one]; rfl
      have hcnt1 : (List.infSlice TauCeti.thueMorse (4 * (n / 4)) 2).count true = 1 := by
        rw [hsl]; cases h0' : TauCeti.thueMorse (4 * (n / 4)) <;>
          cases h1' : TauCeti.thueMorse (4 * (n / 4) + 1) <;> simp_all
      rw [hcnt1] at hev; obtain ⟨m, hm⟩ := hev.1; omega
    · obtain ⟨k, hk⟩ := hev.even_length; rw [List.length_infPrefix] at hk; omega
  · subst hq; rw [isEvenWord_bool_iff, (count_infPrefix_thueMorse_four_mul q).1,
      (count_infPrefix_thueMorse_four_mul q).2]; exact ⟨⟨q, by omega⟩, ⟨q, by omega⟩⟩

private theorem isShuffleSquare_tmFourBlock_four (b₀ b₁ b₂ b₃ : Bool) :
    IsShuffleSquare (tmFourBlock b₀ ++ tmFourBlock b₁ ++ tmFourBlock b₂ ++ tmFourBlock b₃) := by
  have hfalse : ∀ c₁ c₂ c₃ : Bool, IsShuffleSquare
      (tmFourBlock false ++ tmFourBlock c₁ ++ tmFourBlock c₂ ++ tmFourBlock c₃) := fun c₁ c₂ c₃ ↦ by
    cases c₁ <;> cases c₂ <;> cases c₃ <;> dsimp [tmFourBlock]
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,4,5,6,7} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,5,7,8,9} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,7,8,11,12} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,5,7,9,11} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,5,6,9,10,11} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,4,5,6,7} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,5,6,7,11,12} (by decide) (by decide)
    · exact isShuffleSquare_of_finset_witness _ {0,1,2,3,4,5,9,11} (by decide) (by decide)
  cases b₀
  · exact hfalse b₁ b₂ b₃
  · have heq : tmFourBlock true ++ tmFourBlock b₁ ++ tmFourBlock b₂ ++ tmFourBlock b₃ =
        (tmFourBlock false ++ tmFourBlock (!b₁) ++ tmFourBlock (!b₂) ++
          tmFourBlock (!b₃)).map (!·) := by cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
    rw [heq]; exact (hfalse (!b₁) (!b₂) (!b₃)).map (!·)

private theorem infPrefix_thueMorse_four_mul_eq_blocks :
    ∀ k : ℕ, List.infPrefix TauCeti.thueMorse (4 * k) =
      ((List.range k).map fun q ↦ tmFourBlock (TauCeti.thueMorse q)).flatten
  | 0 => by simp
  | k + 1 => by
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, List.infPrefix_add,
      infPrefix_thueMorse_four_mul_eq_blocks k, infSlice_thueMorse_four_mul, List.range_succ,
      List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]

/-- Every Thue–Morse prefix of length $4k$ with $k \ge 3$ is a shuffle square. -/
theorem isShuffleSquare_infPrefix_thueMorse {k : ℕ} (hk : 3 ≤ k) :
    IsShuffleSquare (List.infPrefix TauCeti.thueMorse (4 * k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ht0 := TauCeti.thueMorse_zero; have ht1 := TauCeti.thueMorse_one
    have ht2 : TauCeti.thueMorse 2 = true := by simpa using TauCeti.thueMorse_two_pow 1
    have ht3 : TauCeti.thueMorse 3 = false := thueMorse_three
    have ht4 : TauCeti.thueMorse 4 = true := by simpa using TauCeti.thueMorse_two_pow 2
    have ht5 : TauCeti.thueMorse 5 = false := thueMorse_five
    by_cases hk6 : k ≤ 6
    · rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl | rfl
      · rw [infPrefix_thueMorse_four_mul_eq_blocks 3]
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.map_append,
          List.flatten_append, List.flatten_singleton, List.flatten_nil, ht0, ht1, ht2, tmFourBlock]
        exact isShuffleSquare_of_finset_witness _ ({0,1,2,5,6,7} : Finset (Fin 12))
          (by decide) (by decide)
      · rw [infPrefix_thueMorse_four_mul_eq_blocks 4]
        simpa [List.range_succ, List.append_assoc] using isShuffleSquare_tmFourBlock_four
          (TauCeti.thueMorse 0) (TauCeti.thueMorse 1) (TauCeti.thueMorse 2) (TauCeti.thueMorse 3)
      · rw [infPrefix_thueMorse_four_mul_eq_blocks 5]
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.map_append,
          List.flatten_append, List.flatten_singleton, List.flatten_nil,
          ht0, ht1, ht2, ht3, ht4, tmFourBlock]
        exact isShuffleSquare_of_finset_witness _ ({0,1,2,3,4,5,7,9,10,13} : Finset (Fin 20))
          (by decide) (by decide)
      · rw [infPrefix_thueMorse_four_mul_eq_blocks 6]
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.map_append,
          List.flatten_append, List.flatten_singleton, List.flatten_nil,
          ht0, ht1, ht2, ht3, ht4, ht5, tmFourBlock]
        exact isShuffleSquare_of_finset_witness _
          ({0,1,2,3,4,5,7,9,10,13,19,20} : Finset (Fin 24)) (by decide) (by decide)
    · let m := k - 4
      have hs1 : List.infSlice TauCeti.thueMorse (4 * m + 4) 4 =
          tmFourBlock (TauCeti.thueMorse (m + 1)) := by
        simpa [Nat.mul_add] using infSlice_thueMorse_four_mul (m + 1)
      have hs2 : List.infSlice TauCeti.thueMorse (4 * m + 4 + 4) 4 =
          tmFourBlock (TauCeti.thueMorse (m + 2)) := by
        simpa [show 4 * (m + 2) = 4 * m + 4 + 4 by omega] using infSlice_thueMorse_four_mul (m + 2)
      have hs3 : List.infSlice TauCeti.thueMorse (4 * m + 4 + 4 + 4) 4 =
          tmFourBlock (TauCeti.thueMorse (m + 3)) := by
        simpa [show 4 * (m + 3) = 4 * m + 4 + 4 + 4 by omega] using
          infSlice_thueMorse_four_mul (m + 3)
      rw [show k = m + 4 by omega, show 4 * (m + 4) = 4 * m + 4 + 4 + 4 + 4 by omega,
        List.infPrefix_add, List.infPrefix_add, List.infPrefix_add, List.infPrefix_add,
        infSlice_thueMorse_four_mul m, hs1, hs2, hs3]
      simpa [List.append_assoc] using (ih m (by omega) (by omega)).append
        (isShuffleSquare_tmFourBlock_four (TauCeti.thueMorse m)
          (TauCeti.thueMorse (m + 1)) (TauCeti.thueMorse (m + 2)) (TauCeti.thueMorse (m + 3)))

/-- Complete characterization of shuffle-square prefixes of the Thue–Morse word. -/
theorem isShuffleSquare_infPrefix_thueMorse_iff (n : ℕ) :
    IsShuffleSquare (List.infPrefix TauCeti.thueMorse n) ↔ n = 0 ∨ (4 ∣ n ∧ 12 ≤ n) := by
  refine ⟨fun hss ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (isEvenWord_infPrefix_thueMorse_iff n).mp hss.isEvenWord
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · exact Or.inl rfl
    · have hw4 : List.infPrefix TauCeti.thueMorse 4 = [false, true, true, false] := by
        simpa [tmFourBlock, TauCeti.thueMorse_zero] using infPrefix_thueMorse_four_mul_eq_blocks 1
      have hd := deletionDist_false_true_true_false
      rw [← hw4, (shuffleDeletionDist_eq_zero_iff _).mpr hss] at hd; omega
    · have hw8 : List.infPrefix TauCeti.thueMorse 8 =
          [false, true, true, false, true, false, false, true] := by
        rw [infPrefix_thueMorse_four_mul_eq_blocks 2]
        simp [List.range_succ, tmFourBlock, TauCeti.thueMorse_zero, TauCeti.thueMorse_one]
      rw [hw8] at hss; exact absurd hss (not_isShuffleSquare_of_check_false (by decide))
    · exact Or.inr ⟨⟨k, rfl⟩, by omega⟩
  · rcases h with rfl | ⟨⟨k, rfl⟩, hk12⟩
    · simp
    · exact isShuffleSquare_infPrefix_thueMorse (by omega)

/-! ### The self-defining Kolakoski word and its even prefixes -/

/-- Prefix consisting of the first `m` runs of the Kolakoski word over `{true, false}`. -/
@[expose] def kolakoskiRunPrefix : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [true, false, false]
  | m + 3 =>
    let prev := kolakoskiRunPrefix (m + 2)
    prev ++ List.replicate (if prev.getD (m + 2) true then 1 else 2) (decide ((m + 2) % 2 = 0))

private theorem length_kolakoskiRunPrefix_ge (k : ℕ) :
    k + 3 ≤ (kolakoskiRunPrefix (k + 2)).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k + 4 ≤ (kolakoskiRunPrefix (k + 2) ++ _).length
    rw [List.length_append, List.length_replicate]; split_ifs <;> omega

private theorem kolakoskiRunPrefix_prefix_of_le {a b : ℕ} (hab : a ≤ b) :
    kolakoskiRunPrefix a <+: kolakoskiRunPrefix b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih =>
    refine ih.trans ?_
    rcases k with _ | _ | k
    · exact List.nil_prefix
    · exact ⟨[false, false], rfl⟩
    · exact List.prefix_append _ _

/-- The right-infinite self-defining Kolakoski word $K = \mathtt{1221121221221121\dots}$. -/
@[expose] def kolakoskiWord (n : ℕ) : Bool := (kolakoskiRunPrefix (n + 2)).getD n true

theorem kolakoskiWord_def (n : ℕ) :
    kolakoskiWord n = (kolakoskiRunPrefix (n + 2)).getD n true := by rfl

private theorem getElem_kolakoskiRunPrefix_eq (m n : ℕ)
    (hn : n < (kolakoskiRunPrefix m).length) : (kolakoskiRunPrefix m)[n] = kolakoskiWord n := by
  rw [kolakoskiWord_def]
  have hn2 : n < (kolakoskiRunPrefix (n + 2)).length := by
    have := length_kolakoskiRunPrefix_ge n; omega
  have hgetD : (kolakoskiRunPrefix (n + 2)).getD n true = (kolakoskiRunPrefix (n + 2))[n] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn2]
  rw [hgetD]
  rcases le_total m (n + 2) with hle | hle
  · obtain ⟨t, ht⟩ := kolakoskiRunPrefix_prefix_of_le hle
    simpa [← ht] using (List.getElem_append_left hn).symm
  · obtain ⟨t, ht⟩ := kolakoskiRunPrefix_prefix_of_le hle
    simpa [← ht] using List.getElem_append_left hn2

theorem kolakoskiRunPrefix_eq_infPrefix (m : ℕ) :
    kolakoskiRunPrefix m = List.infPrefix kolakoskiWord (kolakoskiRunPrefix m).length :=
  List.ext_getElem (by simp) fun n hn₁ _ ↦ by
    rw [List.getElem_infPrefix, getElem_kolakoskiRunPrefix_eq m n hn₁]

/-- Self-defining run-length identity of `kolakoskiWord`. -/
theorem kolakoskiRunPrefix_eq_wordOfRunLengths (m : ℕ) :
    kolakoskiRunPrefix m =
      wordOfRunLengths (List.ofFn fun i : Fin m ↦ if kolakoskiWord i.1 then 1 else 2) := by
  have hspec : ∀ r : ℕ, kolakoskiRunPrefix r =
      wordOfRuns (List.ofFn fun i : Fin r ↦
        (decide (i.1 % 2 = 0), if kolakoskiWord i.1 then 1 else 2)) := fun r ↦ by
    rcases r with _ | _ | k
    · simp [kolakoskiRunPrefix, wordOfRuns_nil]
    · have hk0 : kolakoskiWord 0 = true := rfl
      simp [kolakoskiRunPrefix, hk0, wordOfRuns_cons, wordOfRuns_nil]
    · induction k with
      | zero =>
        have hk0 : kolakoskiWord 0 = true := rfl; have hk1 : kolakoskiWord 1 = false := rfl
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
        simp [kolakoskiRunPrefix, hk0, hk1, wordOfRuns_cons, wordOfRuns_nil]
      | succ k ih =>
        have hk2 : k + 2 < (kolakoskiRunPrefix (k + 2)).length := by
          have := length_kolakoskiRunPrefix_ge k; omega
        have hget : (kolakoskiRunPrefix (k + 2)).getD (k + 2) true = kolakoskiWord (k + 2) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
          exact getElem_kolakoskiRunPrefix_eq (k + 2) (k + 2) hk2
        have hstep : kolakoskiRunPrefix (k + 3) = kolakoskiRunPrefix (k + 2) ++
            List.replicate (if kolakoskiWord (k + 2) then 1 else 2)
              (decide ((k + 2) % 2 = 0)) := by change kolakoskiRunPrefix (k + 2) ++ _ = _; rw [hget]
        have hofFn : (List.ofFn fun i : Fin (k + 3) ↦
            (decide (i.1 % 2 = 0), if kolakoskiWord i.1 then 1 else 2)) =
            (List.ofFn fun i : Fin (k + 2) ↦
              (decide (i.1 % 2 = 0), if kolakoskiWord i.1 then 1 else 2)) ++
            [(decide ((k + 2) % 2 = 0), if kolakoskiWord (k + 2) then 1 else 2)] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [hstep, ih, hofFn, wordOfRuns_append, wordOfRuns_cons, wordOfRuns_nil, List.append_nil]
  rw [hspec m, wordOfRunLengths_def, binaryRunSpec_def]
  congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Every finite prefix of `kolakoskiWord` is doubly binary. -/
theorem isDoublyBinaryWord_infPrefix_kolakoskiWord (n : ℕ) :
    IsDoublyBinaryWord (List.infPrefix kolakoskiWord n) := by
  let ns := List.ofFn fun i : Fin (n + 2) ↦ if kolakoskiWord i.1 then 1 else 2
  have hpos : ∀ x ∈ ns, 1 ≤ x := fun x hx ↦ by
    rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; split_ifs <;> omega
  have hruns : runs (kolakoskiRunPrefix (n + 2)) =
      (binaryRunSpec ns).map fun p ↦ List.replicate p.2 p.1 := by
    rw [kolakoskiRunPrefix_eq_wordOfRunLengths, wordOfRunLengths_def,
      runs_wordOfRuns (isRunSpec_binaryRunSpec hpos)]
  have hdb_full : IsDoublyBinaryWord (kolakoskiRunPrefix (n + 2)) := by
    rw [isDoublyBinaryWord_iff, hruns]; intro u hu
    rw [List.mem_map] at hu; obtain ⟨p, hp, rfl⟩ := hu
    rw [binaryRunSpec_def, List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
    simp only [List.length_replicate, ns, List.getElem_ofFn]; split_ifs <;> simp
  have hlen : n ≤ (kolakoskiRunPrefix (n + 2)).length := by
    have := length_kolakoskiRunPrefix_ge n; omega
  have htake : (kolakoskiRunPrefix (n + 2)).take n = List.infPrefix kolakoskiWord n := by
    have h := congrArg (List.take n) (kolakoskiRunPrefix_eq_infPrefix (n + 2))
    rwa [List.infPrefix_take, Nat.min_eq_left hlen] at h
  rw [← htake, isDoublyBinaryWord_iff]
  intro u hu
  obtain ⟨a, r, hr_pos, rfl⟩ := exists_replicate_of_mem_runs hu
  simp only [List.length_replicate]; by_contra hnot; have hr3 : 3 ≤ r := by omega
  have hu_inf : List.replicate r a <:+: (kolakoskiRunPrefix (n + 2)).take n := by
    obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp hu
    have hflat := flatten_runs ((kolakoskiRunPrefix (n + 2)).take n)
    rw [hst, List.flatten_append, List.flatten_cons] at hflat
    exact ⟨s.flatten, t.flatten, by simpa [List.append_assoc] using hflat⟩
  obtain ⟨x, y, hxy⟩ := hu_inf.trans (List.take_prefix n _).isInfix
  have hmem_runs : ∃ v ∈ runs (kolakoskiRunPrefix (n + 2)), 3 ≤ v.length := by
    let w := kolakoskiRunPrefix (n + 2)
    have hxy_w : x ++ (List.replicate r a ++ y) = w := by simpa [List.append_assoc, w] using hxy
    have hlen_w : x.length + (r + y.length) = w.length := by
      have hl := congrArg List.length hxy_w; simpa using hl
    have hp0 : x.length + 2 < w.length := by omega
    have hw_at : ∀ d (hd : d < r), w[x.length + d]'(by omega) = a := fun d hd ↦ by
      have hget : (x ++ (List.replicate r a ++ y))[x.length + d]'(by simp; omega) = a := by
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by simp; omega)]; simp
      exact (List.getElem_of_eq hxy_w.symm (by omega)).trans hget
    let i₀ : Fin w.length := ⟨x.length, by omega⟩
    let i₁ : Fin w.length := ⟨x.length + 1, by omega⟩
    let i₂ : Fin w.length := ⟨x.length + 2, hp0⟩
    have hr01 : runIndexOf w i₀ = runIndexOf w i₁ :=
      (runIndexOf_eq_iff_of_succ w rfl).mpr ((hw_at 0 (by omega)).trans (hw_at 1 (by omega)).symm)
    have hr12 : runIndexOf w i₁ = runIndexOf w i₂ :=
      (runIndexOf_eq_iff_of_succ w rfl).mpr ((hw_at 1 (by omega)).trans (hw_at 2 (by omega)).symm)
    let u₀ := runIndexOf w i₀
    refine ⟨(runs w)[u₀.1], List.getElem_mem u₀.2, ?_⟩
    rw [← runLen_def w u₀, ← card_runSupport w u₀]
    have hsub : ({i₀, i₁, i₂} : Finset (Fin w.length)) ⊆ runSupport w u₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_runSupport_runIndexOf w i₀
      · exact mem_runSupport_iff_runIndexOf_eq.mpr hr01.symm
      · exact mem_runSupport_iff_runIndexOf_eq.mpr (hr01.trans hr12).symm
    have h3 : ({i₀, i₁, i₂} : Finset (Fin w.length)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [i₁, i₂, Fin.ext_iff]
      · simp [i₀, i₁, i₂, Fin.ext_iff]
    exact h3 ▸ Finset.card_le_card hsub
  obtain ⟨v, hv, hv3⟩ := hmem_runs
  have hv12 := (isDoublyBinaryWord_iff _).mp hdb_full v hv; omega

theorem infPrefix_kolakoskiWord_sixteen :
    List.infPrefix kolakoskiWord 16 =
      [true, false, false, true, true, false, true, false,
       false, true, false, false, true, true, false, true] := by
  have h16 : 16 ≤ (kolakoskiRunPrefix 11).length := by decide
  have htake : (kolakoskiRunPrefix 11).take 16 =
      [true, false, false, true, true, false, true, false,
       false, true, false, false, true, true, false, true] := by decide
  have hpref := congrArg (List.take 16) (kolakoskiRunPrefix_eq_infPrefix 11)
  rw [List.infPrefix_take, Nat.min_eq_left h16, htake] at hpref; exact hpref.symm

/-- Among lengths $n \le 16$, `List.infPrefix kolakoskiWord n` is an even word if and only if
$n \in \{0, 4, 8, 16\}$. -/
theorem isEvenWord_infPrefix_kolakoskiWord_le_sixteen_iff {n : ℕ} (hn : n ≤ 16) :
    IsEvenWord (List.infPrefix kolakoskiWord n) ↔ n = 0 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
  have hpref : List.infPrefix kolakoskiWord n = (List.infPrefix kolakoskiWord 16).take n := by
    have h := congrArg (List.take n) infPrefix_kolakoskiWord_sixteen
    rw [List.infPrefix_take, Nat.min_eq_left hn] at h
    exact h.trans (by rw [← infPrefix_kolakoskiWord_sixteen])
  rw [hpref, infPrefix_kolakoskiWord_sixteen, isEvenWord_bool_iff]
  revert n hn; decide

private theorem kolakoski_del2 {n : ℕ} (hn : n ≤ 16) {w : List Bool}
    (htake : (List.infPrefix kolakoskiWord 16).take n = w)
    (hchk : checkShuffleSquareBool w = false) {I J : Finset (Fin w.length)}
    (htw : IsTwins w I J) (hcard : 2 * I.card + 2 = w.length) (hev : IsEvenWord w) :
    IsEvenWord (List.infPrefix kolakoskiWord n) ∧
      ¬ IsShuffleSquare (List.infPrefix kolakoskiWord n) ∧
      shuffleDeletionDist (List.infPrefix kolakoskiWord n) = 2 := by
  have hpref : List.infPrefix kolakoskiWord n = w := by
    have h := congrArg (List.take n) infPrefix_kolakoskiWord_sixteen
    rw [List.infPrefix_take, Nat.min_eq_left hn] at h
    exact h.trans (by rw [← infPrefix_kolakoskiWord_sixteen, htake])
  have hnss := not_isShuffleSquare_of_check_false hchk
  have hle := shuffleDeletionDist_le_of_isTwins htw
  have hne0 : shuffleDeletionDist w ≠ 0 := mt (shuffleDeletionDist_eq_zero_iff w).mp hnss
  have hbnd := two_mul_maxTwinLen_le_length w
  rw [shuffleDeletionDist_def] at hle hne0 ⊢; rw [hpref]; exact ⟨hev, hnss, by omega⟩

/-- The first nonempty even prefix of `kolakoskiWord` has length $4$ ($\mathtt{1221}$), is not a
shuffle square, and has deletion distance $2$. -/
theorem deletionDist_infPrefix_kolakoskiWord_four :
    IsEvenWord (List.infPrefix kolakoskiWord 4) ∧
      ¬ IsShuffleSquare (List.infPrefix kolakoskiWord 4) ∧
      shuffleDeletionDist (List.infPrefix kolakoskiWord 4) = 2 :=
  kolakoski_del2 (by omega) (by rw [infPrefix_kolakoskiWord_sixteen]; rfl) (by decide)
    ((isTwins_iff [true, false, false, true] {1} {2}).mpr (by
      rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; decide))
    (by decide) (by rw [isEvenWord_bool_iff]; decide)

/-- The second nonempty even prefix of `kolakoskiWord` has length $8$ ($\mathtt{12211212}$), is not
a shuffle square, and has deletion distance $2$. -/
theorem deletionDist_infPrefix_kolakoskiWord_eight :
    IsEvenWord (List.infPrefix kolakoskiWord 8) ∧
      ¬ IsShuffleSquare (List.infPrefix kolakoskiWord 8) ∧
      shuffleDeletionDist (List.infPrefix kolakoskiWord 8) = 2 :=
  kolakoski_del2 (by omega) (by rw [infPrefix_kolakoskiWord_sixteen]; rfl) (by decide)
    ((isTwins_iff [true, false, false, true, true, false, true, false] {0,1,2} {3,5,7}).mpr (by
      rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; decide))
    (by decide) (by rw [isEvenWord_bool_iff]; decide)

/-- The third nonempty even prefix of `kolakoskiWord`, of length $16$
($\mathtt{1221121221221121}$), is a shuffle square with perfect twins $\mathtt{12212121}$. -/
theorem isShuffleSquare_infPrefix_kolakoskiWord_sixteen :
    IsShuffleSquare (List.infPrefix kolakoskiWord 16) := by
  rw [infPrefix_kolakoskiWord_sixteen]
  exact isShuffleSquare_of_finset_witness _ {0, 1, 2, 3, 5, 6, 10, 12} (by decide) (by decide)

/-- Affirmative answer to Question 1 of Section 6.1: there exists a positive-length prefix of the
Kolakoski word that is a shuffle square. -/
theorem exists_pos_isShuffleSquare_infPrefix_kolakoskiWord :
    ∃ n : ℕ, 1 ≤ n ∧ IsShuffleSquare (List.infPrefix kolakoskiWord n) :=
  ⟨16, by decide, isShuffleSquare_infPrefix_kolakoskiWord_sixteen⟩

end Papers.arxiv_2503_22043

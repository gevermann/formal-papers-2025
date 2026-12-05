module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/


public import Papers.arxiv_2505_11947.SparseDigraph

/-!
# Linear-Time Maximal Zig-Zag Trail Decomposition (Proposition 5)

Constructive linear-time maximal zig-zag trail decomposition algorithm (`compZigZagDecomp`) and
its full correctness, classification, adjacency, and `O(|E(N)|)` step-count specification
(`compZigZagDecomp_spec`) for rooted binary phylogenetic networks.

## Main declarations

- `compZigZagDecomp`, `compZigZagDecomp_spec`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2.2, Proposition 5
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

section TrailDecomposition

private def buildVertsTF {W : Type*} {m : ℕ} (hm : 1 ≤ m) (e : Fin m → W × W)
    (i : Fin (m + 1)) : W :=
  if hi : i.1 < m then if Even i.1 then (e ⟨i.1, hi⟩).2 else (e ⟨i.1, hi⟩).1
  else if Even m then (e ⟨m - 1, by omega⟩).2 else (e ⟨m - 1, by omega⟩).1

private lemma buildVertsTF_spec {W : Type*} {m : ℕ} (hm : 1 ≤ m) {e : Fin m → W × W}
    (ht : ∀ k, (hk : 2 * k + 1 < m) → (e ⟨2 * k, by omega⟩).1 = (e ⟨2 * k + 1, hk⟩).1)
    (hh : ∀ k, (hk : 2 * k + 2 < m) → (e ⟨2 * k + 1, by omega⟩).2 = (e ⟨2 * k + 2, hk⟩).2) :
    (∀ k, (hk : 2 * k < m) → e ⟨2 * k, hk⟩ =
      (buildVertsTF hm e ⟨2 * k + 1, by omega⟩, buildVertsTF hm e ⟨2 * k, by omega⟩)) ∧
    (∀ k, (hk : 2 * k + 1 < m) → e ⟨2 * k + 1, hk⟩ =
      (buildVertsTF hm e ⟨2 * k + 1, by omega⟩, buildVertsTF hm e ⟨2 * k + 2, by omega⟩)) := by
  have hev : ∀ k, Even (2 * k) := fun k ↦ ⟨k, by omega⟩
  have hnev : ∀ k, ¬ Even (2 * k + 1) := fun k ⟨r, hr⟩ ↦ by omega
  refine ⟨fun k hk ↦ Prod.ext ?_ ?_, fun k hk ↦ Prod.ext ?_ ?_⟩
  · dsimp [buildVertsTF]; split_ifs with h1 h2 h3
    · exact (hnev k h2).elim
    · exact ht k h1
    · obtain ⟨r, hr⟩ := h3; omega
    · exact congrArg (fun j ↦ (e j).1) (Fin.ext (by dsimp; omega))
  · dsimp [buildVertsTF]; simp [hk, hev k]
  · dsimp [buildVertsTF]; simp [hk, hnev k]
  · dsimp [buildVertsTF]; split_ifs with h1 h2 h3
    · exact hh k h1
    · exact (h2 ⟨k + 1, by omega⟩).elim
    · exact congrArg (fun j ↦ (e j).2) (Fin.ext (by dsimp; omega))
    · exact (h3 ⟨k + 1, by omega⟩).elim

private def buildVertsHF {W : Type*} {m : ℕ} (hm : 1 ≤ m) (e : Fin m → W × W) :
    Fin (m + 1) → W := buildVertsTF hm (Prod.swap ∘ e)

private lemma buildVertsHF_spec {W : Type*} {m : ℕ} (hm : 1 ≤ m) {e : Fin m → W × W}
    (hh : ∀ k, (hk : 2 * k + 1 < m) → (e ⟨2 * k, by omega⟩).2 = (e ⟨2 * k + 1, hk⟩).2)
    (ht : ∀ k, (hk : 2 * k + 2 < m) → (e ⟨2 * k + 1, by omega⟩).1 = (e ⟨2 * k + 2, hk⟩).1) :
    (∀ k, (hk : 2 * k < m) → e ⟨2 * k, hk⟩ =
      (buildVertsHF hm e ⟨2 * k, by omega⟩, buildVertsHF hm e ⟨2 * k + 1, by omega⟩)) ∧
    (∀ k, (hk : 2 * k + 1 < m) → e ⟨2 * k + 1, hk⟩ =
      (buildVertsHF hm e ⟨2 * k + 2, by omega⟩, buildVertsHF hm e ⟨2 * k + 1, by omega⟩)) := by
  have hs := buildVertsTF_spec hm (e := Prod.swap ∘ e) hh ht
  exact ⟨fun k hk ↦ Prod.swap_inj.mp (hs.1 k hk), fun k hk ↦ Prod.swap_inj.mp (hs.2 k hk)⟩

private def findOther (nbrs : List ℕ) (cur s : ℕ) : Option ℕ × ℕ :=
  match nbrs with
  | [] => (none, s + 1)
  | [j] => (if j = cur then none else some j, s + 1)
  | j :: rest => if j = cur then findOther rest cur (s + 1) else (some j, s + 1)

private lemma findOther_spec (nbrs : List ℕ) (cur s : ℕ) :
    s + 1 ≤ (findOther nbrs cur s).2 ∧
    (findOther nbrs cur s).2 ≤ s + max 1 nbrs.length ∧
    (∀ nxt, (findOther nbrs cur s).1 = some nxt → nxt ∈ nbrs ∧ nxt ≠ cur) ∧
    ((findOther nbrs cur s).1 = none → ∀ j ∈ nbrs, j = cur) := by
  induction nbrs generalizing s with
  | nil => simp [findOther]
  | cons a rest ih =>
    cases rest with
    | nil =>
      dsimp [findOther]; split_ifs with h
      · subst h; simp
      · simp [h]
    | cons b bs =>
      dsimp [findOther]; split_ifs with h
      · subst h; obtain ⟨hs1, hs2, hsome, hnone⟩ := ih (s + 1)
        refine ⟨by omega, by simp at hs2 ⊢; omega, fun nxt hn ↦ ?_, fun hn j hj ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := hsome nxt hn; exact ⟨List.mem_cons_of_mem a h1, h2⟩
        · rcases List.mem_cons.mp hj with rfl | hj'; exacts [rfl, hnone hn j hj']
      · refine ⟨by omega, by simp, fun nxt hn ↦ ?_, fun hn ↦ by simp at hn⟩
        cases hn; exact ⟨List.mem_cons_self, h⟩

private def walkDir {n : ℕ} (d : ArcIndexData n) (start : ℕ) :
    ℕ → Bool → ℕ → Vector Bool d.arcs.size → List ℕ → ℕ →
      List ℕ × Vector Bool d.arcs.size × Bool × ℕ
  | _, _, 0, uv, acc, s => (acc, uv, false, s + 1)
  | cur, shareTail, fuel + 1, uv, acc, s =>
    if hcur : cur < d.arcs.size then
      let nbrs := if shareTail then d.outArcs[d.arcs[cur].1] else d.inArcs[d.arcs[cur].2]
      let fo := findOther nbrs cur s
      match fo.1 with
      | none => (acc, uv, false, fo.2 + 1)
      | some nxt =>
        if hnxt : nxt < d.arcs.size then
          if uv[nxt] then
            walkDir d start nxt (!shareTail) fuel (uv.set nxt false) (nxt :: acc) (fo.2 + 1)
          else (acc, uv, nxt == start, fo.2 + 1)
        else (acc, uv, false, fo.2 + 1)
    else (acc, uv, false, s + 1)

private def orientTrail {n : ℕ} (d : ArcIndexData n) (closed : Bool) (L : List ℕ) :
    TrailKind × List ℕ :=
  if closed then (.crown, L)
  else if L.length % 2 = 0 then
    match L with
    | x₀ :: x₁ :: _ =>
      if hx₀ : x₀ < d.arcs.size then if hx₁ : x₁ < d.arcs.size then
        if d.arcs[x₀].1 == d.arcs[x₁].1 then (.mFence, L) else (.wFence, L)
      else (.wFence, L) else (.wFence, L)
    | _ => (.nFence, L)
  else if L.length = 1 then (.nFence, L)
  else match L with
    | x₀ :: x₁ :: _ =>
      if hx₀ : x₀ < d.arcs.size then if hx₁ : x₁ < d.arcs.size then
        if d.arcs[x₀].1 == d.arcs[x₁].1 then (.nFence, L.reverse) else (.nFence, L)
      else (.nFence, L) else (.nFence, L)
    | _ => (.nFence, L)

private lemma orientTrail_mem {n : ℕ} (d : ArcIndexData n) (closed : Bool) (L : List ℕ) :
    (orientTrail d closed L).2 = L ∨ (orientTrail d closed L).2 = L.reverse := by
  dsimp [orientTrail]; split_ifs
  · exact .inl rfl
  · rcases L with _ | ⟨a, _ | ⟨b, _⟩⟩
    exacts [.inl rfl, .inl rfl, by dsimp; split_ifs <;> exact .inl rfl]
  · exact .inl rfl
  · rcases L with _ | ⟨a, _ | ⟨b, _⟩⟩; exacts [.inl rfl, .inl rfl, by dsimp; split_ifs <;> simp]

private def mapArcs {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V)
    (arcs : Array (Fin n × Fin n)) : List ℕ → List (V × V)
  | [] => []
  | j :: rest =>
    if hj : j < arcs.size then
      (vertEquiv arcs[j].1, vertEquiv arcs[j].2) :: mapArcs vertEquiv arcs rest
    else mapArcs vertEquiv arcs rest

private lemma mapArcs_length {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V)
    (arcs : Array (Fin n × Fin n)) (L : List ℕ) (hL : ∀ j ∈ L, j < arcs.size) :
    (mapArcs vertEquiv arcs L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp [mapArcs, hL a List.mem_cons_self, ih fun j hj ↦ hL j (List.mem_cons_of_mem a hj)]

private lemma mapArcs_mem_iff {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V)
    (arcs : Array (Fin n × Fin n)) (L : List ℕ) (hL : ∀ j ∈ L, j < arcs.size) (e : V × V) :
    e ∈ mapArcs vertEquiv arcs L ↔
      ∃ j ∈ L, ∃ hj : j < arcs.size, (vertEquiv arcs[j].1, vertEquiv arcs[j].2) = e := by
  induction L with
  | nil => simp [mapArcs]
  | cons a t ih =>
    have ha : a < arcs.size := hL a List.mem_cons_self
    simp only [mapArcs, ha, ↓reduceDIte, List.mem_cons,
      ih fun j hj ↦ hL j (List.mem_cons_of_mem a hj)]
    refine ⟨by rintro (rfl | ⟨j, hj, hlt, he⟩)
               · exact ⟨a, .inl rfl, ha, rfl⟩
               · exact ⟨j, .inr hj, hlt, he⟩,
      by rintro ⟨j, hj, hlt, he⟩; rcases hj with rfl | hj'
         · exact .inl he.symm
         · exact .inr ⟨j, hj', hlt, he⟩⟩

private lemma mapArcs_nodup {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V)
    (arcs : Array (Fin n × Fin n)) (hnodup_arcs : arcs.toList.Nodup) (L : List ℕ)
    (hnodup : L.Nodup) (hL : ∀ j ∈ L, j < arcs.size) :
    (mapArcs vertEquiv arcs L).Nodup := by
  induction L with
  | nil => simp [mapArcs]
  | cons a t ih =>
    have ha : a < arcs.size := hL a List.mem_cons_self
    have ht : ∀ j ∈ t, j < arcs.size := fun j hj ↦ hL j (List.mem_cons_of_mem a hj)
    obtain ⟨han, hnd_t⟩ := List.nodup_cons.mp hnodup
    simp only [mapArcs, ha, ↓reduceDIte, List.nodup_cons]
    refine ⟨fun hmem ↦ han ?_, ih hnd_t ht⟩
    obtain ⟨j, hj, hlt, heq⟩ := (mapArcs_mem_iff vertEquiv arcs t ht _).mp hmem
    have hpair : arcs.toList[j] = arcs.toList[a] :=
      Prod.ext (vertEquiv.injective (Prod.mk.inj heq).1)
        (vertEquiv.injective (Prod.mk.inj heq).2)
    have hidx : j = a := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup_arcs)
      (a₁ := ⟨j, by simpa using hlt⟩) (a₂ := ⟨a, by simpa using ha⟩) hpair)
    exact hidx ▸ hj

private lemma mapArcs_getElem {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V)
    (arcs : Array (Fin n × Fin n)) (L : List ℕ) (hL : ∀ j ∈ L, j < arcs.size)
    (k : ℕ) (hk : k < (mapArcs vertEquiv arcs L).length) :
    have hk' : k < L.length := by rwa [← mapArcs_length vertEquiv arcs L hL]
    (mapArcs vertEquiv arcs L)[k] =
      (vertEquiv (arcs[L[k]]'(hL _ (List.getElem_mem hk'))).1,
       vertEquiv (arcs[L[k]]'(hL _ (List.getElem_mem hk'))).2) := by
  induction L generalizing k with
  | nil => simp [mapArcs] at hk
  | cons a t ih =>
    have ha : a < arcs.size := hL a List.mem_cons_self
    have ht : ∀ j ∈ t, j < arcs.size := fun j hj ↦ hL j (List.mem_cons_of_mem a hj)
    cases k with
    | zero => simp [mapArcs, ha]
    | succ k =>
      have hk_t : k < (mapArcs vertEquiv arcs t).length := by
        simp only [mapArcs, ha, ↓reduceDIte, List.length_cons] at hk; omega
      simpa [mapArcs, ha] using ih ht k hk_t

private def AdjOk {n : ℕ} (d : ArcIndexData n) : Prop :=
  d.arcs.toList.Nodup ∧
  (∀ (w : Fin n) i, i ∈ d.outArcs[w] ↔ ∃ hi : i < d.arcs.size, d.arcs[i].1 = w) ∧
  (∀ (w : Fin n) i, i ∈ d.inArcs[w] ↔ ∃ hi : i < d.arcs.size, d.arcs[i].2 = w) ∧
  ∀ w : Fin n, (d.outArcs[w]).Nodup ∧ (d.outArcs[w]).length ≤ 2 ∧
    (d.inArcs[w]).Nodup ∧ (d.inArcs[w]).length ≤ 2

private def Mate {n : ℕ} (d : ArcIndexData n) (dir : Bool) (i j : ℕ) : Prop :=
  ∃ (hi : i < d.arcs.size) (hj : j < d.arcs.size), i ≠ j ∧
    (if dir then d.arcs[i].1 = d.arcs[j].1 else d.arcs[i].2 = d.arcs[j].2)

private lemma Mate.symm {n : ℕ} {d : ArcIndexData n} {dir : Bool} {i j : ℕ}
    (h : Mate d dir i j) : Mate d dir j i := by
  obtain ⟨hi, hj, hne, heq⟩ := h
  refine ⟨hj, hi, hne.symm, ?_⟩; cases dir <;> simpa using heq.symm

private lemma Mate.not_both {n : ℕ} {d : ArcIndexData n} (hd : d.arcs.toList.Nodup) {i j : ℕ}
    (ht : Mate d true i j) (hh : Mate d false i j) : False := by
  obtain ⟨hi, hj, hne, h1⟩ := ht; obtain ⟨_, _, _, h2⟩ := hh
  have hp : d.arcs.toList[i] = d.arcs.toList[j] := Prod.ext h1 h2
  exact hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hd)
    (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) hp))

private lemma list_other_unique {L : List ℕ} (hnd : L.Nodup) (hlen : L.length ≤ 2)
    {x y₁ y₂ : ℕ} (hx : x ∈ L) (hy₁ : y₁ ∈ L) (hy₂ : y₂ ∈ L) (h1 : y₁ ≠ x) (h2 : y₂ ≠ x) :
    y₁ = y₂ := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · cases hx
  · simp only [List.mem_singleton] at hx hy₁ hy₂; omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true] at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy₁ hy₂; omega
  · simp at hlen

private lemma Mate.subsingleton {n : ℕ} {d : ArcIndexData n} (hAdj : AdjOk d) {dir : Bool}
    {i j₁ j₂ : ℕ} (h₁ : Mate d dir i j₁) (h₂ : Mate d dir i j₂) : j₁ = j₂ := by
  obtain ⟨hi, hj₁, hne₁, heq₁⟩ := h₁; obtain ⟨_, hj₂, hne₂, heq₂⟩ := h₂
  cases dir
  · exact list_other_unique (hAdj.2.2.2 _).2.2.1 (hAdj.2.2.2 _).2.2.2
      ((hAdj.2.2.1 _ _).mpr ⟨hi, rfl⟩) ((hAdj.2.2.1 _ _).mpr ⟨hj₁, heq₁.symm⟩)
      ((hAdj.2.2.1 _ _).mpr ⟨hj₂, heq₂.symm⟩) hne₁.symm hne₂.symm
  · exact list_other_unique (hAdj.2.2.2 _).1 (hAdj.2.2.2 _).2.1
      ((hAdj.2.1 _ _).mpr ⟨hi, rfl⟩) ((hAdj.2.1 _ _).mpr ⟨hj₁, heq₁.symm⟩)
      ((hAdj.2.1 _ _).mpr ⟨hj₂, heq₂.symm⟩) hne₁.symm hne₂.symm

private def trueCount {m : ℕ} (uv : Vector Bool m) : ℕ :=
  ∑ j : Fin m, if uv[j.1] then 1 else 0

private lemma trueCount_le {m : ℕ} (uv : Vector Bool m) : trueCount uv ≤ m := by
  calc trueCount uv = ∑ j : Fin m, if uv[j.1] then 1 else 0 := rfl
    _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
    _ = m := by simp

private lemma trueCount_set_false {m : ℕ} (uv : Vector Bool m) {i : ℕ} (hi : i < m)
    (ht : uv[i] = true) : trueCount (uv.set i false) + 1 = trueCount uv := by
  dsimp [trueCount]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m))]
  have hi1 : (if (uv.set i false)[(⟨i, hi⟩ : Fin m).1] = true then 1 else 0) = 0 := by simp
  have hi2 : (if uv[(⟨i, hi⟩ : Fin m).1] = true then 1 else 0) = 1 := by simp [ht]
  have hsum : ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m),
        (if (uv.set i false)[j.1] = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), (if uv[j.1] = true then 1 else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : i ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
      rw [Vector.getElem_set_ne hi j.2 hne]
  rw [hi1, hi2, hsum]; omega

private def IsRevAlt {n : ℕ} (d : ArcIndexData n) : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | dir, a :: b :: t => Mate d (!dir) a b ∧ IsRevAlt d (!dir) (b :: t)

private def IsFwdAlt {n : ℕ} (d : ArcIndexData n) : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | dir, a :: b :: t => Mate d dir a b ∧ IsFwdAlt d (!dir) (b :: t)

private lemma isRevAlt_getElem {n : ℕ} {d : ArcIndexData n} {dir : Bool} {L : List ℕ}
    (h : IsRevAlt d dir L) : ∀ j : ℕ, (hj : j + 1 < L.length) →
    Mate d (if Even j then !dir else dir) L[j] L[j + 1] := by
  induction L generalizing dir with
  | nil => intro _ hj; simp at hj
  | cons a t ih =>
    cases t with
    | nil => intro _ hj; simp at hj
    | cons b bs =>
      intro j hj; cases j with
      | zero => simpa using h.1
      | succ j =>
        have ihj := ih h.2 j (by simp at hj ⊢; omega)
        by_cases hj' : Even j <;>
          (simp only [Nat.even_add_one, hj', ↓reduceIte, Bool.not_not] at ihj ⊢; exact ihj)

private lemma isFwdAlt_getElem {n : ℕ} {d : ArcIndexData n} {dir : Bool} {L : List ℕ}
    (h : IsFwdAlt d dir L) : ∀ j : ℕ, (hj : j + 1 < L.length) →
    Mate d (if Even j then dir else !dir) L[j] L[j + 1] := by
  induction L generalizing dir with
  | nil => intro _ hj; simp at hj
  | cons a t ih =>
    cases t with
    | nil => intro _ hj; simp at hj
    | cons b bs =>
      intro j hj; cases j with
      | zero => simpa using h.1
      | succ j =>
        have ihj := ih h.2 j (by simp at hj ⊢; omega)
        by_cases hj' : Even j <;>
          (simp only [Nat.even_add_one, hj', ↓reduceIte, Bool.not_not] at ihj ⊢; exact ihj)

private lemma isRevAlt_of_getElem {n : ℕ} {d : ArcIndexData n} {dir : Bool} {L : List ℕ}
    (h : ∀ j : ℕ, (hj : j + 1 < L.length) →
      Mate d (if Even j then !dir else dir) L[j] L[j + 1]) : IsRevAlt d dir L := by
  induction L generalizing dir with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b bs =>
      refine ⟨by simpa using h 0 (by simp), ih fun j hj ↦ ?_⟩
      have h1 := h (j + 1) (by simp at hj ⊢; omega)
      by_cases hj' : Even j <;>
        (simp only [Nat.even_add_one, hj', ↓reduceIte, Bool.not_not] at h1 ⊢; exact h1)

private lemma isFwdAlt_of_getElem {n : ℕ} {d : ArcIndexData n} {dir : Bool} {L : List ℕ}
    (h : ∀ j : ℕ, (hj : j + 1 < L.length) →
      Mate d (if Even j then dir else !dir) L[j] L[j + 1]) : IsFwdAlt d dir L := by
  induction L generalizing dir with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b bs =>
      refine ⟨by simpa using h 0 (by simp), ih fun j hj ↦ ?_⟩
      have h1 := h (j + 1) (by simp at hj ⊢; omega)
      by_cases hj' : Even j <;>
        (simp only [Nat.even_add_one, hj', ↓reduceIte, Bool.not_not] at h1 ⊢; exact h1)

private lemma isRevAlt_mate_mem {n : ℕ} {d : ArcIndexData n} (hAdj : AdjOk d) {dir : Bool}
    {L : List ℕ} (hnd : L.Nodup) (halt : IsRevAlt d dir L) (hne : L ≠ [])
    {nxt : ℕ} (hmem : nxt ∈ L) (hmate : Mate d dir (L.head hne) nxt) :
    4 ≤ L.length ∧ Even L.length ∧ nxt = L.getLast hne := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hhead : L.head hne = L[0] := by
    cases L with | nil => exact absurd rfl hne | cons _ _ => rfl
  rw [hhead] at hmate
  have hinj : ∀ a b : ℕ, (ha : a < L.length) → (hb : b < L.length) → L[a] = L[b] → a = b :=
    fun a b ha hb heq ↦ congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
  have hm0 : m ≠ 0 := by rintro rfl; exact hmate.2.2.1 rfl
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h01 := isRevAlt_getElem halt 0 (by omega)
    simp only [Even.zero, ↓reduceIte] at h01
    cases dir
    · exact Mate.not_both hAdj.1 h01 hmate
    · exact Mate.not_both hAdj.1 hmate h01
  have hm_last : m = L.length - 1 := by
    by_contra hne_last
    have hm2 : 2 ≤ m := by omega
    have hmp : m + 1 < L.length := by omega
    have hprev := (isRevAlt_getElem halt (m - 1) (by omega)).symm
    rw [show (L[m - 1 + 1]'(by omega)) = L[m] by congr 1; omega] at hprev
    have hnext := isRevAlt_getElem halt m hmp
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hpo : ¬ Even (m - 1) := by obtain ⟨k, rfl⟩ := hm_ev; exact fun ⟨r, hr⟩ ↦ by omega
      simp only [hpo, ↓reduceIte] at hprev
      have hsub := hinj 0 (m - 1) (by omega) (by omega) (Mate.subsingleton hAdj hmate.symm hprev)
      omega
    · have hno : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
      simp only [hno, ↓reduceIte] at hnext
      have hsub := hinj 0 (m + 1) (by omega) hmp (Mate.subsingleton hAdj hmate.symm hnext)
      omega
  have hev_len : Even L.length := by
    by_contra hodd
    have hm2 : 2 ≤ m := by omega
    have hev_m : Even m := by
      rw [Nat.not_even_iff_odd] at hodd; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have hpo : ¬ Even (m - 1) := by obtain ⟨k, hk⟩ := hev_m; exact fun ⟨r, hr⟩ ↦ by omega
    have hprev := (isRevAlt_getElem halt (m - 1) (by omega)).symm
    rw [show (L[m - 1 + 1]'(by omega)) = L[m] by congr 1; omega] at hprev
    simp only [hpo, ↓reduceIte] at hprev
    have hsub := hinj 0 (m - 1) (by omega) (by omega) (Mate.subsingleton hAdj hmate.symm hprev)
    omega
  refine ⟨by obtain ⟨k, hk⟩ := hev_len; omega, hev_len, ?_⟩
  rw [List.getLast_eq_getElem hne]; congr 1

private def ClosedUpTo {n : ℕ} (d : ArcIndexData n) (uv : Vector Bool d.arcs.size)
    (ex : List (ℕ × Bool)) : Prop :=
  ∀ x (hx : x < d.arcs.size), uv[x] = false → ∀ dir j, Mate d dir x j →
    (x, dir) ∈ ex ∨ ∃ hj : j < d.arcs.size, uv[j] = false

private lemma walkDir_list_inv {n : ℕ} (d : ArcIndexData n) (start cur : ℕ) (shareTail : Bool)
    (fuel : ℕ) (uv : Vector Bool d.arcs.size) (acc : List ℕ) (s : ℕ)
    (hcur : cur < d.arcs.size) (hnd : acc.Nodup)
    (hacc : ∀ x ∈ acc, ∃ hx : x < d.arcs.size, uv[x] = false) :
    let res := walkDir d start cur shareTail fuel uv acc s
    res.1.Nodup ∧ (∀ x ∈ acc, x ∈ res.1) ∧
    (∀ x ∈ res.1, ∃ hx : x < d.arcs.size, res.2.1[x] = false) := by
  induction fuel generalizing cur shareTail uv acc s with
  | zero => exact ⟨hnd, fun _ h ↦ h, hacc⟩
  | succ fuel ih =>
    dsimp only [walkDir]; simp only [hcur, ↓reduceDIte]
    rcases Option.eq_none_or_eq_some (findOther
        (if shareTail then d.outArcs[d.arcs[cur].1] else d.inArcs[d.arcs[cur].2]) cur s).1 with
        hfo | ⟨nxt, hfo⟩
    · simp only [hfo]; exact ⟨hnd, fun _ h ↦ h, hacc⟩
    · simp only [hfo]
      by_cases hnxt : nxt < d.arcs.size
      · simp only [hnxt, ↓reduceDIte]
        by_cases huv : uv[nxt] = true
        · simp only [huv, ↓reduceIte]
          have hn_nmem : nxt ∉ acc := fun h ↦ by obtain ⟨_, hf⟩ := hacc nxt h; simp [huv] at hf
          have ihres := ih nxt (!shareTail) (uv.set nxt false) (nxt :: acc)
            ((findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
              d.inArcs[d.arcs[cur].2]) cur s).2 + 1) hnxt
            (List.nodup_cons.mpr ⟨hn_nmem, hnd⟩) fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hnxt, by simp⟩
              · obtain ⟨hxlt, hxf⟩ := hacc x hx'
                exact ⟨hxlt, by
                  rw [Vector.getElem_set_ne hnxt hxlt (fun h ↦ hn_nmem (h ▸ hx'))]; exact hxf⟩
          exact ⟨ihres.1, fun x hx ↦ ihres.2.1 x (List.mem_cons_of_mem nxt hx), ihres.2.2⟩
        · have huv_f : uv[nxt] = false := Bool.eq_false_iff.mpr huv
          simp only [huv_f, Bool.false_eq_true, ↓reduceIte]; exact ⟨hnd, fun _ h ↦ h, hacc⟩
      · simp only [hnxt, ↓reduceDIte]; exact ⟨hnd, fun _ h ↦ h, hacc⟩

private lemma walkDir_spec {n : ℕ} (d : ArcIndexData n) (hAdj : AdjOk d)
    (start first cur : ℕ) (shareTail : Bool) (fuel : ℕ) (uv : Vector Bool d.arcs.size)
    (acc : List ℕ) (s : ℕ) (dir0 : Bool) (exBase : List (ℕ × Bool))
    (hfuel : trueCount uv + 1 ≤ fuel)
    (hcur : cur < d.arcs.size)
    (hdir : shareTail = (if Even acc.length then !dir0 else dir0))
    (hhead : acc.head? = some cur)
    (hlast : acc.getLast? = some first)
    (hnd : acc.Nodup)
    (halt : IsRevAlt d shareTail acc)
    (hacc : ∀ x ∈ acc, ∃ hx : x < d.arcs.size, uv[x] = false)
    (hclosed : ClosedUpTo d uv ((cur, shareTail) :: exBase)) :
    let res := walkDir d start cur shareTail fuel uv acc s
    res.1.Nodup ∧ (∀ x ∈ acc, x ∈ res.1) ∧
    (∀ x ∈ res.1, x ∈ acc ∨ ∃ hx : x < d.arcs.size, uv[x] = true) ∧
    (∀ x ∈ res.1, ∃ hx : x < d.arcs.size, res.2.1[x] = false) ∧
    (∀ x : ℕ, (hx : x < d.arcs.size) → res.2.1[x] = true → uv[x] = true) ∧
    (∀ x : ℕ, (hx : x < d.arcs.size) → res.2.1[x] = false → x ∈ res.1 ∨ uv[x] = false) ∧
    res.1.getLast? = some first ∧
    res.1.length + trueCount res.2.1 = acc.length + trueCount uv ∧
    s + 1 ≤ res.2.2.2 ∧ res.2.2.2 + 3 * trueCount res.2.1 ≤ s + 3 * trueCount uv + 3 ∧
    ∃ endDir endCur, res.1.head? = some endCur ∧ endCur < d.arcs.size ∧
      endDir = (if Even res.1.length then !dir0 else dir0) ∧ IsRevAlt d endDir res.1 ∧
      ((res.2.2.1 = false ∧ ClosedUpTo d res.2.1 exBase ∧ ∀ j, ¬ Mate d endDir endCur j) ∨
       (ClosedUpTo d res.2.1 ((endCur, endDir) :: exBase) ∧ ∃ nxt, Mate d endDir endCur nxt ∧
         (∃ hn : nxt < d.arcs.size, res.2.1[nxt] = false) ∧ res.2.2.1 = (nxt == start))) := by
  induction fuel generalizing cur shareTail uv acc s with
  | zero => omega
  | succ fuel ih =>
    dsimp only [walkDir]; simp only [hcur, ↓reduceDIte]
    set nbrs := if shareTail then d.outArcs[d.arcs[cur].1] else d.inArcs[d.arcs[cur].2]
    have hs1 : s + 1 ≤ (findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
        d.inArcs[d.arcs[cur].2]) cur s).2 := (findOther_spec nbrs cur s).1
    have hs2 : (findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
        d.inArcs[d.arcs[cur].2]) cur s).2 ≤ s + 2 := by
      have hlen : nbrs.length ≤ 2 := by
        dsimp [nbrs]; cases shareTail
        exacts [(hAdj.2.2.2 _).2.2.2, (hAdj.2.2.2 _).2.1]
      have h2 : (findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
          d.inArcs[d.arcs[cur].2]) cur s).2 ≤ s + max 1 nbrs.length :=
        (findOther_spec nbrs cur s).2.1
      omega
    have hnone_mate : (findOther nbrs cur s).1 = none → ∀ j, ¬ Mate d shareTail cur j := by
      intro hn j ⟨_, hj, hne, heq⟩
      have hmem : j ∈ nbrs := by
        dsimp [nbrs]; cases shareTail
        exacts [(hAdj.2.2.1 _ _).mpr ⟨hj, heq.symm⟩, (hAdj.2.1 _ _).mpr ⟨hj, heq.symm⟩]
      exact hne ((findOther_spec nbrs cur s).2.2.2 hn j hmem).symm
    rcases Option.eq_none_or_eq_some (findOther nbrs cur s).1 with hfo_fst | ⟨nxt, hfo_fst⟩
    · have hfo' : (findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
          d.inArcs[d.arcs[cur].2]) cur s).1 = none := hfo_fst
      simp only [hfo']
      refine ⟨hnd, fun _ h ↦ h, fun _ h ↦ .inl h, hacc, fun _ _ h ↦ h,
        fun _ _ h ↦ .inr h, hlast, trivial, by omega, by omega,
        shareTail, cur, hhead, hcur, hdir, halt, .inl ⟨trivial, fun x hx hxf dir j hm ↦ ?_,
          hnone_mate hfo_fst⟩⟩
      rcases hclosed x hx hxf dir j hm with hmem | hfalse
      · rcases List.mem_cons.mp hmem with heq | hex
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hm (hnone_mate hfo_fst j)
        · exact .inl hex
      · exact .inr hfalse
    · have hfo' : (findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
          d.inArcs[d.arcs[cur].2]) cur s).1 = some nxt := hfo_fst
      simp only [hfo']
      obtain ⟨hnxt_mem, hne_cur⟩ := (findOther_spec nbrs cur s).2.2.1 nxt hfo_fst
      have hmate : Mate d shareTail cur nxt := by
        dsimp [nbrs] at hnxt_mem
        rcases hst : shareTail with _ | _
        · rw [hst] at hnxt_mem; obtain ⟨hnxt, heq⟩ := (hAdj.2.2.1 _ _).mp hnxt_mem
          exact ⟨hcur, hnxt, hne_cur.symm, by simp [heq]⟩
        · rw [hst] at hnxt_mem; obtain ⟨hnxt, heq⟩ := (hAdj.2.1 _ _).mp hnxt_mem
          exact ⟨hcur, hnxt, hne_cur.symm, by simp [heq]⟩
      have hnxt : nxt < d.arcs.size := hmate.2.1
      simp only [hnxt, ↓reduceDIte]
      by_cases huv : uv[nxt] = true
      · simp only [huv, ↓reduceIte]
        have hn_nmem : nxt ∉ acc := fun h ↦ by obtain ⟨_, hf⟩ := hacc nxt h; simp [huv] at hf
        have hdir' : (!shareTail) = (if Even (nxt :: acc).length then !dir0 else dir0) := by
          simp only [List.length_cons, Nat.even_add_one, hdir]
          by_cases he : Even acc.length <;> simp [he]
        have hlast' : (nxt :: acc).getLast? = some first := by
          cases acc with | nil => simp at hhead | cons _ _ => simpa using hlast
        have halt' : IsRevAlt d (!shareTail) (nxt :: acc) := by
          cases acc with
          | nil => simp at hhead
          | cons a t =>
            have ha : a = cur := by simpa using hhead
            rw [ha] at halt ⊢; exact ⟨by simpa using hmate.symm, by simpa using halt⟩
        have hacc' : ∀ x ∈ nxt :: acc, ∃ hx : x < d.arcs.size, (uv.set nxt false)[x] = false := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hnxt, by simp⟩
          · obtain ⟨hxlt, hxf⟩ := hacc x hx'
            exact ⟨hxlt, by
              rw [Vector.getElem_set_ne hnxt hxlt (fun h ↦ hn_nmem (h ▸ hx'))]; exact hxf⟩
        have hclosed' : ClosedUpTo d (uv.set nxt false) ((nxt, !shareTail) :: exBase) := by
          intro x hx hxf dir j hm
          by_cases hxn : x = nxt
          · subst hxn
            by_cases hds : dir = !shareTail
            · subst hds; exact .inl List.mem_cons_self
            · have hds' : dir = shareTail := by revert hds; cases dir <;> cases shareTail <;> simp
              subst hds'
              have hj_eq : j = cur := Mate.subsingleton hAdj hm hmate.symm
              rw [hj_eq]
              have hcur_mem : cur ∈ acc := by
                cases hL : acc with
                | nil => simp [hL] at hhead
                | cons a t =>
                  simp only [hL, List.head?_cons, Option.some.injEq] at hhead
                  rw [hhead]; exact List.mem_cons_self
              obtain ⟨hc, hcf⟩ := hacc cur hcur_mem
              exact .inr ⟨hc, by rw [Vector.getElem_set_ne hnxt hc hne_cur]; exact hcf⟩
          · rw [Vector.getElem_set_ne hnxt hx (Ne.symm hxn)] at hxf
            rcases hclosed x hx hxf dir j hm with hmem | ⟨hj, hjf⟩
            · rcases List.mem_cons.mp hmem with heq | hex
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                have hj_eq : j = nxt := Mate.subsingleton hAdj hm hmate
                rw [hj_eq]; exact .inr ⟨hnxt, by simp⟩
              · exact .inl (List.mem_cons_of_mem _ hex)
            · by_cases hjn : j = nxt
              · rw [hjn]; exact .inr ⟨hnxt, by simp⟩
              · exact .inr ⟨hj, by rw [Vector.getElem_set_ne hnxt hj (Ne.symm hjn)]; exact hjf⟩
        have htc : trueCount (uv.set nxt false) + 1 = trueCount uv :=
          trueCount_set_false uv hnxt huv
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, endDir, endCur, hec, hec_lt, hed, halt_e,
          hdisj⟩ := ih nxt (!shareTail) (uv.set nxt false) (nxt :: acc)
            ((findOther (if shareTail then d.outArcs[d.arcs[cur].1] else
              d.inArcs[d.arcs[cur].2]) cur s).2 + 1) (by omega) hnxt hdir' rfl hlast'
            (List.nodup_cons.mpr ⟨hn_nmem, hnd⟩) halt' hacc' hclosed'
        refine ⟨r1, fun x hx ↦ r2 x (List.mem_cons_of_mem nxt hx), fun x hx ↦ ?_, r4,
          fun x hx ht ↦ ?_, fun x hx hf ↦ ?_, r7, ?_, by omega, by omega,
          endDir, endCur, hec, hec_lt, hed, halt_e, hdisj⟩
        · rcases r3 x hx with hmem | ⟨hxlt, ht⟩
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact .inr ⟨hnxt, huv⟩
            · exact .inl hmem'
          · by_cases hxn : x = nxt
            · subst hxn; simp [Vector.getElem_set_self] at ht
            · rw [Vector.getElem_set_ne hnxt hxlt (Ne.symm hxn)] at ht; exact .inr ⟨hxlt, ht⟩
        · have ht' := r5 x hx ht
          by_cases hxn : x = nxt
          · subst hxn; simp [Vector.getElem_set_self] at ht'
          · rwa [Vector.getElem_set_ne hnxt hx (Ne.symm hxn)] at ht'
        · rcases r6 x hx hf with hmem | hsf
          · exact .inl hmem
          · by_cases hxn : x = nxt
            · exact .inl (hxn ▸ r2 nxt List.mem_cons_self)
            · rw [Vector.getElem_set_ne hnxt hx (Ne.symm hxn)] at hsf; exact .inr hsf
        · simp only [List.length_cons] at r8; omega
      · have huv_f : uv[nxt] = false := Bool.eq_false_iff.mpr huv
        simp only [huv_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hnd, fun _ h ↦ h, fun _ h ↦ .inl h, hacc, fun _ _ h ↦ h,
          fun _ _ h ↦ .inr h, hlast, trivial, by omega, by omega,
          shareTail, cur, hhead, hcur, hdir, halt,
          .inr ⟨hclosed, nxt, hmate, ⟨hnxt, huv_f⟩, rfl⟩⟩

private lemma isRevAlt_reverse_false {n : ℕ} {d : ArcIndexData n} {L : List ℕ}
    (h : IsRevAlt d (if Even L.length then false else true) L) : IsRevAlt d false L.reverse := by
  refine isRevAlt_of_getElem fun k hk ↦ ?_
  have hlen : L.reverse.length = L.length := List.length_reverse
  rw [hlen] at hk
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hgetL : L[L.length - 1 - (k + 1)]'(by omega) = L[L.length - 2 - k]'(by omega) := by
    congr 1; omega
  rw [hgetL]
  have hm := (isRevAlt_getElem h (L.length - 2 - k) (by omega)).symm
  rw [show (L[L.length - 2 - k + 1]'(by omega)) = L[L.length - 1 - k] by congr 1; omega] at hm
  by_cases heL : Even L.length <;> simp only [heL, ↓reduceIte, Bool.not_false, Bool.not_true] at hm
  · obtain ⟨r, hr⟩ := heL
    have hev_iff : Even (L.length - 2 - k) ↔ Even k := by
      constructor <;> intro ⟨t, ht⟩
      · by_contra hnk; rw [Nat.not_even_iff_odd] at hnk; obtain ⟨s, hs⟩ := hnk; omega
      · exact ⟨r - 1 - t, by omega⟩
    by_cases hek : Even k
    · have h2 := hev_iff.mpr hek; simpa [hek, h2] using hm
    · have h2 : ¬ Even (L.length - 2 - k) := fun h' ↦ hek (hev_iff.mp h')
      simpa [hek, h2] using hm
  · rw [Nat.not_even_iff_odd] at heL; obtain ⟨r, hr⟩ := heL
    have hev_iff : Even (L.length - 2 - k) ↔ ¬ Even k := by
      refine ⟨fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ by omega, fun hnk ↦ ?_⟩
      rw [Nat.not_even_iff_odd] at hnk; obtain ⟨s, hs⟩ := hnk; exact ⟨r - 1 - s, by omega⟩
    by_cases hek : Even k
    · have h2 : ¬ Even (L.length - 2 - k) := fun h' ↦ hev_iff.mp h' hek
      simpa [hek, h2] using hm
    · have h2 := hev_iff.mpr hek; simpa [hek, h2] using hm

private lemma isFwdAlt_reverse_of_isRevAlt {n : ℕ} {d : ArcIndexData n} {L : List ℕ}
    (hodd : Odd L.length) (h : IsRevAlt d false L) : IsFwdAlt d false L.reverse := by
  refine isFwdAlt_of_getElem fun k hk ↦ ?_
  have hlen : L.reverse.length = L.length := List.length_reverse
  rw [hlen] at hk
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hgetL : L[L.length - 1 - (k + 1)]'(by omega) = L[L.length - 2 - k]'(by omega) := by
    congr 1; omega
  rw [hgetL]
  have hm := (isRevAlt_getElem h (L.length - 2 - k) (by omega)).symm
  rw [show (L[L.length - 2 - k + 1]'(by omega)) = L[L.length - 1 - k] by congr 1; omega] at hm
  obtain ⟨r, hr⟩ := hodd
  have hev_iff : Even (L.length - 2 - k) ↔ ¬ Even k := by
    refine ⟨fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ by omega, fun hnk ↦ ?_⟩
    rw [Nat.not_even_iff_odd] at hnk; obtain ⟨t, rfl⟩ := hnk; exact ⟨r - 1 - t, by omega⟩
  by_cases hek : Even k
  · have hno : ¬ Even (L.length - 2 - k) := fun h' ↦ (hev_iff.mp h') hek
    simpa [hek, hno] using hm
  · have hyes : Even (L.length - 2 - k) := hev_iff.mpr hek
    simpa [hek, hyes] using hm

private lemma isFwdAlt_of_isRevAlt_false {n : ℕ} {d : ArcIndexData n} {L : List ℕ}
    (h : IsRevAlt d false L) : IsFwdAlt d true L :=
  isFwdAlt_of_getElem fun j hj ↦ by simpa using isRevAlt_getElem h j hj

private lemma isFwdAlt_of_isRevAlt_true {n : ℕ} {d : ArcIndexData n} {L : List ℕ}
    (h : IsRevAlt d true L) : IsFwdAlt d false L :=
  isFwdAlt_of_getElem fun j hj ↦ by simpa using isRevAlt_getElem h j hj

private structure RawTrail (m : ℕ) where
  kind : TrailKind
  idxs : List ℕ
  nodup : idxs.Nodup
  nonempty : 1 ≤ idxs.length
  lt_size : ∀ j ∈ idxs, j < m

private def RawTrail.toCompTrail {V : Type*} {n : ℕ} (vertEquiv : Fin n ≃ V) (d : ArcIndexData n)
    (hd : d.arcs.toList.Nodup) (r : RawTrail d.arcs.size) : CompZigZagTrail V :=
  ⟨r.kind, mapArcs vertEquiv d.arcs r.idxs,
    mapArcs_nodup vertEquiv d.arcs hd r.idxs r.nodup r.lt_size,
    by rw [mapArcs_length vertEquiv d.arcs r.idxs r.lt_size]; exact r.nonempty⟩

private def rawDecompLoop {n : ℕ} (d : ArcIndexData n) (i fuel : ℕ)
    (uv : Vector Bool d.arcs.size) (acc : List (RawTrail d.arcs.size)) (s : ℕ) :
    List (RawTrail d.arcs.size) × ℕ :=
  match fuel with
  | 0 => (acc.reverse, s)
  | fuel + 1 =>
    if hi : i < d.arcs.size then
      if uv[i] then
        let uv₁ := uv.set i false
        let r1 := walkDir d i i true d.arcs.size uv₁ [i] s
        if r1.2.2.1 then
          have hinv1 := walkDir_list_inv d i i true d.arcs.size uv₁ [i] s hi
            (List.nodup_singleton i)
            fun x hx ↦ by
              rcases List.mem_singleton.mp hx with rfl; exact ⟨hi, by simp [uv₁]⟩
          let tr : RawTrail d.arcs.size :=
            ⟨.crown, r1.1, hinv1.1, by
                have hmem := hinv1.2.1 i List.mem_cons_self
                exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem),
              fun x hx ↦ (hinv1.2.2 x hx).1⟩
          rawDecompLoop d (i + 1) fuel r1.2.1 (tr :: acc) (r1.2.2.2 + r1.1.length)
        else
          have hinv1 := walkDir_list_inv d i i true d.arcs.size uv₁ [i] s hi
            (List.nodup_singleton i)
            fun x hx ↦ by
              rcases List.mem_singleton.mp hx with rfl; exact ⟨hi, by simp [uv₁]⟩
          let r2 := walkDir d i i false d.arcs.size r1.2.1 r1.1.reverse r1.2.2.2
          have hinv2 := walkDir_list_inv d i i false d.arcs.size r1.2.1 r1.1.reverse r1.2.2.2
            hi (List.nodup_reverse.mpr hinv1.1) fun x hx ↦ hinv1.2.2 x (List.mem_reverse.mp hx)
          let resO := orientTrail d false r2.1
          have hmem2 : r2.1 ≠ [] := List.ne_nil_of_mem
            (hinv2.2.1 i (List.mem_reverse.mpr (hinv1.2.1 i List.mem_cons_self)))
          have hmemO : resO.2.Nodup ∧ 1 ≤ resO.2.length ∧ ∀ x ∈ resO.2, x < d.arcs.size := by
            rcases orientTrail_mem d false r2.1 with heq | heq <;> rw [heq]
            · exact ⟨hinv2.1, List.length_pos_of_ne_nil hmem2, fun x hx ↦ (hinv2.2.2 x hx).1⟩
            · exact ⟨List.nodup_reverse.mpr hinv2.1,
                by rw [List.length_reverse]; exact List.length_pos_of_ne_nil hmem2,
                fun x hx ↦ (hinv2.2.2 x (List.mem_reverse.mp hx)).1⟩
          let tr : RawTrail d.arcs.size := ⟨resO.1, resO.2, hmemO.1, hmemO.2.1, hmemO.2.2⟩
          rawDecompLoop d (i + 1) fuel r2.2.1 (tr :: acc) (r2.2.2.2 + resO.2.length)
      else rawDecompLoop d (i + 1) fuel uv acc (s + 1)
    else (acc.reverse, s)

/-- Constructive linear-time maximal zig-zag trail decomposition. -/
def compZigZagDecomp {V : Type*} [Fintype V] {N : Digraph V} (S : SparseDigraphAdj N) :
    List (CompZigZagTrail V) × ℕ :=
  let d := indexArcs S
  let res := rawDecompLoop d 0 d.arcs.size (Vector.replicate d.arcs.size true) [] d.steps
  (res.1.map (RawTrail.toCompTrail S.vertEquiv d (indexArcs_spec S).1), res.2)

private def RawTrailOk {n : ℕ} (d : ArcIndexData n) (r : RawTrail d.arcs.size) : Prop :=
  IsFwdAlt d (if r.kind = .crown ∨ r.kind = .mFence then true else false) r.idxs ∧
  (r.kind = .crown → 4 ≤ r.idxs.length ∧ Even r.idxs.length ∧
    Mate d false (r.idxs[r.idxs.length - 1]'(by have := r.nonempty; omega))
      (r.idxs[0]'(by have := r.nonempty; omega))) ∧
  (r.kind = .mFence → Even r.idxs.length ∧ 2 ≤ r.idxs.length) ∧
  (r.kind = .nFence → Odd r.idxs.length ∧ 1 ≤ r.idxs.length) ∧
  (r.kind = .wFence → Even r.idxs.length ∧ 2 ≤ r.idxs.length) ∧
  (r.kind ≠ .crown → ∃ x ∈ r.idxs, ∃ dir, ∀ j, ¬ Mate d dir x j) ∧
  (∀ j ∈ r.idxs, ∀ dir nxt, Mate d dir j nxt → nxt ∈ r.idxs)

private lemma rawDecompLoop_spec {n : ℕ} (d : ArcIndexData n) (hAdj : AdjOk d)
    (i fuel : ℕ) (hsum : i + fuel = d.arcs.size) (uv : Vector Bool d.arcs.size)
    (acc : List (RawTrail d.arcs.size)) (s : ℕ)
    (hclosed : ClosedUpTo d uv [])
    (hbefore : ∀ x, (hx : x < i) → uv[x]'(by omega) = false)
    (hacc_ok : ∀ r ∈ acc, RawTrailOk d r)
    (hacc_cov : ∀ x : ℕ, (hx : x < d.arcs.size) → uv[x] = false ↔ ∃ r ∈ acc, x ∈ r.idxs)
    (hacc_disj : acc.Pairwise fun r₁ r₂ ↦ List.Disjoint r₁.idxs r₂.idxs) :
    let res := rawDecompLoop d i fuel uv acc s
    (∀ r ∈ res.1, RawTrailOk d r) ∧
    (∀ x : ℕ, (hx : x < d.arcs.size) → ∃ r ∈ res.1, x ∈ r.idxs) ∧
    res.1.Pairwise (fun r₁ r₂ ↦ List.Disjoint r₁.idxs r₂.idxs) ∧
    s ≤ res.2 ∧ res.2 ≤ s + 7 * trueCount uv + fuel := by
  induction fuel generalizing i uv acc s with
  | zero =>
    have hi_eq : i = d.arcs.size := by omega
    have hfalse : ∀ x (hx : x < d.arcs.size), uv[x] = false := fun x hx ↦ hbefore x (hi_eq ▸ hx)
    refine ⟨fun r hr ↦ hacc_ok r (List.mem_reverse.mp hr), fun x hx ↦ ?_,
      List.pairwise_reverse.mpr (hacc_disj.imp fun h ↦ h.symm), le_rfl, Nat.le_add_right _ _⟩
    obtain ⟨r, hr, hxr⟩ := (hacc_cov x hx).mp (hfalse x hx)
    exact ⟨r, List.mem_reverse.mpr hr, hxr⟩
  | succ fuel ih =>
    have hi : i < d.arcs.size := by omega
    dsimp only [rawDecompLoop]; simp only [hi, ↓reduceDIte]
    by_cases huvi : uv[i] = true
    · simp only [huvi, ↓reduceIte]
      set uv₁ := uv.set i false
      have htc0 : trueCount uv₁ + 1 = trueCount uv := trueCount_set_false uv hi huvi
      have hfuel1 : trueCount uv₁ + 1 ≤ d.arcs.size := by have := trueCount_le uv; omega
      have hacc1 : ∀ x ∈ ([i] : List ℕ), ∃ hx : x < d.arcs.size, uv₁[x] = false := by
        intro x hx; rcases List.mem_singleton.mp hx with rfl; exact ⟨hi, by simp [uv₁]⟩
      have hclosed1 : ClosedUpTo d uv₁ ((i, true) :: [(i, false)]) := by
        intro x hx hxf dir j hm
        by_cases hxi : x = i
        · subst hxi; cases dir
          · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact .inl List.mem_cons_self
        · rw [Vector.getElem_set_ne hi hx (Ne.symm hxi)] at hxf
          rcases hclosed x hx hxf dir j hm with hmem | ⟨hj, hjf⟩
          · cases hmem
          · by_cases hji : j = i
            · subst hji; exact .inr ⟨hi, by simp [uv₁]⟩
            · exact .inr ⟨hj, by rw [Vector.getElem_set_ne hi hj (Ne.symm hji)]; exact hjf⟩
      obtain ⟨r1_nd, r1_mem, r1_new, r1_false, r1_true, r1_cov, r1_last, r1_len, r1_s1, r1_s2,
        endDir₁, endCur₁, r1_head, r1_ec_lt, r1_ed, r1_alt, r1_disj⟩ :=
        walkDir_spec d hAdj i i i true d.arcs.size uv₁ [i] s true [(i, false)]
          hfuel1 hi rfl rfl rfl (List.nodup_singleton i) trivial hacc1 hclosed1
      set r1 := walkDir d i i true d.arcs.size uv₁ [i] s
      have r1_uv_true : ∀ x ∈ r1.1, ∃ hx : x < d.arcs.size, uv[x] = true := fun x hx ↦ by
        rcases r1_new x hx with hmem | ⟨hxlt, ht⟩
        · rw [List.mem_singleton.mp hmem]; exact ⟨hi, huvi⟩
        · by_cases hxi : x = i
          · subst hxi; exact ⟨hi, huvi⟩
          · rw [Vector.getElem_set_ne hi hxlt (Ne.symm hxi)] at ht; exact ⟨hxlt, ht⟩
      have r1_only_i : r1.2.2.1 = false → ClosedUpTo d r1.2.1 [(i, false)] ∧
          ∀ j, ¬ Mate d endDir₁ endCur₁ j := fun hfalse ↦ by
        rcases r1_disj with ⟨-, hcl1, hno1⟩ | ⟨-, nxt, hm_nxt, ⟨hn_lt, hn_f⟩, heq_c⟩
        · exact ⟨hcl1, hno1⟩
        · have hni : nxt ≠ i := by intro h; subst h; simp [hfalse] at heq_c
          rcases r1_cov nxt hn_lt hn_f with hmem | hnv
          · have hhead_eq : r1.1.head (List.ne_nil_of_mem (r1_mem i List.mem_cons_self)) =
                endCur₁ := by
              rw [← Option.some_inj, ← List.head?_eq_some_head, r1_head]
            obtain ⟨_, _, rfl⟩ := isRevAlt_mate_mem hAdj r1_nd r1_alt
              (List.ne_nil_of_mem (r1_mem i List.mem_cons_self)) hmem (hhead_eq.symm ▸ hm_nxt)
            have hlast_eq : r1.1.getLast
                (List.ne_nil_of_mem (r1_mem i List.mem_cons_self)) = i := by
              rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, r1_last]
            exact absurd hlast_eq hni
          · by_cases hni' : nxt = i
            · exact absurd hni' hni
            · rw [Vector.getElem_set_ne hi hn_lt (Ne.symm hni')] at hnv
              rcases hclosed nxt hn_lt hnv endDir₁ endCur₁ hm_nxt.symm with hmem | ⟨_, hec_t⟩
              · cases hmem
              · obtain ⟨_, hec_true⟩ := r1_uv_true endCur₁
                  (by cases hL : r1.1 <;> simp_all [List.mem_cons])
                simp [hec_true] at hec_t
      by_cases hcl : r1.2.2.1 = true
      · have hcl' : (walkDir d i i true d.arcs.size (uv.set i false) [i] s).2.2.1 = true := hcl
        simp only [hcl', ↓reduceIte]
        have r1_ne : r1.1 ≠ [] := List.ne_nil_of_mem (r1_mem i List.mem_cons_self)
        rcases r1_disj with ⟨hfalse, -⟩ | ⟨hcl_r1, nxt, hm_nxt, -, hclose_eq⟩
        · simp [hcl] at hfalse
        have hnxt_eq : nxt = i := by simpa [hcl] using hclose_eq.symm
        rw [hnxt_eq] at hm_nxt
        have hmem_i : i ∈ r1.1 := r1_mem i List.mem_cons_self
        have hhead1_eq : r1.1.head r1_ne = endCur₁ := by
          rw [← Option.some_inj, ← List.head?_eq_some_head, r1_head]
        have hm_cyc : Mate d endDir₁ (r1.1.head r1_ne) i := hhead1_eq.symm ▸ hm_nxt
        obtain ⟨h4, hev, hgl⟩ := isRevAlt_mate_mem hAdj r1_nd r1_alt r1_ne hmem_i hm_cyc
        have hed1 : endDir₁ = false := by simp [r1_ed, hev]
        subst hed1
        have hcl_end : ClosedUpTo d r1.2.1 [] := by
          intro x hx hxf dir j hm
          rcases hcl_r1 x hx hxf dir j hm with hmem | hfl
          · rcases List.mem_cons.mp hmem with h1 | h2
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              have hj_eq : j = i := Mate.subsingleton hAdj hm hm_nxt
              rw [hj_eq]; exact .inr (r1_false i (r1_mem i List.mem_cons_self))
            · rcases List.mem_singleton.mp h2 with ⟨rfl, rfl⟩
              have hj_eq : j = endCur₁ := Mate.subsingleton hAdj hm hm_nxt.symm
              rw [hj_eq]; exact .inr (r1_false endCur₁ (hhead1_eq ▸ List.head_mem r1_ne))
          · exact .inr hfl
        have hcov_r1 : ∀ x : ℕ, (hx : x < d.arcs.size) →
            r1.2.1[x] = false ↔ x ∈ r1.1 ∨ uv[x] = false := fun x hx ↦ by
          refine ⟨fun hxf ↦ ?_, fun h ↦ ?_⟩
          · rcases r1_cov x hx hxf with h1 | h2
            · exact .inl h1
            · by_cases hxi : x = i
              · exact .inl (hxi ▸ r1_mem i List.mem_cons_self)
              · rw [Vector.getElem_set_ne hi hx (Ne.symm hxi)] at h2; exact .inr h2
          · rcases h with hmem | huvf
            · exact (r1_false x hmem).2
            · have hx_ne : x ≠ i := fun h ↦ by subst h; simp [huvi] at huvf
              by_contra hnt; have htr := Bool.eq_true_of_not_eq_false hnt
              have htr' := r1_true x hx htr
              rw [Vector.getElem_set_ne hi hx (Ne.symm hx_ne)] at htr'; simp [huvf] at htr'
        have hΔ : r1.1.length + trueCount r1.2.1 = 1 + trueCount uv₁ := by simpa using r1_len
        let tr : RawTrail d.arcs.size :=
          ⟨.crown, r1.1, r1_nd, by omega, fun x hx ↦ (r1_false x hx).1⟩
        have htr_ok : RawTrailOk d tr := by
          refine ⟨isFwdAlt_of_isRevAlt_false r1_alt, fun _ ↦ ⟨h4, hev, ?_⟩,
            by simp [tr], by simp [tr], by simp [tr], fun h ↦ (h rfl).elim,
            fun j hj dir nxt' hm ↦ ?_⟩
          · have hlast_eq : r1.1[r1.1.length - 1]'(by omega) = i := by
              rw [← List.getLast_eq_getElem r1_ne, ← Option.some_inj,
                ← List.getLast?_eq_some_getLast, r1_last]
            have h0_eq : r1.1[0]'(by omega) = endCur₁ := by
              rw [← List.head_eq_getElem_zero r1_ne, hhead1_eq]
            rw [hlast_eq, h0_eq]; exact hm_nxt.symm
          · obtain ⟨hj_lt, hj_uv⟩ := r1_uv_true j hj
            rcases hcl_end j hj_lt (r1_false j hj).2 dir nxt' hm with hno | ⟨hn_lt, hn_f⟩
            · cases hno
            · rcases (hcov_r1 nxt' hn_lt).mp hn_f with hmem | huvf
              · exact hmem
              · rcases hclosed nxt' hn_lt huvf dir j hm.symm with hno | ⟨_, hjf⟩
                · cases hno
                · simp [hj_uv] at hjf
        have ihres := ih (i + 1) (by omega) r1.2.1 (tr :: acc) (r1.2.2.2 + r1.1.length) hcl_end
          (fun x hx ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | hxi
            · exact (hcov_r1 x (by omega)).mpr (.inr (hbefore x hlt))
            · exact hxi ▸ (r1_false i (r1_mem i List.mem_cons_self)).2)
          (fun r hr ↦ by
            rcases List.mem_cons.mp hr with rfl | hr'; exacts [htr_ok, hacc_ok r hr'])
          (fun x hx ↦ by
            rw [hcov_r1 x hx, List.exists_mem_cons_iff, ← hacc_cov x hx])
          (List.pairwise_cons.mpr ⟨fun r' hr' x hxr hxr' ↦ by
            have hxr_lt : x < d.arcs.size := tr.lt_size x hxr
            have huvf : uv[x]'hxr_lt = false := (hacc_cov x hxr_lt).mpr ⟨r', hr', hxr'⟩
            obtain ⟨_, huvt⟩ := r1_uv_true x hxr; simp [huvt] at huvf, hacc_disj⟩)
        change _ ∧ _ ∧ _ ∧
          s ≤ (rawDecompLoop d (i + 1) fuel r1.2.1 (tr :: acc) (r1.2.2.2 + r1.1.length)).2 ∧
          (rawDecompLoop d (i + 1) fuel r1.2.1 (tr :: acc) (r1.2.2.2 + r1.1.length)).2 ≤ _
        refine ⟨ihres.1, ihres.2.1, ihres.2.2.1, by omega, ?_⟩
        have hstep1 : r1.2.2.2 + r1.1.length + 7 * trueCount r1.2.1 + fuel ≤
            s + 7 * trueCount uv + (fuel + 1) := by omega
        exact ihres.2.2.2.2.trans hstep1
      · have hcl_f : r1.2.2.1 = false := Bool.eq_false_iff.mpr hcl
        have hcl_f' :
            (walkDir d i i true d.arcs.size (uv.set i false) [i] s).2.2.1 = false := hcl_f
        simp only [hcl_f', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hclosed_r1, hno_ec1⟩ := r1_only_i hcl_f
        have hrev_alt : IsRevAlt d false r1.1.reverse := isRevAlt_reverse_false (r1_ed ▸ r1_alt)
        have hdir2 : (false : Bool) = (if Even r1.1.reverse.length then
            !(decide (Even r1.1.length)) else decide (Even r1.1.length)) := by
          rw [List.length_reverse]; by_cases he : Even r1.1.length <;> simp [he]
        have hhead2 : r1.1.reverse.head? = some i := by rw [List.head?_reverse, r1_last]
        have hlast2 : r1.1.reverse.getLast? = some endCur₁ := by rw [List.getLast?_reverse, r1_head]
        have hfuel2 : trueCount r1.2.1 + 1 ≤ d.arcs.size := by
          have := trueCount_le r1.2.1
          have h1 : 1 ≤ r1.1.length :=
            List.length_pos_of_ne_nil (List.ne_nil_of_mem (r1_mem i List.mem_cons_self))
          have htc1 : trueCount uv₁ + 1 ≤ d.arcs.size := by have := trueCount_le uv; omega
          omega
        obtain ⟨r2_nd, r2_mem, r2_new, r2_false, r2_true, r2_cov, r2_last, r2_len, r2_s1, r2_s2,
          endDir₂, endCur₂, r2_head, r2_ec_lt, r2_ed, r2_alt, r2_disj⟩ :=
          walkDir_spec d hAdj i endCur₁ i false d.arcs.size r1.2.1 r1.1.reverse r1.2.2.2
            (decide (Even r1.1.length)) [] hfuel2 hi hdir2 hhead2 hlast2
            (List.nodup_reverse.mpr r1_nd) hrev_alt (fun x hx ↦ r1_false x (List.mem_reverse.mp hx))
            hclosed_r1
        set r2 := walkDir d i i false d.arcs.size r1.2.1 r1.1.reverse r1.2.2.2
        have r2_uv_true : ∀ x ∈ r2.1, ∃ hx : x < d.arcs.size, uv[x] = true := fun x hx ↦ by
          rcases r2_new x hx with hmem | ⟨hxlt, ht⟩
          · exact r1_uv_true x (List.mem_reverse.mp hmem)
          · have htr := r1_true x hxlt ht
            by_cases hxi : x = i
            · subst hxi; exact ⟨hi, huvi⟩
            · rw [Vector.getElem_set_ne hi hxlt (Ne.symm hxi)] at htr; exact ⟨hxlt, htr⟩
        have hcov_r2 : ∀ x : ℕ, (hx : x < d.arcs.size) →
            r2.2.1[x] = false ↔ x ∈ r2.1 ∨ uv[x] = false := fun x hx ↦ by
          refine ⟨fun hxf ↦ ?_, fun h ↦ ?_⟩
          · rcases r2_cov x hx hxf with h1 | h2
            · exact .inl h1
            · rcases r1_cov x hx h2 with h3 | h4
              · exact .inl (r2_mem x (List.mem_reverse.mpr h3))
              · by_cases hxi : x = i
                · exact .inl
                    (hxi ▸ r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))
                · rw [Vector.getElem_set_ne hi hx (Ne.symm hxi)] at h4; exact .inr h4
          · rcases h with hmem | huvf
            · exact (r2_false x hmem).2
            · have hx_ne : x ≠ i := fun h ↦ by subst h; simp [huvi] at huvf
              by_contra hnt; have htr := Bool.eq_true_of_not_eq_false hnt
              have htr' := r1_true x hx (r2_true x hx htr)
              rw [Vector.getElem_set_ne hi hx (Ne.symm hx_ne)] at htr'; simp [huvf] at htr'
        have hr2_open : ClosedUpTo d r2.2.1 [] ∧ ∀ j, ¬ Mate d endDir₂ endCur₂ j := by
          rcases r2_disj with ⟨-, hcl2, hno2⟩ | ⟨-, nxt, hm_nxt, ⟨hn_lt, hn_f⟩, -⟩
          · exact ⟨hcl2, hno2⟩
          · exfalso
            have r2_ne : r2.1 ≠ [] := List.ne_nil_of_mem
              (r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))
            have hhead2_eq : r2.1.head r2_ne = endCur₂ := by
              rw [← Option.some_inj, ← List.head?_eq_some_head, r2_head]
            have hnot_mem : nxt ∉ r2.1 := fun hmem ↦ by
              obtain ⟨_, hev2, hgl2⟩ := isRevAlt_mate_mem hAdj r2_nd r2_alt r2_ne hmem
                (hhead2_eq.symm ▸ hm_nxt)
              have hlast_eq : r2.1.getLast r2_ne = endCur₁ := by
                rw [← Option.some_inj, ← List.getLast?_eq_some_getLast, r2_last]
              have hed_eq : endDir₂ = endDir₁ := by
                rw [r2_ed, r1_ed]; by_cases he : Even r1.1.length <;> simp [hev2, he]
              rw [hgl2, hlast_eq, hed_eq] at hm_nxt
              exact hno_ec1 endCur₂ hm_nxt.symm
            rcases r2_cov nxt hn_lt hn_f with hmem | hnv
            · exact hnot_mem hmem
            · rcases hclosed_r1 nxt hn_lt hnv endDir₂ endCur₂ hm_nxt.symm with hmem | ⟨_, hec_f⟩
              · obtain ⟨hni_eq, _⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
                exact hnot_mem
                  (hni_eq ▸ r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))
              · have hec2_mem : endCur₂ ∈ r2.1 := hhead2_eq ▸ List.head_mem r2_ne
                rcases r2_new endCur₂ hec2_mem with hrev | ⟨_, ht⟩
                · rcases r1_cov nxt hn_lt hnv with h1 | h2
                  · exact hnot_mem (r2_mem nxt (List.mem_reverse.mpr h1))
                  · have hni : nxt ≠ i := fun h ↦
                      hnot_mem (h ▸ r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))
                    rw [Vector.getElem_set_ne hi hn_lt (Ne.symm hni)] at h2
                    rcases hclosed nxt hn_lt h2 endDir₂ endCur₂ hm_nxt.symm with hno | ⟨_, huvf⟩
                    · cases hno
                    · obtain ⟨_, huvt⟩ := r1_uv_true endCur₂ (List.mem_reverse.mp hrev)
                      simp [huvt] at huvf
                · simp [hec_f] at ht
        obtain ⟨hcl_end, hno_ec2⟩ := hr2_open
        set resO := orientTrail d false r2.1
        have hmem2 : r2.1 ≠ [] := List.ne_nil_of_mem
          (r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))
        have hmemO : resO.2.Nodup ∧ 1 ≤ resO.2.length ∧ ∀ x ∈ resO.2, x < d.arcs.size := by
          rcases orientTrail_mem d false r2.1 with heq | heq <;> rw [heq]
          · exact ⟨r2_nd, List.length_pos_of_ne_nil hmem2, fun x hx ↦ (r2_false x hx).1⟩
          · exact ⟨List.nodup_reverse.mpr r2_nd,
              by rw [List.length_reverse]; exact List.length_pos_of_ne_nil hmem2,
              fun x hx ↦ (r2_false x (List.mem_reverse.mp hx)).1⟩
        let tr : RawTrail d.arcs.size := ⟨resO.1, resO.2, hmemO.1, hmemO.2.1, hmemO.2.2⟩
        have hmem_resO : ∀ x, x ∈ resO.2 ↔ x ∈ r2.1 := fun x ↦ by
          rcases orientTrail_mem d false r2.1 with heq | heq
          · rw [heq]
          · rw [heq]; exact List.mem_reverse
        have htr_ok : RawTrailOk d tr := by
          have hcomp : ∀ j ∈ resO.2, ∀ dir nxt', Mate d dir j nxt' → nxt' ∈ resO.2 := by
            intro j hj dir nxt' hm
            have hj2 : j ∈ r2.1 := (hmem_resO j).mp hj
            obtain ⟨hj_lt, hj_uv⟩ := r2_uv_true j hj2
            rcases hcl_end j hj_lt (r2_false j hj2).2 dir nxt' hm with hno | ⟨hn_lt, hn_f⟩
            · cases hno
            · rcases (hcov_r2 nxt' hn_lt).mp hn_f with hmem | huvf
              · exact (hmem_resO nxt').mpr hmem
              · rcases hclosed nxt' hn_lt huvf dir j hm.symm with hno | ⟨_, hjf⟩
                · cases hno
                · simp [hj_uv] at hjf
          have hend_mem : endCur₂ ∈ resO.2 := (hmem_resO endCur₂).mpr (by
            have hhead2_eq : r2.1.head hmem2 = endCur₂ := by
              rw [← Option.some_inj, ← List.head?_eq_some_head, r2_head]
            exact hhead2_eq ▸ List.head_mem hmem2)
          have hk_props : IsFwdAlt d (if resO.1 = .crown ∨ resO.1 = .mFence then true else false)
                resO.2 ∧ resO.1 ≠ .crown ∧
              (resO.1 = .mFence → Even resO.2.length ∧ 2 ≤ resO.2.length) ∧
              (resO.1 = .nFence → Odd resO.2.length ∧ 1 ≤ resO.2.length) ∧
              (resO.1 = .wFence → Even resO.2.length ∧ 2 ≤ resO.2.length) := by
            cases hL : r2.1 with
            | nil => exact absurd hL hmem2
            | cons x₀ t =>
              cases t with
              | nil =>
                have hresO_eq : resO = (.nFence, [x₀]) := by simp [resO, orientTrail, hL]
                simp [hresO_eq, IsFwdAlt]
              | cons x₁ rest =>
                have halt_L : IsRevAlt d endDir₂ (x₀ :: x₁ :: rest) := hL ▸ r2_alt
                have hx₀_lt : x₀ < d.arcs.size := (r2_false x₀ (hL ▸ List.mem_cons_self)).1
                have hx₁_lt : x₁ < d.arcs.size :=
                  (r2_false x₁ (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
                have hlen_ge : 2 ≤ (x₀ :: x₁ :: rest).length := by simp
                have hm01 : Mate d (!endDir₂) x₀ x₁ := halt_L.1
                by_cases htail : d.arcs[x₀].1 == d.arcs[x₁].1
                · have hed_f : endDir₂ = false := by
                    by_contra hnt
                    have hed_t : endDir₂ = true := Bool.eq_true_of_not_eq_false hnt
                    rw [hed_t] at hm01
                    exact Mate.not_both hAdj.1
                      ⟨hx₀_lt, hx₁_lt, hm01.2.2.1, by simp [beq_iff_eq.mp htail]⟩ hm01
                  by_cases hev_len : (x₀ :: x₁ :: rest).length % 2 = 0
                  · have hresO_eq : resO = (.mFence, x₀ :: x₁ :: rest) := by
                      dsimp only [resO, orientTrail]; rw [hL]
                      simp only [Bool.false_eq_true, ↓reduceIte, hev_len, hx₀_lt, hx₁_lt,
                        ↓reduceDIte, htail]
                    have hev : Even (x₀ :: x₁ :: rest).length := Nat.even_iff.mpr hev_len
                    rw [hresO_eq]
                    exact ⟨isFwdAlt_of_isRevAlt_false (hed_f ▸ halt_L), by simp,
                      fun _ ↦ ⟨hev, hlen_ge⟩, by simp, by simp⟩
                  · have hne1 : (x₀ :: x₁ :: rest).length ≠ 1 := by simp
                    have hresO_eq : resO = (.nFence, (x₀ :: x₁ :: rest).reverse) := by
                      dsimp only [resO, orientTrail]; rw [hL]
                      simp only [Bool.false_eq_true, ↓reduceIte, hev_len, hne1, hx₀_lt, hx₁_lt,
                        ↓reduceDIte, htail]
                    have hodd : Odd (x₀ :: x₁ :: rest).length :=
                      Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hev_len (by omega)
                    rw [hresO_eq]
                    exact ⟨isFwdAlt_reverse_of_isRevAlt hodd (hed_f ▸ halt_L), by simp,
                      by simp, fun _ ↦ ⟨by rw [List.length_reverse]; exact hodd,
                        by rw [List.length_reverse]; omega⟩, by simp⟩
                · have htail_f : (d.arcs[x₀].1 == d.arcs[x₁].1) = false :=
                    Bool.eq_false_iff.mpr htail
                  have hed_t : endDir₂ = true := by
                    by_contra hnf
                    have hed_f : endDir₂ = false := Bool.eq_false_iff.mpr hnf
                    rw [hed_f] at hm01
                    exact htail (beq_iff_eq.mpr (by simpa using hm01.2.2.2))
                  by_cases hev_len : (x₀ :: x₁ :: rest).length % 2 = 0
                  · have hresO_eq : resO = (.wFence, x₀ :: x₁ :: rest) := by
                      dsimp only [resO, orientTrail]; rw [hL]
                      simp only [Bool.false_eq_true, ↓reduceIte, hev_len, hx₀_lt, hx₁_lt,
                        ↓reduceDIte, htail_f]
                    have hev : Even (x₀ :: x₁ :: rest).length := Nat.even_iff.mpr hev_len
                    rw [hresO_eq]
                    exact ⟨isFwdAlt_of_isRevAlt_true (hed_t ▸ halt_L), by simp,
                      by simp, by simp, fun _ ↦ ⟨hev, hlen_ge⟩⟩
                  · have hne1 : (x₀ :: x₁ :: rest).length ≠ 1 := by simp
                    have hresO_eq : resO = (.nFence, x₀ :: x₁ :: rest) := by
                      dsimp only [resO, orientTrail]; rw [hL]
                      simp only [Bool.false_eq_true, ↓reduceIte, hev_len, hne1, hx₀_lt, hx₁_lt,
                        ↓reduceDIte, htail_f]
                    have hodd : Odd (x₀ :: x₁ :: rest).length :=
                      Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hev_len (by omega)
                    rw [hresO_eq]
                    exact ⟨isFwdAlt_of_isRevAlt_true (hed_t ▸ halt_L), by simp,
                      by simp, fun _ ↦ ⟨hodd, by simp⟩, by simp⟩
          exact ⟨hk_props.1, fun hc ↦ (hk_props.2.1 hc).elim, hk_props.2.2.1, hk_props.2.2.2.1,
            hk_props.2.2.2.2, fun _ ↦ ⟨endCur₂, hend_mem, endDir₂, hno_ec2⟩, hcomp⟩
        have hresO_len : resO.2.length = r2.1.length := by
          rcases orientTrail_mem d false r2.1 with heq | heq <;> rw [heq]; simp
        have hlen1 : 1 ≤ r2.1.length := List.length_pos_of_ne_nil hmem2
        have ihres := ih (i + 1) (by omega) r2.2.1 (tr :: acc) (r2.2.2.2 + resO.2.length) hcl_end
          (fun x hx ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | hxi
            · exact (hcov_r2 x (by omega)).mpr (.inr (hbefore x hlt))
            · exact hxi ▸
                (r2_false i (r2_mem i (List.mem_reverse.mpr (r1_mem i List.mem_cons_self)))).2)
          (fun r hr ↦ by rcases List.mem_cons.mp hr with rfl | hr'; exacts [htr_ok, hacc_ok r hr'])
          (fun x hx ↦ by
            rw [hcov_r2 x hx, List.exists_mem_cons_iff, ← hacc_cov x hx]
            simp only [tr, hmem_resO])
          (List.pairwise_cons.mpr ⟨fun r' hr' x hxr hxr' ↦ by
            have hxr_lt : x < d.arcs.size := tr.lt_size x hxr
            have huvf : uv[x]'hxr_lt = false := (hacc_cov x hxr_lt).mpr ⟨r', hr', hxr'⟩
            obtain ⟨_, huvt⟩ := r2_uv_true x ((hmem_resO x).mp hxr)
            simp [huvt] at huvf, hacc_disj⟩)
        change _ ∧ _ ∧ _ ∧
          s ≤ (rawDecompLoop d (i + 1) fuel r2.2.1 (tr :: acc) (r2.2.2.2 + resO.2.length)).2 ∧
          (rawDecompLoop d (i + 1) fuel r2.2.1 (tr :: acc) (r2.2.2.2 + resO.2.length)).2 ≤ _
        refine ⟨ihres.1, ihres.2.1, ihres.2.2.1, by omega, ?_⟩
        have hΔ : r2.1.length + trueCount r2.2.1 = trueCount uv := by
          have hr1l : r1.1.length + trueCount r1.2.1 = 1 + trueCount uv₁ := by simpa using r1_len
          have hr2l : r2.1.length + trueCount r2.2.1 = r1.1.length + trueCount r1.2.1 := by
            simpa [List.length_reverse] using r2_len
          omega
        have hstep2 : r2.2.2.2 + resO.2.length + 7 * trueCount r2.2.1 + fuel ≤
            s + 7 * trueCount uv + (fuel + 1) := by omega
        exact ihres.2.2.2.2.trans hstep2
    · have huvi_f : uv[i] = false := Bool.eq_false_iff.mpr huvi
      simp only [huvi_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) (by omega) uv acc (s + 1) hclosed
        (fun x hx ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl; exacts [hbefore x h, huvi_f])
        hacc_ok hacc_cov hacc_disj
      exact ⟨h1, h2, h3, by omega, by omega⟩

private lemma compZigZagTrail_repr {V : Type*} [Fintype V] {N : Digraph V}
    (S : SparseDigraphAdj N) (hN : IsRootedBinaryPhylogeneticNetwork N)
    (r : RawTrail (indexArcs S).arcs.size) (hr : RawTrailOk (indexArcs S) r) :
    let d := indexArcs S
    let t := r.toCompTrail S.vertEquiv d (indexArcs_spec S).1
    let Z := t.toSubdigraph N
    Z ∈ zigZagDecomp N ∧ Z.edgeCount = t.edgeList.length ∧
    (t.kind = .crown ↔ IsCrown N Z) ∧ (t.kind = .mFence ↔ IsMFence N Z) ∧
    (t.kind = .nFence ↔ IsNFence N Z) ∧ (t.kind = .wFence ↔ IsWFence N Z) ∧
    (∀ k : ℕ, (hk : k + 1 < t.edgeList.length) →
      AreZigZagAdj t.edgeList[k] t.edgeList[k + 1]) ∧
    (t.kind = .crown →
      AreZigZagAdj (t.edgeList[t.edgeList.length - 1]'(by have := t.nonempty; omega))
        (t.edgeList[0]'t.nonempty)) := by
  classical
  dsimp only
  let d := indexArcs S
  obtain ⟨hd_nd, -, hd_mem, hd_out, hd_in, -, -⟩ := indexArcs_spec S
  let t := r.toCompTrail S.vertEquiv d hd_nd
  let Z := t.toSubdigraph N
  have ht_eq : t.edgeList = mapArcs S.vertEquiv d.arcs r.idxs := rfl
  have hsub : ∀ e ∈ t.edgeList, e ∈ N.arcSet := fun e he ↦ by
    obtain ⟨j, _, hj, rfl⟩ := (mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size e).mp he
    exact (hd_mem _).mpr ⟨j, hj, rfl⟩
  have hedge : Z.edgeSet = {e | e ∈ t.edgeList} := by
    ext e; exact t.mem_edgeSet_toSubdigraph hsub
  have hlen : t.edgeList.length = r.idxs.length :=
    mapArcs_length S.vertEquiv d.arcs r.idxs r.lt_size
  have hget : ∀ k (hk : k < r.idxs.length),
      t.edgeList[k]'(hlen ▸ hk) =
        (S.vertEquiv (d.arcs[r.idxs[k]]'(r.lt_size _ (List.getElem_mem hk))).1,
         S.vertEquiv (d.arcs[r.idxs[k]]'(r.lt_size _ (List.getElem_mem hk))).2) :=
    fun k hk ↦ mapArcs_getElem S.vertEquiv d.arcs r.idxs r.lt_size k (hlen ▸ hk)
  have hmate_adj : ∀ {dir a b} (hm : Mate d dir a b),
      AreZigZagAdj (S.vertEquiv (d.arcs[a]'hm.1).1, S.vertEquiv (d.arcs[a]'hm.1).2)
        (S.vertEquiv (d.arcs[b]'hm.2.1).1, S.vertEquiv (d.arcs[b]'hm.2.1).2) :=
    fun {dir a b} ⟨ha, hb, hne, heq⟩ ↦ by
    refine ⟨fun hp ↦ hne ?_, ?_⟩
    · have hpair : d.arcs.toList[a] = d.arcs.toList[b] :=
        Prod.ext (S.vertEquiv.injective (Prod.mk.inj hp).1)
          (S.vertEquiv.injective (Prod.mk.inj hp).2)
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hd_nd)
        (a₁ := ⟨a, by simpa using ha⟩) (a₂ := ⟨b, by simpa using hb⟩) hpair)
    · cases dir
      · exact .inr (congrArg S.vertEquiv heq)
      · exact .inl (congrArg S.vertEquiv heq)
  have hchain_list : ∀ k : ℕ, (hk : k + 1 < t.edgeList.length) →
      AreZigZagAdj t.edgeList[k] t.edgeList[k + 1] := fun k hk ↦ by
    rw [hget k (by omega), hget (k + 1) (by omega)]
    exact hmate_adj (isFwdAlt_getElem hr.1 k (by omega))
  have h0 : 0 < t.edgeList.length := t.nonempty
  let a₀ : N.arcSet := ⟨t.edgeList[0], hsub _ (List.getElem_mem h0)⟩
  let c := (zigZagGraph N).connectedComponentMk a₀
  have hZ_eq : Z = edgeInduce N (Subtype.val '' c.supp) := by
    dsimp only [Z]; rw [CompZigZagTrail.toSubdigraph_def]
    refine congrArg (edgeInduce N) (Set.ext fun e ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      have hrk : ∀ m (hm : m < t.edgeList.length),
          (zigZagGraph N).Reachable a₀ ⟨t.edgeList[m], hsub _ (List.getElem_mem hm)⟩ := by
        intro m; induction m with
        | zero => intro _; exact .refl _
        | succ m ih =>
          intro hm
          exact SimpleGraph.Reachable.trans (ih (by omega))
            ((zigZagGraph_adj _ _).mpr (hchain_list m hm)).reachable
      exact ⟨⟨t.edgeList[k], hsub _ (List.getElem_mem hk)⟩,
        (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr (hrk k hk).symm), rfl⟩
    · obtain ⟨a, ha, rfl⟩ := he
      have hr_walk : (zigZagGraph N).Reachable a₀ a :=
        SimpleGraph.ConnectedComponent.eq.mp
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c a).mp ha).symm
      obtain ⟨w⟩ := hr_walk
      suffices h : ∀ {u v : N.arcSet},
          (zigZagGraph N).Walk u v → u.1 ∈ t.edgeList → v.1 ∈ t.edgeList by
        exact h w (List.getElem_mem h0)
      intro u v w hu
      induction w with
      | nil => exact hu
      | @cons u m v hadj _ ih =>
        refine ih ?_
        obtain ⟨ju, hju_mem, hju_lt, hju_eq⟩ :=
          (mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size u.1).mp hu
        obtain ⟨jm, hjm_lt, hjm_eq⟩ := (hd_mem m.1).mp m.2
        have hne_j : ju ≠ jm := fun h ↦ by
          subst h; exact ((zigZagGraph_adj u m).mp hadj).1 (hju_eq.symm.trans hjm_eq)
        have hdir_or : Mate d true ju jm ∨ Mate d false ju jm := by
          rcases ((zigZagGraph_adj u m).mp hadj).2 with ht | hh
          · left; refine ⟨hju_lt, hjm_lt, hne_j, S.vertEquiv.injective ?_⟩
            rw [← hju_eq, ← hjm_eq] at ht; exact ht
          · right; refine ⟨hju_lt, hjm_lt, hne_j, S.vertEquiv.injective ?_⟩
            rw [← hju_eq, ← hjm_eq] at hh; exact hh
        have hjm_mem : jm ∈ r.idxs := by
          rcases hdir_or with hm | hm <;> exact hr.2.2.2.2.2.2 ju hju_mem _ jm hm
        exact (mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size m.1).mpr
          ⟨jm, hjm_mem, hjm_lt, hjm_eq⟩
  have hZ_mem : Z ∈ zigZagDecomp N :=
    mem_zigZagDecomp_iff.mpr (hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mpr ⟨c, hZ_eq⟩)
  let eFun : Fin t.edgeList.length → Z.edgeSet := fun k ↦
    ⟨t.edgeList[k.1], by rw [hedge]; exact List.getElem_mem k.2⟩
  have eBij : Bijective eFun :=
    ⟨fun k₁ k₂ heq ↦ (List.nodup_iff_injective_getElem.mp t.nodup) (Subtype.ext_iff.mp heq),
     fun ⟨x, hx⟩ ↦ by
       rw [hedge] at hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨⟨k, hk⟩, rfl⟩⟩
  let eList : Fin t.edgeList.length ≃ Z.edgeSet := Equiv.ofBijective eFun eBij
  have hcount : Z.edgeCount = t.edgeList.length := by
    let _ : Fintype Z.edgeSet := Fintype.ofEquiv (Fin t.edgeList.length) eList
    rw [Z.edgeCount_eq_ncard, ← Set.fintypeCard_eq_ncard]
    simpa using (Fintype.card_congr eList).symm
  let eZ : Fin Z.edgeCount ≃ Z.edgeSet := (finCongr hcount).trans eList
  have heZ : ∀ k (hk : k < Z.edgeCount), (eZ ⟨k, hk⟩).1 = t.edgeList[k]'(hcount ▸ hk) :=
    fun _ _ ↦ rfl
  have hk_not_crown : r.kind ≠ .crown → ¬ IsCrown N Z := fun hnc hC ↦ by
    obtain ⟨x, hx, dir, hno⟩ := hr.2.2.2.2.2.1 hnc
    have hx_lt := r.lt_size x hx
    let ax : N.arcSet := ⟨(S.vertEquiv d.arcs[x].1, S.vertEquiv d.arcs[x].2),
      (hd_mem _).mpr ⟨x, hx_lt, rfl⟩⟩
    have hax_mem : ax.1 ∈ Z.edgeSet := by
      rw [hedge]
      exact (mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size _).mpr ⟨x, hx, hx_lt, rfl⟩
    obtain ⟨hout2, hin2, _⟩ := hN.degree_eq_two_of_isCrown hC hax_mem
    cases dir
    · obtain ⟨b, hne, hh⟩ := (hN.exists_headMate_iff ax).mpr hin2
      obtain ⟨j, hj, hje⟩ := (hd_mem b.1).mp b.2
      exact hno j ⟨hx_lt, hj, fun h ↦ by
        subst h; exact hne (Subtype.ext hje.symm),
        S.vertEquiv.injective (by dsimp [ax] at hh; rw [← hje] at hh; exact hh.symm)⟩
    · obtain ⟨b, hne, ht⟩ := (hN.exists_tailMate_iff ax).mpr hout2
      obtain ⟨j, hj, hje⟩ := (hd_mem b.1).mp b.2
      exact hno j ⟨hx_lt, hj, fun h ↦ by
        subst h; exact hne (Subtype.ext hje.symm),
        S.vertEquiv.injective (by dsimp [ax] at ht; rw [← hje] at ht; exact ht.symm)⟩
  have hkind_imp : (t.kind = .crown → IsCrown N Z) ∧ (t.kind = .mFence → IsMFence N Z) ∧
      (t.kind = .nFence → IsNFence N Z) ∧ (t.kind = .wFence → IsWFence N Z) := by
    have htf : (t.kind = .crown ∨ t.kind = .mFence) →
        (∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
          (eZ ⟨2 * k, by omega⟩).1.1 = (eZ ⟨2 * k + 1, hk⟩).1.1) ∧
        (∀ k, (hk : 2 * k + 2 < Z.edgeCount) →
          (eZ ⟨2 * k + 1, by omega⟩).1.2 = (eZ ⟨2 * k + 2, hk⟩).1.2) := by
      intro hor; have hfwd : IsFwdAlt d true r.idxs := by
        rcases hor with h | h <;> change r.kind = _ at h <;> simpa [d, h] using hr.1
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [heZ, heZ, hget (2 * k) (by omega), hget (2 * k + 1) (by omega)]
        have hm := isFwdAlt_getElem hfwd (2 * k) (by omega)
        simp only [show Even (2 * k) from ⟨k, by omega⟩, ↓reduceIte] at hm
        exact congrArg S.vertEquiv hm.2.2.2
      · rw [heZ, heZ, hget (2 * k + 1) (by omega), hget (2 * k + 2) (by omega)]
        have hm := isFwdAlt_getElem hfwd (2 * k + 1) (by omega)
        simp only [show ¬ Even (2 * k + 1) from fun ⟨s, hs⟩ ↦ by omega, ↓reduceIte] at hm
        exact congrArg S.vertEquiv hm.2.2.2
    have hhf : (t.kind = .nFence ∨ t.kind = .wFence) →
        (∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
          (eZ ⟨2 * k, by omega⟩).1.2 = (eZ ⟨2 * k + 1, hk⟩).1.2) ∧
        (∀ k, (hk : 2 * k + 2 < Z.edgeCount) →
          (eZ ⟨2 * k + 1, by omega⟩).1.1 = (eZ ⟨2 * k + 2, hk⟩).1.1) := by
      intro hor
      have hne_cm : ¬ (r.kind = .crown ∨ r.kind = .mFence) := by
        rcases hor with h | h <;> change r.kind = _ at h <;> simp [h]
      have hfwd : IsFwdAlt d false r.idxs := by simpa [d, hne_cm] using hr.1
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [heZ, heZ, hget (2 * k) (by omega), hget (2 * k + 1) (by omega)]
        have hm := isFwdAlt_getElem hfwd (2 * k) (by omega)
        simp only [show Even (2 * k) from ⟨k, by omega⟩, ↓reduceIte] at hm
        exact congrArg S.vertEquiv hm.2.2.2
      · rw [heZ, heZ, hget (2 * k + 1) (by omega), hget (2 * k + 2) (by omega)]
        have hm := isFwdAlt_getElem hfwd (2 * k + 1) (by omega)
        simp only [show ¬ Even (2 * k + 1) from fun ⟨s, hs⟩ ↦ by omega, ↓reduceIte] at hm
        exact congrArg S.vertEquiv hm.2.2.2
    refine ⟨fun hc ↦ ?_, fun hm ↦ ?_, fun hn ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨h4, hev, hclose⟩ := hr.2.1 hc
      have hZ1 : 1 ≤ Z.edgeCount := by omega
      have hsp := buildVertsTF_spec hZ1 (e := fun i ↦ (eZ i).1) (htf (.inl hc)).1 (htf (.inl hc)).2
      refine ⟨mem_zigZagDecomp_iff.mp hZ_mem, hcount ▸ hlen.symm ▸ hev, hcount ▸ hlen.symm ▸ h4,
        eZ, buildVertsTF hZ1 (fun i ↦ (eZ i).1), ?_, hsp.1, hsp.2⟩
      have hZ0 : 0 < Z.edgeCount := by omega
      have hZ_len : Z.edgeCount = r.idxs.length := hcount.trans hlen
      dsimp only [buildVertsTF]
      simp only [Nat.lt_irrefl, ↓reduceDIte, hcount ▸ hlen.symm ▸ hev, hZ0, Even.zero, ↓reduceIte]
      rw [heZ (Z.edgeCount - 1) (by omega), heZ 0 hZ0]
      have hlast : t.edgeList[Z.edgeCount - 1]'(by omega) =
          t.edgeList[r.idxs.length - 1]'(by omega) := by congr 1; omega
      rw [hlast, hget (r.idxs.length - 1) (by omega), hget 0 (by omega)]
      exact congrArg S.vertEquiv hclose.2.2.2
    · obtain ⟨hev, h2⟩ := hr.2.2.1 hm
      have hZ1 : 1 ≤ Z.edgeCount := by omega
      have hsp := buildVertsTF_spec hZ1 (e := fun i ↦ (eZ i).1) (htf (.inr hm)).1 (htf (.inr hm)).2
      exact ⟨⟨mem_zigZagDecomp_iff.mp hZ_mem,
        hk_not_crown (by simp [t, RawTrail.toCompTrail] at hm; simp [hm])⟩,
        hcount ▸ hlen.symm ▸ hev, hcount ▸ hlen.symm ▸ h2,
        eZ, buildVertsTF hZ1 (fun i ↦ (eZ i).1), hsp.1, hsp.2⟩
    · obtain ⟨hodd, h1⟩ := hr.2.2.2.1 hn
      have hZ1 : 1 ≤ Z.edgeCount := by omega
      have hsp := buildVertsHF_spec hZ1 (e := fun i ↦ (eZ i).1) (hhf (.inl hn)).1 (hhf (.inl hn)).2
      exact ⟨⟨mem_zigZagDecomp_iff.mp hZ_mem,
        hk_not_crown (by simp [t, RawTrail.toCompTrail] at hn; simp [hn])⟩,
        hcount ▸ hlen.symm ▸ hodd, hcount ▸ hlen.symm ▸ h1,
        eZ, buildVertsHF hZ1 (fun i ↦ (eZ i).1), hsp.1, hsp.2⟩
    · obtain ⟨hev, h2⟩ := hr.2.2.2.2.1 hw
      have hZ1 : 1 ≤ Z.edgeCount := by omega
      have hsp := buildVertsHF_spec hZ1 (e := fun i ↦ (eZ i).1) (hhf (.inr hw)).1 (hhf (.inr hw)).2
      exact ⟨⟨mem_zigZagDecomp_iff.mp hZ_mem,
        hk_not_crown (by simp [t, RawTrail.toCompTrail] at hw; simp [hw])⟩,
        hcount ▸ hlen.symm ▸ hev, hcount ▸ hlen.symm ▸ h2,
        eZ, buildVertsHF hZ1 (fun i ↦ (eZ i).1), hsp.1, hsp.2⟩
  refine ⟨hZ_mem, hcount, ?_, ?_, ?_, ?_, hchain_list, fun hc ↦ ?_⟩
  · exact ⟨hkind_imp.1, fun hC ↦ by
      cases hk : t.kind
      · rfl
      · exact absurd ⟨hC, hkind_imp.2.1 hk⟩ hN.disjoint_trail_types.1
      · exact absurd ⟨hC, hkind_imp.2.2.1 hk⟩ hN.disjoint_trail_types.2.1
      · exact absurd ⟨hC, hkind_imp.2.2.2 hk⟩ hN.disjoint_trail_types.2.2.1⟩
  · exact ⟨hkind_imp.2.1, fun hM ↦ by
      cases hk : t.kind
      · exact absurd ⟨hkind_imp.1 hk, hM⟩ hN.disjoint_trail_types.1
      · rfl
      · exact absurd ⟨hM, hkind_imp.2.2.1 hk⟩ hN.disjoint_trail_types.2.2.2.1
      · exact absurd ⟨hM, hkind_imp.2.2.2 hk⟩ hN.disjoint_trail_types.2.2.2.2.1⟩
  · exact ⟨hkind_imp.2.2.1, fun hNf ↦ by
      cases hk : t.kind
      · exact absurd ⟨hkind_imp.1 hk, hNf⟩ hN.disjoint_trail_types.2.1
      · exact absurd ⟨hkind_imp.2.1 hk, hNf⟩ hN.disjoint_trail_types.2.2.2.1
      · rfl
      · exact absurd ⟨hNf, hkind_imp.2.2.2 hk⟩ hN.disjoint_trail_types.2.2.2.2.2⟩
  · exact ⟨hkind_imp.2.2.2, fun hW ↦ by
      cases hk : t.kind
      · exact absurd ⟨hkind_imp.1 hk, hW⟩ hN.disjoint_trail_types.2.2.1
      · exact absurd ⟨hkind_imp.2.1 hk, hW⟩ hN.disjoint_trail_types.2.2.2.2.1
      · exact absurd ⟨hkind_imp.2.2.1 hk, hW⟩ hN.disjoint_trail_types.2.2.2.2.2
      · rfl⟩
  · obtain ⟨_, _, hclose⟩ := hr.2.1 hc
    rw [hget (t.edgeList.length - 1) (by omega), hget 0 (by omega)]
    simpa [hlen] using hmate_adj hclose

/-- Specification of `compZigZagDecomp S` under `IsRootedBinaryPhylogeneticNetwork N`:
exact maximal zig-zag trail decomposition, canonical classification, arc adjacency, and
`O(|E(N)|)` step count. -/
theorem compZigZagDecomp_spec {V : Type*} [Fintype V] {N : Digraph V}
    (S : SparseDigraphAdj N) (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let res := compZigZagDecomp S
    (∀ t ∈ res.1, t.toSubdigraph N ∈ zigZagDecomp N) ∧
    (res.1.map (CompZigZagTrail.toSubdigraph N)).Nodup ∧
    (∀ Z : Subdigraph N, Z ∈ zigZagDecomp N ↔ ∃ t ∈ res.1, t.toSubdigraph N = Z) ∧
    (∀ t ∈ res.1, (t.toSubdigraph N).edgeCount = t.edgeList.length) ∧
    (∀ t ∈ res.1,
      (t.kind = .crown ↔ IsCrown N (t.toSubdigraph N)) ∧
      (t.kind = .mFence ↔ IsMFence N (t.toSubdigraph N)) ∧
      (t.kind = .nFence ↔ IsNFence N (t.toSubdigraph N)) ∧
      (t.kind = .wFence ↔ IsWFence N (t.toSubdigraph N))) ∧
    (∀ t ∈ res.1,
      (∀ k : ℕ, (hk : k + 1 < t.edgeList.length) →
        AreZigZagAdj t.edgeList[k] t.edgeList[k + 1]) ∧
      (t.kind = .crown →
        AreZigZagAdj (t.edgeList[t.edgeList.length - 1]'(by have := t.nonempty; omega))
          (t.edgeList[0]'t.nonempty))) ∧
    (N.arcCount ≤ res.2 ∧ res.2 ≤ 12 * N.arcCount) := by
  set d := indexArcs S
  obtain ⟨hd_nd, hd_size, hd_mem, hd_out, hd_in, hd_s1, _⟩ := indexArcs_spec S
  obtain ⟨hd_s2, hdeg_le⟩ := indexArcs_binary_bounds S hN
  have hAdj : AdjOk d :=
    ⟨hd_nd, fun w i ↦ (hd_out w).2 i, fun w i ↦ (hd_in w).2 i,
      fun w ↦ ⟨(hd_out w).1, (hdeg_le w).1, (hd_in w).1, (hdeg_le w).2⟩⟩
  let uv₀ := Vector.replicate d.arcs.size true
  obtain ⟨hraw_ok, hraw_cov, hraw_disj, hs_lo, hs_hi⟩ :=
    rawDecompLoop_spec d hAdj 0 d.arcs.size (Nat.zero_add _) uv₀ [] d.steps
      (fun x hx hxf ↦ by simp [uv₀] at hxf) (fun x hx ↦ by omega)
      (fun _ h ↦ by cases h) (fun x hx ↦ by simp [uv₀]) List.Pairwise.nil
  set raw := rawDecompLoop d 0 d.arcs.size uv₀ [] d.steps
  have hrepr : ∀ r ∈ raw.1, _ := fun r hr ↦ compZigZagTrail_repr S hN r (hraw_ok r hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact (hrepr r hr).1
  · dsimp only [compZigZagDecomp]; rw [List.map_map]
    have hraw_nd : raw.1.Nodup :=
      List.nodup_iff_pairwise_ne.mpr (hraw_disj.imp fun {r₁ r₂} hd h ↦ by
        subst h; exact hd (List.getElem_mem r₁.nonempty) (List.getElem_mem r₁.nonempty))
    refine (List.nodup_map_iff_inj_on hraw_nd).mpr ?_
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hdisj : List.Disjoint r₁.idxs r₂.idxs := by
      obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hr₁
      obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hr₂
      have hne_i : i₁ ≠ i₂ := fun h ↦ hne (h1.symm.trans (h ▸ h2))
      rcases lt_or_gt_of_ne hne_i with hlt | hlt
      · exact h1 ▸ h2 ▸ List.pairwise_iff_getElem.mp hraw_disj i₁ i₂ hi₁ hi₂ hlt
      · exact (h2 ▸ h1 ▸ List.pairwise_iff_getElem.mp hraw_disj i₂ i₁ hi₂ hi₁ hlt).symm
    have hsub₁ : ∀ e ∈ (r₁.toCompTrail S.vertEquiv d hd_nd).edgeList, e ∈ N.arcSet :=
      fun e he ↦ by
      obtain ⟨j, _, hj, rfl⟩ := (mapArcs_mem_iff S.vertEquiv d.arcs r₁.idxs r₁.lt_size e).mp he
      exact (hd_mem _).mpr ⟨j, hj, rfl⟩
    have hsub₂ : ∀ e ∈ (r₂.toCompTrail S.vertEquiv d hd_nd).edgeList, e ∈ N.arcSet :=
      fun e he ↦ by
      obtain ⟨j, _, hj, rfl⟩ := (mapArcs_mem_iff S.vertEquiv d.arcs r₂.idxs r₂.lt_size e).mp he
      exact (hd_mem _).mpr ⟨j, hj, rfl⟩
    have hj₀ : r₁.idxs[0]'(by have := r₁.nonempty; omega) ∈ r₁.idxs := List.getElem_mem _
    have hj₀_lt : r₁.idxs[0]'(by have := r₁.nonempty; omega) < d.arcs.size := r₁.lt_size _ hj₀
    have he₀_mem : (S.vertEquiv (d.arcs[r₁.idxs[0]'(by have := r₁.nonempty; omega)]'hj₀_lt).1,
        S.vertEquiv (d.arcs[r₁.idxs[0]'(by have := r₁.nonempty; omega)]'hj₀_lt).2) ∈
        (r₁.toCompTrail S.vertEquiv d hd_nd).edgeList :=
      (mapArcs_mem_iff S.vertEquiv d.arcs r₁.idxs r₁.lt_size _).mpr ⟨_, hj₀, hj₀_lt, rfl⟩
    have he₀_edge : _ ∈ ((r₁.toCompTrail S.vertEquiv d hd_nd).toSubdigraph N).edgeSet :=
      (CompZigZagTrail.mem_edgeSet_toSubdigraph hsub₁).mpr he₀_mem
    change (r₁.toCompTrail S.vertEquiv d hd_nd).toSubdigraph N =
      (r₂.toCompTrail S.vertEquiv d hd_nd).toSubdigraph N at heq
    rw [heq, CompZigZagTrail.mem_edgeSet_toSubdigraph hsub₂] at he₀_edge
    obtain ⟨j₂, hj₂, hj₂_lt, heq₂⟩ :=
      (mapArcs_mem_iff S.vertEquiv d.arcs r₂.idxs r₂.lt_size _).mp he₀_edge
    have hpair : d.arcs.toList[j₂]'(by simpa using hj₂_lt) =
        d.arcs.toList[r₁.idxs[0]'(by have := r₁.nonempty; omega)]'(by simpa using hj₀_lt) :=
      Prod.ext (S.vertEquiv.injective (Prod.mk.inj heq₂).1)
        (S.vertEquiv.injective (Prod.mk.inj heq₂).2)
    have hj_eq : j₂ = r₁.idxs[0]'(by have := r₁.nonempty; omega) :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hd_nd)
        (a₁ := ⟨j₂, by simpa using hj₂_lt⟩)
        (a₂ := ⟨r₁.idxs[0]'(by have := r₁.nonempty; omega),
          by simpa using r₁.lt_size _ hj₀⟩) hpair)
    exact hdisj hj₀ (hj_eq ▸ hj₂)
  · intro Z; refine ⟨fun hZ ↦ ?_, ?_⟩
    swap
    · rintro ⟨t, ht, rfl⟩; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact (hrepr r hr).1
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp
      (Z.edgeCount_def ▸ (mem_zigZagDecomp_iff.mp hZ).one_le_edgeCount)
    have he₀_Z : e₀ ∈ Z.edgeSet := Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp he₀)
    obtain ⟨j₀, hj₀, hje⟩ := (hd_mem e₀).mp (Z.edgeSet_subset_arcSet he₀_Z)
    obtain ⟨r, hr, hjr⟩ := hraw_cov j₀ hj₀
    refine ⟨r.toCompTrail S.vertEquiv d hd_nd, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    have hsub_r : ∀ e ∈ (r.toCompTrail S.vertEquiv d hd_nd).edgeList, e ∈ N.arcSet := fun e he ↦ by
      obtain ⟨j, _, hj, rfl⟩ := (mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size e).mp he
      exact (hd_mem _).mpr ⟨j, hj, rfl⟩
    have he₀_tr : e₀ ∈ ((r.toCompTrail S.vertEquiv d hd_nd).toSubdigraph N).edgeSet :=
      (CompZigZagTrail.mem_edgeSet_toSubdigraph hsub_r).mpr
        ((mapArcs_mem_iff S.vertEquiv d.arcs r.idxs r.lt_size e₀).mpr ⟨j₀, hjr, hj₀, hje⟩)
    exact (hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
      (Z.edgeSet_subset_arcSet he₀_Z)).unique ⟨(hrepr r hr).1, he₀_tr⟩ ⟨hZ, he₀_Z⟩
  · intro t ht; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact (hrepr r hr).2.1
  · intro t ht; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hrepr r hr).2.2.1, (hrepr r hr).2.2.2.1,
      (hrepr r hr).2.2.2.2.1, (hrepr r hr).2.2.2.2.2.1⟩
  · intro t ht; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ⟨(hrepr r hr).2.2.2.2.2.2.1, (hrepr r hr).2.2.2.2.2.2.2⟩
  · dsimp only [compZigZagDecomp]
    have htc : trueCount uv₀ ≤ d.arcs.size := trueCount_le uv₀
    change N.arcCount ≤ raw.2 ∧ raw.2 ≤ 12 * N.arcCount
    have hd_sz : d.arcs.size = N.arcCount := hd_size
    have hd_st : d.steps ≤ 3 * N.arcCount := hd_s2
    exact ⟨hd_s1.trans hs_lo, by omega⟩

end TrailDecomposition

end Papers.arxiv_2505_11947

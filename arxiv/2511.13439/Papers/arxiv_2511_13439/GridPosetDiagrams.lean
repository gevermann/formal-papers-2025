module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_13439.SmallHasseDiagrams

import Mathlib.Order.Preorder.Finite

/-!
# Six-Element Grid Poset Transfer Systems and Conjugacy-Restricted Subposets

Exact cardinalities and Hasse-diagram shortest-path lengths for `PosetTransferSystem (Fin 2 ×
Fin 3)` (`68` transfer systems) and its three conjugacy-restricted subposets
`DihedralPrimeSqLiftProp` (`56`), `QuaternionPrimeLiftProp` (`62`), and `F5LiftProp` (`59`),
proved under standard Lean axioms (`Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`,
arXiv:2511.13439v2, Section 4, lines 1022, 1032, 1042–1046).

## Main declarations

- `Papers.arxiv_2511_13439.DihedralPrimeSqLiftProp`,
  `Papers.arxiv_2511_13439.QuaternionPrimeLiftProp`,
  `Papers.arxiv_2511_13439.F5LiftProp`
- `Papers.arxiv_2511_13439.card_posetTransferSystem_fin2_fin3`,
  `Papers.arxiv_2511_13439.card_posetTransferSystem_dihedralPrimeSqLift`,
  `Papers.arxiv_2511_13439.card_posetTransferSystem_quaternionPrimeLift`,
  `Papers.arxiv_2511_13439.card_posetTransferSystem_f5Lift`
- `Papers.arxiv_2511_13439.posetShortestPathLength_fin2_fin3`,
  `Papers.arxiv_2511_13439.posetShortestPathLength_dihedralPrimeSqLift`,
  `Papers.arxiv_2511_13439.posetShortestPathLength_quaternionPrimeLift`,
  `Papers.arxiv_2511_13439.posetShortestPathLength_f5Lift`,
  `Papers.arxiv_2511_13439.exists_isHassePath_seven_f5Lift`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2, Section 4, lines 1022, 1032, 1042–1046).

## Formalization Notes

None in this poset-level module; see `Papers/arxiv_2511_13439/HasseDiagrams.lean` and
`README.md#formalization-notes`
for the length-`7` covering chain on $F_5$.
-/

public section

namespace Papers.arxiv_2511_13439

/-! ### 1. Compact 12-Bit Representation of `PosetTransferSystem (Fin 2 × Fin 3)` -/

@[ext]
private structure B12 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool)

private def b12Eq (u v : B12) : Bool :=
  (u.b0 == v.b0) && (u.b1 == v.b1) && (u.b2 == v.b2) && (u.b3 == v.b3) &&
  (u.b4 == v.b4) && (u.b5 == v.b5) && (u.b6 == v.b6) && (u.b7 == v.b7) &&
  (u.b8 == v.b8) && (u.b9 == v.b9) && (u.b10 == v.b10) && (u.b11 == v.b11)

private instance instDecidableEqB12 : DecidableEq B12 := fun u v ↦
  decidable_of_iff (b12Eq u v = true) <| by
    cases u; cases v
    simp [b12Eq, and_assoc]

private def b12Get (s : B12) : Fin 12 → Bool
  | 0 => s.b0 | 1 => s.b1 | 2 => s.b2 | 3 => s.b3 | 4 => s.b4 | 5 => s.b5
  | 6 => s.b6 | 7 => s.b7 | 8 => s.b8 | 9 => s.b9 | 10 => s.b10 | 11 => s.b11

private def b12OfFun (v : Fin 12 → Bool) : B12 :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩

private def b12OfMask (m : ℕ) : B12 :=
  ⟨m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3, m.testBit 4, m.testBit 5,
   m.testBit 6, m.testBit 7, m.testBit 8, m.testBit 9, m.testBit 10, m.testBit 11⟩

private def b12Le (u v : B12) : Bool :=
  (!u.b0 || v.b0) && (!u.b1 || v.b1) && (!u.b2 || v.b2) && (!u.b3 || v.b3) &&
  (!u.b4 || v.b4) && (!u.b5 || v.b5) && (!u.b6 || v.b6) && (!u.b7 || v.b7) &&
  (!u.b8 || v.b8) && (!u.b9 || v.b9) && (!u.b10 || v.b10) && (!u.b11 || v.b11)

private def b12Lt (u v : B12) : Bool := b12Le u v && !b12Le v u

private lemma b12Get_b12OfFun (v : Fin 12 → Bool) (e : Fin 12) : b12Get (b12OfFun v) e = v e := by
  fin_cases e <;> rfl

private lemma b12OfFun_b12Get (s : B12) : b12OfFun (b12Get s) = s := by
  cases s; rfl

private lemma b12Get_inj {u v : B12} (h : b12Get u = b12Get v) : u = v := by
  rw [← b12OfFun_b12Get u, ← b12OfFun_b12Get v, h]

private instance instPartialOrderB12 : PartialOrder B12 where
  le u v := ∀ e : Fin 12, b12Get u e ≤ b12Get v e
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ e := (h₁ e).trans (h₂ e)
  le_antisymm _ _ h₁ h₂ := b12Get_inj (funext fun e ↦ le_antisymm (h₁ e) (h₂ e))

private lemma b12Le_iff {u v : B12} : b12Le u v = true ↔ u ≤ v := by
  have hb (a b : Bool) : (!a || b) = true ↔ a ≤ b := by cases a <;> cases b <;> decide
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩
  rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩
  simp only [b12Le, Bool.and_eq_true, hb]
  refine ⟨fun h e ↦ by fin_cases e <;> simp_all [b12Get], fun h ↦ ?_⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩, h 8⟩, h 9⟩, h 10⟩, h 11⟩

private lemma b12Lt_iff {u v : B12} : b12Lt u v = true ↔ u < v := by
  simp only [b12Lt, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, b12Le_iff,
    lt_iff_le_not_ge]

private def gridPairs : Fin 12 → (Fin 2 × Fin 3) × (Fin 2 × Fin 3)
  | 0 => ((0, 0), (0, 1)) | 1 => ((0, 0), (1, 0)) | 2 => ((0, 0), (1, 1)) | 3 => ((0, 1), (1, 1))
  | 4 => ((1, 0), (1, 1)) | 5 => ((0, 0), (0, 2)) | 6 => ((0, 1), (0, 2)) | 7 => ((0, 0), (1, 2))
  | 8 => ((0, 1), (1, 2)) | 9 => ((0, 2), (1, 2)) | 10 => ((1, 0), (1, 2))
  | 11 => ((1, 1), (1, 2))

private def gridPairIdx : (Fin 2 × Fin 3) → (Fin 2 × Fin 3) → Option (Fin 12)
  | (0, 0), (0, 1) => some 0 | (0, 0), (1, 0) => some 1 | (0, 0), (1, 1) => some 2
  | (0, 1), (1, 1) => some 3 | (1, 0), (1, 1) => some 4 | (0, 0), (0, 2) => some 5
  | (0, 1), (0, 2) => some 6 | (0, 0), (1, 2) => some 7 | (0, 1), (1, 2) => some 8
  | (0, 2), (1, 2) => some 9 | (1, 0), (1, 2) => some 10 | (1, 1), (1, 2) => some 11
  | _, _ => none

private def gridRel (s : B12) (a b : Fin 2 × Fin 3) : Bool :=
  decide (a = b) || match gridPairIdx a b with | some e => b12Get s e | none => false

private def transList : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 3, 2), (1, 4, 2), (0, 6, 5), (0, 8, 7), (5, 9, 7), (1, 10, 7), (2, 11, 7), (6, 9, 8),
    (3, 11, 8), (4, 11, 10)]

private def restList : List (Fin 12 × Fin 12) :=
  [(2, 0), (2, 1), (3, 1), (4, 0), (5, 0), (7, 0), (7, 1), (7, 2), (7, 5), (8, 1), (8, 3),
    (8, 6), (9, 1), (9, 3), (10, 0), (10, 4), (10, 5), (11, 6)]

private def gridCorePred (s : B12) : Bool :=
  (transList.all fun t ↦ !(b12Get s t.1 && b12Get s t.2.1) || b12Get s t.2.2) &&
    (restList.all fun r ↦ !b12Get s r.1 || b12Get s r.2)

private lemma gridPairs_lt :
    ∀ e : Fin 12, (gridPairs e).1 ≤ (gridPairs e).2 ∧ (gridPairs e).1 ≠ (gridPairs e).2 := by
  decide

private lemma gridPairIdx_pairs :
    ∀ e : Fin 12, gridPairIdx (gridPairs e).1 (gridPairs e).2 = some e := by decide

private lemma gridPairs_of_idx {a b : Fin 2 × Fin 3} {e : Fin 12} (h : gridPairIdx a b = some e) :
    (gridPairs e).1 = a ∧ (gridPairs e).2 = b := by
  have haux : ∀ x y : Fin 2 × Fin 3, (match gridPairIdx x y with
      | some i => decide (gridPairs i = (x, y)) | none => true) = true := by decide
  have hx := haux a b; rw [h, decide_eq_true_eq] at hx
  exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

private lemma gridPairIdx_of_lt {a b : Fin 2 × Fin 3} (h : a < b) :
    ∃ e : Fin 12, gridPairIdx a b = some e :=
  Option.isSome_iff_exists.mp <|
    (by decide : ∀ x y : Fin 2 × Fin 3, x ≤ y → x ≠ y → (gridPairIdx x y).isSome = true)
      a b h.le h.ne

private lemma transList_sound {t : Fin 12 × Fin 12 × Fin 12} (ht : t ∈ transList) :
    (gridPairs t.1).2 = (gridPairs t.2.1).1 ∧
      ((gridPairs t.1).1, (gridPairs t.2.1).2) = gridPairs t.2.2 := by
  have hall : (transList.all fun t ↦ decide ((gridPairs t.1).2 = (gridPairs t.2.1).1 ∧
      ((gridPairs t.1).1, (gridPairs t.2.1).2) = gridPairs t.2.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall t ht)

private lemma restList_sound {r : Fin 12 × Fin 12} (hr : r ∈ restList) :
    (gridPairs r.2).2 ≤ (gridPairs r.1).2 ∧
      ((gridPairs r.1).1 ⊓ (gridPairs r.2).2, (gridPairs r.2).2) = gridPairs r.2 := by
  have hall : (restList.all fun r ↦ decide ((gridPairs r.2).2 ≤ (gridPairs r.1).2 ∧
      ((gridPairs r.1).1 ⊓ (gridPairs r.2).2, (gridPairs r.2).2) = gridPairs r.2)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private lemma transList_complete : ∀ i j : Fin 12, (gridPairs i).2 = (gridPairs j).1 →
    (match gridPairIdx (gridPairs i).1 (gridPairs j).2 with
      | some k => decide ((i, j, k) ∈ transList) | none => false) = true := by decide

private lemma restList_complete {i : Fin 12} {z : Fin 2 × Fin 3} (hz : z < (gridPairs i).2)
    (hne : (gridPairs i).1 ⊓ z ≠ z) :
    (match gridPairIdx ((gridPairs i).1 ⊓ z) z with
      | some j => decide ((i, j) ∈ restList) | none => false) = true :=
  (by decide : ∀ (i : Fin 12) (z : Fin 2 × Fin 3), z ≤ (gridPairs i).2 → z ≠ (gridPairs i).2 →
    (gridPairs i).1 ⊓ z ≠ z → (match gridPairIdx ((gridPairs i).1 ⊓ z) z with
      | some j => decide ((i, j) ∈ restList) | none => false) = true) i z hz.le hz.ne hne

private lemma le_of_gridRel {s : B12} {a b : Fin 2 × Fin 3} (h : gridRel s a b = true) :
    a ≤ b := by
  simp only [gridRel, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h; · exact le_rfl
  cases hi : gridPairIdx a b <;> rw [hi] at h; · cases h
  obtain ⟨h1, h2⟩ := gridPairs_of_idx hi; rw [← h1, ← h2]; exact (gridPairs_lt _).1

private noncomputable def b12OfGridTS (T : PosetTransferSystem (Fin 2 × Fin 3)) : B12 :=
  b12OfFun fun e ↦ by classical exact decide (T.rel (gridPairs e).1 (gridPairs e).2)

private lemma b12Get_b12OfGridTS_iff (T : PosetTransferSystem (Fin 2 × Fin 3)) (e : Fin 12) :
    b12Get (b12OfGridTS T) e = true ↔ T.rel (gridPairs e).1 (gridPairs e).2 := by
  classical simp [b12OfGridTS, b12Get_b12OfFun]

private lemma gridRel_b12OfGridTS_iff (T : PosetTransferSystem (Fin 2 × Fin 3))
    (a b : Fin 2 × Fin 3) : gridRel (b12OfGridTS T) a b = true ↔ T.rel a b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · simp only [gridRel, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h; · exact T.refl a
    cases hi : gridPairIdx a b <;> rw [hi] at h; · cases h
    obtain ⟨h1, h2⟩ := gridPairs_of_idx hi
    rw [← h1, ← h2]; exact (b12Get_b12OfGridTS_iff T _).mp h
  · rcases (T.le_of_rel hab).eq_or_lt with rfl | hlt; · simp [gridRel]
    obtain ⟨e, he⟩ := gridPairIdx_of_lt hlt; obtain ⟨h1, h2⟩ := gridPairs_of_idx he
    simp only [gridRel, he, Bool.or_eq_true]; right
    rwa [b12Get_b12OfGridTS_iff, h1, h2]

private def mkGridTS (s : B12) (hs : gridCorePred s = true) :
    PosetTransferSystem (Fin 2 × Fin 3) :=
  PosetTransferSystem.ofSemilatticeInf (fun a b ↦ gridRel s a b = true)
    (fun h ↦ le_of_gridRel h) (fun a ↦ by simp [gridRel])
    (fun {a b c} hab hbc ↦ by
      by_cases h1 : a = b; · subst h1; exact hbc
      by_cases h2 : b = c; · subst h2; exact hab
      simp only [gridRel, decide_eq_false h1, decide_eq_false h2, Bool.false_or] at hab hbc
      cases hi : gridPairIdx a b <;> rw [hi] at hab; · cases hab
      cases hj : gridPairIdx b c <;> rw [hj] at hbc; · cases hbc
      rename_i i j
      have htc :=
        transList_complete i j ((gridPairs_of_idx hi).2.trans (gridPairs_of_idx hj).1.symm)
      rw [(gridPairs_of_idx hi).1, (gridPairs_of_idx hj).2] at htc
      cases hk : gridPairIdx a c <;> rw [hk] at htc; · cases htc
      have hp := (Bool.and_eq_true _ _).mp hs
      have hcl := List.all_eq_true.mp hp.1 _ (of_decide_eq_true htc)
      simp only [gridRel, hk, Bool.or_eq_true]; right; simpa [hab, hbc] using hcl)
    (fun {u y z} huy hzy ↦ by
      rcases hzy.eq_or_lt with rfl | hzlt; · rwa [inf_of_le_left (le_of_gridRel huy)]
      by_cases hinf : u ⊓ z = z; · simp [gridRel, hinf]
      by_cases huy_eq : u = y; · subst huy_eq; exact absurd (inf_of_le_right hzlt.le) hinf
      simp only [gridRel, decide_eq_false huy_eq, Bool.false_or] at huy
      cases hi : gridPairIdx u y <;> rw [hi] at huy; · cases huy
      rename_i i; obtain ⟨hu_eq, hy_eq⟩ := gridPairs_of_idx hi
      have hrc := restList_complete (hy_eq ▸ hzlt) (hu_eq ▸ hinf)
      rw [hu_eq] at hrc; cases hj : gridPairIdx (u ⊓ z) z <;> rw [hj] at hrc; · cases hrc
      have hp := (Bool.and_eq_true _ _).mp hs
      have hcl := List.all_eq_true.mp hp.2 _ (of_decide_eq_true hrc)
      simp only [gridRel, hj, Bool.or_eq_true]; right; simpa [huy] using hcl)

/-! ### 2. Pruned Exact Enumeration of All 68 Transfer Systems on `Fin 2 × Fin 3` -/

private def optBool (allowFalse allowTrue : Bool) : List Bool :=
  (if allowFalse then [false] else []) ++ (if allowTrue then [true] else [])

private lemma mem_optBool_iff (b af at_ : Bool) :
    b ∈ optBool af at_ ↔ (b || af) = true ∧ (!b || at_) = true := by
  cases b <;> cases af <;> cases at_ <;> decide

private lemma nodup_optBool (af at_ : Bool) : (optBool af at_).Nodup := by
  cases af <;> cases at_ <;> decide

private lemma nodup_flatMap_of_proj {α β : Type*} {l : List α} {f : α → List β} (p : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hp : ∀ a b, b ∈ f a → p b = a) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.imp fun hne _ hb₁ hb₂ ↦
    hne ((hp _ _ hb₁).symm.trans (hp _ _ hb₂))⟩

private def gridList : List B12 :=
  (optBool true true).flatMap fun b0 ↦
  (optBool true true).flatMap fun b1 ↦
  (optBool true b1).flatMap fun b3 ↦
  (optBool true b0).flatMap fun b4 ↦
  (optBool (!(b0 && b3) && !(b1 && b4)) (b0 && b1)).flatMap fun b2 ↦
  (optBool true b0).flatMap fun b5 ↦
  (optBool true (!b0 || b5)).flatMap fun b6 ↦
  (optBool true (b1 && b3)).flatMap fun b9 ↦
  (optBool true b6).flatMap fun b11 ↦
  (optBool (!(b6 && b9) && !(b3 && b11)) (b1 && b3 && b6)).flatMap fun b8 ↦
  (optBool (!(b4 && b11)) (b0 && b4 && b5)).flatMap fun b10 ↦
  (optBool (!(b0 && b8) && !(b5 && b9) && !(b1 && b10) && !(b2 && b11))
    (b0 && b1 && b2 && b5)).map fun b7 ↦
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩

private lemma mem_flatMap_proj {α β : Type*} {l : List α} {f : α → List β} {b : β}
    {p : β → Bool} {v : Bool} (h : ∀ a, ∀ x ∈ f a, p x = v) (hb : b ∈ l.flatMap f) : p b = v :=
  let ⟨a, _, hx⟩ := List.mem_flatMap.mp hb; h a b hx

private lemma mem_map_proj {α β : Type*} {l : List α} {f : α → β} {b : β}
    {p : β → Bool} {v : Bool} (h : ∀ a, p (f a) = v) (hb : b ∈ l.map f) : p b = v :=
  let ⟨a, _, hx⟩ := List.mem_map.mp hb; hx ▸ h a

private lemma mem_optBool_flatMap {α : Type*} (af at_ : Bool) (f : Bool → List α)
    (p : α → Bool) (hp : ∀ b x, x ∈ f b → p x = b) (x : α) :
    x ∈ (optBool af at_).flatMap f ↔
      ((p x || af) = true ∧ (!p x || at_) = true) ∧ x ∈ f (p x) := by
  rw [List.mem_flatMap]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ by
      have hpx := hp b x hx; rw [hpx]; exact ⟨(mem_optBool_iff _ _ _).mp hb, hx⟩,
    fun ⟨h, hx⟩ ↦ ⟨p x, (mem_optBool_iff _ _ _).mpr h, hx⟩⟩

private lemma mem_optBool_map {α : Type*} (af at_ : Bool) (f : Bool → α)
    (p : α → Bool) (hp : ∀ b, p (f b) = b) (x : α) (hf : f (p x) = x) :
    x ∈ (optBool af at_).map f ↔ (p x || af) = true ∧ (!p x || at_) = true := by
  rw [List.mem_map]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ by
      have hpx : p x = b := hx ▸ hp b; rw [hpx]; exact (mem_optBool_iff _ _ _).mp hb,
    fun h ↦ ⟨p x, (mem_optBool_iff _ _ _).mpr h, hf⟩⟩

private lemma mem_gridList_iff (s : B12) : s ∈ gridList ↔ gridCorePred s = true := by
  rcases s with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  have h2 (x y z : Bool) : (x || (y && z)) = true ↔ (x || y) = true ∧ (x || z) = true := by
    cases x <;> cases y <;> cases z <;> decide
  have h4 (a b : Bool) : (a || b) = true ↔ (b || a) = true := by
    cases a <;> cases b <;> decide
  have h5 (a b c : Bool) : (!a || (!b || c)) = true ↔ (!(b && a) || c) = true := by
    cases a <;> cases b <;> cases c <;> decide
  dsimp only [gridList]
  rw [mem_optBool_flatMap _ _ _ B12.b0 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b1 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b3 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b4 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b2 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b5 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b6 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b9 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
      mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b11 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b8 (fun _ _ ↦
      mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_flatMap _ _ _ B12.b10 (fun _ _ ↦ mem_map_proj fun _ ↦ rfl),
    mem_optBool_map _ _ _ B12.b7 (fun _ ↦ rfl) _ rfl]
  simp only [true_and, and_true, Bool.or_true, gridCorePred, transList, restList, List.all_cons,
    List.all_nil, Bool.and_true, b12Get, Bool.and_eq_true, h2, h5, and_assoc]
  constructor
  · rintro ⟨h31, h40, h032, h142, h20, h21, h50, h065, h91, h93, h116, h698, h3118, h81, h83,
      h86, h41110, h100, h104, h105, h087, h597, h1107, h2117, h70, h71, h72, h75⟩
    exact ⟨(h4 _ _).mp h032, (h4 _ _).mp h142, h065, (h4 _ _).mp h087, (h4 _ _).mp h597,
      (h4 _ _).mp h1107, (h4 _ _).mp h2117, (h4 _ _).mp h698, (h4 _ _).mp h3118,
      (h4 _ _).mp h41110, h20, h21, h31, h40, h50, h70, h71, h72, h75, h81, h83, h86, h91, h93,
      h100, h104, h105, h116⟩
  · rintro ⟨h032, h142, h065, h087, h597, h1107, h2117, h698, h3118, h41110, h20, h21, h31, h40,
      h50, h70, h71, h72, h75, h81, h83, h86, h91, h93, h100, h104, h105, h116⟩
    exact ⟨h31, h40, (h4 _ _).mpr h032, (h4 _ _).mpr h142, h20, h21, h50, h065, h91, h93, h116,
      (h4 _ _).mpr h698, (h4 _ _).mpr h3118, h81, h83, h86, (h4 _ _).mpr h41110, h100, h104,
      h105, (h4 _ _).mpr h087, (h4 _ _).mpr h597, (h4 _ _).mpr h1107, (h4 _ _).mpr h2117, h70,
      h71, h72, h75⟩

private lemma nodup_gridList : gridList.Nodup := by
  dsimp only [gridList]
  refine nodup_flatMap_of_proj B12.b0 (nodup_optBool _ _) (fun b0 _ ↦ ?_) fun b0 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b1 (nodup_optBool _ _) (fun b1 _ ↦ ?_) fun b1 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b3 (nodup_optBool _ _) (fun b3 _ ↦ ?_) fun b3 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b4 (nodup_optBool _ _) (fun b4 _ ↦ ?_) fun b4 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b2 (nodup_optBool _ _) (fun b2 _ ↦ ?_) fun b2 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b5 (nodup_optBool _ _) (fun b5 _ ↦ ?_) fun b5 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b6 (nodup_optBool _ _) (fun b6 _ ↦ ?_) fun b6 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b9 (nodup_optBool _ _) (fun b9 _ ↦ ?_) fun b9 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦
    mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b11 (nodup_optBool _ _) (fun b11 _ ↦ ?_) fun b11 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b8 (nodup_optBool _ _) (fun b8 _ ↦ ?_) fun b8 _ ↦
    mem_flatMap_proj fun _ _ ↦ mem_map_proj fun _ ↦ rfl
  refine nodup_flatMap_of_proj B12.b10 (nodup_optBool _ _) (fun b10 _ ↦ ?_) fun b10 _ ↦
    mem_map_proj fun _ ↦ rfl
  exact (nodup_optBool _ _).map fun _ _ h ↦ by cases h; rfl

private noncomputable def gridSubposetIso (extra : B12 → Bool)
    (extraProp : PosetTransferSystem (Fin 2 × Fin 3) → Prop)
    (hextra : ∀ (s : B12) (T : PosetTransferSystem (Fin 2 × Fin 3)),
      (∀ e, b12Get s e = true ↔ T.rel (gridPairs e).1 (gridPairs e).2) →
        (extra s = true ↔ extraProp T)) :
    {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T} ≃o
      {s : B12 // s ∈ gridList.filter extra} where
  toFun T := ⟨b12OfGridTS T.1, by
    rw [List.mem_filter, mem_gridList_iff]
    have himp (a b : Bool) (h : a = true → b = true) : (!a || b) = true := by cases a <;> simp_all
    refine ⟨?_, (hextra _ T.1 (b12Get_b12OfGridTS_iff T.1)).mpr T.2⟩
    simp only [gridCorePred, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun t ht ↦ himp _ _ ?_, fun r hr ↦ himp _ _ ?_⟩
    · simp only [Bool.and_eq_true, b12Get_b12OfGridTS_iff]; obtain ⟨h1, h2⟩ := transList_sound ht
      rintro ⟨ha, hc⟩; rw [← congrArg Prod.fst h2, ← congrArg Prod.snd h2]
      exact T.1.trans ha (h1.symm ▸ hc)
    · simp only [b12Get_b12OfGridTS_iff]; obtain ⟨h1, h2⟩ := restList_sound hr
      intro ha; rw [← congrArg Prod.fst h2, ← congrArg Prod.snd h2]
      exact T.1.restrict_inf ha h1⟩
  invFun x :=
    let hx := List.mem_filter.mp x.2
    let T₀ := mkGridTS x.1 ((mem_gridList_iff x.1).mp hx.1)
    have hT₀ (e : Fin 12) : b12Get x.1 e = true ↔ T₀.rel (gridPairs e).1 (gridPairs e).2 := by
      change b12Get x.1 e = true ↔ gridRel x.1 (gridPairs e).1 (gridPairs e).2 = true
      rw [gridRel, gridPairIdx_pairs, decide_eq_false (gridPairs_lt e).2, Bool.false_or]
    ⟨T₀, (hextra x.1 T₀ hT₀).mp hx.2⟩
  left_inv T := Subtype.ext (by ext a b; exact gridRel_b12OfGridTS_iff T.1 a b)
  right_inv x := Subtype.ext (b12Get_inj (funext fun e ↦ Bool.eq_iff_iff.mpr <| by
    rw [b12Get_b12OfGridTS_iff]
    change gridRel x.1 (gridPairs e).1 (gridPairs e).2 = true ↔ b12Get x.1 e = true
    rw [gridRel, gridPairIdx_pairs, decide_eq_false (gridPairs_lt e).2, Bool.false_or]))
  map_rel_iff' {T₁ T₂} := by
    refine ⟨fun h a b hab ↦ ?_, fun h e ↦ ?_⟩
    · rcases (T₁.1.le_of_rel hab).eq_or_lt with rfl | hlt; · exact T₂.1.refl a
      obtain ⟨e, he⟩ := gridPairIdx_of_lt hlt; obtain ⟨h1, h2⟩ := gridPairs_of_idx he
      have he' : b12Get (b12OfGridTS T₁.1) e ≤ b12Get (b12OfGridTS T₂.1) e := h e
      have hev : T₁.1.rel (gridPairs e).1 (gridPairs e).2 →
          T₂.1.rel (gridPairs e).1 (gridPairs e).2 := by
        simpa only [Bool.le_iff_imp, b12Get_b12OfGridTS_iff] using he'
      rw [h1, h2] at hev; exact hev hab
    · change b12Get (b12OfGridTS T₁.1) e ≤ b12Get (b12OfGridTS T₂.1) e
      simp only [Bool.le_iff_imp, b12Get_b12OfGridTS_iff]; exact h _ _

private lemma natCard_subtype_mem_list {α : Type} {l : List α} (hl : l.Nodup) :
    Nat.card {x : α // x ∈ l} = l.length := by
  rw [← Nat.card_fin l.length]
  let f : Fin l.length → {x : α // x ∈ l} := fun i ↦ ⟨l[i.1], List.getElem_mem i.2⟩
  refine (Nat.card_congr (Equiv.ofBijective f
    ⟨fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hl).mp (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ ?_⟩)).symm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨⟨i, hi⟩, rfl⟩

/-! ### 3. Conjugacy-Restricted Lifting Predicates and Exact Cardinalities -/

/-- Lifting condition on `PosetTransferSystem (Fin 2 × Fin 3)` cutting out the transfer system
lattice of `DihedralGroup (p ^ 2)` for an odd prime `p`. -/
@[expose] def DihedralPrimeSqLiftProp (T : PosetTransferSystem (Fin 2 × Fin 3)) : Prop :=
  (T.rel (1, 0) (1, 1) → T.rel (0, 0) (1, 1)) ∧
    (T.rel (1, 0) (1, 2) → T.rel (0, 0) (1, 2)) ∧ (T.rel (1, 1) (1, 2) → T.rel (0, 1) (1, 2))

/-- Definitional equation for `DihedralPrimeSqLiftProp`. -/
theorem dihedralPrimeSqLiftProp_def (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    DihedralPrimeSqLiftProp T = ((T.rel (1, 0) (1, 1) → T.rel (0, 0) (1, 1)) ∧
      (T.rel (1, 0) (1, 2) → T.rel (0, 0) (1, 2)) ∧
      (T.rel (1, 1) (1, 2) → T.rel (0, 1) (1, 2))) := rfl

/-- Characterization of `DihedralPrimeSqLiftProp`. -/
@[simp, grind =] theorem dihedralPrimeSqLiftProp_iff (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    DihedralPrimeSqLiftProp T ↔ (T.rel (1, 0) (1, 1) → T.rel (0, 0) (1, 1)) ∧
      (T.rel (1, 0) (1, 2) → T.rel (0, 0) (1, 2)) ∧
      (T.rel (1, 1) (1, 2) → T.rel (0, 1) (1, 2)) := Iff.rfl

/-- Lifting condition on `PosetTransferSystem (Fin 2 × Fin 3)` cutting out the transfer system
lattice of `QuaternionGroup p` ($\mathrm{Dic}_p$) for an odd prime `p`. -/
@[expose] def QuaternionPrimeLiftProp (T : PosetTransferSystem (Fin 2 × Fin 3)) : Prop :=
  T.rel (0, 2) (1, 2) → T.rel (0, 1) (1, 2)

/-- Definitional equation for `QuaternionPrimeLiftProp`. -/
theorem quaternionPrimeLiftProp_def (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    QuaternionPrimeLiftProp T = (T.rel (0, 2) (1, 2) → T.rel (0, 1) (1, 2)) := rfl

/-- Characterization of `QuaternionPrimeLiftProp`. -/
@[simp, grind =] theorem quaternionPrimeLiftProp_iff (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    QuaternionPrimeLiftProp T ↔ (T.rel (0, 2) (1, 2) → T.rel (0, 1) (1, 2)) := Iff.rfl

/-- Lifting condition on `PosetTransferSystem (Fin 2 × Fin 3)` cutting out the transfer system
lattice of `TauCeti.AffineGroup (ZMod 5)` ($F_5$). -/
@[expose] def F5LiftProp (T : PosetTransferSystem (Fin 2 × Fin 3)) : Prop :=
  (T.rel (0, 1) (1, 1) → T.rel (0, 0) (1, 1)) ∧
    (T.rel (0, 1) (1, 2) → T.rel (0, 0) (1, 2)) ∧ (T.rel (0, 2) (1, 2) → T.rel (0, 0) (1, 2))

/-- Definitional equation for `F5LiftProp`. -/
theorem f5LiftProp_def (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    F5LiftProp T = ((T.rel (0, 1) (1, 1) → T.rel (0, 0) (1, 1)) ∧
      (T.rel (0, 1) (1, 2) → T.rel (0, 0) (1, 2)) ∧
      (T.rel (0, 2) (1, 2) → T.rel (0, 0) (1, 2))) := rfl

/-- Characterization of `F5LiftProp`. -/
@[simp, grind =] theorem f5LiftProp_iff (T : PosetTransferSystem (Fin 2 × Fin 3)) :
    F5LiftProp T ↔ (T.rel (0, 1) (1, 1) → T.rel (0, 0) (1, 1)) ∧
      (T.rel (0, 1) (1, 2) → T.rel (0, 0) (1, 2)) ∧
      (T.rel (0, 2) (1, 2) → T.rel (0, 0) (1, 2)) := Iff.rfl

/-- Bounded-order structure on the `DihedralPrimeSqLiftProp` subposet. -/
instance instBoundedOrderDihedralPrimeSqLift :
    BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // DihedralPrimeSqLiftProp T} where
  bot := ⟨⊥, by simp [dihedralPrimeSqLiftProp_iff]⟩
  bot_le T := (bot_le : (⊥ : PosetTransferSystem (Fin 2 × Fin 3)) ≤ T.1)
  top := ⟨⊤, by simp only [dihedralPrimeSqLiftProp_iff, PosetTransferSystem.top_rel]; decide⟩
  le_top T := (le_top : T.1 ≤ (⊤ : PosetTransferSystem (Fin 2 × Fin 3)))

/-- Bounded-order structure on the `QuaternionPrimeLiftProp` subposet. -/
instance instBoundedOrderQuaternionPrimeLift :
    BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // QuaternionPrimeLiftProp T} where
  bot := ⟨⊥, by simp [quaternionPrimeLiftProp_iff]⟩
  bot_le T := (bot_le : (⊥ : PosetTransferSystem (Fin 2 × Fin 3)) ≤ T.1)
  top := ⟨⊤, by simp only [quaternionPrimeLiftProp_iff, PosetTransferSystem.top_rel]; decide⟩
  le_top T := (le_top : T.1 ≤ (⊤ : PosetTransferSystem (Fin 2 × Fin 3)))

/-- Bounded-order structure on the `F5LiftProp` subposet. -/
instance instBoundedOrderF5Lift :
    BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T} where
  bot := ⟨⊥, by simp [f5LiftProp_iff]⟩
  bot_le T := (bot_le : (⊥ : PosetTransferSystem (Fin 2 × Fin 3)) ≤ T.1)
  top := ⟨⊤, by simp only [f5LiftProp_iff, PosetTransferSystem.top_rel]; decide⟩
  le_top T := (le_top : T.1 ≤ (⊤ : PosetTransferSystem (Fin 2 × Fin 3)))

private def dp2Extra (s : B12) : Bool :=
  (!s.b4 || s.b2) && (!s.b10 || s.b7) && (!s.b11 || s.b8)

private def dicpExtra (s : B12) : Bool := !s.b9 || s.b8

private def f5Extra (s : B12) : Bool :=
  (!s.b3 || s.b2) && (!s.b8 || s.b7) && (!s.b9 || s.b7)

private lemma bool_imp_iff {a b : Bool} {P Q : Prop} (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    (!a || b) = true ↔ (P → Q) := by
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ha, hb, imp_iff_not_or]

private def univSubtypeOrderIso (α : Type*) [Preorder α] : α ≃o {a : α // a = a} :=
  ⟨⟨fun a ↦ ⟨a, rfl⟩, fun a ↦ a.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private noncomputable def gridSubposetOrderIso :
    {T : PosetTransferSystem (Fin 2 × Fin 3) // T = T} ≃o
      {s : B12 // s ∈ gridList.filter fun _ ↦ true} :=
  gridSubposetIso (fun _ ↦ true) (fun T ↦ T = T) (fun _ _ _ ↦ iff_of_true rfl rfl)

private noncomputable def dp2SubposetOrderIso :
    {T : PosetTransferSystem (Fin 2 × Fin 3) // DihedralPrimeSqLiftProp T} ≃o
      {s : B12 // s ∈ gridList.filter dp2Extra} :=
  gridSubposetIso dp2Extra DihedralPrimeSqLiftProp fun _ _ hv ↦ by
    rw [dp2Extra, dihedralPrimeSqLiftProp_iff, Bool.and_eq_true, Bool.and_eq_true, and_assoc]
    exact and_congr (bool_imp_iff (hv 4) (hv 2))
      (and_congr (bool_imp_iff (hv 10) (hv 7)) (bool_imp_iff (hv 11) (hv 8)))

private noncomputable def dicpSubposetOrderIso :
    {T : PosetTransferSystem (Fin 2 × Fin 3) // QuaternionPrimeLiftProp T} ≃o
      {s : B12 // s ∈ gridList.filter dicpExtra} :=
  gridSubposetIso dicpExtra QuaternionPrimeLiftProp fun _ _ hv ↦
    bool_imp_iff (hv 9) (hv 8)

private noncomputable def f5SubposetOrderIso :
    {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T} ≃o
      {s : B12 // s ∈ gridList.filter f5Extra} :=
  gridSubposetIso f5Extra F5LiftProp fun _ _ hv ↦ by
    rw [f5Extra, f5LiftProp_iff, Bool.and_eq_true, Bool.and_eq_true, and_assoc]
    exact and_congr (bool_imp_iff (hv 3) (hv 2))
      (and_congr (bool_imp_iff (hv 8) (hv 7)) (bool_imp_iff (hv 9) (hv 7)))

/-- `PosetTransferSystem (Fin 2 × Fin 3)` has cardinality `68`. -/
theorem card_posetTransferSystem_fin2_fin3 :
    Nat.card (PosetTransferSystem (Fin 2 × Fin 3)) = 68 :=
  (Nat.card_congr ((univSubtypeOrderIso _).trans gridSubposetOrderIso).toEquiv).trans
    ((natCard_subtype_mem_list (nodup_gridList.filter _)).trans rfl)

/-- The `DihedralPrimeSqLiftProp` subposet of `PosetTransferSystem (Fin 2 × Fin 3)` has
cardinality `56`. -/
theorem card_posetTransferSystem_dihedralPrimeSqLift :
    Nat.card {T : PosetTransferSystem (Fin 2 × Fin 3) // DihedralPrimeSqLiftProp T} = 56 :=
  (Nat.card_congr dp2SubposetOrderIso.toEquiv).trans
    ((natCard_subtype_mem_list (nodup_gridList.filter _)).trans rfl)

/-- The `QuaternionPrimeLiftProp` subposet of `PosetTransferSystem (Fin 2 × Fin 3)` has
cardinality `62`. -/
theorem card_posetTransferSystem_quaternionPrimeLift :
    Nat.card {T : PosetTransferSystem (Fin 2 × Fin 3) // QuaternionPrimeLiftProp T} = 62 :=
  (Nat.card_congr dicpSubposetOrderIso.toEquiv).trans
    ((natCard_subtype_mem_list (nodup_gridList.filter _)).trans rfl)

/-- The `F5LiftProp` subposet of `PosetTransferSystem (Fin 2 × Fin 3)` has cardinality `59`. -/
theorem card_posetTransferSystem_f5Lift :
    Nat.card {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T} = 59 :=
  (Nat.card_congr f5SubposetOrderIso.toEquiv).trans
    ((natCard_subtype_mem_list (nodup_gridList.filter _)).trans rfl)

/-! ### 4. Closure Witnesses and Shortest Hasse-Path Length `7` -/

private def shortBit : Fin 7 → Fin 12 := ![0, 1, 6, 4, 3, 9, 11]

private def countTrue : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, u => (u 0).toNat + countTrue (fun r ↦ u r.succ)

private lemma exists_one_false_true : ∀ {m : ℕ} {u w : Fin m → Bool},
    (∀ r, u r ≤ w r) → countTrue u + 1 ≤ countTrue w → ∃ r : Fin m, u r = false ∧ w r = true
  | 0, _, _, _, hcnt => by simp [countTrue] at hcnt
  | _ + 1, u, w, hle, hcnt => by
    simp only [countTrue] at hcnt
    by_cases h0 : u 0 = w 0
    · obtain ⟨r, hr⟩ := exists_one_false_true (fun r ↦ hle r.succ) (by rw [h0] at hcnt; omega)
      exact ⟨r.succ, hr⟩
    · refine ⟨0, ?_⟩
      have h := hle 0; revert h0 h; cases u 0 <;> cases w 0 <;> decide

private lemma exists_two_false_true : ∀ {m : ℕ} {u w : Fin m → Bool},
    (∀ r, u r ≤ w r) → countTrue u + 2 ≤ countTrue w →
      ∃ r₁ r₂ : Fin m, r₁ < r₂ ∧ u r₁ = false ∧ w r₁ = true ∧ u r₂ = false ∧ w r₂ = true
  | 0, _, _, _, hcnt => by simp [countTrue] at hcnt
  | _ + 1, u, w, hle, hcnt => by
    simp only [countTrue] at hcnt
    by_cases h0 : u 0 = w 0
    · obtain ⟨r₁, r₂, hlt, h⟩ := exists_two_false_true (fun r ↦ hle r.succ)
        (by rw [h0] at hcnt; omega)
      exact ⟨r₁.succ, r₂.succ, Fin.succ_lt_succ_iff.mpr hlt, h⟩
    · have h0' : u 0 = false ∧ w 0 = true := by
        have h := hle 0; revert h0 h; cases u 0 <;> cases w 0 <;> decide
      obtain ⟨r₂, h3, h4⟩ := exists_one_false_true (fun r ↦ hle r.succ)
        (by simp [h0'.1, h0'.2] at hcnt; omega)
      exact ⟨0, r₂.succ, Fin.succ_pos r₂, h0'.1, h0'.2, h3, h4⟩

private def stepB12 (mode : Fin 4) (x : B12) : B12 :=
  { b0 := x.b0 || x.b2 || x.b4 || x.b5 || x.b7 || x.b10
    b1 := x.b1 || x.b2 || x.b3 || x.b7 || x.b8 || x.b9
    b2 := x.b2 || (x.b0 && x.b3) || (x.b1 && x.b4) || x.b7 ||
      (mode == 1 && x.b4) || (mode == 3 && x.b3)
    b3 := x.b3 || x.b8 || x.b9
    b4 := x.b4 || x.b10
    b5 := x.b5 || (x.b0 && x.b6) || x.b7 || x.b10
    b6 := x.b6 || x.b8 || x.b11
    b7 := x.b7 || (x.b0 && x.b8) || (x.b5 && x.b9) || (x.b1 && x.b10) || (x.b2 && x.b11) ||
      (mode == 1 && x.b10) || (mode == 3 && (x.b8 || x.b9))
    b8 := x.b8 || (x.b6 && x.b9) || (x.b3 && x.b11) ||
      (mode == 1 && x.b11) || (mode == 2 && x.b9)
    b9 := x.b9
    b10 := x.b10 || (x.b4 && x.b11)
    b11 := x.b11 }

private def setB12 (u : B12) (e : Fin 12) : B12 :=
  ⟨u.b0 || (e == 0), u.b1 || (e == 1), u.b2 || (e == 2), u.b3 || (e == 3),
   u.b4 || (e == 4), u.b5 || (e == 5), u.b6 || (e == 6), u.b7 || (e == 7),
   u.b8 || (e == 8), u.b9 || (e == 9), u.b10 || (e == 10), u.b11 || (e == 11)⟩

private def close4Mode (mode : Fin 4) (u : B12) (r₁ : Fin 7) : B12 :=
  stepB12 mode (stepB12 mode (stepB12 mode (stepB12 mode (setB12 u (shortBit r₁)))))

private def rowWitnessOk (extra : B12 → Bool) (mode : Fin 4) (u : B12) (r₁ : Fin 7) : Bool :=
  if b12Get u (shortBit r₁) then true
  else
    let w := close4Mode mode u r₁
    gridCorePred w && extra w && b12Le u w && b12Get w (shortBit r₁) &&
      (List.finRange 7).all fun r₂ ↦
        if decide (r₁ < r₂) && !b12Get u (shortBit r₂) then !b12Get w (shortBit r₂) else true

private def allWitnessOk (extra : B12 → Bool) (mode : Fin 4) : Bool :=
  (gridList.filter extra).all fun u ↦ (List.finRange 7).all (rowWitnessOk extra mode u)

private def pathStepOk (extra : B12 → Bool) (p : Fin (7 + 1) → B12) (s : Fin 7) : Bool :=
  let a := p s.castSucc; let b := p s.succ
  b12Lt a b && (gridList.filter extra).all fun z ↦ !(b12Lt a z && b12Lt z b)

private lemma isHassePath_subposet_of_path {extra : B12 → Bool}
    {extraProp : PosetTransferSystem (Fin 2 × Fin 3) → Prop}
    [BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}]
    (hbot_eq : (⊥ : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}).1 = ⊥)
    (htop_eq : (⊤ : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}).1 = ⊤)
    (iso : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T} ≃o
      {s : B12 // s ∈ gridList.filter extra})
    (hiso : ∀ T e, b12Get (iso T).1 e = true ↔ T.1.rel (gridPairs e).1 (gridPairs e).2)
    (p : Fin (7 + 1) → B12) (hmem : ∀ s, p s ∈ gridList.filter extra)
    (hp0 : p 0 = b12OfMask 0) (hpl : p (Fin.last 7) = b12OfMask 4095)
    (hcov : ∀ s : Fin 7, pathStepOk extra p s = true) :
    IsHassePath (⊥ : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}) ⊤
      (fun s ↦ iso.symm ⟨p s, hmem s⟩) := by
  refine ⟨iso.injective (Subtype.ext (b12Get_inj (funext fun e ↦ ?_))),
    iso.injective (Subtype.ext (b12Get_inj (funext fun e ↦ ?_))), fun s ↦ ?_⟩
  · rw [iso.apply_symm_apply]; change b12Get (p 0) e = _; rw [hp0]
    have h0 : b12Get (b12OfMask 0) e = false := by fin_cases e <;> rfl
    rw [h0]
    exact (Bool.eq_false_iff.mpr fun h ↦
      (gridPairs_lt e).2 (by simpa [hbot_eq] using (hiso ⊥ e).mp h)).symm
  · rw [iso.apply_symm_apply]; change b12Get (p (Fin.last 7)) e = _; rw [hpl]
    have h1 : b12Get (b12OfMask 4095) e = true := by fin_cases e <;> rfl
    rw [h1]
    exact ((hiso ⊤ e).mpr (by simpa [htop_eq] using (gridPairs_lt e).1)).symm
  · have hc := hcov s
    simp only [pathStepOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq] at hc
    refine ⟨iso.symm.lt_iff_lt.mpr (b12Lt_iff.mp hc.1), fun z hxz hzy ↦ ?_⟩
    have h1 : b12Lt (p s.castSucc) (iso z).1 = true := by
      rw [b12Lt_iff]; have hlt := iso.lt_iff_lt.mpr hxz; rwa [iso.apply_symm_apply] at hlt
    have h2 : b12Lt (iso z).1 (p s.succ) = true := by
      rw [b12Lt_iff]; have hlt := iso.lt_iff_lt.mpr hzy; rwa [iso.apply_symm_apply] at hlt
    exact hc.2 (iso z).1 (iso z).2 ⟨h1, h2⟩

private lemma subposet_shortestPath_seven {extra : B12 → Bool}
    {extraProp : PosetTransferSystem (Fin 2 × Fin 3) → Prop}
    [BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}]
    (hbot_eq : (⊥ : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}).1 = ⊥)
    (htop_eq : (⊤ : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}).1 = ⊤)
    (hsInf : ∀ S : Set (PosetTransferSystem (Fin 2 × Fin 3)),
      (∀ U ∈ S, extraProp U) → extraProp (sInf S))
    (iso : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T} ≃o
      {s : B12 // s ∈ gridList.filter extra})
    (hiso : ∀ T e, b12Get (iso T).1 e = true ↔ T.1.rel (gridPairs e).1 (gridPairs e).2)
    (mode : Fin 4) (hwit : allWitnessOk extra mode = true)
    (p : Fin (7 + 1) → B12) (hmem : ∀ s, p s ∈ gridList.filter extra)
    (hp0 : p 0 = b12OfMask 0) (hpl : p (Fin.last 7) = b12OfMask 4095)
    (hcov : ∀ s : Fin 7, pathStepOk extra p s = true) :
    posetShortestPathLength {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T} = 7 := by
  let lvl (T : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}) : ℕ :=
    countTrue fun r : Fin 7 ↦ b12Get (iso T).1 (shortBit r)
  have hl0 : lvl ⊥ = 0 := by
    have hv : (fun r : Fin 7 ↦ b12Get (iso ⊥).1 (shortBit r)) = fun _ ↦ false := funext fun r ↦
      Bool.eq_false_iff.mpr fun h ↦
        (gridPairs_lt (shortBit r)).2 (by simpa [hbot_eq] using (hiso ⊥ _).mp h)
    dsimp only [lvl]; rw [hv]; decide
  have hl7 : lvl ⊤ = 7 := by
    have hv : (fun r : Fin 7 ↦ b12Get (iso ⊤).1 (shortBit r)) = fun _ ↦ true := funext fun r ↦
      (hiso ⊤ _).mpr (by simpa [htop_eq] using (gridPairs_lt (shortBit r)).1)
    dsimp only [lvl]; rw [hv]; decide
  refine posetShortestPathLength_eq_of_level lvl hl0 hl7 (fun T₁ T₂ hTcov ↦ ?_)
    (isHassePath_subposet_of_path hbot_eq htop_eq iso hiso p hmem hp0 hpl hcov)
  by_contra! hgt
  obtain ⟨r₁, r₂, hrlt, h1f, h1t, h2f, h2t⟩ := exists_two_false_true
    (fun r ↦ (iso.le_iff_le.mpr hTcov.le) (shortBit r)) hgt
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hwit (iso T₁).1 (iso T₁).2)
    r₁ (List.mem_finRange r₁)
  simp only [rowWitnessOk, h1f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    List.all_eq_true] at hrow
  obtain ⟨⟨⟨⟨hw_core, hw_ex⟩, hiw⟩, hw1⟩, hall2⟩ := hrow
  have hw2_raw := hall2 r₂ (List.mem_finRange r₂)
  simp only [decide_eq_true hrlt, h2f, Bool.not_false, and_self, ↓reduceIte,
    Bool.not_eq_true'] at hw2_raw
  let w := close4Mode mode (iso T₁).1 r₁
  have hw_mem : w ∈ gridList.filter extra :=
    List.mem_filter.mpr ⟨(mem_gridList_iff w).mpr hw_core, hw_ex⟩
  let W := iso.symm ⟨w, hw_mem⟩
  have hT₁W : T₁ ≤ W := by
    rw [← iso.le_iff_le, iso.apply_symm_apply]; exact b12Le_iff.mp hiw
  let p₁ := gridPairs (shortBit r₁); let p₂ := gridPairs (shortBit r₂)
  have hW1 : W.1.rel p₁.1 p₁.2 := by
    rw [← hiso W (shortBit r₁), iso.apply_symm_apply]; exact hw1
  have hW2 : ¬ W.1.rel p₂.1 p₂.2 := by
    rw [← hiso W (shortBit r₂), iso.apply_symm_apply]
    change b12Get w (shortBit r₂) ≠ true; rw [hw2_raw]; decide
  let S : Set (PosetTransferSystem (Fin 2 × Fin 3)) :=
    {U | extraProp U ∧ T₁.1 ≤ U ∧ U.rel p₁.1 p₁.2}
  let T_mid : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T} :=
    ⟨sInf S, hsInf S fun _ hU ↦ hU.1⟩
  have hmid_p₁ : T_mid.1.rel p₁.1 p₁.2 :=
    (PosetTransferSystem.sInf_rel S p₁.1 p₁.2).mpr ⟨(gridPairs_lt _).1, fun _ hU ↦ hU.2.2⟩
  have hT₁_not_p₁ : ¬ T₁.1.rel p₁.1 p₁.2 := by
    dsimp only [p₁]; rw [← hiso T₁ (shortBit r₁), h1f]; decide
  have hT₁_mid : T₁ < T_mid := lt_of_le_of_ne
    (show T₁.1 ≤ sInf S from le_sInf fun _ hU ↦ hU.2.1) fun heq ↦ hT₁_not_p₁ (heq ▸ hmid_p₁)
  have hmid_W_le : T_mid.1 ≤ W.1 := sInf_le ⟨W.2, hT₁W, hW1⟩
  exact hTcov.2 hT₁_mid (lt_of_le_of_ne
    (show sInf S ≤ T₂.1 from sInf_le ⟨T₂.2, hTcov.le, (hiso T₂ _).mp h1t⟩)
    fun heq ↦ hW2 (hmid_W_le _ _ (heq ▸ (hiso T₂ _).mp h2t)))

private lemma hiso_rel {extra : B12 → Bool}
    {extraProp : PosetTransferSystem (Fin 2 × Fin 3) → Prop}
    (hextra : ∀ (s : B12) (T : PosetTransferSystem (Fin 2 × Fin 3)),
      (∀ e, b12Get s e = true ↔ T.rel (gridPairs e).1 (gridPairs e).2) →
        (extra s = true ↔ extraProp T))
    (T : {T : PosetTransferSystem (Fin 2 × Fin 3) // extraProp T}) (e : Fin 12) :
    b12Get (gridSubposetIso extra extraProp hextra T).1 e = true ↔
      T.1.rel (gridPairs e).1 (gridPairs e).2 :=
  b12Get_b12OfGridTS_iff T.1 e

/-- The shortest Hasse path from `⊥` to `⊤` in `PosetTransferSystem (Fin 2 × Fin 3)` has
length `7`. -/
theorem posetShortestPathLength_fin2_fin3 :
    posetShortestPathLength (PosetTransferSystem (Fin 2 × Fin 3)) = 7 := by
  let _ : BoundedOrder {T : PosetTransferSystem (Fin 2 × Fin 3) // T = T} :=
    { bot := ⟨⊥, rfl⟩, bot_le := fun T ↦ (bot_le : ⊥ ≤ T.1),
      top := ⟨⊤, rfl⟩, le_top := fun T ↦ (le_top : T.1 ≤ ⊤) }
  rw [posetShortestPathLength_congr (univSubtypeOrderIso _)]
  exact subposet_shortestPath_seven rfl rfl (fun _ _ ↦ rfl) gridSubposetOrderIso
    (hiso_rel _) 0 rfl (fun s ↦ b12OfMask (![0, 2, 10, 522, 842, 1007, 3055, 4095] s))
    (by decide) rfl rfl (by decide)

/-- The shortest Hasse path from `⊥` to `⊤` in the `DihedralPrimeSqLiftProp` subposet has
length `7`. -/
theorem posetShortestPathLength_dihedralPrimeSqLift :
    posetShortestPathLength
      {T : PosetTransferSystem (Fin 2 × Fin 3) // DihedralPrimeSqLiftProp T} = 7 :=
  subposet_shortestPath_seven rfl rfl
    (fun S hS ↦ ⟨fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).1 (h.2 U hU)⟩,
      fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).2.1 (h.2 U hU)⟩,
      fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).2.2 (h.2 U hU)⟩⟩)
    dp2SubposetOrderIso (hiso_rel _) 1 rfl
    (fun s ↦ b12OfMask (![0, 2, 10, 522, 842, 1007, 3055, 4095] s))
    (by decide) rfl rfl (by decide)

/-- The shortest Hasse path from `⊥` to `⊤` in the `QuaternionPrimeLiftProp` subposet has
length `7`. -/
theorem posetShortestPathLength_quaternionPrimeLift :
    posetShortestPathLength
      {T : PosetTransferSystem (Fin 2 × Fin 3) // QuaternionPrimeLiftProp T} = 7 :=
  subposet_shortestPath_seven rfl rfl (fun S hS h ↦ ⟨by decide, fun U hU ↦ (hS U hU) (h.2 U hU)⟩)
    dicpSubposetOrderIso (hiso_rel _) 2 rfl
    (fun s ↦ b12OfMask (![0, 2, 66, 2114, 2378, 2543, 3055, 4095] s))
    (by decide) rfl rfl (by decide)

/-- There exists an explicit Hasse path of length `7` from `⊥` to `⊤` in the `F5LiftProp`
subposet of `PosetTransferSystem (Fin 2 × Fin 3)`. -/
theorem exists_isHassePath_seven_f5Lift :
    ∃ g : Fin (7 + 1) → {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T},
      IsHassePath ⊥ ⊤ g :=
  ⟨_, isHassePath_subposet_of_path rfl rfl f5SubposetOrderIso (hiso_rel _)
    (fun s ↦ b12OfMask (![0, 64, 97, 2145, 3185, 3319, 3583, 4095] s))
    (by decide) rfl rfl (by decide)⟩

/-- The shortest Hasse path from `⊥` to `⊤` in the `F5LiftProp` subposet has length `7`. -/
theorem posetShortestPathLength_f5Lift :
    posetShortestPathLength {T : PosetTransferSystem (Fin 2 × Fin 3) // F5LiftProp T} = 7 :=
  subposet_shortestPath_seven rfl rfl
    (fun S hS ↦ ⟨fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).1 (h.2 U hU)⟩,
      fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).2.1 (h.2 U hU)⟩,
      fun h ↦ ⟨by decide, fun U hU ↦ (hS U hU).2.2 (h.2 U hU)⟩⟩)
    f5SubposetOrderIso (hiso_rel _) 3 rfl
    (fun s ↦ b12OfMask (![0, 64, 97, 2145, 3185, 3319, 3583, 4095] s))
    (by decide) rfl rfl (by decide)

end Papers.arxiv_2511_13439

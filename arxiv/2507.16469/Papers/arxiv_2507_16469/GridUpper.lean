module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_16469.Defs

/-!
# Recursive 3-Uniform Word Construction and 3-Representability of Grid Graphs

This module formalizes the recursive substitution construction `gridWord` and proves that every
grid graph `gridGraph m n` with $n \ge 3$ is $3$-representable, establishing the row-subword
invariants across all rows and the contiguous two-letter factor invariants on the top row for
*On the representation number of grid graphs and cylindric grid graphs* (`arXiv:2507.16469v1`)
by Nawaf Shafi Alshammari, Sergey Kitaev, and Artem Pyatkin.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Recursive Substitution Construction `gridToken`, `gridStep`, and `gridWord` -/

private def gridToken (m n : ℕ) (v : Fin m × Fin n) (occ : ℕ) : List (Fin (m + 1) × Fin n) :=
  let prev : Fin (m + 1) × Fin n := (v.1.castSucc, v.2); let top : Fin (m + 1) := Fin.last m
  if hn : 3 ≤ n then if v.1.val = m - 1 then let c := v.2.val
    if occ = 1 then
      if c = 0 then [(top, ⟨0, by omega⟩), prev, (top, ⟨1, by omega⟩), (top, ⟨0, by omega⟩)]
      else if hc : c % 2 = 0 ∧ 2 ≤ c ∧ c / 2 < n / 2 then [(top, ⟨c, v.2.isLt⟩), prev,
        (top, ⟨c - 1, by omega⟩), (top, ⟨c - 2, by omega⟩), (top, ⟨c + 1, by omega⟩)]
      else if n % 2 = 1 ∧ c = n - 1 then
        [(top, ⟨n - 1, by omega⟩), prev, (top, ⟨n - 2, by omega⟩)]
      else [prev]
    else if occ = 2 then
      if hc : c % 2 = 1 ∧ (c + 1) / 2 < n / 2 then
        [prev, (top, ⟨c + 1, by omega⟩), (top, ⟨c, v.2.isLt⟩)]
      else if n % 2 = 1 ∧ c = n - 2 then [prev, (top, ⟨n - 3, by omega⟩)]
      else if c = n - 1 then
        [(top, ⟨n - 1, by omega⟩), (top, ⟨n - 2, by omega⟩), prev, (top, ⟨n - 1, by omega⟩)]
      else [prev]
    else [prev] else [prev] else [prev]

private def gridStep (m n : ℕ) (w : List (Fin m × Fin n)) : List (Fin (m + 1) × Fin n) :=
  (List.finRange w.length).flatMap (fun i ↦ gridToken m n w[i] ((w.take i.val).count w[i]))

/-- Recursive 3-uniform word over $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ representing the grid
graph $\mathrm{Gr}_{m,n}$ for $n \ge 3$. -/
def gridWord : (m n : ℕ) → List (Fin m × Fin n)
  | 0, _ => []
  | 1, n => (pathWord n).map (fun x ↦ (⟨0, Nat.one_pos⟩, x))
  | m + 2, n => gridStep (m + 1) n (gridWord (m + 1) n)

/-- Base case `m = 0` of `gridWord`. -/
@[simp] lemma gridWord_zero (n : ℕ) : gridWord 0 n = [] := by rw [gridWord]
/-- Base case `m = 1` of `gridWord`. -/
@[simp] lemma gridWord_one (n : ℕ) :
    gridWord 1 n = (pathWord n).map (fun x ↦ (⟨0, Nat.one_pos⟩, x)) := by rw [gridWord]
private lemma gridWord_succ_of_pos {m n : ℕ} (hm : 1 ≤ m) :
    gridWord (m + 1) n = gridStep m n (gridWord m n) := by
  cases m with | zero => omega | succ _ => rw [gridWord]

/-! ### General Occurrence-Indexed Expansion Combinator -/

private def occExpandFrom {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) :
    (α → ℕ) → List α → List β
  | _, [] => []
  | b, a :: as => f a (b a) ++ occExpandFrom f (fun x ↦ if x = a then b x + 1 else b x) as
private def occExpand {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) (w : List α) :
    List β := occExpandFrom f (fun _ ↦ 0) w
private lemma occExpandFrom_congr_base {α β : Type*} [DecidableEq α] (f : α → ℕ → List β)
    {b₁ b₂ : α → ℕ} (w : List α) (h : ∀ x, b₁ x = b₂ x) :
    occExpandFrom f b₁ w = occExpandFrom f b₂ w := by rw [funext h]
private lemma occExpand_append {α β : Type*} [DecidableEq α] (f : α → ℕ → List β) (u v : List α) :
    occExpand f (u ++ v) = occExpand f u ++ occExpandFrom f (fun x ↦ u.count x) v := by
  have h : ∀ (b : α → ℕ) u, occExpandFrom f b (u ++ v) =
      occExpandFrom f b u ++ occExpandFrom f (fun x ↦ b x + u.count x) v := by
    intro b u; induction u generalizing b with
    | nil => simp [occExpandFrom]
    | cons a _ ih =>
      simp only [List.cons_append, occExpandFrom, ih, List.append_assoc]; congr 2
      refine occExpandFrom_congr_base f _ fun x ↦ ?_
      by_cases hxa : x = a <;> simp [hxa, Ne.symm]; omega
  rw [occExpand, h]; simp only [Nat.zero_add]; rfl
private lemma gridStep_eq_occExpand (m n : ℕ) (w : List (Fin m × Fin n)) :
    gridStep m n w = occExpand (gridToken m n) w := by
  have h : ∀ (b : (Fin m × Fin n) → ℕ) (w : List (Fin m × Fin n)),
      occExpandFrom (gridToken m n) b w = (List.finRange w.length).flatMap
        (fun i ↦ gridToken m n w[i] (b w[i] + (w.take i.val).count w[i])) := by
    intro b w; induction w generalizing b with
    | nil => simp [occExpandFrom]
    | cons a as ih =>
      rw [occExpandFrom, ih]; change _ = (List.finRange (as.length + 1)).flatMap _
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp only [Fin.val_zero, List.take_zero, List.count_nil, Nat.add_zero]; congr 1
      apply List.flatMap_congr; intro i _; simp only [Fin.val_succ, List.take_succ_cons]; congr 1
      by_cases hxa : as[i.val] = a <;> simp [hxa, Ne.symm]; omega
  rw [gridStep, occExpand, h]; simp only [Nat.zero_add]
private lemma occExpand_split_occPos {α β : Type*} [DecidableEq α] (f : α → ℕ → List β)
    {w : List α} {z : α} {cz : ℕ} (hcz : cz < w.count z) : let p := occPos w z cz
    occExpand f w = occExpand f (w.take p) ++ f z cz ++
      occExpandFrom f (fun x ↦ (w.take (p + 1)).count x) (w.drop (p + 1)) := by
  intro p; have hp := occPos_lt_length_iff.mpr hcz; have hget := getElem_occPos hcz
  have htake1 : w.take (p + 1) = w.take p ++ [z] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, hget]
  conv_lhs => rw [← List.take_append_drop p w, List.drop_eq_getElem_cons hp, hget]
  rw [occExpand_append, occExpandFrom, (occPos_eq_iff.mp ⟨hp, rfl⟩).2.2, List.append_assoc]
  congr 2; refine occExpandFrom_congr_base f _ fun x ↦ ?_
  rw [htake1, List.count_append, List.count_singleton]
  by_cases hxz : x = z <;> simp [hxz, Ne.symm]
private lemma occExpand_split_hasOccFactor {α β : Type*} [DecidableEq α]
    (f : α → ℕ → List β) {w : List α} {z₁ z₂ : α} {cz₁ cz₂ : ℕ}
    (hfac : HasOccFactor w z₁ cz₁ z₂ cz₂) : let p := occPos w z₁ cz₁
    occExpand f w = occExpand f (w.take p) ++ f z₁ cz₁ ++ f z₂ cz₂ ++
      occExpandFrom f (fun x ↦ (w.take (p + 2)).count x) (w.drop (p + 2)) := by
  intro p; have hp1_eq : p + 1 = occPos w z₂ cz₂ := hfac.occPos_eq
  have hp1 : p + 1 < w.length := hp1_eq ▸ occPos_lt_length_iff.mpr hfac.right_lt_count
  have hget2 : w[p + 1] = z₂ := by simpa [← hp1_eq] using getElem_occPos hfac.right_lt_count
  have htake2 : w.take (p + 2) = w.take (p + 1) ++ [z₂] := by
    rw [show p + 2 = (p + 1) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem hp1, Option.toList_some, hget2]
  rw [occExpand_split_occPos f hfac.left_lt_count, List.drop_eq_getElem_cons hp1, hget2,
    occExpandFrom, (occPos_eq_iff.mp ⟨hp1, hp1_eq.symm⟩).2.2]
  simp only [List.append_assoc]; congr 3; refine occExpandFrom_congr_base f _ fun x ↦ ?_
  rw [htake2, List.count_append, List.count_singleton]
  by_cases hxz : x = z₂ <;> simp [hxz, Ne.symm, p]
private def EmittedAt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → ℕ → List β) (w : List α) (z : α) (cz : ℕ) (b : β) (cb : ℕ) : Prop :=
  cz < w.count z ∧ let pre := occExpand f (w.take (occPos w z cz))
  pre.count b ≤ cb ∧ cb < pre.count b + (f z cz).count b
private lemma occPos_slice_of_append {β : Type*} [DecidableEq β]
    {W pre blk suf : List β} (hW : W = pre ++ blk ++ suf)
    {b : β} {kb cb : ℕ} (hpre : pre.count b = cb) (hkb : kb < blk.count b) :
    occPos W b (cb + kb) = pre.length + occPos blk b kb := by
  rw [hW, List.append_assoc, occPos_append_right (by omega), hpre, Nat.add_sub_cancel_left,
    occPos_append_left hkb]
private lemma occPos_lt_of_emittedAt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → ℕ → List β} {w : List α} {z₁ z₂ : α} {cz₁ cz₂ : ℕ} {b₁ b₂ : β} {cb₁ cb₂ : ℕ}
    (h₁ : EmittedAt f w z₁ cz₁ b₁ cb₁) (h₂ : EmittedAt f w z₂ cz₂ b₂ cb₂)
    (hlt : occPos w z₁ cz₁ < occPos w z₂ cz₂) :
    occPos (occExpand f w) b₁ cb₁ < occPos (occExpand f w) b₂ cb₂ := by
  have hb : ∀ {z cz b cb}, EmittedAt f w z cz b cb →
      (occExpand f (w.take (occPos w z cz))).length ≤ occPos (occExpand f w) b cb ∧
      occPos (occExpand f w) b cb <
        (occExpand f (w.take (occPos w z cz))).length + (f z cz).length := by
    intro z cz b cb ⟨hcz, hle, hltb⟩; set pre := occExpand f (w.take (occPos w z cz))
    have hkb : cb - pre.count b < (f z cz).count b := by omega
    have hpos : occPos (occExpand f w) b cb =
        pre.length + occPos (f z cz) b (cb - pre.count b) := by
      conv_lhs => rw [show cb = pre.count b + (cb - pre.count b) by omega]
      exact occPos_slice_of_append (occExpand_split_occPos f hcz) rfl hkb
    have := occPos_lt_length_iff.mpr hkb; omega
  obtain ⟨_, hb₁⟩ := hb h₁; obtain ⟨hb₂, _⟩ := hb h₂
  set p₁ := occPos w z₁ cz₁; set p₂ := occPos w z₂ cz₂
  have hp₂ := occPos_lt_length_iff.mpr h₂.1; have hp₁ : p₁ < w.length := by omega
  have htake : w.take p₂ = w.take p₁ ++ z₁ :: ((w.drop (p₁ + 1)).take (p₂ - (p₁ + 1))) := by
    have h1 := (List.take_append_drop p₁ (w.take p₂)).symm
    rw [List.take_take, Nat.min_eq_left (by omega)] at h1
    rw [h1, List.drop_take, List.drop_eq_getElem_cons hp₁, getElem_occPos h₁.1,
      show p₂ - p₁ = (p₂ - (p₁ + 1)) + 1 by omega, List.take_succ_cons]
  have hlen : (occExpand f (w.take p₁)).length + (f z₁ cz₁).length ≤
      (occExpand f (w.take p₂)).length := by
    rw [htake, occExpand_append, occExpandFrom, (occPos_eq_iff.mp ⟨hp₁, rfl⟩).2.2,
      List.length_append, List.length_append]; omega
  omega

/-! ### Row Projections and `pathWord` Expansion under `gridToken` -/

private def topPiece (n : ℕ) (hn : 3 ≤ n) (col : Fin n) (occ : ℕ) : List (Fin n) :=
  let c := col.val
  if occ = 1 then
    if c = 0 then [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
    else if hc : c % 2 = 0 ∧ 2 ≤ c ∧ c / 2 < n / 2 then
      [⟨c, col.isLt⟩, ⟨c - 1, by omega⟩, ⟨c - 2, by omega⟩, ⟨c + 1, by omega⟩]
    else if n % 2 = 1 ∧ c = n - 1 then [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] else []
  else if occ = 2 then
    if hc : c % 2 = 1 ∧ (c + 1) / 2 < n / 2 then [⟨c + 1, by omega⟩, ⟨c, col.isLt⟩]
    else if n % 2 = 1 ∧ c = n - 2 then [⟨n - 3, by omega⟩]
    else if c = n - 1 then [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] else []
  else []
private lemma topPiece_one_last {n : ℕ} (hn : 3 ≤ n) : topPiece n hn ⟨n - 1, by omega⟩ 1 =
    if n % 2 = 1 then [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩] else [] := by
  have h2 : ¬((n - 1) % 2 = 0 ∧ 2 ≤ n - 1 ∧ (n - 1) / 2 < n / 2) := by rintro ⟨_, _, h⟩; omega
  simp [topPiece, show n - 1 ≠ 0 by omega, h2]
private lemma topPiece_two_penult {n : ℕ} (hn : 3 ≤ n) :
    topPiece n hn ⟨n - 2, by omega⟩ 2 = if n % 2 = 1 then [⟨n - 3, by omega⟩] else [] := by
  have h1 : ¬((n - 2) % 2 = 1 ∧ (n - 2 + 1) / 2 < n / 2) := by rintro ⟨_, h⟩; omega
  simp [topPiece, h1, show n - 2 ≠ n - 1 by omega]
private lemma topPiece_two_last {n : ℕ} (hn : 3 ≤ n) : topPiece n hn ⟨n - 1, by omega⟩ 2 =
    [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
  have h1 : ¬((n - 1) % 2 = 1 ∧ (n - 1 + 1) / 2 < n / 2) := by rintro ⟨_, h⟩; omega
  simp [topPiece, h1, show ¬(n % 2 = 1 ∧ n - 1 = n - 2) by omega]
private lemma filter_ne_last_gridToken (m n : ℕ) (v : Fin m × Fin n) (occ : ℕ) :
    (gridToken m n v occ).filter (fun p ↦ p.1 != Fin.last m) = [(v.1.castSucc, v.2)] := by
  have hne : (v.1.castSucc != Fin.last m) = true := bne_iff_ne.mpr (Fin.castSucc_ne_last v.1)
  rw [gridToken]; dsimp only; split_ifs <;> simp [hne]
private lemma filter_ne_last_occExpandFrom_gridToken (m n : ℕ) (b : Fin m × Fin n → ℕ)
    (w : List (Fin m × Fin n)) : (occExpandFrom (gridToken m n) b w).filter
      (fun p ↦ p.1 != Fin.last m) = w.map (fun v ↦ (v.1.castSucc, v.2)) := by
  induction w generalizing b with
  | nil => rfl
  | cons _ _ ih =>
    rw [occExpandFrom, List.filter_append, filter_ne_last_gridToken, ih,
      List.singleton_append, List.map_cons]
private lemma castSucc_prod_injective (m n : ℕ) :
    Function.Injective (fun v : Fin m × Fin n ↦ (v.1.castSucc, v.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  by simp only [Prod.mk.injEq, Fin.castSucc_inj] at h; exact Prod.ext h.1 h.2
private lemma count_castSucc_occExpand_gridToken (m n : ℕ) (w : List (Fin m × Fin n))
    (u : Fin m × Fin n) :
    (occExpand (gridToken m n) w).count (u.1.castSucc, u.2) = w.count u := by
  rw [← List.count_filter (p := fun p ↦ p.1 != Fin.last m)
      (bne_iff_ne.mpr (Fin.castSucc_ne_last u.1)),
    occExpand, filter_ne_last_occExpandFrom_gridToken]
  exact List.count_map_of_injective w _ (castSucc_prod_injective m n) u
private lemma emittedAt_castSucc_gridToken (m n : ℕ) {w : List (Fin m × Fin n)}
    {u : Fin m × Fin n} {cu : ℕ} (hcu : cu < w.count u) :
    EmittedAt (gridToken m n) w u cu (u.1.castSucc, u.2) cu := by
  have hcnt_pre := (occPos_eq_iff.mp ⟨occPos_lt_length_iff.mpr hcu, rfl⟩).2.2
  have htok : (gridToken m n u cu).count (u.1.castSucc, u.2) = 1 := by
    rw [← List.count_filter (p := fun p ↦ p.1 != Fin.last m)
        (bne_iff_ne.mpr (Fin.castSucc_ne_last u.1)),
      filter_ne_last_gridToken, List.count_singleton_self]
  refine ⟨hcu, ?_⟩; dsimp only; rw [count_castSucc_occExpand_gridToken, hcnt_pre, htok]; omega
private lemma alternatesIn_castSucc_gridStep_iff (m n : ℕ) (w : List (Fin m × Fin n))
    (u v : Fin m × Fin n) : AlternatesIn (gridStep m n w) (u.1.castSucc, u.2)
      (v.1.castSucc, v.2) ↔ AlternatesIn w u v := by
  rw [gridStep_eq_occExpand, occExpand, ← alternatesIn_filter_iff (p := fun q ↦ q.1 != Fin.last m)
      (bne_iff_ne.mpr (Fin.castSucc_ne_last u.1)) (bne_iff_ne.mpr (Fin.castSucc_ne_last v.1)),
    filter_ne_last_occExpandFrom_gridToken, alternatesIn_map_iff (castSucc_prod_injective m n)]
private lemma rowSubword_castSucc_gridStep (m n : ℕ) (w : List (Fin m × Fin n)) (r : Fin m) :
    rowSubword (gridStep m n w) r.castSucc = rowSubword w r := by
  have hflt : (gridStep m n w).filter (fun p ↦ p.1 == r.castSucc) =
      ((gridStep m n w).filter (fun p ↦ p.1 != Fin.last m)).filter
        (fun p ↦ p.1 == r.castSucc) := by
    rw [List.filter_filter]; refine List.filter_congr fun p _ ↦ ?_
    by_cases hp : p.1 = r.castSucc <;> simp [hp, Fin.castSucc_ne_last]
  rw [rowSubword_def, hflt, gridStep_eq_occExpand, occExpand,
    filter_ne_last_occExpandFrom_gridToken, List.filter_map, List.map_map, rowSubword_def]; rfl
private lemma rowSubword_last_gridStep {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (w : List (Fin m × Fin n)) : rowSubword (gridStep m n w) (Fin.last m) =
      occExpand (topPiece n hn) (rowSubword w ⟨m - 1, by omega⟩) := by
  have h : ∀ (b : Fin m × Fin n → ℕ) w, rowSubword (occExpandFrom (gridToken m n) b w)
      (Fin.last m) = occExpandFrom (topPiece n hn) (fun c ↦ b (⟨m - 1, by omega⟩, c))
        (rowSubword w ⟨m - 1, by omega⟩) := by
    intro b w; induction w generalizing b with
    | nil => simp [occExpandFrom, rowSubword_nil]
    | cons v _ ih =>
      rcases v with ⟨r, col⟩
      have htok : rowSubword (gridToken m n (r, col) (b (r, col))) (Fin.last m) =
          if r.val = m - 1 then topPiece n hn col (b (r, col)) else [] := by
        have hne : r.castSucc ≠ Fin.last m := Fin.castSucc_ne_last r
        rw [gridToken, topPiece]; dsimp only
        split_ifs <;> simp [rowSubword_cons, rowSubword_nil, hne]
      rw [occExpandFrom, rowSubword_append, htok, ih, rowSubword_cons]; dsimp only
      by_cases hr : r = ⟨m - 1, by omega⟩
      · subst hr; simp only [↓reduceIte, occExpandFrom]; congr 1
        refine occExpandFrom_congr_base _ _ fun c ↦ by simp [Prod.mk.injEq]
      · simp only [show r.val ≠ m - 1 from fun h ↦ hr (Fin.ext h), hr, ↓reduceIte,
          List.nil_append]
        refine occExpandFrom_congr_base _ _ fun c ↦ by
          simp [show (⟨m - 1, by omega⟩, c) ≠ (r, col) from fun h ↦ hr (Prod.mk.inj h).1.symm]
  rw [gridStep_eq_occExpand, occExpand, occExpand, h]
private lemma rowSubword_take_occPos {m n : ℕ} (w : List (Fin m × Fin n)) (r : Fin m)
    (c : Fin n) (k : ℕ) : rowSubword (w.take (occPos w (r, c) k)) r =
      (rowSubword w r).take (occPos (rowSubword w r) c k) := by
  induction w generalizing k with
  | nil => simp [occPos_nil, rowSubword_nil]
  | cons p _ ih =>
    rcases p with ⟨r', c'⟩; by_cases hr : r' = r
    · subst hr; by_cases hc : c' = c
      · subst hc; cases k <;> simp [occPos_cons_zero, occPos_cons_succ, rowSubword_cons, ih]
      · rw [occPos_cons_ne (fun h ↦ hc (Prod.mk.inj h).2), List.take_succ_cons,
          rowSubword_cons, rowSubword_cons]; simp [occPos_cons_ne hc, ih]
    · rw [occPos_cons_ne (fun h ↦ hr (Prod.mk.inj h).1), List.take_succ_cons,
        rowSubword_cons, rowSubword_cons]; simp [hr, ih]

/-! ### Prefix Invariants of `pathWord` under `topPiece` -/

private def pathPrefix (n : ℕ) (hn : 3 ≤ n) (d : ℕ) : List (Fin n) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ++ (List.range d).flatMap (fun i ↦
    if hi : i + 2 < n then [⟨i + 2, hi⟩, ⟨i + 1, by omega⟩, ⟨i, by omega⟩] else [])
private lemma pathPrefix_succ {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d + 1 ≤ n - 2) :
    pathPrefix n hn (d + 1) =
      pathPrefix n hn d ++ [⟨d + 2, by omega⟩, ⟨d + 1, by omega⟩, ⟨d, by omega⟩] := by
  simp only [pathPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]; congr 2; exact dite_eq_left (by omega)
private lemma pathWord_eq_pathPrefix_suffix {n : ℕ} (hn : 3 ≤ n) : pathWord n =
    pathPrefix n hn (n - 2) ++ [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
  rw [pathWord_def]; split_ifs; rfl
private lemma pathWord_eq_split_at {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d ≤ n - 2) :
    ∃ rest, pathWord n = pathPrefix n hn d ++ rest := by
  have haux : ∀ k, d + k ≤ n - 2 → ∃ r, pathPrefix n hn (d + k) = pathPrefix n hn d ++ r := by
    intro k hk; induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih (by omega)
      refine ⟨r ++ [⟨d + k + 2, by omega⟩, ⟨d + k + 1, by omega⟩, ⟨d + k, by omega⟩], ?_⟩
      rw [show d + (k + 1) = (d + k) + 1 by omega, pathPrefix_succ hn (by omega), hr,
        List.append_assoc]
  obtain ⟨r, hr⟩ := haux (n - 2 - d) (by omega); rw [show d + (n - 2 - d) = n - 2 by omega] at hr
  refine ⟨r ++ [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩], ?_⟩
  rw [pathWord_eq_pathPrefix_suffix hn, hr, List.append_assoc]
private lemma length_pathPrefix {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d ≤ n - 2) :
    (pathPrefix n hn d).length = 3 * d + 3 := by
  induction d with
  | zero => rfl
  | succ _ ih => rw [pathPrefix_succ hn hd, List.length_append, ih (by omega)]; simp; omega
private lemma count_pathPrefix {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d ≤ n - 2) (v : Fin n) :
    (pathPrefix n hn d).count v =
      if v.val < d then 3 else if v.val = d then 2 else if v.val = d + 1 then 1 else 0 := by
  induction d with
  | zero =>
    change ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] : List (Fin n)).count v = _
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
  | succ _ ih =>
    rw [pathPrefix_succ hn hd, List.count_append, ih (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]; split_ifs <;> omega
private lemma count_pathPrefix_eq {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (hd : d ≤ n - 2) (c : ℕ)
    (hc : c < n) {v : ℕ}
    (hv : (if c < d then 3 else if c = d then 2 else if c = d + 1 then 1 else 0) = v := by
      split_ifs <;> omega) : (pathPrefix n hn d).count ⟨c, hc⟩ = v := by
  rw [count_pathPrefix hn hd]; exact hv
private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h ↦ hne (congrArg Fin.val h)
private lemma occExpand_topPiece_step_odd {n s : ℕ} (hn : 3 ≤ n) (hs : 2 * s + 1 ≤ n - 2)
    (hprev : occExpand (topPiece n hn) (pathPrefix n hn (2 * s)) = pathPrefix n hn (2 * s)) :
    occExpand (topPiece n hn) (pathPrefix n hn (2 * s + 1)) = pathPrefix n hn (2 * s) := by
  rw [pathPrefix_succ hn hs, occExpand_append, hprev]
  have hc0 := count_pathPrefix_eq hn (2 * s) (by omega) (2 * s + 2) (by omega) (v := 0)
  have hc1 := count_pathPrefix_eq hn (2 * s) (by omega) (2 * s + 1) (by omega) (v := 1)
  have hc2 := count_pathPrefix_eq hn (2 * s) (by omega) (2 * s) (by omega) (v := 2)
  have htp1 : topPiece n hn ⟨2 * s + 1, by omega⟩ 1 = [] := by
    rw [topPiece]; dsimp only; split_ifs <;> first | rfl | omega
  have htp2 : topPiece n hn ⟨2 * s, by omega⟩ 2 = [] := by
    rw [topPiece]; dsimp only; split_ifs <;> first | rfl | omega
  rw [occExpandFrom, occExpandFrom, occExpandFrom, occExpandFrom]
  simp only [hc0, hc1, hc2, fin_mk_ne (by omega : 2 * s + 1 < n) (by omega : 2 * s + 2 < n)
    (by omega), fin_mk_ne (by omega : 2 * s < n) (by omega : 2 * s + 2 < n) (by omega),
    fin_mk_ne (by omega : 2 * s < n) (by omega : 2 * s + 1 < n) (by omega), ↓reduceIte,
    show topPiece n hn ⟨2 * s + 2, by omega⟩ 0 = [] from by simp [topPiece], htp1, htp2,
    List.append_nil]
private lemma occExpand_topPiece_pathPrefix_even {n : ℕ} (hn : 3 ≤ n) :
    ∀ s : ℕ, 2 * s ≤ n - 2 →
      occExpand (topPiece n hn) (pathPrefix n hn (2 * s)) = pathPrefix n hn (2 * s)
  | 0, _ => by
    change occExpand (topPiece n hn) [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] = _
    rw [occExpand, occExpandFrom, occExpandFrom, occExpandFrom, occExpandFrom]
    simp only [fin_mk_ne (by omega : 1 < n) (by omega : 0 < n) (by omega),
      fin_mk_ne (by omega : 0 < n) (by omega : 1 < n) (by omega), ↓reduceIte,
      show topPiece n hn ⟨0, by omega⟩ 0 = [] from by simp [topPiece],
      show topPiece n hn ⟨1, by omega⟩ 0 = [] from by simp [topPiece],
      show topPiece n hn ⟨0, by omega⟩ 1 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] from
        by simp [topPiece]]; rfl
  | s + 1, hs => by
    have ih := occExpand_topPiece_pathPrefix_even hn s (by omega)
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pathPrefix_succ hn (by omega),
      occExpand_append, occExpand_topPiece_step_odd hn (by omega) ih]
    have hc0 := count_pathPrefix_eq hn (2 * s + 1) (by omega) (2 * s + 3) (by omega) (v := 0)
    have hc1 := count_pathPrefix_eq hn (2 * s + 1) (by omega) (2 * s + 2) (by omega) (v := 1)
    have hc2 := count_pathPrefix_eq hn (2 * s + 1) (by omega) (2 * s + 1) (by omega) (v := 2)
    have he1 : topPiece n hn ⟨2 * s + 2, by omega⟩ 1 = [⟨2 * s + 2, by omega⟩,
        ⟨2 * s + 1, by omega⟩, ⟨2 * s, by omega⟩, ⟨2 * s + 3, by omega⟩] := by
      simp [topPiece, (by omega : s + 1 < n / 2), show 2 * s + 2 - 1 = 2 * s + 1 by omega,
        show 2 * s + 2 + 1 = 2 * s + 3 by omega]
    have he2 : topPiece n hn ⟨2 * s + 1, by omega⟩ 2 =
        [⟨2 * s + 2, by omega⟩, ⟨2 * s + 1, by omega⟩] := by
      simp [topPiece, (⟨by omega, by omega⟩ : (2 * s + 1) % 2 = 1 ∧ (2 * s + 1 + 1) / 2 < n / 2)]
    rw [occExpandFrom, occExpandFrom, occExpandFrom, occExpandFrom]
    simp only [hc0, hc1, hc2, fin_mk_ne (by omega : 2 * s + 2 < n) (by omega : 2 * s + 3 < n)
      (by omega), fin_mk_ne (by omega : 2 * s + 1 < n) (by omega : 2 * s + 3 < n) (by omega),
      fin_mk_ne (by omega : 2 * s + 1 < n) (by omega : 2 * s + 2 < n) (by omega), ↓reduceIte,
      show topPiece n hn ⟨2 * s + 3, by omega⟩ 0 = [] from by simp [topPiece], he1, he2]
    rw [show pathPrefix n hn (2 * s + 1) ++ [⟨2 * s + 1 + 2, by omega⟩,
        ⟨2 * s + 1 + 1, by omega⟩, ⟨2 * s + 1, by omega⟩] = pathPrefix n hn (2 * s) ++
        [⟨2 * s + 2, by omega⟩, ⟨2 * s + 1, by omega⟩, ⟨2 * s, by omega⟩,
          ⟨2 * s + 3, by omega⟩, ⟨2 * s + 2, by omega⟩, ⟨2 * s + 1, by omega⟩] from by
      rw [pathPrefix_succ hn (by omega), List.append_assoc]; rfl]; simp
private lemma occExpand_topPiece_pathPrefix_odd {n d : ℕ} (hn : 3 ≤ n) (hd : d ≤ n - 2)
    (ho : d % 2 = 1) :
    occExpand (topPiece n hn) (pathPrefix n hn d) = pathPrefix n hn (d - 1) := by
  rw [show pathPrefix n hn d = pathPrefix n hn (2 * (d / 2) + 1) by congr 1; omega,
    show pathPrefix n hn (d - 1) = pathPrefix n hn (2 * (d / 2)) by congr 1; omega]
  exact occExpand_topPiece_step_odd hn (by omega)
    (occExpand_topPiece_pathPrefix_even hn (d / 2) (by omega))
private lemma occExpand_topPiece_pathWord {n : ℕ} (hn : 3 ≤ n) :
    occExpand (topPiece n hn) (pathWord n) = pathWord n := by
  rw [pathWord_eq_pathPrefix_suffix hn, occExpand_append]
  have hc1 := count_pathPrefix_eq hn (n - 2) le_rfl (n - 1) (by omega) (v := 1)
  have hc2 := count_pathPrefix_eq hn (n - 2) le_rfl (n - 2) (by omega) (v := 2)
  have hne1 := fin_mk_ne (by omega : n - 2 < n) (by omega : n - 1 < n) (by omega)
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with _ | hodd
  · have hpre : occExpand (topPiece n hn) (pathPrefix n hn (n - 2)) =
        pathPrefix n hn (n - 2) := by
      rw [show pathPrefix n hn (n - 2) = pathPrefix n hn (2 * (n / 2 - 1)) by congr 1; omega]
      exact occExpand_topPiece_pathPrefix_even hn (n / 2 - 1) (by omega)
    rw [hpre, occExpandFrom, occExpandFrom, occExpandFrom, occExpandFrom]
    simp [hc1, hc2, hne1, hne1.symm, topPiece_one_last hn, topPiece_two_penult hn,
      topPiece_two_last hn, show n % 2 ≠ 1 by omega]
  · rw [occExpand_topPiece_pathPrefix_odd hn le_rfl (by omega),
      occExpandFrom, occExpandFrom, occExpandFrom, occExpandFrom]
    simp only [hc1, hc2, hne1, hne1.symm, ↓reduceIte, topPiece_one_last hn,
      topPiece_two_penult hn, topPiece_two_last hn, hodd]
    have hpfx : pathPrefix n hn (n - 2) = pathPrefix n hn (n - 3) ++
        [⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩] := by
      rw [show pathPrefix n hn (n - 2) = pathPrefix n hn ((n - 3) + 1) by congr 1; omega,
        pathPrefix_succ hn (by omega)]
      congr 1; simp only [List.cons.injEq, Fin.ext_iff, and_true]; exact ⟨by omega, by omega⟩
    rw [show n - 2 - 1 = n - 3 by omega, hpfx]; simp [List.append_assoc]
private lemma occExpand_topPiece_take_zero_one {n : ℕ} (hn : 3 ≤ n) :
    occExpand (topPiece n hn) ((pathWord n).take (occPos (pathWord n) ⟨0, by omega⟩ 1)) = [] := by
  obtain ⟨_, hrest⟩ := pathWord_eq_split_at hn (d := 0) (by omega)
  rw [show occPos (pathWord n) ⟨0, by omega⟩ 1 = 2 from by rw [occPos_pathWord_one hn]; simp,
    show (pathWord n).take 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] from by rw [hrest]; rfl,
    occExpand, occExpandFrom, occExpandFrom, occExpandFrom]
  simp [fin_mk_ne (by omega : 1 < n) (by omega : 0 < n) (by omega),
    show topPiece n hn ⟨0, by omega⟩ 0 = [] from by simp [topPiece],
    show topPiece n hn ⟨1, by omega⟩ 0 = [] from by simp [topPiece]]
private lemma occExpand_topPiece_take_even_one {n t : ℕ} (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (ht2 : t < n / 2) : occExpand (topPiece n hn)
      ((pathWord n).take (occPos (pathWord n) ⟨2 * t, by omega⟩ 1)) =
        pathPrefix n hn (2 * t - 2) := by
  have hpos : occPos (pathWord n) ⟨2 * t, by omega⟩ 1 = 6 * t + 1 := by
    rw [occPos_pathWord_one hn]; dsimp only; split_ifs <;> omega
  obtain ⟨_, hrest⟩ := pathWord_eq_split_at hn (d := 2 * t) (by omega)
  have hpfx : pathPrefix n hn (2 * t) =
      (pathPrefix n hn (2 * t - 1) ++ [(⟨2 * t + 1, by omega⟩ : Fin n)]) ++
        [(⟨2 * t, by omega⟩ : Fin n), ⟨2 * t - 1, by omega⟩] := by
    rw [show pathPrefix n hn (2 * t) = pathPrefix n hn ((2 * t - 1) + 1) by congr 1; omega,
      pathPrefix_succ hn (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      show (2 * t - 1) + 2 = 2 * t + 1 by omega, show (2 * t - 1) + 1 = 2 * t by omega]
  have htake : (pathWord n).take (6 * t + 1) =
      pathPrefix n hn (2 * t - 1) ++ [(⟨2 * t + 1, by omega⟩ : Fin n)] := by
    rw [hrest, hpfx, List.append_assoc]; exact List.take_left'
      (by rw [List.length_append, length_pathPrefix hn (by omega)]; simp; omega)
  have hodd := occExpand_topPiece_pathPrefix_odd (n := n) (d := 2 * t - 1) hn (by omega)
    (by omega)
  rw [show (2 * t - 1) - 1 = 2 * t - 2 by omega] at hodd
  have hc0 := count_pathPrefix_eq hn (2 * t - 1) (by omega) (2 * t + 1) (by omega) (v := 0)
  rw [hpos, htake, occExpand_append, hodd, occExpandFrom, occExpandFrom, hc0,
    show topPiece n hn ⟨2 * t + 1, by omega⟩ 0 = [] from by simp [topPiece],
    List.append_nil, List.append_nil]
private lemma occExpand_topPiece_take_odd_last_one {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    occExpand (topPiece n hn) ((pathWord n).take (occPos (pathWord n) ⟨n - 1, by omega⟩ 1)) =
      pathPrefix n hn (n - 3) := by
  have hpos : occPos (pathWord n) ⟨n - 1, by omega⟩ 1 = 3 * n - 3 := by
    rw [occPos_pathWord_one hn]; dsimp only; split_ifs <;> omega
  have htake : (pathWord n).take (3 * n - 3) = pathPrefix n hn (n - 2) := by
    rw [pathWord_eq_pathPrefix_suffix hn]
    exact List.take_left' (by rw [length_pathPrefix hn le_rfl]; omega)
  rw [hpos, htake]; exact occExpand_topPiece_pathPrefix_odd hn le_rfl (by omega)

/-! ### Row Subword, Uniformity, Suffix, and Top-Row Factor Invariants of `gridWord` -/

/-- Every row `j` of `gridWord m n` ($n \ge 3$) induces the subword `pathWord n`. -/
theorem rowSubword_gridWord {m n : ℕ} (hn : 3 ≤ n) (j : Fin m) :
    rowSubword (gridWord m n) j = pathWord n := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih => cases m with
    | zero =>
      have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      subst hj; rw [gridWord_one, rowSubword_map_prodMk_self]
    | succ m' =>
      rw [gridWord]; refine Fin.lastCases ?_ ?_ j
      · rw [rowSubword_last_gridStep (Nat.succ_pos m') hn, ih, occExpand_topPiece_pathWord hn]
      · intro r; rw [rowSubword_castSucc_gridStep, ih]

/-- For $n \ge 3$, every vertex $v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ occurs exactly $3$
times in `gridWord m n`. -/
theorem count_gridWord {m n : ℕ} (hn : 3 ≤ n) (v : Fin m × Fin n) :
    (gridWord m n).count v = 3 := by
  rw [← count_rowSubword, rowSubword_gridWord hn v.1, count_pathWord hn v.2]

private lemma gridToken_col_zero_one {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    gridToken m n (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 1 = [(Fin.last m, ⟨0, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩), (Fin.last m, ⟨1, by omega⟩),
      (Fin.last m, ⟨0, by omega⟩)] := by rw [gridToken]; dsimp only; simp [hn]
private lemma gridToken_odd_last_one {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    gridToken m n (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1 = [(Fin.last m, ⟨n - 1, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩), (Fin.last m, ⟨n - 2, by omega⟩)] := by
  rw [gridToken]; dsimp only; split_ifs <;> first | rfl | omega
private lemma gridToken_odd_penult_two {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    gridToken m n (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) 2 =
      [(⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩), (Fin.last m, ⟨n - 3, by omega⟩)] := by
  rw [gridToken]; dsimp only; split_ifs <;> first | rfl | omega
private lemma gridToken_last_two {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    gridToken m n (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 2 = [(Fin.last m, ⟨n - 1, by omega⟩),
      (Fin.last m, ⟨n - 2, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
      (Fin.last m, ⟨n - 1, by omega⟩)] := by
  rw [gridToken]; dsimp only; split_ifs <;> first | rfl | omega
private lemma gridToken_even_one {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t < n / 2) : gridToken m n (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1 =
      [(Fin.last m, ⟨2 * t, by omega⟩), (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩),
        (Fin.last m, ⟨2 * t - 1, by omega⟩), (Fin.last m, ⟨2 * t - 2, by omega⟩),
        (Fin.last m, ⟨2 * t + 1, by omega⟩)] := by
  rw [gridToken]; dsimp only; split_ifs <;> first | rfl | omega
private lemma gridToken_odd_two {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t < n / 2) : gridToken m n (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) 2 =
      [(⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩), (Fin.last m, ⟨2 * t, by omega⟩),
        (Fin.last m, ⟨2 * t - 1, by omega⟩)] := by
  rw [gridToken]; dsimp only; split_ifs <;> try omega
  simp [Fin.ext_iff]; omega
private lemma exists_init_gridWord {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ∃ init, gridWord m n = init ++ [(⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)] := by
  induction m with
  | zero => omega
  | succ m ih => cases m with
    | zero =>
      rw [gridWord_one, pathWord_eq_pathPrefix_suffix hn]
      exact ⟨(pathPrefix n hn (n - 2) ++ [(⟨n - 1, by omega⟩ : Fin n), ⟨n - 2, by omega⟩]).map
        (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1)), by simp [List.append_assoc]⟩
    | succ m' =>
      obtain ⟨init₀, hinit₀⟩ := ih (by omega)
      have hrw : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) = ⟨m', by omega⟩ := rfl
      rw [hrw] at hinit₀
      have hcnt3 : (gridWord (m' + 1) n).count (⟨m', by omega⟩, ⟨n - 1, by omega⟩) = 3 :=
        count_gridWord hn _
      have hcnt2 : init₀.count (⟨m', by omega⟩, ⟨n - 1, by omega⟩) = 2 := by
        rw [hinit₀, List.count_append, List.count_singleton_self] at hcnt3; omega
      have htok := gridToken_last_two (m := m' + 1) (n := n) (by omega) hn; rw [hrw] at htok
      rw [gridWord, gridStep_eq_occExpand, hinit₀, occExpand_append, occExpandFrom,
        occExpandFrom, hcnt2, htok]
      exact ⟨occExpand (gridToken (m' + 1) n) init₀ ++ [(Fin.last (m' + 1), ⟨n - 1, by omega⟩),
        (Fin.last (m' + 1), ⟨n - 2, by omega⟩), (⟨m', by omega⟩, ⟨n - 1, by omega⟩)],
        by simp [List.append_assoc]; rfl⟩
private lemma count_cons_finPair {m n : ℕ} (a b : Fin m × Fin n) (xs : List (Fin m × Fin n)) :
    (a :: xs).count b =
      xs.count b + if a.1.val = b.1.val then if a.2.val = b.2.val then 1 else 0 else 0 := by
  simp only [List.count_cons, beq_iff_eq, Prod.ext_iff, Fin.ext_iff]; split_ifs <;> omega
private lemma occPos_gridSlice {m n : ℕ} {pre blk suf : List (Fin (m + 1) × Fin n)}
    (hw : gridWord (m + 1) n = pre ++ blk ++ suf) {b : Fin (m + 1) × Fin n} {k cb idx : ℕ}
    (hpre : pre.count b = cb) (hidx : idx < blk.length) (hget : blk[idx] = b)
    (hk : cb + (blk.take idx).count b = k := by
      simp only [List.take, count_cons_finPair, List.count_nil, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega) : occPos (gridWord (m + 1) n) b k = pre.length + idx := by
  have hkb : (blk.take idx).count b < blk.count b := by
    have hsp : blk = blk.take idx ++ b :: blk.drop (idx + 1) := by
      conv_lhs => rw [← List.take_append_drop idx blk, List.drop_eq_getElem_cons hidx, hget]
    (conv_rhs => rw [hsp]); rw [List.count_append, List.count_cons_self]; omega
  rw [← hk, occPos_slice_of_append hw hpre hkb, (occPos_eq_iff.mpr ⟨hidx, hget, rfl⟩).2]
private lemma tail4_occPos {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ∃ pre, gridWord (m + 1) n = pre ++ [(Fin.last m, ⟨n - 1, by omega⟩),
        (Fin.last m, ⟨n - 2, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
        (Fin.last m, ⟨n - 1, by omega⟩)] ∧
      pre.count (Fin.last m, ⟨n - 1, by omega⟩) = 1 ∧
      pre.count (Fin.last m, ⟨n - 2, by omega⟩) = 2 ∧
      pre.count ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) = 2 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 1, by omega⟩) 1 = pre.length ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 2, by omega⟩) 2 = pre.length + 1 ∧
      occPos (gridWord (m + 1) n)
        ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) 2 = pre.length + 2 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 1, by omega⟩) 2 = pre.length + 3 := by
  obtain ⟨init₀, hinit₀⟩ := exists_init_gridWord hm hn
  have hcnt_top : (gridWord m n).count (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 3 :=
    count_gridWord hn _
  have hcnt_init : init₀.count (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 2 := by
    rw [hinit₀, List.count_append, List.count_singleton_self] at hcnt_top; omega
  set pre := occExpand (gridToken m n) init₀
  let tail4 : List (Fin (m + 1) × Fin n) :=
    [(Fin.last m, ⟨n - 1, by omega⟩), (Fin.last m, ⟨n - 2, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩), (Fin.last m, ⟨n - 1, by omega⟩)]
  have hw_raw : gridWord (m + 1) n = pre ++ tail4 := by
    rw [gridWord_succ_of_pos hm, gridStep_eq_occExpand, hinit₀, occExpand_append,
      occExpandFrom, occExpandFrom, hcnt_init, gridToken_last_two hm hn, List.append_nil]
  have hw : gridWord (m + 1) n = pre ++ tail4 ++ [] := by simpa using hw_raw
  have hcnt_t : ∀ a b, tail4.count a = b → pre.count a = 3 - b := fun a b hb ↦ by
    have h := count_gridWord (m := m + 1) hn a; rw [hw_raw, List.count_append, hb] at h; omega
  have hrow : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨n - 1, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := rfl
  have hc1 : pre.count (Fin.last m, ⟨n - 1, by omega⟩) = 1 := hcnt_t _ 2 (by
    simp only [tail4, count_cons_finPair, List.count_nil, Fin.val_last]; split_ifs <;> omega)
  have hc2 : pre.count (Fin.last m, ⟨n - 2, by omega⟩) = 2 := hcnt_t _ 1 (by
    simp only [tail4, count_cons_finPair, List.count_nil, Fin.val_last]; split_ifs <;> omega)
  have hc3 : pre.count ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) = 2 :=
    hcnt_t _ 1 (by rw [hrow]; simp only [tail4, count_cons_finPair, List.count_nil, Fin.val_last]
                   split_ifs <;> omega)
  refine ⟨pre, hw_raw, hc1, hc2, hc3,
    occPos_gridSlice hw hc1 (k := 1) (idx := 0) (by simp [tail4]) rfl rfl,
    occPos_gridSlice hw hc2 (k := 2) (idx := 1) (by simp [tail4]) rfl (by
      simp only [tail4, List.take, count_cons_finPair, List.count_nil, Fin.val_last]
      split_ifs <;> omega),
    occPos_gridSlice hw hc3 (k := 2) (idx := 2) (by simp [tail4]) (by rw [hrow]; rfl) (by
      rw [hrow]; simp only [tail4, List.take, count_cons_finPair, List.count_nil, Fin.val_last]
      split_ifs <;> omega),
    occPos_gridSlice hw hc1 (k := 2) (idx := 3) (by simp [tail4]) rfl (by
      simp only [tail4, List.take, count_cons_finPair, List.count_nil, Fin.val_last]
      split_ifs <;> omega)⟩

/-- Top-row contiguous factor $x_{m,n}^2 x_{m,n-1}^3$ in `gridWord m n` for $m \ge 1, n \ge 3$. -/
theorem gridWord_hasOccFactor_last {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    HasOccFactor (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1
      (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) 2 := by
  cases m with
  | zero => omega
  | succ m' => cases m' with
    | zero =>
      have hfac := pathWord_hasOccFactor_last hn
      rw [hasOccFactor_iff_count, count_gridWord hn, count_gridWord hn]
      refine ⟨by omega, by omega, ?_⟩
      change occPos ((pathWord n).map (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1))) _ 1 + 1 =
        occPos ((pathWord n).map (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1))) _ 2
      rw [occPos_map (Prod.mk_right_injective _), occPos_map (Prod.mk_right_injective _)]
      exact hfac.occPos_eq
    | succ m'' =>
      obtain ⟨_, hw, hc1, hc2, _⟩ := tail4_occPos (m := m'' + 1) (by omega) hn
      have hne : ((Fin.last (m'' + 1), (⟨n - 1, by omega⟩ : Fin n)) : Fin (m'' + 2) × Fin n) ≠
          (Fin.last (m'' + 1), ⟨n - 2, by omega⟩) := by simp [Prod.mk.injEq, Fin.ext_iff]; omega
      rw [show (⟨m'' + 1 + 1 - 1, by omega⟩ : Fin (m'' + 2)) = Fin.last (m'' + 1) from rfl]
      exact hasOccFactor_of_eq_append hw hc1
        (by rw [List.count_append, hc2, List.count_singleton]; simp [hne])

private lemma count_last_pre_gridWord {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (c col : Fin n)
    (cz : ℕ) : (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, c) cz))).count (Fin.last m, col) =
      (occExpand (topPiece n hn) ((pathWord n).take (occPos (pathWord n) c cz))).count col := by
  rw [← count_rowSubword, ← gridStep_eq_occExpand, rowSubword_last_gridStep hm hn,
    rowSubword_take_occPos, rowSubword_gridWord hn]
private lemma emittedAt_top_gridToken {m n : ℕ} (hn : 3 ≤ n) {z : Fin m × Fin n} {cz : ℕ}
    (hcz : cz < 3) {col : Fin n} {cb : ℕ} (hpre : (occExpand (gridToken m n)
      ((gridWord m n).take (occPos (gridWord m n) z cz))).count (Fin.last m, col) = cb)
    (hmem : (Fin.last m, col) ∈ gridToken m n z cz) :
    EmittedAt (gridToken m n) (gridWord m n) z cz (Fin.last m, col) cb := by
  refine ⟨by rw [count_gridWord hn]; omega, ?_⟩; dsimp only
  have hpos : 0 < (gridToken m n z cz).count (Fin.last m, col) := List.count_pos_iff.mpr hmem
  rw [hpre]; omega
private lemma count_take_occPos_eq {V : Type*} [DecidableEq V] {w : List V} {z : V} {cz : ℕ}
    (hcz : cz < w.count z) : (w.take (occPos w z cz)).count z = cz :=
  (occPos_eq_iff.mp ⟨occPos_lt_length_iff.mpr hcz, rfl⟩).2.2
private lemma take_occPos_of_hasOccFactor {V : Type*} {w : List V} {z₁ z₂ : V} {cz₁ cz₂ : ℕ}
    (h : HasOccFactor w z₁ cz₁ z₂ cz₂) :
    w.take (occPos w z₂ cz₂) = w.take (occPos w z₁ cz₁) ++ [z₁] := by
  classical
  have hp := occPos_lt_length_iff.mpr h.left_lt_count
  rw [← h.occPos_eq, List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    getElem_occPos h.left_lt_count]
private lemma count_take_occPos_succ_of_hasOccFactor {V : Type*} [DecidableEq V]
    {w : List V} {z₁ z₂ : V} {cz₁ cz₂ : ℕ} (h : HasOccFactor w z₁ cz₁ z₂ cz₂)
    (hne : z₁ ≠ z₂) : (w.take (occPos w z₁ cz₁)).count z₂ = cz₂ := by
  have h2 := count_take_occPos_eq h.right_lt_count
  rw [take_occPos_of_hasOccFactor h, List.count_append, List.count_singleton] at h2
  simpa [hne] using h2
private lemma count_occExpand_take_of_hasOccFactor {m n : ℕ}
    {w : List (Fin m × Fin n)} {z₁ z₂ : Fin m × Fin n} {cz₁ cz₂ : ℕ}
    (h : HasOccFactor w z₁ cz₁ z₂ cz₂) (x : Fin (m + 1) × Fin n) :
    (occExpand (gridToken m n) (w.take (occPos w z₂ cz₂))).count x =
      (occExpand (gridToken m n) (w.take (occPos w z₁ cz₁))).count x +
        (gridToken m n z₁ cz₁).count x := by
  rw [take_occPos_of_hasOccFactor h, occExpand_append, occExpandFrom, occExpandFrom,
    count_take_occPos_eq h.left_lt_count, List.append_nil, List.count_append]
private lemma count_castSucc_take_gridWord {m n : ℕ} {z y : Fin m × Fin n} {cz k : ℕ}
    (hcnt : ((gridWord m n).take (occPos (gridWord m n) z cz)).count y = k) :
    (occExpand (gridToken m n)
      ((gridWord m n).take (occPos (gridWord m n) z cz))).count (y.1.castSucc, y.2) = k := by
  simpa [hcnt] using count_castSucc_occExpand_gridToken m n
    ((gridWord m n).take (occPos (gridWord m n) z cz)) y
private lemma emittedAt_castSucc_three {m n : ℕ} (hn : 3 ≤ n) (u : Fin m × Fin n) (cu : ℕ)
    (hcu : cu < 3) : EmittedAt (gridToken m n) (gridWord m n) u cu (u.1.castSucc, u.2) cu :=
  emittedAt_castSucc_gridToken m n (by rw [count_gridWord hn]; omega)
private lemma occPos_lt_pre4_of_ne {m n : ℕ} (hn : 3 ≤ n) {pre4 : List (Fin (m + 1) × Fin n)}
    (hw4 : gridWord (m + 1) n = pre4 ++ [(Fin.last m, ⟨n - 1, by omega⟩),
      (Fin.last m, ⟨n - 2, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
      (Fin.last m, ⟨n - 1, by omega⟩)]) {y : Fin (m + 1) × Fin n} (hy1 : y.1 ≠ Fin.last m)
    (hy2 : y ≠ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) {k : ℕ} (hk : k < 3) :
    occPos (gridWord (m + 1) n) y k < pre4.length := by
  have hsuf : ([(Fin.last m, ⟨n - 1, by omega⟩), (Fin.last m, ⟨n - 2, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
      (Fin.last m, ⟨n - 1, by omega⟩)] : List (Fin (m + 1) × Fin n)).count y = 0 := by
    rw [List.count_eq_zero]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h) <;> first | exact hy1 (congrArg Prod.fst h) | exact hy2 h
  have hcnt : pre4.count y = 3 := by
    have h := count_gridWord (m := m + 1) hn y; rw [hw4, List.count_append, hsuf] at h; omega
  rw [hw4, occPos_append_left (by omega)]; exact occPos_lt_length_iff.mpr (by omega)
private lemma occPos_gridWord_same_row_lt {m n : ℕ} (hn : 3 ≤ n) (r : Fin m)
    {a b : Fin n} (hab : a < b) {c : ℕ} (hc : c < 3) :
    occPos (gridWord m n) (r, a) c < occPos (gridWord m n) (r, b) c := by
  rw [← occPos_rowSubword_lt_iff, rowSubword_gridWord hn]; exact pathWord_prop_b hn hab hc
private lemma occPos_gridWord_succ_lt_of_emittedAt {m n : ℕ} (hm : 1 ≤ m)
    {z₁ z₂ : Fin m × Fin n} {cz₁ cz₂ : ℕ} {b₁ b₂ : Fin (m + 1) × Fin n} {cb₁ cb₂ : ℕ}
    (hem₁ : EmittedAt (gridToken m n) (gridWord m n) z₁ cz₁ b₁ cb₁)
    (hem₂ : EmittedAt (gridToken m n) (gridWord m n) z₂ cz₂ b₂ cb₂)
    (hlt : occPos (gridWord m n) z₁ cz₁ < occPos (gridWord m n) z₂ cz₂) :
    occPos (gridWord (m + 1) n) b₁ cb₁ < occPos (gridWord (m + 1) n) b₂ cb₂ := by
  have h := occPos_lt_of_emittedAt hem₁ hem₂ hlt
  rwa [← gridStep_eq_occExpand, ← gridWord_succ_of_pos hm] at h
private lemma count_last_pre_ruleA {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (col : Fin n) :
    (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 1))).count (Fin.last m, col) =
      0 := by
  rw [count_last_pre_gridWord hm hn, occExpand_topPiece_take_zero_one hn, List.count_nil]
private lemma count_last_pre_ruleB {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t < n / 2) (c : ℕ) (hc : c < n) {v : ℕ} (hv : (if c < 2 * t - 2 then 3
      else if c = 2 * t - 2 then 2 else if c = 2 * t - 1 then 1 else 0) = v := by
      split_ifs <;> omega) : (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1))).count
        (Fin.last m, ⟨c, hc⟩) = v := by
  rw [count_last_pre_gridWord hm hn, occExpand_topPiece_take_even_one hn ht1 ht2,
    count_pathPrefix hn (by omega)]
  simpa [show 2 * t - 2 + 1 = 2 * t - 1 by omega] using hv
private lemma count_last_pre_ruleC {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (c : ℕ) (hc : c < n) {v : ℕ} (hv : (if c < n - 3 then 3
      else if c = n - 3 then 2 else if c = n - 2 then 1 else 0) = v := by split_ifs <;> omega) :
    (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1))).count
        (Fin.last m, ⟨c, hc⟩) = v := by
  rw [count_last_pre_gridWord hm hn, occExpand_topPiece_take_odd_last_one hn hodd,
    count_pathPrefix hn (by omega)]
  simpa [show n - 3 + 1 = n - 2 by omega] using hv
private lemma emittedAt_ruleB {m n t c cb : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t < n / 2) (hc : c < n)
    (hmem : (Fin.last m, ⟨c, hc⟩) ∈ gridToken m n (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1)
    (hcb : (if c < 2 * t - 2 then 3 else if c = 2 * t - 2 then 2
      else if c = 2 * t - 1 then 1 else 0) = cb := by split_ifs <;> omega) :
    EmittedAt (gridToken m n) (gridWord m n)
      (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1 (Fin.last m, ⟨c, hc⟩) cb :=
  emittedAt_top_gridToken hn (by omega) (count_last_pre_ruleB hm hn ht1 ht2 c hc hcb) hmem
private lemma emittedAt_ruleC {m n c cb : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (hc : c < n)
    (hmem : (Fin.last m, ⟨c, hc⟩) ∈ gridToken m n (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1)
    (hcb : (if c < n - 3 then 3 else if c = n - 3 then 2
      else if c = n - 2 then 1 else 0) = cb := by split_ifs <;> omega) :
    EmittedAt (gridToken m n) (gridWord m n)
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1 (Fin.last m, ⟨c, hc⟩) cb :=
  emittedAt_top_gridToken hn (by omega) (count_last_pre_ruleC hm hn hodd c hc hcb) hmem
private lemma ruleA_occPos {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    let p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 1
    let pre := occExpand (gridToken m n) ((gridWord m n).take p)
    ∃ suf, gridWord (m + 1) n = pre ++ [(Fin.last m, ⟨0, by omega⟩),
        (⟨m - 1, by omega⟩, ⟨0, by omega⟩), (Fin.last m, ⟨1, by omega⟩),
        (Fin.last m, ⟨0, by omega⟩)] ++ suf ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨0, by omega⟩) 0 = pre.length ∧
      occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨0, by omega⟩) 1 =
        pre.length + 1 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨0, by omega⟩) 1 = pre.length + 3 := by
  have h1 : 1 < (gridWord m n).count (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
    rw [count_gridWord hn]; omega
  set p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 1
  set pre := occExpand (gridToken m n) ((gridWord m n).take p)
  have hw : gridWord (m + 1) n = pre ++ [(Fin.last m, ⟨0, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩), (Fin.last m, ⟨1, by omega⟩),
      (Fin.last m, ⟨0, by omega⟩)] ++ occExpandFrom (gridToken m n)
        (fun x ↦ ((gridWord m n).take (p + 1)).count x) ((gridWord m n).drop (p + 1)) := by
    have hsplit := occExpand_split_occPos (gridToken m n) h1; dsimp only at hsplit
    rw [gridWord_succ_of_pos hm, gridStep_eq_occExpand, hsplit, gridToken_col_zero_one hm hn]
  have hc0 := count_last_pre_ruleA hm hn ⟨0, by omega⟩
  have hcy1 := count_castSucc_take_gridWord (m := m) (n := n)
    (z := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) (y := (⟨m - 1, by omega⟩, ⟨0, by omega⟩))
    (cz := 1) (count_take_occPos_eq h1)
  have hrow : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨0, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := rfl
  refine ⟨_, hw, occPos_gridSlice hw hc0 (k := 0) (idx := 0) (by simp) rfl rfl,
    occPos_gridSlice hw hcy1 (k := 1) (idx := 1) (by simp) (by rw [hrow]; rfl),
    occPos_gridSlice hw hc0 (k := 1) (idx := 3) (by simp) rfl (by
      simp only [List.take, count_cons_finPair, List.count_nil, Fin.val_last,
        show m - 1 ≠ m by omega, ↓reduceIte]; norm_num)⟩
private lemma ruleB_hw_of_hasOccFactor {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (ht2 : t < n / 2) (hfac : HasOccFactor (gridWord m n)
      (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1 (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) 2) :
    let p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1
    let pre := occExpand (gridToken m n) ((gridWord m n).take p)
    ∃ suf, gridWord (m + 1) n = pre ++
      [(Fin.last m, ⟨2 * t, by omega⟩), (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩),
        (Fin.last m, ⟨2 * t - 1, by omega⟩), (Fin.last m, ⟨2 * t - 2, by omega⟩),
        (Fin.last m, ⟨2 * t + 1, by omega⟩), (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩),
        (Fin.last m, ⟨2 * t, by omega⟩), (Fin.last m, ⟨2 * t - 1, by omega⟩)] ++ suf := by
  have hsplit := occExpand_split_hasOccFactor (gridToken m n) hfac; dsimp only at hsplit
  set p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1
  refine ⟨occExpandFrom (gridToken m n) (fun x ↦ ((gridWord m n).take (p + 2)).count x)
    ((gridWord m n).drop (p + 2)), ?_⟩
  rw [gridWord_succ_of_pos hm, gridStep_eq_occExpand, hsplit,
    gridToken_even_one hm hn ht1 ht2, gridToken_odd_two hm hn ht1 ht2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Top-row contiguous factors $x_{m,2t+1}^2 x_{m,2t}^3$ ($1 \le t < \lfloor n / 2 \rfloor$) in
`gridWord m n` for $m \ge 1, n \ge 3$. -/
theorem gridWord_hasOccFactor_odd {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ht1 : 1 ≤ t) (ht2 : t < n / 2) : HasOccFactor (gridWord m n)
      (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1 (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) 2 := by
  induction m with
  | zero => omega
  | succ m ih => cases m with
    | zero =>
      have hfac := pathWord_hasOccFactor_odd hn ht1 ht2
      rw [hasOccFactor_iff_count, count_gridWord hn, count_gridWord hn]
      refine ⟨by omega, by omega, ?_⟩
      change occPos ((pathWord n).map (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1))) _ 1 + 1 =
        occPos ((pathWord n).map (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1))) _ 2
      rw [occPos_map (Prod.mk_right_injective _), occPos_map (Prod.mk_right_injective _)]
      exact hfac.occPos_eq
    | succ m' =>
      obtain ⟨suf, hW⟩ :=
        ruleB_hw_of_hasOccFactor (m := m' + 1) (by omega) hn ht1 ht2 (ih (by omega))
      set pre := occExpand (gridToken (m' + 1) n) ((gridWord (m' + 1) n).take
        (occPos (gridWord (m' + 1) n) (⟨m' + 1 - 1, by omega⟩, ⟨2 * t, by omega⟩) 1))
      set pfx6 : List (Fin (m' + 2) × Fin n) :=
        [(Fin.last (m' + 1), ⟨2 * t, by omega⟩), (⟨m', by omega⟩, ⟨2 * t, by omega⟩),
          (Fin.last (m' + 1), ⟨2 * t - 1, by omega⟩), (Fin.last (m' + 1), ⟨2 * t - 2, by omega⟩),
          (Fin.last (m' + 1), ⟨2 * t + 1, by omega⟩), (⟨m', by omega⟩, ⟨2 * t - 1, by omega⟩)]
      have hW' : gridWord (m' + 2) n = (pre ++ pfx6) ++ (Fin.last (m' + 1), ⟨2 * t, by omega⟩) ::
          (Fin.last (m' + 1), ⟨2 * t - 1, by omega⟩) :: suf := by
        simpa [pre, pfx6, List.append_assoc] using hW
      have hc0 := count_last_pre_ruleB (m := m' + 1) (by omega) hn ht1 ht2 (2 * t) (by omega)
        (v := 0)
      have hc1 := count_last_pre_ruleB (m := m' + 1) (by omega) hn ht1 ht2 (2 * t - 1) (by omega)
        (v := 1)
      change HasOccFactor (gridWord (m' + 2) n) (Fin.last (m' + 1), ⟨2 * t, by omega⟩) 1
        (Fin.last (m' + 1), ⟨2 * t - 1, by omega⟩) 2
      refine hasOccFactor_of_eq_append hW' ?_ ?_
      · rw [List.count_append, show pre.count (Fin.last (m' + 1), ⟨2 * t, by omega⟩) = 0 from hc0]
        simp only [pfx6, count_cons_finPair, List.count_nil, Fin.val_last]; split_ifs <;> omega
      · rw [List.count_append, List.count_append,
          show pre.count (Fin.last (m' + 1), ⟨2 * t - 1, by omega⟩) = 1 from hc1]
        simp only [pfx6, count_cons_finPair, List.count_nil, Fin.val_last]; split_ifs <;> omega

/-! ### Slice Occurrence Helpers and Cross-Row Non-Adjacency -/

private lemma ruleB_occPos {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t) (ht2 : t < n / 2) :
    let p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1
    let pre := occExpand (gridToken m n) ((gridWord m n).take p)
    ∃ suf, gridWord (m + 1) n = pre ++
        [(Fin.last m, ⟨2 * t, by omega⟩), (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩),
          (Fin.last m, ⟨2 * t - 1, by omega⟩), (Fin.last m, ⟨2 * t - 2, by omega⟩),
          (Fin.last m, ⟨2 * t + 1, by omega⟩), (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩),
          (Fin.last m, ⟨2 * t, by omega⟩), (Fin.last m, ⟨2 * t - 1, by omega⟩)] ++ suf ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 0 = pre.length ∧
      occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨2 * t, by omega⟩) 1 =
        pre.length + 1 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t - 1, by omega⟩) 1 = pre.length + 2 ∧
      occPos (gridWord (m + 1) n)
        ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨2 * t - 1, by omega⟩) 2 = pre.length + 5 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 1 = pre.length + 6 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t - 1, by omega⟩) 2 = pre.length + 7 := by
  have hfac := gridWord_hasOccFactor_odd hm hn ht1 ht2
  obtain ⟨suf, hw⟩ := ruleB_hw_of_hasOccFactor hm hn ht1 ht2 hfac
  have hc2t := count_last_pre_ruleB hm hn ht1 ht2 (2 * t) (by omega) (v := 0)
  have hc2t1 := count_last_pre_ruleB hm hn ht1 ht2 (2 * t - 1) (by omega) (v := 1)
  have hcy0 := count_castSucc_take_gridWord (m := m) (n := n)
    (z := (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩)) (y := (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩))
    (cz := 1) (count_take_occPos_eq (by rw [count_gridWord hn]; omega))
  have hcy1 := count_castSucc_take_gridWord (m := m) (n := n)
    (z := (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩))
    (y := (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩)) (cz := 1)
    (count_take_occPos_succ_of_hasOccFactor hfac (by simp [Prod.mk.injEq, Fin.ext_iff]; omega))
  have hrow0 : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨2 * t, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) := rfl
  have hrow1 : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨2 * t - 1, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) := rfl
  refine ⟨suf, hw, occPos_gridSlice hw hc2t (k := 0) (idx := 0) (by simp) rfl rfl,
    occPos_gridSlice hw hcy0 (k := 1) (idx := 1) (by simp) (by rw [hrow0]; rfl),
    occPos_gridSlice hw hc2t1 (k := 1) (idx := 2) (by simp) rfl,
    occPos_gridSlice hw hcy1 (k := 2) (idx := 5) (by simp) (by rw [hrow1]; rfl),
    occPos_gridSlice hw hc2t (k := 1) (idx := 6) (by simp) rfl,
    occPos_gridSlice hw hc2t1 (k := 2) (idx := 7) (by simp) rfl⟩
private lemma ruleC_occPos {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    let p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1
    let pre := occExpand (gridToken m n) ((gridWord m n).take p)
    ∃ suf, gridWord (m + 1) n = pre ++
        [(Fin.last m, ⟨n - 1, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
          (Fin.last m, ⟨n - 2, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩),
          (Fin.last m, ⟨n - 3, by omega⟩)] ++ suf ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 1, by omega⟩) 0 = pre.length ∧
      occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) 1 =
        pre.length + 1 ∧
      occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 2, by omega⟩) 1 = pre.length + 2 ∧
      occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 2, by omega⟩) 2 =
        pre.length + 3 := by
  have hfac := gridWord_hasOccFactor_last hm hn
  set p := occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1
  set pre := occExpand (gridToken m n) ((gridWord m n).take p)
  have hw : gridWord (m + 1) n = pre ++ [(Fin.last m, ⟨n - 1, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩), (Fin.last m, ⟨n - 2, by omega⟩),
      (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩), (Fin.last m, ⟨n - 3, by omega⟩)] ++
      occExpandFrom (gridToken m n) (fun x ↦ ((gridWord m n).take (p + 2)).count x)
        ((gridWord m n).drop (p + 2)) := by
    have hsplit := occExpand_split_hasOccFactor (gridToken m n) hfac; dsimp only at hsplit
    rw [gridWord_succ_of_pos hm, gridStep_eq_occExpand, hsplit,
      gridToken_odd_last_one hm hn hodd, gridToken_odd_penult_two hm hn hodd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  have hc1 := count_last_pre_ruleC hm hn hodd (n - 1) (by omega) (v := 0)
  have hc2 := count_last_pre_ruleC hm hn hodd (n - 2) (by omega) (v := 1)
  have hcy1 := count_castSucc_take_gridWord (m := m) (n := n)
    (z := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) (y := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (cz := 1) (count_take_occPos_eq (by rw [count_gridWord hn]; omega))
  have hcy2 := count_castSucc_take_gridWord (m := m) (n := n)
    (z := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) (y := (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩))
    (cz := 1) (count_take_occPos_succ_of_hasOccFactor hfac
      (by simp [Prod.mk.injEq, Fin.ext_iff]; omega))
  have hrow1 : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨n - 1, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := rfl
  have hrow2 : ((⟨m - 1, by omega⟩ : Fin m).castSucc, (⟨n - 2, by omega⟩ : Fin n)) =
      (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) := rfl
  refine ⟨_, hw, occPos_gridSlice hw hc1 (k := 0) (idx := 0) (by simp) rfl rfl,
    occPos_gridSlice hw hcy1 (k := 1) (idx := 1) (by simp) (by rw [hrow1]; rfl),
    occPos_gridSlice hw hc2 (k := 1) (idx := 2) (by simp) rfl,
    occPos_gridSlice hw hcy2 (k := 2) (idx := 3) (by simp) (by rw [hrow2]; rfl)⟩
private lemma emittedAt_top_odd_zero {m n s : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hs : 2 * s + 1 < n) :
    EmittedAt (gridToken m n) (gridWord m n)
      (⟨m - 1, by omega⟩, ⟨2 * s, by omega⟩) 1 (Fin.last m, ⟨2 * s + 1, hs⟩) 0 := by
  by_cases hs0 : s = 0
  · subst hs0
    exact emittedAt_top_gridToken hn (by omega) (count_last_pre_ruleA hm hn ⟨1, by omega⟩)
      (col := ⟨1, by omega⟩) (by rw [gridToken_col_zero_one hm hn]; simp)
  · exact emittedAt_ruleB hm hn (by omega) (by omega) (c := 2 * s + 1) (cb := 0) hs
      (by rw [gridToken_even_one hm hn (by omega) (by omega)]; simp)
private lemma occPos_gridWord_lt_of_emittedAt_castSucc_top {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {u : Fin m × Fin n} (cu : ℕ) (hcu : cu < 3) {z₂ : Fin m × Fin n} {cz₂ : ℕ}
    {col : Fin n} {cb₂ : ℕ} (hem₂ : EmittedAt (gridToken m n) (gridWord m n) z₂ cz₂
      (Fin.last m, col) cb₂) (hlt : occPos (gridWord m n) u cu < occPos (gridWord m n) z₂ cz₂) :
    occPos (gridWord (m + 1) n) (u.1.castSucc, u.2) cu <
      occPos (gridWord (m + 1) n) (Fin.last m, col) cb₂ :=
  occPos_gridWord_succ_lt_of_emittedAt hm (emittedAt_castSucc_three hn u cu hcu) hem₂ hlt
private lemma occPos_gridWord_lt_succ {m n : ℕ} (hn : 3 ≤ n) (x : Fin (m + 1) × Fin n)
    {k : ℕ} (hk : k + 1 < 3) :
    occPos (gridWord (m + 1) n) x k < occPos (gridWord (m + 1) n) x (k + 1) :=
  occPos_strictMono (by omega) (by rw [count_gridWord hn]; omega)
private lemma not_alternatesIn_gridSlice {m n : ℕ} (hn : 3 ≤ n)
    {pre blk suf : List (Fin (m + 1) × Fin n)} (hw : gridWord (m + 1) n = pre ++ blk ++ suf)
    {x y : Fin (m + 1) × Fin n} {k i₁ i₂ : ℕ} (hk : k + 1 < 3)
    (hi₂ : i₂ < blk.length) (hop1 : occPos (gridWord (m + 1) n) x k = pre.length + i₁)
    (hop2 : occPos (gridWord (m + 1) n) x (k + 1) = pre.length + i₂)
    (habs : ∀ idx : ℕ, (hidx : idx < blk.length) → i₁ < idx → idx < i₂ → blk[idx]'hidx ≠ y) :
    ¬AlternatesIn (gridWord (m + 1) n) x y := by
  set w := gridWord (m + 1) n
  have hx : w.count x = 3 := count_gridWord hn _; have hy : w.count y = 3 := count_gridWord hn _
  have hnone : ∀ j < 3, ¬(occPos w x k < occPos w y j ∧ occPos w y j < occPos w x (k + 1)) := by
    intro j hj ⟨h1, h2⟩; have hjc : j < w.count y := by omega
    set idx := occPos w y j - pre.length; have hidx : idx < blk.length := by omega
    have heq : occPos w y j = pre.length + idx := by omega
    have hlt : pre.length + idx < (pre ++ blk ++ suf).length :=
      heq ▸ hw ▸ occPos_lt_length_iff.mpr hjc
    have hget : (pre ++ blk ++ suf)[pre.length + idx]'hlt = y :=
      (by simp only [← hw, heq] : (pre ++ blk ++ suf)[pre.length + idx]'hlt =
        w[occPos w y j]'(occPos_lt_length_iff.mpr hjc)).trans (getElem_occPos hjc)
    have hslice : (pre ++ blk ++ suf)[pre.length + idx]'hlt = blk[idx]'hidx := by
      have h1 : (pre ++ (blk ++ suf))[pre.length + idx]'(by simpa [List.append_assoc] using hlt) =
          (blk ++ suf)[idx]'(by rw [List.length_append]; omega) := by
        rw [List.getElem_append_right (by omega)]; simp
      simpa [List.append_assoc] using h1.trans (List.getElem_append_left hidx)
    exact habs idx hidx (by omega) (by omega) (hslice.symm.trans hget)
  rw [alternatesIn_iff_occPos_three hx hy]; rintro ⟨_, h1 | h2⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hnone 0 (by omega) ⟨h1.1, h1.2.1⟩
    · exact hnone 1 (by omega) ⟨h1.2.2.1, h1.2.2.2.1⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hnone 1 (by omega) ⟨h2.2.1, h2.2.2.1⟩
    · exact hnone 2 (by omega) ⟨h2.2.2.2.1, h2.2.2.2.2⟩
private lemma alternatesIn_castSucc_last {m n : ℕ} (hn : 3 ≤ n) (r : Fin m) (c₁ c₂ : Fin n)
    (h0 : occPos (gridWord (m + 1) n) (r.castSucc, c₁) 0 <
      occPos (gridWord (m + 1) n) (Fin.last m, c₂) 0)
    (h1 : occPos (gridWord (m + 1) n) (Fin.last m, c₂) 0 <
      occPos (gridWord (m + 1) n) (r.castSucc, c₁) 1)
    (h2 : occPos (gridWord (m + 1) n) (r.castSucc, c₁) 1 <
      occPos (gridWord (m + 1) n) (Fin.last m, c₂) 1)
    (h3 : occPos (gridWord (m + 1) n) (Fin.last m, c₂) 1 <
      occPos (gridWord (m + 1) n) (r.castSucc, c₁) 2)
    (h4 : occPos (gridWord (m + 1) n) (r.castSucc, c₁) 2 <
      occPos (gridWord (m + 1) n) (Fin.last m, c₂) 2) :
    AlternatesIn (gridWord (m + 1) n) (r.castSucc, c₁) (Fin.last m, c₂) := by
  rw [alternatesIn_iff_occPos_three (count_gridWord hn _) (count_gridWord hn _)]
  exact ⟨fun h ↦ Fin.castSucc_ne_last r (Prod.mk.inj h).1, Or.inl ⟨h0, h1, h2, h3, h4⟩⟩
private lemma prod_castSucc_eq {m n a : ℕ} (ha : a < m) {r : Fin m} {c c' : Fin n}
    (h1 : (⟨a, by omega⟩ : Fin (m + 1)) = r.castSucc) (h2 : c = c') : (r, c') = (⟨a, ha⟩, c) :=
  Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1.symm)) h2.symm
private lemma count_take_odd_two_even {m n t : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t < n / 2) : (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) 2))).count
      (Fin.last m, ⟨2 * t, by omega⟩) = 1 := by
  rw [count_occExpand_take_of_hasOccFactor (gridWord_hasOccFactor_odd hm hn ht1 ht2),
    count_last_pre_ruleB hm hn ht1 ht2 (2 * t) (by omega) (v := 0),
    gridToken_even_one hm hn ht1 ht2]
  simp [count_cons_finPair, Fin.val_last]; omega
private lemma count_take_penult_two_odd_sub_three {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hodd : n % 2 = 1) : (occExpand (gridToken m n) ((gridWord m n).take
      (occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) 2))).count
      (Fin.last m, ⟨n - 3, by omega⟩) = 2 := by
  rw [count_occExpand_take_of_hasOccFactor (gridWord_hasOccFactor_last hm hn),
    count_last_pre_ruleC hm hn hodd (n - 3) (by omega) (v := 2),
    gridToken_odd_last_one hm hn hodd]
  simp [count_cons_finPair, Fin.val_last]; omega

private lemma not_alternatesIn_cross_row {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {r : Fin m} {col col' : Fin n} (hne : (r, col') ≠ (⟨m - 1, by omega⟩, col)) :
    ¬AlternatesIn (gridWord (m + 1) n) (Fin.last m, col) (r.castSucc, col') := by
  have hlt_n : col.val < n := col.isLt
  by_cases hc0 : col.val = 0
  · rw [show col = ⟨0, by omega⟩ from Fin.ext hc0] at hne ⊢
    obtain ⟨_, hw, hop0, _, hop1⟩ := ruleA_occPos hm hn
    refine not_alternatesIn_gridSlice hn hw (k := 0) (by omega) (i₁ := 0) (i₂ := 3)
      (by simp) hop0 hop1 fun idx _ hi1 hi2 heq ↦ ?_
    rcases (by omega : idx = 1 ∨ idx = 2) with rfl | rfl <;>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at heq <;>
      (first | exact hne (prod_castSucc_eq (by omega) heq.1 heq.2)
             | exact Fin.castSucc_ne_last r heq.1.symm)
  · by_cases hcn1 : col.val = n - 1
    · rw [show col = ⟨n - 1, by omega⟩ from Fin.ext hcn1] at hne ⊢
      obtain ⟨pre, hw_raw, _, _, _, hop1, _, _, hop2⟩ := tail4_occPos hm hn
      have hw : gridWord (m + 1) n = pre ++ [(Fin.last m, ⟨n - 1, by omega⟩),
          (Fin.last m, ⟨n - 2, by omega⟩), (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩),
          (Fin.last m, ⟨n - 1, by omega⟩)] ++ [] := by simpa using hw_raw
      refine not_alternatesIn_gridSlice hn hw (k := 1) (by omega) (i₁ := 0) (i₂ := 3)
        (by simp) hop1 hop2 fun idx _ hi1 hi2 heq ↦ ?_
      rcases (by omega : idx = 1 ∨ idx = 2) with rfl | rfl <;>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at heq <;>
        (first | exact Fin.castSucc_ne_last r heq.1.symm
               | exact hne (prod_castSucc_eq (by omega) heq.1 heq.2))
    · rcases (by omega : col.val % 2 = 0 ∨ col.val % 2 = 1) with _ | _
      · set t := col.val / 2
        rw [show col = ⟨2 * t, by omega⟩ from Fin.ext (by dsimp only; omega)] at hne ⊢
        obtain ⟨_, hw, hop0, _, _, _, hop1, _⟩ :=
          ruleB_occPos hm hn (t := t) (by omega) (by omega)
        by_cases hz₂ : (r, col') = (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩)
        · rcases Prod.mk.inj hz₂ with ⟨rfl, rfl⟩
          have hem_x0 := emittedAt_ruleB hm hn (t := t) (by omega) (by omega) (c := 2 * t)
            (cb := 0) (by omega) (by rw [gridToken_even_one hm hn (t := t) (by omega) (by omega)]
                                     simp)
          have hlt : occPos (gridWord (m + 1) n)
              ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨2 * t - 1, by omega⟩) 1 <
              occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 0 :=
            occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 1 (by omega) hem_x0
              (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩ (a := ⟨2 * t - 1, by omega⟩)
                (b := ⟨2 * t, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by omega))
          have hx01 : occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 0 <
              occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 1 :=
            occPos_gridWord_lt_succ hn (m := m) (Fin.last m, ⟨2 * t, by omega⟩)
              (k := 0) (by omega)
          rw [alternatesIn_iff_occPos_three (count_gridWord hn _) (count_gridWord hn _)]
          rintro ⟨_, h1 | h2⟩ <;> omega
        · refine not_alternatesIn_gridSlice hn hw (k := 0) (by omega) (i₁ := 0) (i₂ := 6)
            (by simp) hop0 hop1 fun idx _ hi1 hi2 heq ↦ ?_
          rcases (by omega : idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5) with
            rfl | rfl | rfl | rfl | rfl <;>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at heq <;>
            (first | exact hne (prod_castSucc_eq (by omega) heq.1 heq.2)
                   | exact Fin.castSucc_ne_last r heq.1.symm
                   | exact hz₂ (prod_castSucc_eq (by omega) heq.1 heq.2))
      · by_cases hlt : (col.val + 1) / 2 < n / 2
        · rw [show col = ⟨2 * ((col.val + 1) / 2) - 1, by omega⟩ from
            Fin.ext (by dsimp only; omega)] at hne ⊢
          set t := (col.val + 1) / 2
          obtain ⟨_, hw, _, _, hop1, _, _, hop2⟩ := ruleB_occPos hm hn (t := t) (by omega) hlt
          refine not_alternatesIn_gridSlice hn hw (k := 1) (by omega) (i₁ := 2) (i₂ := 7)
            (by simp) hop1 hop2 fun idx _ hi1 hi2 heq ↦ ?_
          rcases (by omega : idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6) with rfl | rfl | rfl | rfl <;>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, Prod.mk.injEq] at heq <;>
            (first | exact Fin.castSucc_ne_last r heq.1.symm
                   | exact hne (prod_castSucc_eq (by omega) heq.1 heq.2))
        · have hodd : n % 2 = 1 := by omega
          rw [show col = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp only; omega)] at hne ⊢
          obtain ⟨_, hw, _, _, hop_x1, _⟩ := ruleC_occPos hm hn hodd
          set z₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
          set pre := occExpand (gridToken m n) ((gridWord m n).take (occPos (gridWord m n) z₁ 1))
          by_cases hz₁ : (r, col') = z₁
          · rcases Prod.mk.inj hz₁ with ⟨rfl, rfl⟩
            obtain ⟨_, _, _, _, _, _, hop_x2, hop_y2, _⟩ := tail4_occPos hm hn
            have hy01 := occPos_gridWord_lt_succ hn (m := m)
              ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) (k := 0) (by omega)
            have hy12 := occPos_gridWord_lt_succ hn (m := m)
              ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) (k := 1) (by omega)
            rw [alternatesIn_iff_occPos_three (count_gridWord hn _) (count_gridWord hn _)]; omega
          · by_cases hm2 : 2 ≤ m ∧ (r, col') = (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩)
            · rcases hm2 with ⟨hm2_le, hrc⟩; rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
              have hs : 2 * ((n - 3) / 2) + 1 < n := by omega
              have hem_x0 := emittedAt_top_odd_zero hm hn hs
              rw [show (⟨2 * ((n - 3) / 2), by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from
                    Fin.ext (by dsimp only; omega),
                  show (⟨2 * ((n - 3) / 2) + 1, hs⟩ : Fin n) = ⟨n - 2, by omega⟩ from
                    Fin.ext (by dsimp only; omega)] at hem_x0
              have hlt_m : occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 3, by omega⟩) 1 <
                  occPos (gridWord m n) (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) 0 := by
                obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
                have hem_y0 := emittedAt_castSucc_three (m := k + 1) hn
                  (⟨k, by omega⟩, ⟨n - 1, by omega⟩) 0 (by omega)
                by_cases hn3 : n = 3
                · subst hn3
                  have hrw : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := rfl
                  have hem_x1 : EmittedAt (gridToken (k + 1) 3) (gridWord (k + 1) 3)
                      (⟨k, by omega⟩, ⟨0, by omega⟩) 1 (Fin.last (k + 1), ⟨0, by omega⟩) 1 := by
                    refine ⟨by rw [count_gridWord hn]; omega, ?_⟩
                    have hc := count_last_pre_ruleA (m := k + 1) (by omega) hn ⟨0, by omega⟩
                    have htok := gridToken_col_zero_one (m := k + 1) (by omega) hn
                    rw [hrw] at hc htok; dsimp only; rw [hc, htok]
                    simp [count_cons_finPair, Fin.val_last]
                  have hlt_b : occPos (gridWord (k + 1) 3) (⟨k, by omega⟩, ⟨0, by omega⟩) 1 <
                      occPos (gridWord (k + 1) 3) (⟨k, by omega⟩, ⟨2, by omega⟩) 0 := by
                    rw [← occPos_rowSubword_lt_iff, rowSubword_gridWord hn,
                      occPos_pathWord_one hn, occPos_pathWord_zero hn]; simp
                  simpa [show (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ from rfl,
                    show (⟨0, by omega⟩ : Fin 3) = ⟨3 - 3, by omega⟩ from rfl] using
                    occPos_gridWord_succ_lt_of_emittedAt (by omega) hem_x1 hem_y0 hlt_b
                · set t := n / 2 - 1
                  have hem_x1 := emittedAt_top_gridToken hn (by omega)
                    (count_take_odd_two_even (m := k + 1) (by omega) hn (t := t) (by omega)
                      (by omega)) (col := ⟨2 * t, by omega⟩)
                    (by rw [gridToken_odd_two (by omega) hn (by omega) (by omega)]; simp)
                  have hlt_b : occPos (gridWord (k + 1) n)
                        (⟨k, by omega⟩, ⟨2 * t - 1, by omega⟩) 2 <
                      occPos (gridWord (k + 1) n) (⟨k, by omega⟩, ⟨n - 1, by omega⟩) 0 := by
                    rw [← occPos_rowSubword_lt_iff, rowSubword_gridWord hn,
                      occPos_pathWord_two hn, occPos_pathWord_zero hn]
                    dsimp only; split_ifs <;> omega
                  simpa [show (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ from rfl,
                    show (⟨2 * t, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from
                      Fin.ext (by dsimp only; omega)] using
                    occPos_gridWord_succ_lt_of_emittedAt (by omega) hem_x1 hem_y0 hlt_b
              have hlt_top1 : occPos (gridWord m n) (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) 1 <
                  occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1 := by
                obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
                obtain ⟨_, hw_raw, _, _, hc3, hop_z1, _, _, _⟩ :=
                  tail4_occPos (m := k + 1) (by omega) hn
                have hy_eq : ((⟨k + 1 - 1, by omega⟩ : Fin (k + 1)).castSucc,
                    (⟨n - 1, by omega⟩ : Fin n)) =
                      (⟨k + 2 - 2, by omega⟩, ⟨n - 1, by omega⟩) := rfl
                have hz_eq : (Fin.last (k + 1), (⟨n - 1, by omega⟩ : Fin n)) =
                    (⟨k + 2 - 1, by omega⟩, ⟨n - 1, by omega⟩) := rfl
                rw [← hy_eq, ← hz_eq, hop_z1, hw_raw, occPos_append_left (by omega)]
                exact occPos_lt_length_iff.mpr (by omega)
              have hx0_lt_y0 : occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 2, by omega⟩) 0 <
                  occPos (gridWord (m + 1) n)
                    ((⟨m - 2, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) 0 :=
                occPos_gridWord_succ_lt_of_emittedAt hm hem_x0
                  (emittedAt_castSucc_three hn _ 0 (by omega)) hlt_m
              have hy1_lt_x1 : occPos (gridWord (m + 1) n)
                    ((⟨m - 2, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) 1 <
                  occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 2, by omega⟩) 1 :=
                occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 1 (by omega)
                  (emittedAt_ruleC hm hn hodd (c := n - 2) (cb := 1) (by omega)
                    (by rw [gridToken_odd_last_one hm hn hodd]; simp)) hlt_top1
              have hy01 := occPos_gridWord_lt_succ hn
                ((⟨m - 2, by omega⟩ : Fin m).castSucc, ⟨n - 1, by omega⟩) (k := 0) (by omega)
              rw [alternatesIn_iff_occPos_three (count_gridWord hn _) (count_gridWord hn _)]
              omega
            · have htake : ((gridWord m n).take (occPos (gridWord m n) z₁ 1)).count
                  (r, col') = 3 := by
                cases m with
                | zero => omega
                | succ m0 => cases m0 with
                  | zero =>
                    have hr : r = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
                    have h1 : col'.val ≠ n - 1 :=
                      fun h ↦ hz₁ (Prod.ext (Fin.ext (by omega)) (Fin.ext h))
                    have h2 : col'.val ≠ n - 2 :=
                      fun h ↦ hne (Prod.ext (Fin.ext (by omega)) (Fin.ext h))
                    have hpos : occPos (gridWord 1 n) (⟨0, Nat.one_pos⟩, ⟨n - 1, by omega⟩) 1 =
                        3 * n - 3 := by
                      rw [gridWord_one, occPos_map (Prod.mk_right_injective _),
                        occPos_pathWord_one hn]
                      dsimp only; split_ifs <;> omega
                    have htk : (gridWord 1 n).take (3 * n - 3) =
                        (pathPrefix n hn (n - 2)).map (Prod.mk (⟨0, Nat.one_pos⟩ : Fin 1)) := by
                      rw [gridWord_one, pathWord_eq_pathPrefix_suffix hn, List.map_append]
                      exact List.take_left'
                        (by rw [List.length_map, length_pathPrefix hn le_rfl]; omega)
                    rw [show z₁ = (⟨0, Nat.one_pos⟩, ⟨n - 1, by omega⟩) from rfl, hpos, htk,
                      show (r, col') = (⟨0, Nat.one_pos⟩, col') from Prod.ext hr rfl,
                      List.count_map_of_injective _ _ (Prod.mk_right_injective _),
                      count_pathPrefix hn le_rfl]
                    split_ifs <;> omega
                  | succ m' =>
                    obtain ⟨pre4, hw_raw, _, _, _, hop, _, _, _⟩ :=
                      tail4_occPos (m := m' + 1) (by omega) hn
                    have hpos_eq : occPos (gridWord (m' + 1 + 1) n) z₁ 1 = pre4.length := by
                      rw [show z₁ = (Fin.last (m' + 1), ⟨n - 1, by omega⟩) from rfl, hop]
                    rw [hpos_eq, show (gridWord (m' + 1 + 1) n).take pre4.length = pre4 from by
                      conv_lhs => rw [hw_raw]; exact List.take_left' rfl]
                    have htot := count_gridWord (m := m' + 2) hn (r, col')
                    rw [hw_raw, List.count_append] at htot
                    have h3 : (r, col') ≠ (⟨m' + 2 - 2, by omega⟩, ⟨n - 1, by omega⟩) :=
                      fun c ↦ hm2 ⟨by omega, c⟩
                    have hsuf : ([(Fin.last (m' + 1), ⟨n - 1, by omega⟩),
                        (Fin.last (m' + 1), ⟨n - 2, by omega⟩), (⟨m' + 1 - 1, by omega⟩,
                          ⟨n - 1, by omega⟩), (Fin.last (m' + 1), ⟨n - 1, by omega⟩)] :
                          List (Fin (m' + 2) × Fin n)).count (r, col') = 0 := by
                      rw [List.count_eq_zero]
                      simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rintro (h | h | h | h) <;> first | exact hz₁ h | exact hne h | exact h3 h
                    omega
              have hcnt3_pre : pre.count (r.castSucc, col') = 3 := by
                change (occExpand (gridToken m n) ((gridWord m n).take
                  (occPos (gridWord m n) z₁ 1))).count (r.castSucc, col') = 3
                rw [count_castSucc_occExpand_gridToken m n _ (r, col')]; exact htake
              have hy2_lt : occPos (gridWord (m + 1) n) (r.castSucc, col') 2 < pre.length := by
                rw [hw, List.append_assoc, occPos_append_left (by omega)]
                exact occPos_lt_length_iff.mpr (by omega)
              have hy01 := occPos_gridWord_lt_succ hn (r.castSucc, col') (k := 0) (by omega)
              have hy12 := occPos_gridWord_lt_succ hn (r.castSucc, col') (k := 1) (by omega)
              have hx12 := occPos_gridWord_lt_succ hn (Fin.last m, ⟨n - 2, by omega⟩)
                (k := 1) (by omega)
              rw [alternatesIn_iff_occPos_three (count_gridWord hn _) (count_gridWord hn _)]
              omega

/-! ### Vertical Adjacency, Full Representation Theorem, and 3-Representability of Grid Graphs -/

private lemma vertical_adj_lt_top_zero {m n s : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ih : (gridGraph m n).Represents (gridWord m n)) (hs : 2 * s + 1 < n) :
    let y : Fin (m + 1) × Fin n := ((⟨m - 1, by omega⟩ : Fin m).castSucc, ⟨2 * s + 1, hs⟩)
    let x : Fin (m + 1) × Fin n := (Fin.last m, ⟨2 * s + 1, hs⟩)
    occPos (gridWord (m + 1) n) y 0 < occPos (gridWord (m + 1) n) x 0 ∧
      occPos (gridWord (m + 1) n) x 0 < occPos (gridWord (m + 1) n) y 1 := by
  have hem := emittedAt_top_odd_zero hm hn hs
  have hadj : (gridGraph m n).Adj (⟨m - 1, by omega⟩, ⟨2 * s, by omega⟩)
      (⟨m - 1, by omega⟩, ⟨2 * s + 1, hs⟩) := gridGraph_adj_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)
  have hobs := (occPos_gt_pred_of_adj ih hadj (i := 0)
    (by rw [count_gridWord hn]; omega) (by rw [count_gridWord hn]; omega)).1
  exact ⟨occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 0 (by omega) hem hobs,
    occPos_gridWord_succ_lt_of_emittedAt hm hem (emittedAt_castSucc_three hn _ 1 (by omega))
      (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩
        (a := ⟨2 * s, by omega⟩) (b := ⟨2 * s + 1, hs⟩) (Fin.mk_lt_mk.mpr (by omega)) (by omega))⟩

private lemma alternatesIn_vertical_gridWord {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ih : (gridGraph m n).Represents (gridWord m n)) (col : Fin n) :
    AlternatesIn (gridWord (m + 1) n)
      ((⟨m - 1, by omega⟩ : Fin m).castSucc, col) (Fin.last m, col) := by
  have hlt_n : col.val < n := col.isLt
  by_cases hc0 : col.val = 0
  · rw [show col = ⟨0, by omega⟩ from Fin.ext hc0]
    obtain ⟨_, _, hop_x0, hop_y1, hop_x1⟩ := ruleA_occPos hm hn
    have hc0' := count_last_pre_ruleA hm hn ⟨0, by omega⟩
    have hy0_lt_x0 := occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 0 (by omega)
      (emittedAt_top_gridToken hn (by omega) hc0' (col := ⟨0, by omega⟩)
        (by rw [gridToken_col_zero_one hm hn]; simp))
      (occPos_strictMono (by omega) (by rw [count_gridWord hn]; omega))
    have hem_x1 : EmittedAt (gridToken m n) (gridWord m n)
        (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 1 (Fin.last m, ⟨0, by omega⟩) 1 := by
      refine ⟨by rw [count_gridWord hn]; omega, ?_⟩
      dsimp only; rw [hc0', gridToken_col_zero_one hm hn]
      simp [count_cons_finPair, Fin.val_last, show m - 1 ≠ m by omega]
    have hy2_lt_x2 : occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc,
        ⟨0, by omega⟩) 2 < occPos (gridWord (m + 1) n) (Fin.last m, ⟨0, by omega⟩) 2 := by
      by_cases hn3 : n = 3
      · subst hn3
        exact occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 2 (by omega)
          (emittedAt_top_gridToken hn (by omega)
            (count_take_penult_two_odd_sub_three hm hn rfl) (col := ⟨0, by omega⟩)
            (by rw [gridToken_odd_penult_two hm hn rfl]; simp))
          (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)) (by omega))
      · have hlt_b : occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨0, by omega⟩) 2 <
            occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2, by omega⟩) 1 := by
          rw [← occPos_rowSubword_lt_iff, rowSubword_gridWord hn,
            occPos_pathWord_two hn, occPos_pathWord_one hn]; simp; split_ifs <;> omega
        exact occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 2 (by omega)
          (emittedAt_ruleB hm hn (t := 1) (by omega) (by omega) (c := 0) (cb := 2) (by omega)
            (by rw [gridToken_even_one hm hn (t := 1) (by omega) (by omega)]; simp)) hlt_b
    exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0
      (by rw [hop_x0, hop_y1]; omega) (by rw [hop_y1, hop_x1]; omega)
      (occPos_gridWord_succ_lt_of_emittedAt hm hem_x1 (emittedAt_castSucc_three hn _ 2 (by omega))
        (occPos_strictMono (by omega) (by rw [count_gridWord hn]; omega))) hy2_lt_x2
  · by_cases hcn1 : col.val = n - 1
    · rw [show col = ⟨n - 1, by omega⟩ from Fin.ext hcn1]
      obtain ⟨_, hw4_raw, _, _, hc3, hop_x1, _, hop_y2, hop_x2⟩ := tail4_occPos hm hn
      have hy1_lt_x1 : occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc,
          ⟨n - 1, by omega⟩) 1 <
          occPos (gridWord (m + 1) n) (Fin.last m, ⟨n - 1, by omega⟩) 1 := by
        rw [hop_x1, hw4_raw, occPos_append_left (by omega)]
        exact occPos_lt_length_iff.mpr (by omega)
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with _ | hodd
      · have hs_lt : 2 * (n / 2 - 1) + 1 < n := by omega
        obtain ⟨hy0_lt_x0, hx0_lt_y1⟩ := vertical_adj_lt_top_zero hm hn ih hs_lt
        rw [show (⟨2 * (n / 2 - 1) + 1, hs_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at hy0_lt_x0 hx0_lt_y1
        exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0 hx0_lt_y1 hy1_lt_x1
          (by rw [hop_x1, hop_y2]; omega) (by rw [hop_y2, hop_x2]; omega)
      · obtain ⟨_, _, hop_x0, hop_y1, _, _⟩ := ruleC_occPos hm hn hodd
        have hy0_lt_x0 := occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 0 (by omega)
          (emittedAt_ruleC hm hn hodd (c := n - 1) (cb := 0) (by omega)
            (by rw [gridToken_odd_last_one hm hn hodd]; simp))
          (occPos_strictMono (by omega) (by rw [count_gridWord hn]; omega))
        exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0
          (by rw [hop_x0, hop_y1]; omega) hy1_lt_x1
          (by rw [hop_x1, hop_y2]; omega) (by rw [hop_y2, hop_x2]; omega)
    · rcases (by omega : col.val % 2 = 0 ∨ col.val % 2 = 1) with _ | _
      · rw [show col = ⟨2 * (col.val / 2), by omega⟩ from Fin.ext (by dsimp only; omega)]
        set t := col.val / 2
        obtain ⟨_, _, hop_x0, hop_y1, _, _, hop_x1, _⟩ :=
          ruleB_occPos hm hn (t := t) (by omega) (by omega)
        have hy0_lt_x0 := occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 0 (by omega)
          (emittedAt_ruleB hm hn (t := t) (by omega) (by omega) (c := 2 * t) (cb := 0)
            (by omega) (by rw [gridToken_even_one hm hn (t := t) (by omega) (by omega)]; simp))
          (occPos_strictMono (by omega) (by rw [count_gridWord hn]; omega))
        have hx1_lt_y2 := occPos_gridWord_succ_lt_of_emittedAt hm
          (emittedAt_top_gridToken hn (by omega)
            (count_take_odd_two_even hm hn (t := t) (by omega) (by omega))
            (col := ⟨2 * t, by omega⟩)
            (by rw [gridToken_odd_two hm hn (by omega) (by omega)]; simp))
          (emittedAt_castSucc_three hn _ 2 (by omega))
          (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩ (a := ⟨2 * t - 1, by omega⟩)
            (b := ⟨2 * t, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by omega))
        have hy2_lt_x2 : occPos (gridWord (m + 1) n) ((⟨m - 1, by omega⟩ : Fin m).castSucc,
            ⟨2 * t, by omega⟩) 2 <
            occPos (gridWord (m + 1) n) (Fin.last m, ⟨2 * t, by omega⟩) 2 := by
          by_cases hlast : t + 1 < n / 2
          · have hem_x2 := emittedAt_ruleB hm hn (t := t + 1) (by omega) hlast
              (c := 2 * t) (cb := 2) (by omega) (by
                rw [gridToken_even_one hm hn (t := t + 1) (by omega) hlast]
                simp [show (⟨2 * (t + 1) - 2, by omega⟩ : Fin n) = ⟨2 * t, by omega⟩ from
                  Fin.ext (by dsimp only; omega)])
            have hlt_b : occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 2 <
                occPos (gridWord m n) (⟨m - 1, by omega⟩, ⟨2 * (t + 1), by omega⟩) 1 := by
              rw [← occPos_rowSubword_lt_iff, rowSubword_gridWord hn,
                occPos_pathWord_two hn, occPos_pathWord_one hn]; dsimp only
              have hlt3 : 2 * t ≤ n - 3 := by omega
              have hle2 : 2 * (t + 1) ≤ n - 2 := by omega
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt3 h),
                ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h)]; omega
            exact occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 2 (by omega) hem_x2 hlt_b
          · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with _ | hodd
            · obtain ⟨_, hw4_raw, _, _, _, _, hop_x2, _, _⟩ := tail4_occPos hm hn
              have hy2_lt_pre := occPos_lt_pre4_of_ne hn hw4_raw (y := ((⟨m - 1, by omega⟩ :
                  Fin m).castSucc, ⟨2 * t, by omega⟩)) (Fin.castSucc_ne_last _)
                (by simp [Prod.mk.injEq, Fin.ext_iff]; omega) (k := 2) (by omega)
              rw [show (Fin.last m, (⟨2 * t, by omega⟩ : Fin n)) =
                  (Fin.last m, ⟨n - 2, by omega⟩) from
                Prod.ext rfl (Fin.ext (by dsimp only; omega)), hop_x2]
              exact hy2_lt_pre.trans (Nat.lt_succ_self _)
            · rw [show (Fin.last m, (⟨2 * t, by omega⟩ : Fin n)) =
                  (Fin.last m, ⟨n - 3, by omega⟩) from
                Prod.ext rfl (Fin.ext (by dsimp only; omega))]
              exact occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 2 (by omega)
                (emittedAt_top_gridToken hn (by omega)
                  (count_take_penult_two_odd_sub_three hm hn hodd) (col := ⟨n - 3, by omega⟩)
                  (by rw [gridToken_odd_penult_two hm hn hodd]; simp))
                (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩
                  (Fin.mk_lt_mk.mpr (by omega)) (by omega))
        exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0
          (by rw [hop_x0, hop_y1]; omega) (by rw [hop_y1, hop_x1]; omega) hx1_lt_y2 hy2_lt_x2
      · by_cases hlt : (col.val + 1) / 2 < n / 2
        · rw [show col = ⟨2 * ((col.val + 1) / 2) - 1, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
          set t := (col.val + 1) / 2
          obtain ⟨_, _, _, _, hop_x1, hop_y2, _, hop_x2⟩ :=
            ruleB_occPos hm hn (t := t) (by omega) hlt
          have hs_lt : 2 * (t - 1) + 1 < n := by omega
          obtain ⟨hy0_lt_x0, hx0_lt_y1⟩ := vertical_adj_lt_top_zero hm hn ih hs_lt
          rw [show (⟨2 * (t - 1) + 1, hs_lt⟩ : Fin n) = ⟨2 * t - 1, by omega⟩ from
            Fin.ext (by dsimp only; omega)] at hy0_lt_x0 hx0_lt_y1
          have hy1_lt_x1 := occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 1 (by omega)
            (emittedAt_ruleB hm hn (t := t) (by omega) hlt (c := 2 * t - 1) (cb := 1)
              (by omega) (by rw [gridToken_even_one hm hn (t := t) (by omega) hlt]; simp))
            (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩ (a := ⟨2 * t - 1, by omega⟩)
              (b := ⟨2 * t, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by omega))
          exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0 hx0_lt_y1 hy1_lt_x1
            (by rw [hop_x1, hop_y2]; omega) (by rw [hop_y2, hop_x2]; omega)
        · have hodd : n % 2 = 1 := by omega
          rw [show col = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp only; omega)]
          obtain ⟨_, _, _, _, hop_x1, hop_y2⟩ := ruleC_occPos hm hn hodd
          obtain ⟨_, hw4_raw, _, _, _, _, hop_x2, _, _⟩ := tail4_occPos hm hn
          have hy2_lt_pre := occPos_lt_pre4_of_ne hn hw4_raw (y := ((⟨m - 1, by omega⟩ :
              Fin m).castSucc, ⟨n - 2, by omega⟩)) (Fin.castSucc_ne_last _)
            (by simp [Prod.mk.injEq, Fin.ext_iff]; omega) (k := 2) (by omega)
          have hs_lt : 2 * ((n - 3) / 2) + 1 < n := by omega
          obtain ⟨hy0_lt_x0, hx0_lt_y1⟩ := vertical_adj_lt_top_zero hm hn ih hs_lt
          rw [show (⟨2 * ((n - 3) / 2) + 1, hs_lt⟩ : Fin n) = ⟨n - 2, by omega⟩ from
            Fin.ext (by dsimp only; omega)] at hy0_lt_x0 hx0_lt_y1
          have hy1_lt_x1 := occPos_gridWord_lt_of_emittedAt_castSucc_top hm hn 1 (by omega)
            (emittedAt_ruleC hm hn hodd (c := n - 2) (cb := 1) (by omega)
              (by rw [gridToken_odd_last_one hm hn hodd]; simp))
            (occPos_gridWord_same_row_lt hn ⟨m - 1, by omega⟩ (a := ⟨n - 2, by omega⟩)
              (b := ⟨n - 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)) (by omega))
          exact alternatesIn_castSucc_last hn _ _ _ hy0_lt_x0 hx0_lt_y1 hy1_lt_x1
            (by rw [hop_x1, hop_y2]; omega)
            (by rw [hop_x2]; exact hy2_lt_pre.trans (Nat.lt_succ_self _))

private lemma represents_top_cross {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (ih : (gridGraph m n).Represents (gridWord m n)) (c : Fin n) (r : Fin m) (c' : Fin n) :
    AlternatesIn (gridWord (m + 1) n) (Fin.last m, c) (r.castSucc, c') ↔
      (gridGraph (m + 1) n).Adj (Fin.last m, c) (r.castSucc, c') := by
  by_cases hrc : (r, c') = (⟨m - 1, by omega⟩, c)
  · obtain ⟨hr, hc⟩ := Prod.mk.inj hrc; rw [hr, hc, alternatesIn_comm]
    have hadj : (gridGraph (m + 1) n).Adj (Fin.last m, c)
        ((⟨m - 1, by omega⟩ : Fin m).castSucc, c) := gridGraph_adj_iff.mpr
      (Or.inl ⟨Or.inr (by simp only [Fin.val_last, Fin.val_castSucc]; omega), rfl⟩)
    exact ⟨fun _ ↦ hadj, fun _ ↦ alternatesIn_vertical_gridWord hm hn ih c⟩
  · have hna := not_alternatesIn_cross_row hm hn hrc
    have hnadj : ¬(gridGraph (m + 1) n).Adj (Fin.last m, c) (r.castSucc, c') := by
      rw [gridGraph_adj_iff]; rintro (⟨h1 | h1, h2⟩ | ⟨_, h1⟩) <;>
        simp only [Fin.val_last, Fin.val_castSucc] at *
      · omega
      · exact hrc (Prod.ext (Fin.ext (by dsimp only; omega)) h2.symm)
      · exact (Fin.castSucc_ne_last r h1.symm).elim
    exact ⟨fun h ↦ absurd h hna, fun h ↦ absurd h hnadj⟩

/-- For $m \ge 1$ and $n \ge 3$, `gridWord m n` represents `gridGraph m n`. -/
theorem represents_gridWord {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (gridGraph m n).Represents (gridWord m n) := by
  induction m with
  | zero => omega
  | succ m ih => cases m with
    | zero =>
      rw [represents_def]
      refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_gridWord hn]; omega), fun {u v} h ↦ ?_⟩
      have hu : u.1 = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      have hv : v.1 = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      have huv2 : u.2 ≠ v.2 := fun h' ↦ h (Prod.ext (hu.trans hv.symm) h')
      rw [show u = (⟨0, Nat.one_pos⟩, u.2) from Prod.ext hu rfl,
        show v = (⟨0, Nat.one_pos⟩, v.2) from Prod.ext hv rfl,
        ← alternatesIn_rowSubword_iff, rowSubword_gridWord hn,
        (represents_pathWord hn).alternatesIn_iff huv2, gridGraph_adj_iff]; simp [pathGraph_adj]
    | succ m' =>
      have hm' : 1 ≤ m' + 1 := by omega
      have ih' := ih hm'
      rw [represents_def]
      refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_gridWord hn]; omega), ?_⟩
      intro u v huv; rcases u with ⟨ru, cu⟩; rcases v with ⟨rv, cv⟩; revert huv
      refine Fin.lastCases ?_ ?_ ru <;> refine Fin.lastCases ?_ ?_ rv
      · intro huv; have hcu : cu ≠ cv := fun h ↦ huv (Prod.ext rfl h)
        rw [← alternatesIn_rowSubword_iff, rowSubword_gridWord hn,
          (represents_pathWord hn).alternatesIn_iff hcu, gridGraph_adj_iff]; simp [pathGraph_adj]
      · exact fun rv' _ ↦ represents_top_cross hm' hn ih' cu rv' cv
      · intro ru' _; rw [alternatesIn_comm, adj_comm]
        exact represents_top_cross hm' hn ih' cv ru' cu
      · intro rv' ru' huv
        have huv' : (ru', cu) ≠ (rv', cv) := fun h ↦
          huv (Prod.ext (congrArg Fin.castSucc (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        rw [gridWord,
          alternatesIn_castSucc_gridStep_iff (m' + 1) n (gridWord (m' + 1) n)
            (ru', cu) (rv', cv),
          ih'.alternatesIn_iff huv', gridGraph_adj_iff, gridGraph_adj_iff]
        simp [Fin.castSucc_inj]

/-- Lemma 5: For $m \ge 1$ and $n \ge 3$, there exists a 3-uniform word
representing `gridGraph m n` whose every row subword equals `pathWord n` and whose top row
contains the contiguous two-letter factors $x_{m,2t+1}^2 x_{m,2t}^3$
($1 \le t < \lfloor n / 2 \rfloor$) and $x_{m,n}^2 x_{m,n-1}^3$. -/
theorem exists_represents_gridGraph_subword_and_top_factors {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ∃ w : List (Fin m × Fin n),
      (∀ v, w.count v = 3) ∧
      (gridGraph m n).Represents w ∧
      (∀ j : Fin m, rowSubword w j = pathWord n) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ ht : t < n / 2,
        HasOccFactor w (⟨m - 1, by omega⟩, ⟨2 * t, by omega⟩) 1
          (⟨m - 1, by omega⟩, ⟨2 * t - 1, by omega⟩) 2) ∧
      HasOccFactor w (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) 1
        (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩) 2 :=
  ⟨gridWord m n, count_gridWord hn, represents_gridWord hm hn, rowSubword_gridWord hn,
    fun _ ht1 ht2 ↦ gridWord_hasOccFactor_odd hm hn ht1 ht2, gridWord_hasOccFactor_last hm hn⟩

/-- For every $m \ge 0$ and $n \ge 3$, the grid graph $\mathrm{Gr}_{m,n}$ is $3$-representable. -/
theorem isKRepresentable_gridGraph_three {m n : ℕ} (hn : 3 ≤ n) :
    (gridGraph m n).IsKRepresentable 3 := by
  rw [isKRepresentable_iff_count]; cases m with
  | zero => exact ⟨by omega, [], fun v ↦ Fin.elim0 v.1, by
      rw [represents_def]; exact ⟨fun v ↦ Fin.elim0 v.1, fun {x} _ ↦ Fin.elim0 x.1⟩⟩
  | succ m =>
    exact ⟨by omega, gridWord (m + 1) n, count_gridWord hn, represents_gridWord (by omega) hn⟩

end Papers.arxiv_2507_16469

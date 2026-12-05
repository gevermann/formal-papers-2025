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
# 3-Representability of 3-Column Cylindric Grids and Small Toroidal Grid Cases

This module proves that every three-column cylindric grid graph
$\mathrm{CGr}_{m,3} = P_m \square C_3$ ($m \ge 1$) is $3$-word-representable via the paper's
recursive occurrence-indexed construction `cylThreeWord m`. It also verifies the explicit
$3$-uniform word representations of the toroidal grid graphs $\mathrm{TGr}_{3,3}$ and
$\mathrm{TGr}_{3,4}$ and states the equivalence lemma for
`SimpleGraph.ToroidalGridWordRepConjecture`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Boolean Alternation and Adjacency Checkers -/

private def noAdjEq {V : Type*} [DecidableEq V] : List V → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≠ b) && noAdjEq (b :: rest)

private lemma noAdjEq_iff {V : Type*} [DecidableEq V] :
    ∀ l : List V, noAdjEq l = true ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), l[i] ≠ l[i + 1]
  | [] => by simp [noAdjEq]
  | [_] => by simp [noAdjEq]
  | a :: b :: rest => by
    rw [noAdjEq, Bool.and_eq_true, decide_eq_true_eq, noAdjEq_iff (b :: rest)]
    constructor
    · rintro ⟨hab, hrest⟩ i hi
      cases i with
      | zero => exact hab
      | succ i' => exact hrest i' (Nat.lt_of_succ_lt_succ hi)
    · intro h
      refine ⟨h 0 (by simp), fun i' hi' ↦ h (i' + 1) (Nat.succ_lt_succ hi')⟩

private def alternatesBool {V : Type*} [DecidableEq V] (w : List V) (x y : V) : Bool :=
  decide (x ≠ y) && decide (x ∈ w) && decide (y ∈ w) &&
    noAdjEq (w.filter (fun z ↦ decide (z = x ∨ z = y)))

private lemma alternatesBool_iff {V : Type*} [DecidableEq V] (w : List V) (x y : V) :
    alternatesBool w x y = true ↔ SimpleGraph.AlternatesIn w x y := by
  simp only [alternatesBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hxy, hxw⟩, hyw⟩, hno⟩
    rw [← SimpleGraph.alternatesIn_filter_iff (p := fun z ↦ decide (z = x ∨ z = y))
      (by simp) (by simp)]
    set p := w.filter (fun z ↦ decide (z = x ∨ z = y))
    have hxp : x ∈ p := List.mem_filter.mpr ⟨hxw, by simp⟩
    have hyp : y ∈ p := List.mem_filter.mpr ⟨hyw, by simp⟩
    have hp : ∀ z ∈ p, z = x ∨ z = y := fun z hz ↦ by
      simpa using (List.mem_filter.mp hz).2
    have hno' := (noAdjEq_iff p).mp hno
    rw [SimpleGraph.alternatesIn_def]
    refine ⟨hxy, hxp, hyp, ?_, ?_⟩
    · intro i j hi hj hij hpi hpj
      have hij1 : i + 1 < j := by
        by_contra hle
        have hji : j = i + 1 := by omega
        subst hji
        exact hno' i hj (hpi.trans hpj.symm)
      have hmem : p[i + 1]'(by omega) ∈ p := List.getElem_mem (by omega)
      have hne : p[i + 1]'(by omega) ≠ x := fun heq ↦
        hno' i (by omega) (hpi.trans heq.symm)
      have hpy : p[i + 1]'(by omega) = y := (hp _ hmem).resolve_left hne
      exact ⟨i + 1, by omega, by omega, hij1, hpy⟩
    · intro i j hi hj hij hpi hpj
      have hij1 : i + 1 < j := by
        by_contra hle
        have hji : j = i + 1 := by omega
        subst hji
        exact hno' i hj (hpi.trans hpj.symm)
      have hmem : p[i + 1]'(by omega) ∈ p := List.getElem_mem (by omega)
      have hne : p[i + 1]'(by omega) ≠ y := fun heq ↦
        hno' i (by omega) (hpi.trans heq.symm)
      have hpx : p[i + 1]'(by omega) = x := (hp _ hmem).resolve_right hne
      exact ⟨i + 1, by omega, by omega, hij1, hpx⟩
  · intro halt
    have hxy := halt.ne
    have hxw := halt.mem_left
    have hyw := halt.mem_right
    refine ⟨⟨⟨hxy, hxw⟩, hyw⟩, ?_⟩
    rw [← SimpleGraph.alternatesIn_filter_iff (p := fun z ↦ decide (z = x ∨ z = y))
      (by simp) (by simp)] at halt
    set p := w.filter (fun z ↦ decide (z = x ∨ z = y))
    have hp : ∀ z ∈ p, z = x ∨ z = y := fun z hz ↦ by
      simpa using (List.mem_filter.mp hz).2
    rw [SimpleGraph.alternatesIn_def] at halt
    obtain ⟨_, _, _, hbx, hby⟩ := halt
    rw [noAdjEq_iff]
    intro i hi heq
    have hmem : p[i]'(by omega) ∈ p := List.getElem_mem (by omega)
    rcases hp _ hmem with hix | hiy
    · obtain ⟨k, _, hik, hki, _⟩ :=
        hbx i (i + 1) (by omega) hi (by omega) hix (heq.symm.trans hix)
      omega
    · obtain ⟨k, _, hik, hki, _⟩ :=
        hby i (i + 1) (by omega) hi (by omega) hiy (heq.symm.trans hiy)
      omega

/-! ### Recursive Construction for $\mathrm{CGr}_{m,3}$ -/

private def withOccAux {α : Type*} [DecidableEq α] (pref : List α) :
    List α → List (α × ℕ)
  | [] => []
  | x :: xs => (x, pref.count x) :: withOccAux (pref ++ [x]) xs

private def withOcc {α : Type*} [DecidableEq α] (l : List α) : List (α × ℕ) :=
  withOccAux [] l

private lemma withOccAux_append {α : Type*} [DecidableEq α] (pref l₁ l₂ : List α) :
    withOccAux pref (l₁ ++ l₂) = withOccAux pref l₁ ++ withOccAux (pref ++ l₁) l₂ := by
  induction l₁ generalizing pref with
  | nil => simp [withOccAux]
  | cons a as ih =>
    simp only [List.cons_append, withOccAux, ih (pref ++ [a]), List.append_assoc, List.nil_append]

private def cylStep (m : ℕ) (p : (Fin (m + 1) × Fin 3) × ℕ) :
    List (Fin (m + 2) × Fin 3) :=
  let prev : Fin (m + 1) := Fin.last m
  let last : Fin (m + 2) := Fin.last (m + 1)
  if p.1 = (prev, 0) ∧ p.2 = 1 then
    [(last, 0), (last, 1), (prev.castSucc, 0)]
  else if p.1 = (prev, 2) ∧ p.2 = 1 then
    [(last, 2), (prev.castSucc, 2), (last, 0)]
  else if p.1 = (prev, 1) ∧ p.2 = 2 then
    [(last, 1), (last, 2), (last, 0), (prev.castSucc, 1), (last, 1)]
  else if p.1 = (prev, 2) ∧ p.2 = 2 then
    [(prev.castSucc, 2), (last, 2)]
  else
    [(p.1.1.castSucc, p.1.2)]

/-- Recursive 3-uniform word representation of the three-column cylindric grid graph
$\mathrm{CGr}_{m,3}$ ($m \ge 1$), returning `[]` for `m = 0`. -/
def cylThreeWord : (m : ℕ) → List (Fin m × Fin 3)
  | 0 => []
  | 1 => [(0, 0), (0, 1), (0, 2), (0, 0), (0, 1), (0, 2), (0, 0), (0, 1), (0, 2)]
  | m + 2 => (withOcc (cylThreeWord (m + 1))).flatMap (cylStep m)

/-- Base case `m = 0` of `cylThreeWord`. -/
lemma cylThreeWord_zero : cylThreeWord 0 = [] := by
  rw [cylThreeWord]

/-- Base case `m = 1` of `cylThreeWord`. -/
lemma cylThreeWord_one :
    cylThreeWord 1 =
      [(0, 0), (0, 1), (0, 2), (0, 0), (0, 1), (0, 2), (0, 0), (0, 1), (0, 2)] := by
  rw [cylThreeWord]

private lemma cylStep_filter_ne_last (m : ℕ) (p : (Fin (m + 1) × Fin 3) × ℕ) :
    (cylStep m p).filter (fun q ↦ decide (q.1 ≠ Fin.last (m + 1))) =
      [(p.1.1.castSucc, p.1.2)] := by
  rcases p with ⟨⟨r, c⟩, k⟩
  have hcast : ∀ s : Fin (m + 1), s.castSucc ≠ Fin.last (m + 1) :=
    fun s ↦ Fin.ne_of_lt (Fin.castSucc_lt_last s)
  simp only [cylStep]
  split_ifs with h1 h2 h3 h4
  · rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩; simp [hcast]
  · rcases Prod.mk.inj h2.1 with ⟨rfl, rfl⟩; simp [hcast]
  · rcases Prod.mk.inj h3.1 with ⟨rfl, rfl⟩; simp [hcast]
  · rcases Prod.mk.inj h4.1 with ⟨rfl, rfl⟩; simp [hcast]
  · simp [hcast]

private lemma filter_flatMap_cylStep_aux (m : ℕ)
    (pref l : List (Fin (m + 1) × Fin 3)) :
    ((withOccAux pref l).flatMap (cylStep m)).filter
        (fun q ↦ decide (q.1 ≠ Fin.last (m + 1))) =
      l.map (fun x ↦ (x.1.castSucc, x.2)) := by
  induction l generalizing pref with
  | nil => simp [withOccAux]
  | cons a as ih =>
    rw [withOccAux, List.flatMap_cons, List.filter_append, cylStep_filter_ne_last,
      ih (pref ++ [a])]
    rfl

private def cylRowStep : Fin 3 × ℕ → List (Fin 3)
  | (0, 1) => [0, 1]
  | (2, 1) => [2, 0]
  | (1, 2) => [1, 2, 0, 1]
  | (2, 2) => [2]
  | _ => []

private lemma rowSubword_cylStep_last (m : ℕ) (r : Fin (m + 1)) (c : Fin 3) (k : ℕ) :
    rowSubword (cylStep m ((r, c), k)) (Fin.last (m + 1)) =
      if r = Fin.last m then cylRowStep (c, k) else [] := by
  have hcast : ∀ s : Fin (m + 1), s.castSucc ≠ Fin.last (m + 1) :=
    fun s ↦ Fin.ne_of_lt (Fin.castSucc_lt_last s)
  by_cases hr : r = Fin.last m
  · subst hr
    simp only [cylStep, ↓reduceIte, Prod.mk.injEq, true_and]
    fin_cases c <;> rcases k with _ | _ | _ | k <;>
      simp [cylRowStep, hcast, rowSubword_cons, rowSubword_nil]
  · have h1 : ¬((r, c) = (Fin.last m, 0) ∧ k = 1) := fun h ↦ hr (Prod.mk.inj h.1).1
    have h2 : ¬((r, c) = (Fin.last m, 2) ∧ k = 1) := fun h ↦ hr (Prod.mk.inj h.1).1
    have h3 : ¬((r, c) = (Fin.last m, 1) ∧ k = 2) := fun h ↦ hr (Prod.mk.inj h.1).1
    have h4 : ¬((r, c) = (Fin.last m, 2) ∧ k = 2) := fun h ↦ hr (Prod.mk.inj h.1).1
    simp only [cylStep, h1, h2, h3, h4, ↓reduceIte, hr]
    simp [hcast]

private lemma rowSubword_flatMap_cylStep_aux (m : ℕ)
    (pref l : List (Fin (m + 1) × Fin 3)) :
    rowSubword ((withOccAux pref l).flatMap (cylStep m)) (Fin.last (m + 1)) =
      (withOccAux (rowSubword pref (Fin.last m)) (rowSubword l (Fin.last m))).flatMap
        cylRowStep := by
  induction l generalizing pref with
  | nil => simp [withOccAux]
  | cons p ls ih =>
    rcases p with ⟨r, c⟩
    rw [withOccAux, List.flatMap_cons, rowSubword_append, ih (pref ++ [(r, c)]),
      rowSubword_cylStep_last]
    by_cases hr : r = Fin.last m
    · subst hr
      simp only [↓reduceIte, rowSubword_cons, rowSubword_append, rowSubword_nil,
        List.flatMap_cons, withOccAux, count_rowSubword]
    · simp only [hr, ↓reduceIte, List.nil_append, rowSubword_append, rowSubword_cons,
        rowSubword_nil, List.append_nil]

private lemma rowSubword_filter_ne_last (m : ℕ) (s : Fin (m + 1)) :
    ∀ l : List (Fin (m + 2) × Fin 3),
      rowSubword (l.filter (fun q ↦ decide (q.1 ≠ Fin.last (m + 1)))) s.castSucc =
        rowSubword l s.castSucc
  | [] => by simp
  | (r, c) :: ls => by
    have hne : s.castSucc ≠ Fin.last (m + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last s)
    by_cases hr : r = Fin.last (m + 1)
    · subst hr
      rw [List.filter_cons]
      split_ifs with h
      · simp at h
      · rw [rowSubword_cons]
        split_ifs with h2
        · exact absurd h2.symm hne
        · exact rowSubword_filter_ne_last m s ls
    · rw [List.filter_cons]
      split_ifs with h
      · rw [rowSubword_cons, rowSubword_cons, rowSubword_filter_ne_last m s ls]
      · simp [hr] at h

private lemma rowSubword_map_castSucc (m : ℕ) (s : Fin (m + 1)) :
    ∀ l : List (Fin (m + 1) × Fin 3),
      rowSubword (l.map (fun x ↦ (x.1.castSucc, x.2))) s.castSucc = rowSubword l s
  | [] => by simp
  | (r, c) :: ls => by
    simp only [List.map_cons, rowSubword_cons, Fin.castSucc_inj, rowSubword_map_castSucc m s ls]

private lemma rowSubword_take_occPos {m n : ℕ} (w : List (Fin m × Fin n))
    (r : Fin m) (c : Fin n) (k : ℕ) :
    rowSubword (w.take (SimpleGraph.occPos w (r, c) k)) r =
      (rowSubword w r).take (SimpleGraph.occPos (rowSubword w r) c k) := by
  induction w generalizing k with
  | nil => simp
  | cons p ws ih =>
    rcases p with ⟨r', c'⟩
    by_cases hr : r' = r
    · subst hr
      by_cases hc : c' = c
      · subst hc
        cases k with
        | zero => simp
        | succ k' => simp [ih k']
      · have hne : (r', c') ≠ (r', c) := fun h ↦ hc (Prod.mk.inj h).2
        simp [SimpleGraph.occPos_cons_ne hne, SimpleGraph.occPos_cons_ne hc, ih k]
    · have hne : (r', c') ≠ (r, c) := fun h ↦ hr (Prod.mk.inj h).1
      simp [SimpleGraph.occPos_cons_ne hne, hr, ih k]

private lemma occPos_cycleThreeWord (c : Fin 3) (k : ℕ) (hk : k < 3) :
    SimpleGraph.occPos ([0, 1, 2, 0, 1, 2, 0, 1, 2] : List (Fin 3)) c k =
      3 * k + c.val := by
  fin_cases c <;> rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [SimpleGraph.occPos_cons_ne]

private lemma occPos_lt_of_hasOccFactor_of_lt {V : Type*} [DecidableEq V]
    {w : List V} {x y z : V} {i j k : ℕ}
    (hxy : HasOccFactor w x i y j)
    (hxz : SimpleGraph.occPos w x i < SimpleGraph.occPos w z k)
    (hk : k < w.count z)
    (hyz : ¬(y = z ∧ j = k)) :
    SimpleGraph.occPos w y j < SimpleGraph.occPos w z k := by
  have hj : j < w.count y := hxy.right_lt_count
  have hpos : SimpleGraph.occPos w x i + 1 = SimpleGraph.occPos w y j := hxy.occPos_eq
  have hle : SimpleGraph.occPos w y j ≤ SimpleGraph.occPos w z k := by omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hlen : SimpleGraph.occPos w y j < w.length :=
      SimpleGraph.occPos_lt_length_iff.mpr hj
    have hwy : w[SimpleGraph.occPos w y j]'hlen = y := SimpleGraph.getElem_occPos hj
    have hwz : w[SimpleGraph.occPos w y j]'hlen = z := by
      have hget := SimpleGraph.getElem_occPos hk
      simpa [← heq] using hget
    have heqyz : y = z := hwy.symm.trans hwz
    subst heqyz
    have hjk : j = k := by
      rcases lt_trichotomy j k with hltjk | rfl | hgtjk
      · exact absurd heq (ne_of_lt (SimpleGraph.occPos_strictMono hltjk hk))
      · rfl
      · exact absurd heq.symm (ne_of_lt (SimpleGraph.occPos_strictMono hgtjk hj))
    exact hyz ⟨rfl, hjk⟩
  · exact hlt

private lemma cylStep_split_occ (m : ℕ) {w : List (Fin (m + 1) × Fin 3)}
    {c₀ : Fin 3} {k : ℕ}
    (hrow : rowSubword w (Fin.last m) = [0, 1, 2, 0, 1, 2, 0, 1, 2])
    (hk : k < 3) :
    ∃ pref' suff' : List (Fin (m + 2) × Fin 3),
      (withOcc w).flatMap (cylStep m) = pref' ++ cylStep m ((Fin.last m, c₀), k) ++ suff' ∧
      pref'.count ((Fin.last m).castSucc, c₀) = k ∧
      ∀ c : Fin 3,
        pref'.count (Fin.last (m + 1), c) =
          ((withOcc ([0, 1, 2, 0, 1, 2, 0, 1, 2].take (3 * k + c₀.val))).flatMap
            cylRowStep).count c := by
  let x : Fin (m + 1) × Fin 3 := (Fin.last m, c₀)
  have hcntx : w.count x = 3 := by
    rw [← count_rowSubword, hrow]
    fin_cases c₀ <;> decide
  have hkx : k < w.count x := by omega
  let pos := SimpleGraph.occPos w x k
  let u := w.take pos
  let v := w.drop (pos + 1)
  have hpos : pos < w.length := SimpleGraph.occPos_lt_length_iff.mpr hkx
  have hwx : w[pos]'hpos = x := SimpleGraph.getElem_occPos hkx
  have hu_cnt : u.count x = k := ((SimpleGraph.occPos_eq_iff).mp ⟨hpos, rfl⟩).2.2
  have hw_eq : w = u ++ x :: v := by
    calc
      w = w.take pos ++ w.drop pos := (List.take_append_drop pos w).symm
      _ = w.take pos ++ w[pos]'hpos :: w.drop (pos + 1) := by
        rw [List.drop_eq_getElem_cons hpos]
      _ = u ++ x :: v := by rw [hwx]
  let pref' := (withOcc u).flatMap (cylStep m)
  let suff' := (withOccAux (u ++ [x]) v).flatMap (cylStep m)
  refine ⟨pref', suff', ?_, ?_, ?_⟩
  · change (withOcc w).flatMap (cylStep m) = pref' ++ cylStep m (x, k) ++ suff'
    have hwo : withOcc w = withOcc u ++ (x, k) :: withOccAux (u ++ [x]) v := by
      conv_lhs => rw [hw_eq, withOcc]
      rw [withOccAux_append, List.nil_append, withOccAux, hu_cnt, withOcc]
    rw [hwo, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · have hne : ((Fin.last m).castSucc, c₀).1 ≠ Fin.last (m + 1) :=
      Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last m))
    have hinj : Function.Injective (fun y : Fin (m + 1) × Fin 3 ↦ (y.1.castSucc, y.2)) :=
      fun a b h ↦ Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    rw [← List.count_filter (p := fun q ↦ decide (q.1 ≠ Fin.last (m + 1))) (by simp [hne])]
    change (((withOccAux [] u).flatMap (cylStep m)).filter
      (fun q ↦ decide (q.1 ≠ Fin.last (m + 1)))).count (x.1.castSucc, x.2) = k
    rw [filter_flatMap_cylStep_aux, List.count_map_of_injective _ _ hinj, hu_cnt]
  · intro c
    rw [← count_rowSubword]
    change (rowSubword ((withOccAux [] u).flatMap (cylStep m)) (Fin.last (m + 1))).count c = _
    rw [rowSubword_flatMap_cylStep_aux, rowSubword_nil]
    have htake :
        rowSubword u (Fin.last m) = [0, 1, 2, 0, 1, 2, 0, 1, 2].take (3 * k + c₀.val) := by
      change rowSubword (w.take (SimpleGraph.occPos w (Fin.last m, c₀) k)) (Fin.last m) = _
      rw [rowSubword_take_occPos, hrow, occPos_cycleThreeWord c₀ k hk]
    rw [htake]
    rfl

private lemma cylindricGridGraph_one_three_adj_iff {u v : Fin 1 × Fin 3} :
    (cylindricGridGraph 1 3).Adj u v ↔ u ≠ v := by
  rw [cylindricGridGraph_adj_iff_of_three_le (by omega), gridGraph_adj_iff]
  have huv1 : u.1 = v.1 := Subsingleton.elim u.1 v.1
  constructor
  · intro h heq
    subst heq
    omega
  · intro hne
    have hc : u.2 ≠ v.2 := fun h ↦ hne (Prod.ext huv1 h)
    have hu2 : u.2.val < 3 := u.2.isLt
    have hv2 : v.2.val < 3 := v.2.isLt
    have hcval : u.2.val ≠ v.2.val := fun h ↦ hc (Fin.ext h)
    rcases (by omega : u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val ∨
      (u.2.val = 0 ∧ v.2.val = 2) ∨ (v.2.val = 0 ∧ u.2.val = 2)) with h | h | h | h
    · exact Or.inl (Or.inr ⟨Or.inl h, huv1⟩)
    · exact Or.inl (Or.inr ⟨Or.inr h, huv1⟩)
    · exact Or.inr ⟨huv1, Or.inl h⟩
    · exact Or.inr ⟨huv1, Or.inr h⟩

private lemma alternatesIn_cycleThreeWord_iff {a b : Fin 3} :
    SimpleGraph.AlternatesIn ([0, 1, 2, 0, 1, 2, 0, 1, 2] : List (Fin 3)) a b ↔ a ≠ b := by
  have halt : ∀ x y : Fin 3,
      alternatesBool ([0, 1, 2, 0, 1, 2, 0, 1, 2] : List (Fin 3)) x y = decide (x ≠ y) := by
    decide
  rw [← alternatesBool_iff, halt a b, decide_eq_true_eq]

private lemma cylindricGridGraph_last_adj_last_iff {m : ℕ} {a b : Fin 3} :
    (cylindricGridGraph (m + 2) 3).Adj (Fin.last (m + 1), a) (Fin.last (m + 1), b) ↔ a ≠ b := by
  rw [cylindricGridGraph_adj_iff_of_three_le (by omega), gridGraph_adj_iff]
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  constructor
  · intro h heq
    subst heq
    omega
  · intro hne
    have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
    rcases (by omega : a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)) with h | h | h | h
    · exact Or.inl (Or.inr ⟨Or.inl h, rfl⟩)
    · exact Or.inl (Or.inr ⟨Or.inr h, rfl⟩)
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨rfl, Or.inr h⟩

private lemma cylindricGridGraph_last_adj_castSucc_iff {m : ℕ} {r : Fin (m + 1)} {i j : Fin 3} :
    (cylindricGridGraph (m + 2) 3).Adj (Fin.last (m + 1), i) (r.castSucc, j) ↔
      r = Fin.last m ∧ i = j := by
  rw [cylindricGridGraph_adj_iff_of_three_le (by omega), gridGraph_adj_iff]
  have hcast_lt : r.castSucc.val < (Fin.last (m + 1)).val := Fin.castSucc_lt_last r
  have hne_row : (Fin.last (m + 1) : Fin (m + 2)) ≠ r.castSucc :=
    Fin.ne_of_gt (Fin.castSucc_lt_last r)
  constructor
  · intro h
    dsimp only at h
    rcases h with (⟨⟨h1 | h1, hcol⟩ | ⟨_, hrow⟩⟩) | ⟨hrow, _⟩
    · exfalso; omega
    · have hr : r.val = m := by
        change r.val + 1 = m + 1 at h1
        omega
      exact ⟨Fin.ext hr, hcol⟩
    · exact absurd hrow hne_row
    · exact absurd hrow hne_row
  · rintro ⟨rfl, rfl⟩
    refine Or.inl (Or.inl ⟨Or.inr ?_, rfl⟩)
    change (Fin.last m).val + 1 = (Fin.last (m + 1)).val
    simp

private lemma cylThreeWord_spec :
    ∀ m : ℕ, 1 ≤ m →
      (∀ r : Fin m, rowSubword (cylThreeWord m) r = [0, 1, 2, 0, 1, 2, 0, 1, 2]) ∧
      (cylindricGridGraph m 3).Represents (cylThreeWord m) ∧
      (∀ (r : ℕ) (hr : r + 1 < m),
        SimpleGraph.occPos (cylThreeWord m) (⟨r, by omega⟩, (2 : Fin 3)) 1 <
          SimpleGraph.occPos (cylThreeWord m) (⟨r + 1, hr⟩, (0 : Fin 3)) 1)
  | 0, hm => by omega
  | 1, _ => by
    refine ⟨fun r ↦ ?_, ?_, fun r hr ↦ by omega⟩
    · rw [Subsingleton.elim r 0, cylThreeWord_one]
      simp
    · rw [SimpleGraph.represents_def]
      have hmem : ∀ v : Fin 1 × Fin 3, v ∈ cylThreeWord 1 := by decide
      have halt : ∀ u v : Fin 1 × Fin 3,
          u ≠ v → alternatesBool (cylThreeWord 1) u v = true := by decide
      refine ⟨hmem, fun {x y} hxy ↦ ?_⟩
      rw [← alternatesBool_iff, halt x y hxy, cylindricGridGraph_one_three_adj_iff]
      exact ⟨fun _ ↦ hxy, fun _ ↦ rfl⟩
  | m + 2, _ => by
    obtain ⟨ih_row, ih_rep, ih_chain⟩ := cylThreeWord_spec (m + 1) (by omega)
    let w := cylThreeWord (m + 1)
    let w' := cylThreeWord (m + 2)
    let prev : Fin (m + 1) := Fin.last m
    let last : Fin (m + 2) := Fin.last (m + 1)
    let emb : Fin (m + 1) × Fin 3 → Fin (m + 2) × Fin 3 := fun p ↦ (p.1.castSucc, p.2)
    have hemb_inj : Function.Injective emb :=
      fun a b h ↦ Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
    let pNeLast : Fin (m + 2) × Fin 3 → Bool := fun q ↦ decide (q.1 ≠ last)
    have hfilt : w'.filter pNeLast = w.map emb :=
      filter_flatMap_cylStep_aux m [] w
    have hrow_last : rowSubword w' last = [0, 1, 2, 0, 1, 2, 0, 1, 2] := by
      change rowSubword ((withOccAux [] w).flatMap (cylStep m)) last = _
      rw [rowSubword_flatMap_cylStep_aux, rowSubword_nil, ih_row prev]
      decide
    have hrow' : ∀ r : Fin (m + 2), rowSubword w' r = [0, 1, 2, 0, 1, 2, 0, 1, 2] := by
      intro r
      refine Fin.lastCases hrow_last (fun s ↦ ?_) r
      rw [← rowSubword_filter_ne_last m s w']
      change rowSubword (w'.filter pNeLast) s.castSucc = _
      rw [hfilt, rowSubword_map_castSucc, ih_row s]
    have hcnt' : ∀ v : Fin (m + 2) × Fin 3, w'.count v = 3 := by
      intro ⟨r, c⟩
      rw [← count_rowSubword, hrow' r]
      fin_cases c <;> decide
    have hmem' : ∀ v : Fin (m + 2) × Fin 3, v ∈ w' :=
      fun v ↦ List.count_pos_iff.mp (by rw [hcnt' v]; omega)
    have hrow_ord : ∀ (r : Fin (m + 2)) {a b : Fin 3} {i j : ℕ},
        i < 3 → j < 3 → 3 * i + a.val < 3 * j + b.val →
        SimpleGraph.occPos w' (r, a) i < SimpleGraph.occPos w' (r, b) j := by
      intro r a b i j hi hj hlt
      rw [← occPos_rowSubword_lt_iff, hrow' r, occPos_cycleThreeWord a i hi,
        occPos_cycleThreeWord b j hj]
      exact hlt
    have hocc_emb : ∀ (u v : Fin (m + 1) × Fin 3) (i j : ℕ),
        SimpleGraph.occPos w' (emb u) i < SimpleGraph.occPos w' (emb v) j ↔
          SimpleGraph.occPos w u i < SimpleGraph.occPos w v j := by
      intro u v i j
      have hu : pNeLast (emb u) = true := decide_eq_true (Fin.ne_of_lt (Fin.castSucc_lt_last u.1))
      have hv : pNeLast (emb v) = true := decide_eq_true (Fin.ne_of_lt (Fin.castSucc_lt_last v.1))
      rw [← SimpleGraph.occPos_filter_lt_iff (w := w') hu hv, hfilt,
        SimpleGraph.occPos_map hemb_inj, SimpleGraph.occPos_map hemb_inj]
    have halt_emb : ∀ (u v : Fin (m + 1) × Fin 3),
        SimpleGraph.AlternatesIn w' (emb u) (emb v) ↔ SimpleGraph.AlternatesIn w u v := by
      intro u v
      have hu : pNeLast (emb u) = true := decide_eq_true (Fin.ne_of_lt (Fin.castSucc_lt_last u.1))
      have hv : pNeLast (emb v) = true := decide_eq_true (Fin.ne_of_lt (Fin.castSucc_lt_last v.1))
      rw [← SimpleGraph.alternatesIn_filter_iff (w := w') hu hv, hfilt,
        SimpleGraph.alternatesIn_map_iff hemb_inj]
    let P0 : Fin (m + 2) × Fin 3 := (prev.castSucc, 0)
    let P1 : Fin (m + 2) × Fin 3 := (prev.castSucc, 1)
    let P2 : Fin (m + 2) × Fin 3 := (prev.castSucc, 2)
    let L0 : Fin (m + 2) × Fin 3 := (last, 0)
    let L1 : Fin (m + 2) × Fin 3 := (last, 1)
    let L2 : Fin (m + 2) × Fin 3 := (last, 2)
    have hP_neq_L : ∀ (c₁ c₂ : Fin 3), (prev.castSucc, c₁) ≠ (last, c₂) := by
      intro c₁ c₂ h
      exact (Fin.ne_of_lt (Fin.castSucc_lt_last prev)) (Prod.mk.inj h).1
    have hcnt_pref_P : ∀ (pref xs : List (Fin (m + 2) × Fin 3)) (c : Fin 3),
        (∀ q ∈ xs, q.1 = last) →
        (pref ++ xs).count (prev.castSucc, c) = pref.count (prev.castSucc, c) := by
      intro pref xs c hxs
      have hzero : xs.count (prev.castSucc, c) = 0 :=
        List.count_eq_zero.mpr (fun hm ↦
          (Fin.ne_of_lt (Fin.castSucc_lt_last prev)) (hxs _ hm))
      rw [List.count_append, hzero, Nat.add_zero]
    have hcnt_pref_L : ∀ (pref xs : List (Fin (m + 2) × Fin 3)) (c : Fin 3),
        (∀ q ∈ xs, q.1 ≠ last ∨ q.2 ≠ c) →
        (pref ++ xs).count (last, c) = pref.count (last, c) := by
      intro pref xs c hxs
      have hzero : xs.count (last, c) = 0 :=
        List.count_eq_zero.mpr (fun hm ↦ by
          rcases hxs _ hm with h1 | h2
          · exact h1 rfl
          · exact h2 rfl)
      rw [List.count_append, hzero, Nat.add_zero]
    have hw'_eq : (withOcc w).flatMap (cylStep m) = w' := by
      change _ = cylThreeWord (m + 2)
      rw [cylThreeWord]
    -- Split at (prev, 0) occ 1 -> [L0, L1, P0]
    obtain ⟨pref1, suff1, hw1, hcP1, hcL1⟩ :=
      cylStep_split_occ m (c₀ := 0) (k := 1) (ih_row prev) (by omega)
    have hcyl1 : cylStep m ((Fin.last m, (0 : Fin 3)), 1) = [L0, L1, P0] := by
      simp [cylStep, prev, last, L0, L1, P0]
    rw [hw'_eq, hcyl1] at hw1
    have hL1_0 : pref1.count L0 = 0 := by rw [hcL1 0]; decide
    have hL1_1 : pref1.count L1 = 0 := by rw [hcL1 1]; decide
    have hf_L00_L10 : HasOccFactor w' L0 0 L1 0 :=
      hasOccFactor_of_eq_append (u := pref1) (v := [P0] ++ suff1)
        (by simpa [List.append_assoc] using hw1) hL1_0 (by simp [hL1_1, L0, L1])
    have hf_L10_P01 : HasOccFactor w' L1 0 P0 1 :=
      hasOccFactor_of_eq_append (u := pref1 ++ [L0]) (v := suff1)
        (by simpa [List.append_assoc] using hw1) (by simp [hL1_1, L0, L1]) (by
          dsimp only [P0]
          rw [List.append_assoc, hcnt_pref_P _ _ _ (by simp [L0, L1])]
          exact hcP1)
    -- Split at (prev, 2) occ 1 -> [L2, P2, L0]
    obtain ⟨pref2, suff2, hw2, hcP2, hcL2⟩ :=
      cylStep_split_occ m (c₀ := 2) (k := 1) (ih_row prev) (by omega)
    have hcyl2 : cylStep m ((Fin.last m, (2 : Fin 3)), 1) = [L2, P2, L0] := by
      simp [cylStep, prev, last, L2, P2, L0]
    rw [hw'_eq, hcyl2] at hw2
    have hL2_0 : pref2.count L0 = 1 := by rw [hcL2 0]; decide
    have hL2_2 : pref2.count L2 = 0 := by rw [hcL2 2]; decide
    have hf_L20_P21 : HasOccFactor w' L2 0 P2 1 :=
      hasOccFactor_of_eq_append (u := pref2) (v := [L0] ++ suff2)
        (by simpa [List.append_assoc] using hw2) hL2_2 (by
          dsimp only [P2]
          rw [hcnt_pref_P _ _ _ (by simp [L2])]
          exact hcP2)
    have hf_P21_L01 : HasOccFactor w' P2 1 L0 1 :=
      hasOccFactor_of_eq_append (u := pref2 ++ [L2]) (v := suff2)
        (by simpa [List.append_assoc] using hw2)
        (by
          dsimp only [P2]
          rw [hcnt_pref_P _ _ _ (by simp [L2])]
          exact hcP2)
        (by
          dsimp only [L0]
          rw [List.append_assoc, hcnt_pref_L _ _ _ (by
            intro q hq
            simp only [List.mem_append, List.mem_singleton, L2, P2] at hq
            rcases hq with rfl | rfl
            · exact Or.inr (by simp)
            · exact Or.inl (Fin.ne_of_lt (Fin.castSucc_lt_last prev)))]
          exact hL2_0)
    -- Split at (prev, 1) occ 2 -> [L1, L2, L0, P1, L1]
    obtain ⟨pref3, suff3, hw3, hcP3, hcL3⟩ :=
      cylStep_split_occ m (c₀ := 1) (k := 2) (ih_row prev) (by omega)
    have hcyl3 : cylStep m ((Fin.last m, (1 : Fin 3)), 2) = [L1, L2, L0, P1, L1] := by
      simp [cylStep, prev, last, L1, L2, L0, P1]
    rw [hw'_eq, hcyl3] at hw3
    have hL3_0 : pref3.count L0 = 2 := by rw [hcL3 0]; decide
    have hL3_1 : pref3.count L1 = 1 := by rw [hcL3 1]; decide
    have hL3_2 : pref3.count L2 = 1 := by rw [hcL3 2]; decide
    have hf_L11_L21 : HasOccFactor w' L1 1 L2 1 :=
      hasOccFactor_of_eq_append (u := pref3) (v := [L0, P1, L1] ++ suff3)
        (by simpa [List.append_assoc] using hw3) hL3_1 (by simp [hL3_2, L1, L2])
    have hf_L21_L02 : HasOccFactor w' L2 1 L0 2 :=
      hasOccFactor_of_eq_append (u := pref3 ++ [L1]) (v := [P1, L1] ++ suff3)
        (by simpa [List.append_assoc] using hw3) (by simp [hL3_2, L1, L2])
        (by simp [hL3_0, L0, L1, L2])
    have hf_L02_P12 : HasOccFactor w' L0 2 P1 2 :=
      hasOccFactor_of_eq_append (u := pref3 ++ [L1, L2]) (v := [L1] ++ suff3)
        (by simpa [List.append_assoc] using hw3) (by simp [hL3_0, L0, L1, L2]) (by
          dsimp only [P1]
          rw [List.append_assoc, hcnt_pref_P _ _ _ (by simp [L0, L1, L2])]
          exact hcP3)
    have hf_P12_L12 : HasOccFactor w' P1 2 L1 2 :=
      hasOccFactor_of_eq_append (u := pref3 ++ [L1, L2, L0]) (v := suff3)
        (by simpa [List.append_assoc] using hw3)
        (by
          dsimp only [P1]
          rw [hcnt_pref_P _ _ _ (by simp [L0, L1, L2])]
          exact hcP3)
        (by
          dsimp only [L1]
          rw [hcnt_pref_L _ [P1] _ (by
            intro q hq
            simp only [List.mem_singleton, P1] at hq
            subst hq
            exact Or.inl (Fin.ne_of_lt (Fin.castSucc_lt_last prev))), List.count_append]
          have htri : ([L1, L2, L0] : List (Fin (m + 2) × Fin 3)).count (last, 1) = 1 := by
            simp [L0, L1, L2]
          rw [htri]
          dsimp only [L1] at hL3_1
          omega)
    -- Split at (prev, 2) occ 2 -> [P2, L2]
    obtain ⟨pref4, suff4, hw4, hcP4, hcL4⟩ :=
      cylStep_split_occ m (c₀ := 2) (k := 2) (ih_row prev) (by omega)
    have hcyl4 : cylStep m ((Fin.last m, (2 : Fin 3)), 2) = [P2, L2] := by
      simp [cylStep, prev, last, P2, L2]
    rw [hw'_eq, hcyl4] at hw4
    have hL4_2 : pref4.count L2 = 2 := by rw [hcL4 2]; decide
    have hf_P22_L22 : HasOccFactor w' P2 2 L2 2 :=
      hasOccFactor_of_eq_append (u := pref4) (v := suff4)
        (by simpa [List.append_assoc] using hw4) hcP4 (by
          dsimp only [L2]
          rw [hcnt_pref_L _ [P2] _ (by
            intro q hq
            simp only [List.mem_singleton, P2] at hq
            subst hq
            exact Or.inl (Fin.ne_of_lt (Fin.castSucc_lt_last prev)))]
          exact hL4_2)
    -- Key inequality helpers between prev and last
    have hL00_L10 : SimpleGraph.occPos w' L0 0 < SimpleGraph.occPos w' L1 0 :=
      hf_L00_L10.occPos_lt
    have hL10_P01 : SimpleGraph.occPos w' L1 0 < SimpleGraph.occPos w' P0 1 :=
      hf_L10_P01.occPos_lt
    have hL20_P21 : SimpleGraph.occPos w' L2 0 < SimpleGraph.occPos w' P2 1 :=
      hf_L20_P21.occPos_lt
    have hP21_L01 : SimpleGraph.occPos w' P2 1 < SimpleGraph.occPos w' L0 1 :=
      hf_P21_L01.occPos_lt
    have hL11_L21 : SimpleGraph.occPos w' L1 1 < SimpleGraph.occPos w' L2 1 :=
      hf_L11_L21.occPos_lt
    have hL21_L02 : SimpleGraph.occPos w' L2 1 < SimpleGraph.occPos w' L0 2 :=
      hf_L21_L02.occPos_lt
    have hL02_P12 : SimpleGraph.occPos w' L0 2 < SimpleGraph.occPos w' P1 2 :=
      hf_L02_P12.occPos_lt
    have hP12_L12 : SimpleGraph.occPos w' P1 2 < SimpleGraph.occPos w' L1 2 :=
      hf_P12_L12.occPos_lt
    have hP22_L22 : SimpleGraph.occPos w' P2 2 < SimpleGraph.occPos w' L2 2 :=
      hf_P22_L22.occPos_lt
    -- Additional cross-row inequalities via left/right shift through HasOccFactor
    have hP00_L10 : SimpleGraph.occPos w' P0 0 < SimpleGraph.occPos w' L1 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L10_P01
        (SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega))
        (fun h ↦ hP_neq_L 0 1 h.1)
    have hP00_L00 : SimpleGraph.occPos w' P0 0 < SimpleGraph.occPos w' L0 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L00_L10 hP00_L10
        (fun h ↦ hP_neq_L 0 0 h.1)
    have hL01_P02 : SimpleGraph.occPos w' L0 1 < SimpleGraph.occPos w' P0 2 :=
      occPos_lt_of_hasOccFactor_of_lt hf_P21_L01
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (by rw [hcnt']; omega) (fun h ↦ (hP_neq_L 0 0).symm h.1)
    have hP02_L02 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L0 2 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L02_P12
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (fun h ↦ hP_neq_L 0 0 h.1)
    have hP10_L10 : SimpleGraph.occPos w' P1 0 < SimpleGraph.occPos w' L1 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L10_P01
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (fun h ↦ hP_neq_L 1 1 h.1)
    have hP11_L02 : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' L0 2 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L02_P12
        (SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega))
        (fun h ↦ hP_neq_L 1 0 h.1)
    have hP11_L21 : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' L2 1 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L21_L02 hP11_L02
        (fun h ↦ hP_neq_L 1 2 h.1)
    have hP11_L11 : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' L1 1 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L11_L21 hP11_L21
        (fun h ↦ hP_neq_L 1 1 h.1)
    have hP20_L20 : SimpleGraph.occPos w' P2 0 < SimpleGraph.occPos w' L2 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L20_P21
        (SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega))
        (fun h ↦ hP_neq_L 2 2 h.1)
    have hP02_L11 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L1 1 := by
      have h1 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L0 2 := hP02_L02
      have h2 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L2 1 :=
        occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L21_L02 h1
          (fun h ↦ hP_neq_L 0 2 h.1)
      exact occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L11_L21 h2
        (fun h ↦ hP_neq_L 0 1 h.1)
    have hL12_P22 : SimpleGraph.occPos w' L1 2 < SimpleGraph.occPos w' P2 2 :=
      occPos_lt_of_hasOccFactor_of_lt hf_P12_L12
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (by rw [hcnt']; omega) (fun h ↦ (hP_neq_L 2 1).symm h.1)
    have hP01_L20 : SimpleGraph.occPos w' P0 1 < SimpleGraph.occPos w' L2 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L20_P21
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (fun h ↦ hP_neq_L 0 2 h.1)
    have hP11_L20 : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' L2 0 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L20_P21
        (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        (fun h ↦ hP_neq_L 1 2 h.1)
    have hP02_L21 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L2 1 :=
      occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L21_L02 hP02_L02
        (fun h ↦ hP_neq_L 0 2 h.1)
    -- Step: last vs prev adjacency
    have hlast_prev : ∀ (i j : Fin 3),
        SimpleGraph.AlternatesIn w' (last, i) (prev.castSucc, j) ↔ i = j := by
      intro i j
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rw [SimpleGraph.alternatesIn_iff_occPos_three (hcnt' (last, i)) (hcnt' (prev.castSucc, j))]
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · have h0 : SimpleGraph.occPos w' P0 0 < SimpleGraph.occPos w' L0 0 := hP00_L00
        have h1 : SimpleGraph.occPos w' L0 0 < SimpleGraph.occPos w' P0 1 :=
          lt_trans hL00_L10 hL10_P01
        have h2 : SimpleGraph.occPos w' P0 1 < SimpleGraph.occPos w' L0 1 :=
          lt_trans (hrow_ord prev.castSucc (by omega) (by omega) (by decide)) hP21_L01
        have h3 : SimpleGraph.occPos w' L0 1 < SimpleGraph.occPos w' P0 2 := hL01_P02
        have h4 : SimpleGraph.occPos w' P0 2 < SimpleGraph.occPos w' L0 2 := hP02_L02
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨(hP_neq_L 0 0).symm, Or.inr ⟨h0, h1, h2, h3, h4⟩⟩⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          have : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' P2 1 :=
            hrow_ord prev.castSucc (by omega) (by omega) (by decide)
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          have : SimpleGraph.occPos w' P1 2 < SimpleGraph.occPos w' P2 2 :=
            hrow_ord prev.castSucc (by omega) (by omega) (by decide)
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · have h0 : SimpleGraph.occPos w' P1 0 < SimpleGraph.occPos w' L1 0 := hP10_L10
        have h1 : SimpleGraph.occPos w' L1 0 < SimpleGraph.occPos w' P1 1 :=
          lt_trans hL10_P01 (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        have h2 : SimpleGraph.occPos w' P1 1 < SimpleGraph.occPos w' L1 1 := hP11_L11
        have h3 : SimpleGraph.occPos w' L1 1 < SimpleGraph.occPos w' P1 2 :=
          lt_trans hL11_L21 (lt_trans hL21_L02 hL02_P12)
        have h4 : SimpleGraph.occPos w' P1 2 < SimpleGraph.occPos w' L1 2 := hP12_L12
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨(hP_neq_L 1 1).symm, Or.inr ⟨h0, h1, h2, h3, h4⟩⟩⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          have : SimpleGraph.occPos w' L0 1 < SimpleGraph.occPos w' L1 1 :=
            hrow_ord last (by omega) (by omega) (by decide)
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          have : SimpleGraph.occPos w' P0 0 < SimpleGraph.occPos w' P0 1 :=
            SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega)
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun ⟨_, hord⟩ ↦ False.elim (by
          have : SimpleGraph.occPos w' P1 0 < SimpleGraph.occPos w' P1 1 :=
            SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega)
          dsimp only [P0, P1, P2, L0, L1, L2] at *
          rcases hord with hord | hord <;> omega), fun h ↦ absurd h (by decide)⟩
      · have h0 : SimpleGraph.occPos w' P2 0 < SimpleGraph.occPos w' L2 0 := hP20_L20
        have h1 : SimpleGraph.occPos w' L2 0 < SimpleGraph.occPos w' P2 1 := hL20_P21
        have h2 : SimpleGraph.occPos w' P2 1 < SimpleGraph.occPos w' L2 1 :=
          lt_trans hP21_L01 (hrow_ord last (by omega) (by omega) (by decide))
        have h3 : SimpleGraph.occPos w' L2 1 < SimpleGraph.occPos w' P2 2 :=
          lt_trans (lt_trans hL21_L02 hL02_P12)
            (hrow_ord prev.castSucc (by omega) (by omega) (by decide))
        have h4 : SimpleGraph.occPos w' P2 2 < SimpleGraph.occPos w' L2 2 := hP22_L22
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨(hP_neq_L 2 2).symm, Or.inr ⟨h0, h1, h2, h3, h4⟩⟩⟩
    -- Step: last vs r < prev non-adjacency
    have hchain_w : ∀ {k r : ℕ} (hk : k < r) (hr : r ≤ m),
        SimpleGraph.occPos w (⟨k, by omega⟩, (2 : Fin 3)) 1 <
          SimpleGraph.occPos w (⟨r, by omega⟩, (0 : Fin 3)) 1 := by
      intro k r hk hr
      induction r with
      | zero => omega
      | succ r' ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact ih_chain k (by omega)
        · have h1 := ih hlt (by omega)
          have h2 : SimpleGraph.occPos w (⟨r', by omega⟩, (0 : Fin 3)) 1 <
              SimpleGraph.occPos w (⟨r', by omega⟩, (2 : Fin 3)) 1 := by
            rw [← occPos_rowSubword_lt_iff, ih_row ⟨r', by omega⟩,
              occPos_cycleThreeWord 0 1 (by omega), occPos_cycleThreeWord 2 1 (by omega)]
            omega
          have h3 : SimpleGraph.occPos w (⟨r', by omega⟩, (2 : Fin 3)) 1 <
              SimpleGraph.occPos w (⟨r' + 1, by omega⟩, (0 : Fin 3)) 1 :=
            ih_chain r' (by omega)
          omega
    have hlast_lt_prev : ∀ (r : Fin (m + 1)) (hr : r.val < m) (i j : Fin 3),
        ¬ SimpleGraph.AlternatesIn w' (last, i) (r.castSucc, j) := by
      intro r hr i j halt
      have hw_kj : SimpleGraph.occPos w (r, j) 1 ≤ SimpleGraph.occPos w (r, 2) 1 := by
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
        · exact le_rfl
        · refine le_of_lt ?_
          rw [← occPos_rowSubword_lt_iff, ih_row r,
            occPos_cycleThreeWord j 1 (by omega), occPos_cycleThreeWord 2 1 (by omega)]
          have hjval : j.val < 2 := hlt
          omega
      have hw_rP0 : SimpleGraph.occPos w (r, j) 1 < SimpleGraph.occPos w (prev, 0) 1 := by
        have hch := hchain_w hr le_rfl
        have hr' : (⟨r.val, by omega⟩ : Fin (m + 1)) = r := Fin.ext rfl
        rw [hr'] at hch
        exact lt_of_le_of_lt hw_kj hch
      have hw'_rP0 : SimpleGraph.occPos w' (r.castSucc, j) 1 < SimpleGraph.occPos w' P0 1 :=
        (hocc_emb (r, j) (prev, 0) 1 1).mpr hw_rP0
      have hne_row : (r.castSucc, j).1 ≠ last := Fin.ne_of_lt (Fin.castSucc_lt_last r)
      have hw'_rL1 : SimpleGraph.occPos w' (r.castSucc, j) 1 < SimpleGraph.occPos w' L1 0 :=
        occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L10_P01 hw'_rP0
          (fun h ↦ hne_row (congrArg Prod.fst h.1))
      have hw'_rL0 : SimpleGraph.occPos w' (r.castSucc, j) 1 < SimpleGraph.occPos w' L0 0 :=
        occPos_lt_of_lt_of_hasOccFactor (by rw [hcnt']; omega) hf_L00_L10 hw'_rL1
          (fun h ↦ hne_row (congrArg Prod.fst h.1))
      have hL0_Li : SimpleGraph.occPos w' L0 0 ≤ SimpleGraph.occPos w' (last, i) 0 := by
        rcases eq_or_lt_of_le (Fin.zero_le i) with heq | hlt
        · have hi0 : (0 : Fin 3) = i := heq
          subst hi0
          exact le_rfl
        · refine le_of_lt (hrow_ord last (by omega) (by omega) ?_)
          have hival : 0 < i.val := hlt
          omega
      have hlt_01 : SimpleGraph.occPos w' (r.castSucc, j) 1 < SimpleGraph.occPos w' (last, i) 0 :=
        lt_of_lt_of_le hw'_rL0 hL0_Li
      rw [SimpleGraph.alternatesIn_iff_occPos_three (hcnt' (last, i)) (hcnt' (r.castSucc, j))]
        at halt
      have hmono : SimpleGraph.occPos w' (r.castSucc, j) 0 <
          SimpleGraph.occPos w' (r.castSucc, j) 1 :=
        SimpleGraph.occPos_strictMono (by omega) (by rw [hcnt']; omega)
      rcases halt.2 with hord | hord <;> omega
    have hlast_cast : ∀ (r : Fin (m + 1)) (i j : Fin 3),
        SimpleGraph.AlternatesIn w' (last, i) (r.castSucc, j) ↔
          (cylindricGridGraph (m + 2) 3).Adj (last, i) (r.castSucc, j) := by
      intro r i j
      rw [cylindricGridGraph_last_adj_castSucc_iff]
      by_cases hr : r = prev
      · subst hr
        rw [hlast_prev i j]
        simp [prev]
      · have hlt : r.val < m := by
          have : r.val ≤ m := Nat.le_of_lt_succ r.isLt
          have hne : r.val ≠ m := fun h ↦ hr (Fin.ext h)
          omega
        constructor
        · intro halt
          exact absurd halt (hlast_lt_prev r hlt i j)
        · rintro ⟨hr', _⟩
          exact absurd hr' hr
    refine ⟨hrow', ?_, ?_⟩
    · rw [SimpleGraph.represents_def]
      refine ⟨hmem', ?_⟩
      rintro ⟨ru, cu⟩ ⟨rv, cv⟩
      refine Fin.lastCases ?_ (fun su ↦ ?_) ru <;>
        refine Fin.lastCases ?_ (fun sv ↦ ?_) rv <;> intro huv
      · have hcu : cu ≠ cv := fun h ↦ huv (Prod.ext rfl h)
        rw [← alternatesIn_rowSubword_iff, hrow_last, alternatesIn_cycleThreeWord_iff,
          cylindricGridGraph_last_adj_last_iff]
      · exact hlast_cast sv cu cv
      · rw [SimpleGraph.alternatesIn_comm, SimpleGraph.adj_comm]
        exact hlast_cast su cv cu
      · rw [halt_emb (su, cu) (sv, cv)]
        have hne : (su, cu) ≠ (sv, cv) := fun h ↦ huv (congrArg emb h)
        rw [ih_rep.alternatesIn_iff hne,
          ← (cylindricGridGraphEmbedRows (Nat.le_succ (m + 1))).map_rel_iff]
        simp only [cylindricGridGraphEmbedRows_apply]
        rfl
    · intro r hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · have h1 : (⟨r, by omega⟩, (2 : Fin 3)) = emb (⟨r, by omega⟩, (2 : Fin 3)) := rfl
        have h2 : (⟨r + 1, hr⟩, (0 : Fin 3)) = emb (⟨r + 1, hlt⟩, (0 : Fin 3)) := rfl
        rw [h1, h2, hocc_emb]
        exact ih_chain r hlt
      · have hm_eq : r = m := by omega
        have h1 : (⟨r, by omega⟩, (2 : Fin 3)) = P2 := by
          simp [P2, prev, Fin.ext_iff, hm_eq]
        have h2 : (⟨r + 1, hr⟩, (0 : Fin 3)) = L0 := by
          simp [L0, last, Fin.ext_iff, hm_eq]
        rw [h1, h2]
        exact hP21_L01

/-- For every $m \ge 1$, `cylThreeWord m` represents the three-column cylindric grid graph
$\mathrm{CGr}_{m,3}$. -/
theorem represents_cylThreeWord {m : ℕ} (hm : 1 ≤ m) :
    (cylindricGridGraph m 3).Represents (cylThreeWord m) :=
  (cylThreeWord_spec m hm).2.1

/-- For every $m \ge 1$, the three-column cylindric grid graph $\mathrm{CGr}_{m,3}$ is
$3$-word-representable. -/
theorem isKRepresentable_cylindricGridGraph_three_col {m : ℕ} (hm : 1 ≤ m) :
    (cylindricGridGraph m 3).IsKRepresentable 3 := by
  rw [SimpleGraph.isKRepresentable_iff_count]
  refine ⟨by omega, cylThreeWord m, ?_, represents_cylThreeWord hm⟩
  rintro ⟨r, c⟩
  rw [← count_rowSubword, (cylThreeWord_spec m hm).1 r]
  fin_cases c <;> decide

/-! ### Toroidal Grid Graph Cases and Open Conjecture Bridge -/

/-- Explicit 3-uniform word representation of the $3 \times 3$ toroidal grid graph
$\mathrm{TGr}_{3,3}$. -/
def toroidalThreeThreeWord : List (Fin 3 × Fin 3) :=
  [ (0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2)
  , (0, 0), (0, 1), (1, 2), (2, 2), (0, 2), (1, 0), (2, 0)
  , (0, 0), (1, 1), (1, 2), (1, 0), (2, 1), (0, 1), (1, 1)
  , (2, 2), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2) ]

/-- Definitional unfolding of `toroidalThreeThreeWord`. -/
lemma toroidalThreeThreeWord_def :
    toroidalThreeThreeWord =
      [ (0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2)
      , (0, 0), (0, 1), (1, 2), (2, 2), (0, 2), (1, 0), (2, 0)
      , (0, 0), (1, 1), (1, 2), (1, 0), (2, 1), (0, 1), (1, 1)
      , (2, 2), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2) ] := by
  rw [toroidalThreeThreeWord]

/-- Explicit 3-uniform word representation of the $3 \times 4$ toroidal grid graph
$\mathrm{TGr}_{3,4}$. -/
def toroidalThreeFourWord : List (Fin 3 × Fin 4) :=
  [ (0, 0), (0, 3), (1, 0), (1, 3), (2, 0), (0, 1)
  , (0, 0), (1, 1), (1, 0), (2, 3), (2, 1), (2, 0)
  , (0, 2), (0, 1), (0, 3), (0, 0), (1, 2), (1, 3)
  , (2, 2), (0, 2), (1, 1), (1, 2), (2, 1), (0, 1)
  , (1, 0), (1, 1), (2, 3), (2, 0), (2, 2), (2, 1)
  , (0, 3), (0, 2), (1, 3), (1, 2), (2, 3), (2, 2) ]

/-- Definitional unfolding of `toroidalThreeFourWord`. -/
lemma toroidalThreeFourWord_def :
    toroidalThreeFourWord =
      [ (0, 0), (0, 3), (1, 0), (1, 3), (2, 0), (0, 1)
      , (0, 0), (1, 1), (1, 0), (2, 3), (2, 1), (2, 0)
      , (0, 2), (0, 1), (0, 3), (0, 0), (1, 2), (1, 3)
      , (2, 2), (0, 2), (1, 1), (1, 2), (2, 1), (0, 1)
      , (1, 0), (1, 1), (2, 3), (2, 0), (2, 2), (2, 1)
      , (0, 3), (0, 2), (1, 3), (1, 2), (2, 3), (2, 2) ] := by
  rw [toroidalThreeFourWord]

private def toroidalAdjBool (m n : ℕ) (u v : Fin m × Fin n) : Bool :=
  ((u.1.val + 1 == v.1.val || v.1.val + 1 == u.1.val ||
      (u.1.val == 0 && v.1.val == m - 1) || (v.1.val == 0 && u.1.val == m - 1)) &&
    u.2 == v.2) ||
  ((u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val ||
      (u.2.val == 0 && v.2.val == n - 1) || (v.2.val == 0 && u.2.val == n - 1)) &&
    u.1 == v.1)

private lemma toroidalAdjBool_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (u v : Fin m × Fin n) :
    toroidalAdjBool m n u v = true ↔ (toroidalGridGraph m n).Adj u v := by
  rw [toroidalGridGraph_adj_iff_of_three_le hm, cylindricGridGraph_adj_iff_of_three_le hn,
    gridGraph_adj_iff]
  simp only [toroidalAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

/-- `toroidalThreeThreeWord` represents $\mathrm{TGr}_{3,3}$. -/
theorem represents_toroidalThreeThreeWord :
    (toroidalGridGraph 3 3).Represents toroidalThreeThreeWord := by
  rw [SimpleGraph.represents_def]
  have hmem : ∀ v : Fin 3 × Fin 3, v ∈ toroidalThreeThreeWord := by decide
  have halt : ∀ u v : Fin 3 × Fin 3,
      u ≠ v → alternatesBool toroidalThreeThreeWord u v = toroidalAdjBool 3 3 u v := by
    decide
  refine ⟨hmem, fun {x y} hxy ↦ ?_⟩
  rw [← alternatesBool_iff, halt x y hxy, ← toroidalAdjBool_iff (by omega) (by omega) x y]

/-- The toroidal grid graph $\mathrm{TGr}_{3,3}$ is $3$-word-representable. -/
theorem isKRepresentable_toroidalGridGraph_three_three :
    (toroidalGridGraph 3 3).IsKRepresentable 3 := by
  rw [SimpleGraph.isKRepresentable_iff_count]
  exact ⟨by omega, toroidalThreeThreeWord, by decide, represents_toroidalThreeThreeWord⟩

/-- `toroidalThreeFourWord` represents $\mathrm{TGr}_{3,4}$. -/
theorem represents_toroidalThreeFourWord :
    (toroidalGridGraph 3 4).Represents toroidalThreeFourWord := by
  rw [SimpleGraph.represents_def]
  have hmem : ∀ v : Fin 3 × Fin 4, v ∈ toroidalThreeFourWord := by decide
  have halt : ∀ u v : Fin 3 × Fin 4,
      u ≠ v → alternatesBool toroidalThreeFourWord u v = toroidalAdjBool 3 4 u v := by
    decide
  refine ⟨hmem, fun {x y} hxy ↦ ?_⟩
  rw [← alternatesBool_iff, halt x y hxy, ← toroidalAdjBool_iff (by omega) (by omega) x y]

/-- The toroidal grid graph $\mathrm{TGr}_{3,4}$ is $3$-word-representable. -/
theorem isKRepresentable_toroidalGridGraph_three_four :
    (toroidalGridGraph 3 4).IsKRepresentable 3 := by
  rw [SimpleGraph.isKRepresentable_iff_count]
  exact ⟨by omega, toroidalThreeFourWord, by decide, represents_toroidalThreeFourWord⟩

/-- Bridge characterization of the open lower-bound conjecture for toroidal grid graphs in terms
of `toroidalGridGraph`. -/
theorem toroidalGridWordRepConjecture_iff :
    SimpleGraph.ToroidalGridWordRepConjecture ↔
      ∀ {m n : ℕ}, 3 ≤ m → 3 ≤ n → 8 ≤ m + n → 4 ≤ (toroidalGridGraph m n).repNumber :=
  SimpleGraph.toroidalGridWordRepConjecture_def

end Papers.arxiv_2507_16469

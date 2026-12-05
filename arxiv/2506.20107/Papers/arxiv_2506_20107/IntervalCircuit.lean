module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.ORSP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Interval Union Circuits and Block-Surplus Decomposition

This module provides the combinatorial core of the Chazelle–Rosenberg (1991) ORSP lower bound:
1. Reduction from any `SemigroupCircuit` solving an `ORSPInstance m` (instantiated over the free
   nonempty-list semigroup) to an `IsIntervalCircuit m E` of size `E.card ≤ C.numGates`.
2. Block decomposition with separator stride `s + 1`: within-block restriction, the Coarse Circuit
   Lemma (`intervalCircuit_coarse`), and the Surplus Lemma (`intervalCircuit_surplus`).
-/

namespace Papers.arxiv_2506_20107

public section

/-- Free semigroup of nonempty lists of natural numbers under concatenation. -/
private structure NEList where
  val : List ℕ
  ne_nil : val ≠ []

private instance : Semigroup NEList where
  mul x y := ⟨x.val ++ y.val, List.append_ne_nil_of_left_ne_nil x.ne_nil y.val⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    change (⟨_, _⟩ : NEList) = ⟨_, _⟩
    congr 1
    exact List.append_assoc _ _ _

private theorem listProd_neList {m : ℕ} (w : List ℕ) (hne : w ≠ []) (hlt : ∀ x ∈ w, x < m) :
    (listProd (fun j : Fin m ↦ (⟨[j.1], List.cons_ne_nil _ _⟩ : NEList)) w hne hlt).val = w := by
  let a : Fin m → NEList := fun j ↦ ⟨[j.1], List.cons_ne_nil _ _⟩
  induction w with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [listProd_singleton a x (hlt x List.mem_cons_self)]
    | cons y ys =>
      have hx : x < m := hlt x List.mem_cons_self
      have hys : ∀ z ∈ y :: ys, z < m := fun z hz ↦ hlt z (List.mem_cons_of_mem _ hz)
      have h1 := listProd_append a (List.cons_ne_nil x []) (List.cons_ne_nil y ys)
        (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst hz; exact hx) hys
      simp only [List.singleton_append] at h1
      change (listProd a (x :: y :: ys) hne hlt).val = x :: y :: ys
      rw [h1, listProd_singleton a x hx]
      have hmul : (a ⟨x, hx⟩ * listProd a (y :: ys) (List.cons_ne_nil y ys) hys).val =
          [x] ++ (listProd a (y :: ys) (List.cons_ne_nil y ys) hys).val := rfl
      rw [hmul, ih (List.cons_ne_nil y ys) hys]
      rfl

private theorem rangeProd_neList {m : ℕ} (l r : ℕ) (hlr : l ≤ r) (hr : r < m) :
    (rangeProd (fun j : Fin m ↦ (⟨[j.1], List.cons_ne_nil _ _⟩ : NEList)) l r hlr hr).val =
      List.range' l (r - l + 1) := by
  rw [rangeProd_eq_listProd]
  exact listProd_neList (m := m) (List.range' l (r - l + 1)) _ _

/-- Recognize whether a list equals `List.range' a (b - a)` with `a < b ≤ m`. -/
private def toInterval (m : ℕ) (w : List ℕ) : Option (ℕ × ℕ) :=
  match w with
  | [] => none
  | a :: _ =>
    if a + w.length ≤ m ∧ w = List.range' a w.length then some (a, a + w.length) else none

private theorem toInterval_eq_some_iff {m : ℕ} {w : List ℕ} {a b : ℕ} :
    toInterval m w = some (a, b) ↔ a < b ∧ b ≤ m ∧ w = List.range' a (b - a) := by
  cases w with
  | nil =>
    simp only [toInterval, reduceCtorEq, false_iff]
    rintro ⟨hab, _, hnil⟩
    have hlen : (0 : ℕ) = b - a := by
      simpa only [List.length_nil, List.length_range'] using congrArg List.length hnil
    omega
  | cons x xs =>
    simp only [toInterval, List.length_cons]
    split_ifs with h
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨by omega, h.1, by simpa only [Nat.add_sub_cancel_left] using h.2⟩
      · rintro ⟨hab, hbm, hreq⟩
        have hx : x = a := by
          have h1 : (x :: xs)[0] = (List.range' a (b - a))[0]'(by simp; omega) := by
            simp only [hreq]
          simpa only [List.getElem_cons_zero, List.getElem_range', Nat.mul_zero,
            Nat.add_zero] using h1
        have hlen : xs.length + 1 = b - a := by
          simpa only [List.length_cons, List.length_range'] using congrArg List.length hreq
        exact ⟨hx, by omega⟩
    · simp only [false_iff]
      rintro ⟨hab, hbm, hreq⟩
      have hx : x = a := by
        have h1 : (x :: xs)[0] = (List.range' a (b - a))[0]'(by simp; omega) := by
          simp only [hreq]
        simpa only [List.getElem_cons_zero, List.getElem_range', Nat.mul_zero,
          Nat.add_zero] using h1
      have hlen : xs.length + 1 = b - a := by
        simpa only [List.length_cons, List.length_range'] using congrArg List.length hreq
      apply h
      exact ⟨by omega, by simpa only [hx, hlen] using hreq⟩

private theorem toInterval_append_split {m a b : ℕ} {u v : List ℕ}
    (hu : u ≠ []) (hv : v ≠ []) (huv : toInterval m (u ++ v) = some (a, b)) :
    let c := a + u.length
    a < c ∧ c < b ∧ toInterval m u = some (a, c) ∧ toInterval m v = some (c, b) := by
  rcases toInterval_eq_some_iff.mp huv with ⟨hab, hbm, heq⟩
  have hlen : u.length + v.length = b - a := by
    simpa only [List.length_append, List.length_range'] using congrArg List.length heq
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
  have hsplit := (List.range'_append (s := a) (m := u.length) (n := v.length) (step := 1)).symm
  rw [show b - a = u.length + v.length by omega, hsplit] at heq
  have hu_eq : u = List.range' a u.length := by
    have ht := congrArg (List.take u.length) heq
    rw [List.take_left, List.take_append, List.take_of_length_le (by simp),
      show u.length - (List.range' a u.length).length = 0 by simp, List.take_zero,
      List.append_nil] at ht
    exact ht
  have hv_eq : v = List.range' (a + u.length) v.length := by
    have hd := congrArg (List.drop u.length) heq
    rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
      show u.length - (List.range' a u.length).length = 0 by simp, List.drop_zero,
      Nat.one_mul] at hd
    exact hd
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact toInterval_eq_some_iff.mpr
      ⟨by omega, by omega, by simpa only [Nat.add_sub_cancel_left] using hu_eq⟩
  · exact toInterval_eq_some_iff.mpr
      ⟨by omega, by omega, by simpa only [show b - (a + u.length) = v.length by omega] using hv_eq⟩

/-- An interval union circuit on `[0, m)`: a finite set `E` of half-open intervals `[a, b)` of
length `≥ 2` (`a + 2 ≤ b ≤ m`) where every `[a, b) ∈ E` is an overlapping/adjacent union of two
strictly shorter intervals `[a, c₁)` and `[c₂, b)` (`a < c₂ ≤ c₁ < b`) that are singletons or in
`E`. -/
@[expose] def IsIntervalCircuit (m : ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, e.1 + 2 ≤ e.2 ∧ e.2 ≤ m ∧
    ∃ c₁ c₂, e.1 < c₂ ∧ c₂ ≤ c₁ ∧ c₁ < e.2 ∧
      (e.1 + 1 = c₁ ∨ (e.1, c₁) ∈ E) ∧ (c₂ + 1 = e.2 ∨ (c₂, e.2) ∈ E)

/-- Any semigroup circuit solving `Q` induces an interval circuit `E` of cardinality at most
`C.numGates` containing `[l_i, r_i + 1)` for every non-singleton query `l_i < r_i`. -/
theorem circuit_to_intervalCircuit {m : ℕ} {Q : ORSPInstance m}
    (C : SemigroupCircuit m m) (hsol : C.Solves Q) :
    ∃ E : Finset (ℕ × ℕ), IsIntervalCircuit m E ∧ E.card ≤ C.numGates ∧
      ∀ i : Fin m, (Q.queries i).1 < (Q.queries i).2 →
        ((Q.queries i).1, (Q.queries i).2 + 1) ∈ E := by
  classical
  let a : Fin m → NEList := fun j ↦ ⟨[j.1], List.cons_ne_nil _ _⟩
  let wireVal : Fin (m + C.numGates) → List ℕ := fun k ↦ (C.eval a k).val
  let gateInt : Fin C.numGates → Option (ℕ × ℕ) := fun g ↦
    match toInterval m (wireVal ⟨m + g.1, by omega⟩) with
    | some (u, v) => if u + 2 ≤ v then some (u, v) else none
    | none => none
  let validGates : Finset (Fin C.numGates) := Finset.univ.filter fun g ↦ (gateInt g).isSome
  let E : Finset (ℕ × ℕ) :=
    validGates.image fun g ↦ (gateInt g).getD (0, 0)
  have hmem_E : ∀ u v, (u, v) ∈ E ↔
      u + 2 ≤ v ∧
        ∃ g : Fin C.numGates, toInterval m (wireVal ⟨m + g.1, by omega⟩) = some (u, v) := by
    intro u v
    simp only [E, validGates, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hsome, hget⟩
      cases hti : toInterval m (wireVal ⟨m + g.1, by omega⟩) with
      | none =>
        dsimp only [gateInt] at hsome
        rw [hti] at hsome
        exact nomatch hsome
      | some p =>
        rcases p with ⟨u', v'⟩
        dsimp only [gateInt] at hsome hget
        rw [hti] at hsome hget
        by_cases hlen : u' + 2 ≤ v'
        · simp only [hlen, ↓reduceIte, Option.getD_some, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl⟩
          exact ⟨hlen, g, hti⟩
        · simp only [hlen, ↓reduceIte, Option.isSome_none] at hsome
          exact nomatch hsome
    · rintro ⟨hlen, g, hti⟩
      refine ⟨g, ?_, ?_⟩
      · dsimp only [gateInt]; rw [hti]; simp only [hlen, ↓reduceIte, Option.isSome_some]
      · dsimp only [gateInt]; rw [hti]; simp only [hlen, ↓reduceIte, Option.getD_some]
  have hwire_to_E : ∀ (k : Fin (m + C.numGates)) (u v : ℕ),
      toInterval m (wireVal k) = some (u, v) → u + 1 = v ∨ (u, v) ∈ E := by
    intro k u v hti
    by_cases hlt : k.1 < m
    · have hk : k = ⟨(⟨k.1, hlt⟩ : Fin m).1, Nat.lt_add_right C.numGates hlt⟩ := Fin.ext rfl
      have hw : wireVal k = [k.1] := by
        dsimp only [wireVal]
        rw [hk, C.eval_input a ⟨k.1, hlt⟩]
      rcases toInterval_eq_some_iff.mp (hw ▸ hti) with ⟨hab, _, hreq⟩
      have hlen : (1 : ℕ) = v - u := by
        simpa only [List.length_singleton, List.length_range'] using congrArg List.length hreq
      exact Or.inl (by omega)
    · rcases toInterval_eq_some_iff.mp hti with ⟨hab, _, _⟩
      by_cases h1 : u + 1 = v
      · exact Or.inl h1
      · right
        rw [hmem_E]
        refine ⟨by omega, ⟨k.1 - m, by omega⟩, ?_⟩
        have hk : (⟨m + (⟨k.1 - m, by omega⟩ : Fin C.numGates).1, by dsimp only; omega⟩ :
            Fin (m + C.numGates)) = k := Fin.ext (by dsimp only; omega)
        rwa [hk]
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    rcases e with ⟨u, v⟩
    rcases (hmem_E u v).mp he with ⟨huv, g, hti⟩
    rcases toInterval_eq_some_iff.mp hti with ⟨_, hvm, _⟩
    refine ⟨huv, hvm, ?_⟩
    have hge := C.eval_gate a g
    let k₁ : Fin (m + C.numGates) := ⟨(C.gates g).1.1, by have := (C.gates g).1.2; omega⟩
    let k₂ : Fin (m + C.numGates) := ⟨(C.gates g).2.1, by have := (C.gates g).2.2; omega⟩
    have hval_eq : wireVal ⟨m + g.1, by omega⟩ = wireVal k₁ ++ wireVal k₂ := by
      simp only [wireVal, hge]; rfl
    rw [hval_eq] at hti
    have hsp := toInterval_append_split (C.eval a k₁).ne_nil (C.eval a k₂).ne_nil hti
    refine ⟨u + (wireVal k₁).length, u + (wireVal k₁).length, hsp.1, le_rfl, hsp.2.1,
      hwire_to_E k₁ _ _ hsp.2.2.1, hwire_to_E k₂ _ _ hsp.2.2.2⟩
  · calc E.card ≤ validGates.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin C.numGates)).card := Finset.card_filter_le _ _
      _ = C.numGates := by simp
  · intro i hlt
    have hsi := hsol NEList a i
    have hw : wireVal (C.outputs i) =
        List.range' (Q.queries i).1 ((Q.queries i).2 - (Q.queries i).1 + 1) := by
      simp only [wireVal, hsi]
      exact rangeProd_neList (Q.queries i).1 (Q.queries i).2 (Q.valid i).1 (Q.valid i).2
    have hti : toInterval m (wireVal (C.outputs i)) =
        some ((Q.queries i).1, (Q.queries i).2 + 1) := by
      rw [hw]
      exact toInterval_eq_some_iff.mpr ⟨by omega, by have := (Q.valid i).2; omega,
        by congr 1; omega⟩
    rcases hwire_to_E (C.outputs i) _ _ hti with h1 | h2
    · omega
    · exact h2

private theorem div_succ_le_of_eq_add_one {a b d : ℕ} (hd : 0 < d) (h : a + 1 = b) :
    b / d ≤ a / d + 1 := by
  have h1 : a < (a / d + 1) * d := by
    have := Nat.lt_mul_of_div_lt (show a / d < a / d + 1 by omega) hd
    linarith
  have h2 := Nat.div_le_div_right (c := d) (show b ≤ (a / d + 1) * d by omega)
  rwa [Nat.mul_div_cancel _ hd] at h2

theorem intervalCircuit_restrict_block {m s : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : IsIntervalCircuit m E) (r : ℕ) :
    let d := s + 1
    let E₀ := E.filter (fun e ↦ e.1 / d = e.2 / d)
    let Er := (E₀.filter (fun e ↦ e.1 / d = r)).image (fun e ↦ (e.1 - r * d, e.2 - r * d))
    IsIntervalCircuit s Er := by
  intro d E₀ Er e he
  simp only [Er, Finset.mem_image, Finset.mem_filter, E₀] at he
  rcases he with ⟨⟨a, b⟩, ⟨⟨habE, hdiv⟩, ha_div⟩, rfl⟩
  dsimp only at hdiv ha_div
  rcases hE (a, b) habE with ⟨hab2, _, c₁, c₂, hac2, hc21, hc1b, hL, hR⟩
  dsimp only at hab2 hac2 hc1b hL hR
  have ha_ge : r * d ≤ a := by
    have := Nat.div_mul_le_self a d; rw [ha_div] at this; exact this
  have hb_lt : b < (r + 1) * d := by
    have hbd : b / d = r := hdiv.symm.trans ha_div
    have := Nat.lt_mul_of_div_lt (show b / d < r + 1 by omega) (by omega : 0 < d)
    linarith
  have hb_le : b ≤ r * d + s := by dsimp only [d] at hb_lt ⊢; nlinarith
  have hc1_div : c₁ / d = r := by
    have h1 : a / d ≤ c₁ / d := Nat.div_le_div_right (by omega)
    have h2 : c₁ / d ≤ b / d := Nat.div_le_div_right (by omega)
    omega
  have hc2_div : c₂ / d = r := by
    have h1 : a / d ≤ c₂ / d := Nat.div_le_div_right (by omega)
    have h2 : c₂ / d ≤ b / d := Nat.div_le_div_right (by omega)
    omega
  refine ⟨by omega, by omega, c₁ - r * d, c₂ - r * d, by omega, by omega, by omega, ?_, ?_⟩
  · rcases hL with h1 | hmem
    · exact Or.inl (by omega)
    · right
      simp only [Er, E₀, Finset.mem_image, Finset.mem_filter]
      exact ⟨(a, c₁), ⟨⟨hmem, by dsimp only; omega⟩, ha_div⟩, rfl⟩
  · rcases hR with h1 | hmem
    · exact Or.inl (by omega)
    · right
      simp only [Er, E₀, Finset.mem_image, Finset.mem_filter]
      exact ⟨(c₂, b), ⟨⟨hmem, by dsimp only; omega⟩, hc2_div⟩, rfl⟩

theorem intervalCircuit_block_sum_le {B s : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : IsIntervalCircuit (B * (s + 1)) E) :
    let d := s + 1
    let E₀ := E.filter (fun e ↦ e.1 / d = e.2 / d)
    ∑ r ∈ Finset.range B,
      ((E₀.filter (fun e ↦ e.1 / d = r)).image (fun e ↦ (e.1 - r * d, e.2 - r * d))).card ≤
      E₀.card := by
  classical
  intro d E₀
  have h1 : ∑ r ∈ Finset.range B,
      ((E₀.filter (fun e ↦ e.1 / d = r)).image (fun e ↦ (e.1 - r * d, e.2 - r * d))).card ≤
      ∑ r ∈ Finset.range B, (E₀.filter (fun e ↦ e.1 / d = r)).card :=
    Finset.sum_le_sum fun r _ ↦ Finset.card_image_le
  have h2 : ∑ r ∈ Finset.range B, (E₀.filter (fun e ↦ e.1 / d = r)).card = E₀.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, he, _⟩; exact he
      · intro he
        refine ⟨e.1 / d, ?_, he, rfl⟩
        rcases hE e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
        have hlt : e.1 < d * B := by dsimp only [d]; nlinarith
        exact Nat.div_lt_of_lt_mul hlt
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  omega

/-- **Coarse Circuit Lemma**: projecting `E₂` under `(a, b) ↦ (a / (s + 1), b / (s + 1))` yields a
valid interval circuit on `[0, B)`. -/
theorem intervalCircuit_coarse {B s : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : IsIntervalCircuit (B * (s + 1)) E) :
    let d := s + 1
    let E₂ := E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)
    IsIntervalCircuit B (E₂.image (fun e ↦ (e.1 / d, e.2 / d))) := by
  classical
  intro d E₂ J hJ
  rcases J with ⟨u, v⟩
  let fiber := E₂.filter (fun e ↦ e.1 / d = u ∧ e.2 / d = v)
  have hfib_ne : fiber.Nonempty := by
    simp only [Finset.mem_image] at hJ
    rcases hJ with ⟨e, he, hJe⟩
    injection hJe with hu hv
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hu, hv⟩⟩
  rcases Finset.exists_min_image fiber (fun e ↦ e.2 - e.1) hfib_ne with ⟨e, he_fib, hmin⟩
  rcases Finset.mem_filter.mp he_fib with ⟨he2, hu_eq, hv_eq⟩
  rcases Finset.mem_filter.mp he2 with ⟨heE, hdiv2⟩
  rcases hE e heE with ⟨hab2, hb_le, c₁, c₂, hac2, hc21, hc1b, hL, hR⟩
  have hv_le_B : v ≤ B := by
    rw [← hv_eq]
    have := Nat.div_le_div_right (c := d) hb_le
    rwa [Nat.mul_div_cancel B (by omega : 0 < d)] at this
  have hmono1 : u ≤ c₂ / d := by rw [← hu_eq]; exact Nat.div_le_div_right (by omega)
  have hmono2 : c₂ / d ≤ c₁ / d := Nat.div_le_div_right hc21
  have hmono3 : c₁ / d ≤ v := by rw [← hv_eq]; exact Nat.div_le_div_right (by omega)
  have hc2_gt : u < c₂ / d := by
    by_contra hle
    have hc2_eq : c₂ / d = u := by omega
    have hR_mem : (c₂, e.2) ∈ E := by
      rcases hR with h1 | hmem
      · have := div_succ_le_of_eq_add_one (d := d) (by omega) h1; omega
      · exact hmem
    have hR_fib : (c₂, e.2) ∈ fiber :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hR_mem, by dsimp only; omega⟩, hc2_eq, hv_eq⟩
    have := hmin (c₂, e.2) hR_fib
    omega
  have hc1_lt : c₁ / d < v := by
    by_contra hge
    have hc1_eq : c₁ / d = v := by omega
    have hL_mem : (e.1, c₁) ∈ E := by
      rcases hL with h1 | hmem
      · have := div_succ_le_of_eq_add_one (d := d) (by omega) h1; omega
      · exact hmem
    have hL_fib : (e.1, c₁) ∈ fiber :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hL_mem, by dsimp only; omega⟩, hu_eq, hc1_eq⟩
    have := hmin (e.1, c₁) hL_fib
    omega
  refine ⟨by omega, hv_le_B, c₁ / d, c₂ / d, hc2_gt, hmono2, hc1_lt, ?_, ?_⟩
  · by_cases h1 : u + 1 = c₁ / d
    · exact Or.inl h1
    · right
      have hL_mem : (e.1, c₁) ∈ E := by
        rcases hL with hEq | hmem
        · have := div_succ_le_of_eq_add_one (d := d) (by omega) hEq; omega
        · exact hmem
      exact Finset.mem_image.mpr
        ⟨(e.1, c₁), Finset.mem_filter.mpr ⟨hL_mem, by dsimp only; omega⟩, Prod.ext hu_eq rfl⟩
  · by_cases h1 : c₂ / d + 1 = v
    · exact Or.inl h1
    · right
      have hR_mem : (c₂, e.2) ∈ E := by
        rcases hR with hEq | hmem
        · have := div_succ_le_of_eq_add_one (d := d) (by omega) hEq; omega
        · exact hmem
      exact Finset.mem_image.mpr
        ⟨(c₂, e.2), Finset.mem_filter.mpr ⟨hR_mem, by dsimp only; omega⟩, Prod.ext rfl hv_eq⟩

/-- **Surplus Lemma**: if `A` is a set of non-separator left endpoints (`a % (s + 1) < s`) each
starting some interval in `E₂`, then `A.card + E_bar.card ≤ E₂.card + E₁.card`. -/
theorem intervalCircuit_surplus {B s : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : IsIntervalCircuit (B * (s + 1)) E) (A : Finset ℕ)
    (hmod : ∀ a ∈ A, a % (s + 1) < s)
    (hhas : ∀ a ∈ A, ∃ b, (a, b) ∈ E.filter (fun e ↦ e.1 / (s + 1) + 2 ≤ e.2 / (s + 1))) :
    let d := s + 1
    let E₁ := E.filter (fun e ↦ e.2 / d = e.1 / d + 1)
    let E₂ := E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)
    A.card + (E₂.image (fun e ↦ (e.1 / d, e.2 / d))).card ≤ E₂.card + E₁.card := by
  classical
  intro d E₁ E₂
  let E_bar := E₂.image (fun e ↦ (e.1 / d, e.2 / d))
  let A₁ := A.filter (fun a ↦ ∃ b, (a, b) ∈ E₁)
  let A₂ := A \ A₁
  have hA_split : A.card = A₁.card + A₂.card := by
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_sdiff
    have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hA1_le : A₁.card ≤ E₁.card := by
    have hsub : A₁ ⊆ E₁.image Prod.fst := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨b, hb⟩
      exact Finset.mem_image.mpr ⟨(a, b), hb, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hA2_witness : ∀ a ∈ A₂,
      ∃ b, (a, b) ∈ E₂ ∧ ∃ c₂, a < c₂ ∧ (c₂, b) ∈ E₂ ∧ c₂ / d = a / d := by
    intro a ha2
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha2).1
    have hnotA1 : a ∉ A₁ := (Finset.mem_sdiff.mp ha2).2
    let Sa := E₂.filter (fun e ↦ e.1 = a)
    have hSa_ne : Sa.Nonempty := by
      rcases hhas a haA with ⟨b, hb⟩
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    rcases Finset.exists_min_image Sa Prod.snd hSa_ne with ⟨e, heSa, hmin⟩
    rcases Finset.mem_filter.mp heSa with ⟨he2, he1_eq⟩
    rcases Finset.mem_filter.mp he2 with ⟨heE, hdiv2⟩
    rcases e with ⟨a', b⟩
    dsimp only at he1_eq hdiv2
    subst he1_eq
    rcases hE (a', b) heE with ⟨_, _, c₁, c₂, hac2, hc21, hc1b, hL, hR⟩
    dsimp only at hac2 hc1b hL hR
    have hc1_le : c₁ / d ≤ a' / d + 1 := by
      by_contra hgt
      have hL_mem : (a', c₁) ∈ E := by
        rcases hL with h1 | hmem
        · have := div_succ_le_of_eq_add_one (d := d) (by omega) h1; omega
        · exact hmem
      have hL_Sa : (a', c₁) ∈ Sa :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hL_mem, by dsimp only; omega⟩, rfl⟩
      have := hmin (a', c₁) hL_Sa
      omega
    have hc1_ne : c₁ / d ≠ a' / d + 1 := by
      intro heq
      have hmod_a := hmod a' haA
      have ha1_lt : a' + 1 < c₁ := by
        have h1 := Nat.div_add_mod a' d
        have h2 := Nat.div_mul_le_self c₁ d
        rw [heq] at h2
        dsimp only [d] at h1 h2 hmod_a ⊢
        nlinarith
      have hL_mem : (a', c₁) ∈ E := by
        rcases hL with h1 | hmem
        · omega
        · exact hmem
      have hL_E1 : (a', c₁) ∈ E₁ := Finset.mem_filter.mpr ⟨hL_mem, heq⟩
      exact hnotA1 (Finset.mem_filter.mpr ⟨haA, ⟨c₁, hL_E1⟩⟩)
    have hc1_eq : c₁ / d = a' / d := by
      have : a' / d ≤ c₁ / d := Nat.div_le_div_right (by omega)
      omega
    have hc2_eq : c₂ / d = a' / d := by
      have h1 : a' / d ≤ c₂ / d := Nat.div_le_div_right (by omega)
      have h2 : c₂ / d ≤ c₁ / d := Nat.div_le_div_right hc21
      omega
    have hR_mem : (c₂, b) ∈ E := by
      rcases hR with h1 | hmem
      · have := div_succ_le_of_eq_add_one (d := d) (by omega) h1; omega
      · exact hmem
    exact ⟨b, he2, c₂, hac2, Finset.mem_filter.mpr ⟨hR_mem, by dsimp only; omega⟩, hc2_eq⟩
  let bOf : ℕ → ℕ := fun a ↦ if h : a ∈ A₂ then (hA2_witness a h).choose else 0
  have hbOf_mem : ∀ a ∈ A₂, (a, bOf a) ∈ E₂ := fun a ha ↦ by
    simp only [bOf, ha, ↓reduceDIte]; exact (hA2_witness a ha).choose_spec.1
  have hbOf_sib : ∀ a ∈ A₂, ∃ c₂, a < c₂ ∧ (c₂, bOf a) ∈ E₂ ∧ c₂ / d = a / d := fun a ha ↦ by
    simp only [bOf, ha, ↓reduceDIte]; exact (hA2_witness a ha).choose_spec.2
  let JOf : ℕ → ℕ × ℕ := fun a ↦ (a / d, bOf a / d)
  have hJOf_mem : ∀ a ∈ A₂, JOf a ∈ E_bar := fun a ha ↦
    Finset.mem_image.mpr ⟨(a, bOf a), hbOf_mem a ha, rfl⟩
  have hfib_bound : ∀ J ∈ E_bar,
      (A₂.filter (fun a ↦ JOf a = J)).card + 1 ≤
        (E₂.filter (fun e ↦ (e.1 / d, e.2 / d) = J)).card := by
    intro J hJ
    let A2J := A₂.filter (fun a ↦ JOf a = J)
    let E2J := E₂.filter (fun e ↦ (e.1 / d, e.2 / d) = J)
    by_cases hne : A2J.Nonempty
    · let amax := A2J.max' hne
      have hamax_in : amax ∈ A2J := Finset.max'_mem A2J hne
      have hamax_A2 : amax ∈ A₂ := (Finset.mem_filter.mp hamax_in).1
      have hamax_J : JOf amax = J := (Finset.mem_filter.mp hamax_in).2
      rcases hbOf_sib amax hamax_A2 with ⟨c₂, hc2_gt, hc2_E2, hc2_div⟩
      let img := A2J.image (fun a ↦ (a, bOf a))
      have himg_card : img.card = A2J.card :=
        Finset.card_image_of_injective A2J fun a₁ a₂ h ↦ congrArg Prod.fst h
      have himg_sub : img ⊆ E2J := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
        rcases Finset.mem_filter.mp ha with ⟨ha2, haJ⟩
        exact Finset.mem_filter.mpr ⟨hbOf_mem a ha2, haJ⟩
      have hextra_in : (c₂, bOf amax) ∈ E2J := by
        refine Finset.mem_filter.mpr ⟨hc2_E2, ?_⟩
        rw [← hamax_J]; exact Prod.ext hc2_div rfl
      have hextra_not : (c₂, bOf amax) ∉ img := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a, ha, heq⟩
        have hca : a = c₂ := congrArg Prod.fst heq
        have hle : a ≤ amax := Finset.le_max' A2J a ha
        omega
      have hsub : insert (c₂, bOf amax) img ⊆ E2J := Finset.insert_subset hextra_in himg_sub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hextra_not, himg_card] at hcard
      exact hcard
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [A2J] at hne
      rw [hne, Finset.card_empty, Nat.zero_add]
      rcases Finset.mem_image.mp hJ with ⟨e, he, hJe⟩
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hJe⟩⟩
  have hsum_A2 : ∑ J ∈ E_bar, (A₂.filter (fun a ↦ JOf a = J)).card = A₂.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨JOf a, hJOf_mem a ha, ha, rfl⟩⟩
    · intro J₁ _ J₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum_E2 : ∑ J ∈ E_bar, (E₂.filter (fun e ↦ (e.1 / d, e.2 / d) = J)).card = E₂.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he,
        fun he ↦ ⟨(e.1 / d, e.2 / d), Finset.mem_image.mpr ⟨e, he, rfl⟩, he, rfl⟩⟩
    · intro J₁ _ J₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum := Finset.sum_le_sum hfib_bound
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), mul_one, hsum_A2,
    hsum_E2] at hsum
  dsimp only [E_bar] at hsum
  omega

/-- Partition identity `E.card = E₀.card + E₁.card + E₂.card` for any interval circuit `E`. -/
theorem intervalCircuit_partition_card {m d : ℕ} {E : Finset (ℕ × ℕ)}
    (hE : IsIntervalCircuit m E) :
    E.card =
      (E.filter (fun e ↦ e.1 / d = e.2 / d)).card +
      (E.filter (fun e ↦ e.2 / d = e.1 / d + 1)).card +
      (E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)).card := by
  classical
  let E₀ := E.filter (fun e ↦ e.1 / d = e.2 / d)
  let E₁ := E.filter (fun e ↦ e.2 / d = e.1 / d + 1)
  let E₂ := E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)
  have h01 : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have h01_2 : Disjoint (E₀ ∪ E₁) E₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
    rw [Finset.mem_filter] at h2
    rcases h1 with h1 | h1 <;> omega
  have hunion : (E₀ ∪ E₁) ∪ E₂ = E := by
    ext e
    simp only [E₀, E₁, E₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro he
      have hab : e.1 < e.2 := by have := (hE e he).1; omega
      have hle : e.1 / d ≤ e.2 / d := Nat.div_le_div_right (le_of_lt hab)
      by_cases h0 : e.1 / d = e.2 / d
      · exact Or.inl (Or.inl ⟨he, h0⟩)
      · by_cases h1 : e.2 / d = e.1 / d + 1
        · exact Or.inl (Or.inr ⟨he, h1⟩)
        · exact Or.inr ⟨he, by omega⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint h01_2, Finset.card_union_of_disjoint h01]

end

end Papers.arxiv_2506_20107

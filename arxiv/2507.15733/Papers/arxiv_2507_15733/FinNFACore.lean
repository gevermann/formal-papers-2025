module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2507_15733.PrimrecTools
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Core Computable Finite-State NFAs (`FinNFA`)

This module defines the `Primcodable` concrete NFA representation `FinNFA`, bridges it to Mathlib's
`NFA` and `Language.IsRegular`, and proves correctness and primitive recursiveness for bitmask/BFS
primitives and basic closure operations (`empty`, `nil`, `singleton`, `allBelow`, `word`, `union`,
`bigUnion`, `inter`, `reverse`, `mapAlpha`, `preimageAlpha`).
-/

public section

namespace Papers.arxiv_2507_15733
/-- A concrete finite-state NFA with states `{0, ..., numStates - 1}` and `ℕ`-labeled transitions.
-/
@[ext]
structure FinNFA where
  /-- Number of states (valid states satisfy `q < numStates`). -/
  numStates : ℕ
  /-- Initial state list. -/
  init : List ℕ
  /-- Transition list `(src, sym, dst)`. -/
  trans : List (ℕ × ℕ × ℕ)
  /-- Accepting state list. -/
  accept : List ℕ
  deriving DecidableEq

namespace FinNFA

/-- Equivalence between `FinNFA` and nested products/lists for `Primcodable`. -/
def equivProd : FinNFA ≃ ℕ × List ℕ × List (ℕ × ℕ × ℕ) × List ℕ where
  toFun A := (A.numStates, A.init, A.trans, A.accept)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinNFA : Primcodable FinNFA :=
  Primcodable.ofEquiv _ equivProd

/-- One-step transition relation of `A : FinNFA`. -/
def Step (A : FinNFA) (p a q : ℕ) : Prop :=
  p < A.numStates ∧ q < A.numStates ∧ (p, a, q) ∈ A.trans

/-- Multi-step reachability `p --w--> q` in `A : FinNFA`. -/
def Reach (A : FinNFA) : ℕ → List ℕ → ℕ → Prop
  | p, [], q => p < A.numStates ∧ p = q
  | p, a :: w, q => ∃ r, A.Step p a r ∧ A.Reach r w q

/-- The word language `L(A) ⊆ ℕ*` accepted by `A : FinNFA`. -/
def accepts (A : FinNFA) : Language ℕ :=
  {w | ∃ p ∈ A.init, ∃ q ∈ A.accept, A.Reach p w q}

/-- Characterization of `Step`. -/
theorem step_iff {A : FinNFA} {p a q : ℕ} :
    A.Step p a q ↔ p < A.numStates ∧ q < A.numStates ∧ (p, a, q) ∈ A.trans := by rfl

/-- `Reach` on the empty word. -/
@[simp]
theorem reach_nil {A : FinNFA} {p q : ℕ} : A.Reach p [] q ↔ p < A.numStates ∧ p = q := by rfl

/-- `Reach` on `a :: w`. -/
@[simp]
theorem reach_cons {A : FinNFA} {p a q : ℕ} {w : List ℕ} :
    A.Reach p (a :: w) q ↔ ∃ r, A.Step p a r ∧ A.Reach r w q := by rfl

/-- Endpoints of a `Reach` path are valid states `< A.numStates`. -/
theorem Reach.lt_left {A : FinNFA} {p q : ℕ} {w : List ℕ} (h : A.Reach p w q) :
    p < A.numStates := by
  cases w with
  | nil => exact h.1
  | cons a ws =>
    obtain ⟨_, hs, _⟩ := h
    exact hs.1

/-- Endpoints of a `Reach` path are valid states `< A.numStates`. -/
theorem Reach.lt_right {A : FinNFA} {p q : ℕ} {w : List ℕ} (h : A.Reach p w q) :
    q < A.numStates := by
  induction w generalizing p with
  | nil => exact h.2 ▸ h.1
  | cons a ws ih =>
    obtain ⟨r, _, hr⟩ := h
    exact ih hr

/-- `Reach` splits over word concatenation `u ++ v`. -/
theorem reach_append {A : FinNFA} {p q : ℕ} {u v : List ℕ} :
    A.Reach p (u ++ v) q ↔ ∃ r, A.Reach p u r ∧ A.Reach r v q := by
  induction u generalizing p with
  | nil =>
    simp only [List.nil_append, reach_nil]
    constructor
    · intro h; exact ⟨p, ⟨h.lt_left, rfl⟩, h⟩
    · rintro ⟨_, ⟨_, rfl⟩, h⟩; exact h
  | cons a us ih =>
    simp only [List.cons_append, reach_cons]
    constructor
    · rintro ⟨r₁, hs, hr⟩
      obtain ⟨r₂, h1, h2⟩ := ih.mp hr
      exact ⟨r₂, ⟨r₁, hs, h1⟩, h2⟩
    · rintro ⟨r₂, ⟨r₁, hs, h1⟩, h2⟩
      exact ⟨r₁, hs, ih.mpr ⟨r₂, h1, h2⟩⟩

/-- Membership in `A.accepts`. -/
theorem mem_accepts {A : FinNFA} {w : List ℕ} :
    w ∈ A.accepts ↔ ∃ p ∈ A.init, ∃ q ∈ A.accept, A.Reach p w q := by rfl

/-! ### Bridge to Mathlib `NFA` and `Language.IsRegular` -/

/-- Conversion of a `FinNFA` to a Mathlib `NFA ℕ (Fin A.numStates)`. -/
def toMathlibNFA (A : FinNFA) : NFA ℕ (Fin A.numStates) where
  step q a := {r | (q.val, a, r.val) ∈ A.trans}
  start := {q | q.val ∈ A.init}
  accept := {q | q.val ∈ A.accept}

private theorem evalFrom_toMathlibNFA (A : FinNFA) (p q : Fin A.numStates) (w : List ℕ) :
    q ∈ A.toMathlibNFA.evalFrom {p} w ↔ A.Reach p.val w q.val := by
  induction w generalizing p with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, reach_nil, p.isLt, true_and]
    exact ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩
  | cons a ws ih =>
    rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨r, hr, hreach⟩
      simp only [NFA.stepSet_singleton, toMathlibNFA, Set.mem_ofPred_eq] at hr
      exact ⟨r.val, ⟨p.isLt, r.isLt, hr⟩, (ih r).mp hreach⟩
    · rintro ⟨r, ⟨_, hrlt, htr⟩, hreach⟩
      refine ⟨⟨r, hrlt⟩, ?_, (ih ⟨r, hrlt⟩).mpr hreach⟩
      simpa [NFA.stepSet_singleton, toMathlibNFA] using htr

/-- `A.toMathlibNFA` accepts the exact same language as `A`. -/
theorem toMathlibNFA_accepts (A : FinNFA) : A.toMathlibNFA.accepts = A.accepts := by
  ext w
  rw [NFA.mem_accepts, mem_accepts]
  constructor
  · rintro ⟨q, hq, hreach⟩
    rw [NFA.mem_evalFrom_iff_exists] at hreach
    obtain ⟨p, hp, hreach⟩ := hreach
    exact ⟨p.val, hp, q.val, hq, (evalFrom_toMathlibNFA A p q w).mp hreach⟩
  · rintro ⟨p, hp, q, hq, hreach⟩
    refine ⟨⟨q, hreach.lt_right⟩, hq, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨⟨p, hreach.lt_left⟩, hp,
      (evalFrom_toMathlibNFA A ⟨p, hreach.lt_left⟩ ⟨q, hreach.lt_right⟩ w).mpr hreach⟩

/-- Every `FinNFA` accepts a regular language in Mathlib's `Language.IsRegular`. -/
theorem isRegular_accepts (A : FinNFA) : A.accepts.IsRegular := by
  refine ⟨Set (Fin A.numStates), inferInstance, A.toMathlibNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, A.toMathlibNFA_accepts]

/-- Preimage of `A.accepts` under any symbol encoding `f : α → ℕ` is regular. -/
theorem isRegular_comap {α : Type*} (A : FinNFA) (f : α → ℕ) :
    Language.IsRegular (List.map f ⁻¹' A.accepts) := by
  refine ⟨Set (Fin A.numStates), inferInstance, A.toMathlibNFA.toDFA.comap f, ?_⟩
  rw [DFA.accepts_comap, NFA.toDFA_correct, A.toMathlibNFA_accepts]

/-- Every regular language over a finite alphabet `α` (with encoding `enc : α ↪ ℕ`) is accepted
by some `FinNFA`. -/
theorem exists_finNFA_of_isRegular {α : Type*} [Finite α] (enc : α ↪ ℕ)
    {L : Language α} (hL : L.IsRegular) :
    ∃ A : FinNFA, ∀ w : List α, w ∈ L ↔ w.map enc ∈ A.accepts := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨σ, hfin, M, hM⟩ := hL
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let transList : List (ℕ × ℕ × ℕ) :=
    (Finset.univ.toList (α := σ)).flatMap fun s =>
      (Finset.univ.toList (α := α)).map fun a =>
        ((e s).val, enc a, (e (M.step s a)).val)
  let accList : List ℕ :=
    ((Finset.univ.toList (α := σ)).filter (fun s => decide (s ∈ M.accept))).map fun s => (e s).val
  let A : FinNFA := ⟨Fintype.card σ, [(e M.start).val], transList, accList⟩
  have hreach : ∀ (s : σ) (w : List α) (q : ℕ),
      A.Reach (e s).val (w.map enc) q ↔ q = (e (M.evalFrom s w)).val := by
    intro s w
    induction w generalizing s with
    | nil =>
      intro q
      simp [A, eq_comm]
    | cons a ws ih =>
      intro q
      simp only [List.map_cons, reach_cons, DFA.evalFrom_cons]
      constructor
      · rintro ⟨r, ⟨_, hrlt, htr⟩, hrw⟩
        simp only [A, transList, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and] at htr
        obtain ⟨s', a', heq⟩ := htr
        have hs' : s' = s := e.injective (Fin.ext (Prod.mk.inj heq).1)
        have ha' : a' = a := enc.injective (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hr : r = (e (M.step s a)).val := by
          subst hs'; subst ha'
          exact (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        subst hr
        exact (ih (M.step s a) q).mp hrw
      · intro hq
        refine ⟨(e (M.step s a)).val, ⟨(e s).isLt, (e (M.step s a)).isLt, ?_⟩,
          (ih (M.step s a) q).mpr hq⟩
        simp only [A, transList, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact ⟨s, a, rfl⟩
  refine ⟨A, fun w => ?_⟩
  rw [← hM, DFA.mem_accepts, mem_accepts]
  constructor
  · intro hw
    refine ⟨(e M.start).val, by simp [A], (e (M.eval w)).val, ?_, (hreach M.start w _).mpr rfl⟩
    simp only [A, accList, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq]
    exact ⟨M.eval w, hw, rfl⟩
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [A, List.mem_singleton] at hp
    subst hp
    have hq_eq := (hreach M.start w q).mp hr
    subst hq_eq
    simp only [A, accList, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq] at hq
    obtain ⟨s, hs, hse⟩ := hq
    have : s = M.eval w := e.injective (Fin.ext hse)
    exact this ▸ hs

/-! ### Bitmask and BFS Reachability Primitives (Elementary & `Primrec`) -/

/-- Test whether bit `q` of natural number `m` is `1`. -/
def bitAt (m q : ℕ) : Bool := (m / 2 ^ q) % 2 == 1

/-- Build the `n`-bit mask whose `q`-th bit (`q < n`) is `p q`. -/
def maskOfPred : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p => maskOfPred n p + if p n then 2 ^ n else 0

/-- `maskOfPred n p < 2 ^ n`. -/
theorem maskOfPred_lt (n : ℕ) (p : ℕ → Bool) : maskOfPred n p < 2 ^ n := by
  induction n with
  | zero => simp [maskOfPred]
  | succ n ih =>
    simp only [maskOfPred, pow_succ]
    split_ifs <;> omega

/-- Exact bit specification of `maskOfPred`. -/
theorem bitAt_maskOfPred (n : ℕ) (p : ℕ → Bool) (q : ℕ) :
    bitAt (maskOfPred n p) q = (decide (q < n) && p q) := by
  induction n with
  | zero => simp [maskOfPred, bitAt]
  | succ n ih =>
    simp only [maskOfPred]
    by_cases hqn : q < n
    · have hpow : 2 ^ n = 2 ^ q * (2 * 2 ^ (n - q - 1)) := by
        have h1 : n = q + 1 + (n - q - 1) := by omega
        conv_lhs => rw [h1, pow_add, pow_add, pow_one, mul_assoc]
      have hdiv : (maskOfPred n p + if p n then 2 ^ n else 0) / 2 ^ q =
          maskOfPred n p / 2 ^ q + if p n then 2 * 2 ^ (n - q - 1) else 0 := by
        split_ifs
        · rw [hpow, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity))]
        · simp
      have hmod : (maskOfPred n p + if p n then 2 ^ n else 0) / 2 ^ q % 2 =
          maskOfPred n p / 2 ^ q % 2 := by
        rw [hdiv]
        split_ifs
        · rw [Nat.add_mul_mod_self_left]
        · simp
      have hqlt : q < n + 1 := Nat.lt_succ_of_lt hqn
      simpa [bitAt, hmod, hqn, hqlt] using ih
    · by_cases hqe : q = n
      · subst hqe
        have hlt := maskOfPred_lt q p
        have hdiv : (maskOfPred q p + if p q then 2 ^ q else 0) / 2 ^ q =
            if p q then 1 else 0 := by
          split_ifs
          · rw [Nat.add_div_right _ (Nat.pos_of_ne_zero (by positivity)),
              Nat.div_eq_of_lt hlt, Nat.zero_add]
          · simp [Nat.div_eq_of_lt hlt]
        simp only [bitAt, hdiv, Nat.lt_succ_self, decide_true, Bool.true_and]
        cases p q <;> rfl
      · have hgt : n + 1 ≤ q := by omega
        have hlt : maskOfPred n p + (if p n then 2 ^ n else 0) < 2 ^ q := by
          have h1 : maskOfPred n p + (if p n then 2 ^ n else 0) < 2 ^ (n + 1) :=
            maskOfPred_lt (n + 1) p
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hgt)
        have hnot : ¬ (q < n + 1) := by omega
        simp [bitAt, Nat.div_eq_of_lt hlt, hnot]

/-- Every bit of `0` is `false`. -/
@[simp]
theorem bitAt_zero (q : ℕ) : bitAt 0 q = false := by
  simp [bitAt]

/-- Two natural numbers `< 2 ^ n` with identical bits `< n` are equal. -/
theorem eq_of_bitAt_eq {n m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ n) (h₂ : m₂ < 2 ^ n)
    (h : ∀ i < n, bitAt m₁ i = bitAt m₂ i) : m₁ = m₂ := by
  induction n generalizing m₁ m₂ with
  | zero => simp at h₁ h₂; omega
  | succ n ih =>
    have hd₁ : m₁ / 2 < 2 ^ n := by rw [pow_succ'] at h₁; omega
    have hd₂ : m₂ / 2 < 2 ^ n := by rw [pow_succ'] at h₂; omega
    have hdiv : m₁ / 2 = m₂ / 2 := by
      apply ih hd₁ hd₂
      intro i hi
      have hbi := h (i + 1) (Nat.succ_lt_succ hi)
      simpa [bitAt, Nat.div_div_eq_div_mul, pow_succ'] using hbi
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [bitAt, pow_zero, Nat.div_one] at h0
    have hmod : m₁ % 2 = m₂ % 2 := by
      have hm₁ : m₁ % 2 < 2 := Nat.mod_lt _ (by omega)
      have hm₂ : m₂ % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h1 : m₁ % 2 = 1 <;> by_cases h2 : m₂ % 2 = 1
      · omega
      · simp_all
      · simp_all
      · omega
    omega

/-- One BFS expansion step along directed edges `edges`. -/
def bfsStep (edges : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  S ++ (edges.filter (fun e => S.any (fun x => decide (x = e.1)))).map Prod.snd

/-- `k`-step BFS expansion from seed list `S` along `edges`. -/
def bfsReach (k : ℕ) (edges : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  Nat.rec S (fun _ acc => bfsStep edges acc) k

private theorem mem_bfsStep {edges : List (ℕ × ℕ)} {S : List ℕ} {q : ℕ} :
    q ∈ bfsStep edges S ↔ q ∈ S ∨ ∃ p ∈ S, (p, q) ∈ edges := by
  simp only [bfsStep, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (hq | ⟨⟨p, r⟩, ⟨he, x, hx, hxp⟩, hrq⟩)
    · exact Or.inl hq
    · subst hxp; subst hrq; exact Or.inr ⟨x, hx, he⟩
  · rintro (hq | ⟨p, hp, he⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨(p, q), ⟨he, p, hp, rfl⟩, rfl⟩

private theorem mem_bfsReach_sound {k : ℕ} {edges : List (ℕ × ℕ)} {S : List ℕ} {q : ℕ}
    (hq : q ∈ bfsReach k edges S) :
    ∃ p ∈ S, Relation.ReflTransGen (fun u v => (u, v) ∈ edges) p q := by
  induction k generalizing q with
  | zero => exact ⟨q, hq, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    rw [bfsReach] at hq
    rcases mem_bfsStep.mp hq with hq' | ⟨r, hr, hre⟩
    · exact ih hq'
    · obtain ⟨p, hp, hpr⟩ := ih hr
      exact ⟨p, hp, hpr.tail hre⟩

private theorem mem_bfsReach_of_path {edges : List (ℕ × ℕ)} {S : List ℕ} :
    ∀ {k : ℕ} {p q : ℕ}, p ∈ S →
      Relation.ReflTransGen (fun u v => (u, v) ∈ edges) p q →
      (∀ u v, (u, v) ∈ edges → u < k ∧ v < k) →
      q ∈ bfsReach k edges S := by
  intro k p q hp hpath hbound
  have hmono : ∀ (r x : ℕ), x ∈ bfsReach r edges S → x ∈ bfsReach (r + 1) edges S := fun _ _ hx =>
    mem_bfsStep.mpr (Or.inl hx)
  have hmono_le : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ x, x ∈ bfsReach r₁ edges S →
      x ∈ bfsReach r₂ edges S := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x hx => hmono _ x (ih x hx)
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨u, hpu, huq⟩
  · exact hmono_le (Nat.zero_le k) p hp
  have hp_lt : p < k := (hbound p u hpu).1
  have hq_lt : q < k := by
    rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨v, _, hvq⟩
    · exact hp_lt
    · exact (hbound v q hvq).2
  let T : ℕ → Finset ℕ := fun t => (Finset.range k).filter (fun x => x ∈ bfsReach t edges S)
  have hT_sub : ∀ t, T t ⊆ T (t + 1) := fun t x hx => by
    simp only [T, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hmono t x hx.2⟩
  by_cases hstab : ∃ t < k, T t = T (t + 1)
  · obtain ⟨t, htk, heq⟩ := hstab
    have hclosed : ∀ x y, x ∈ T t → (x, y) ∈ edges → y ∈ T t := by
      intro x y hx hxy
      rw [heq]
      simp only [T, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨(hbound x y hxy).2, mem_bfsStep.mpr (Or.inr ⟨x, hx.2, hxy⟩)⟩
    have hpT : p ∈ T t := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨hp_lt, hmono_le (Nat.zero_le t) p hp⟩
    have hqT : q ∈ T t := by
      clear hpu huq hq_lt
      induction hpath with
      | refl => exact hpT
      | @tail b c _ hbc ih => exact hclosed b c ih hbc
    have hqTk : q ∈ bfsReach t edges S := (Finset.mem_filter.mp hqT).2
    exact hmono_le (Nat.le_of_lt htk) q hqTk
  · push Not at hstab
    have hcard : ∀ t ≤ k, t ≤ (T t).card := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro htk
        have hlt : (T t).card < (T (t + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub t, hstab t (by omega)⟩)
        have := ih (by omega)
        omega
    have hfull : T k = Finset.range k := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      rw [Finset.card_range]
      exact hcard k le_rfl
    have hqT : q ∈ T k := hfull ▸ Finset.mem_range.mpr hq_lt
    exact (Finset.mem_filter.mp hqT).2

/-- Exact specification of `bfsReach` on graphs with vertices `< k`. -/
theorem mem_bfsReach_iff {k : ℕ} {edges : List (ℕ × ℕ)} {S : List ℕ} {q : ℕ}
    (hbound : ∀ u v, (u, v) ∈ edges → u < k ∧ v < k) :
    q ∈ bfsReach k edges S ↔
      ∃ p ∈ S, Relation.ReflTransGen (fun u v => (u, v) ∈ edges) p q :=
  ⟨mem_bfsReach_sound, fun ⟨_, hp, hpath⟩ => mem_bfsReach_of_path hp hpath hbound⟩

/-! ### Effective Closure Operations on `FinNFA` -/

/-- Valid initial states (`< A.numStates`). -/
def validInit (A : FinNFA) : List ℕ :=
  A.init.filter (fun q => decide (q < A.numStates))

/-- Valid accepting states (`< A.numStates`). -/
def validAccept (A : FinNFA) : List ℕ :=
  A.accept.filter (fun q => decide (q < A.numStates))

/-- Valid transitions (both endpoints `< A.numStates`). -/
def validTrans (A : FinNFA) : List (ℕ × ℕ × ℕ) :=
  A.trans.filter (fun t => decide (t.1 < A.numStates) && decide (t.2.2 < A.numStates))

/-- Empty NFA accepting `∅`. -/
def empty : FinNFA := ⟨0, [], [], []⟩

/-- Single-state NFA accepting `{[]}`. -/
def nil : FinNFA := ⟨1, [0], [], [0]⟩

/-- Two-state NFA accepting `{[a]}`. -/
def singleton (a : ℕ) : FinNFA := ⟨2, [0], [(0, a, 1)], [1]⟩

/-- Single-state NFA accepting all words over `{0, ..., K - 1}`. -/
def allBelow (K : ℕ) : FinNFA :=
  ⟨1, [0], (List.range K).map (fun a => (0, a, 0)), [0]⟩

/-- NFA accepting a single fixed word `{w}`. -/
def word (w : List ℕ) : FinNFA :=
  ⟨w.length + 1, [0],
    (List.range w.length).map (fun i => (i, w.getD i 0, i + 1)),
    [w.length]⟩

/-- Disjoint union `A ∪ B` accepting `A.accepts + B.accepts`. -/
def union (A B : FinNFA) : FinNFA :=
  ⟨A.numStates + B.numStates,
    A.validInit ++ B.validInit.map (· + A.numStates),
    A.validTrans ++ B.validTrans.map (fun t => (t.1 + A.numStates, t.2.1, t.2.2 + A.numStates)),
    A.validAccept ++ B.validAccept.map (· + A.numStates)⟩

/-- Finite union of a list of `FinNFA`s. -/
def bigUnion (As : List FinNFA) : FinNFA :=
  As.foldr union empty

/-- Product NFA `A ∩ B` accepting `A.accepts ⊓ B.accepts`. -/
def inter (A B : FinNFA) : FinNFA :=
  ⟨A.numStates * B.numStates,
    A.validInit.flatMap (fun p => B.validInit.map (fun q => p * B.numStates + q)),
    A.validTrans.flatMap (fun t1 =>
      (B.validTrans.filter (fun t2 => decide (t1.2.1 = t2.2.1))).map (fun t2 =>
        (t1.1 * B.numStates + t2.1, t1.2.1, t1.2.2 * B.numStates + t2.2.2))),
    A.validAccept.flatMap (fun p => B.validAccept.map (fun q => p * B.numStates + q))⟩

/-- Reversed NFA accepting `A.accepts.reverse`. -/
def reverse (A : FinNFA) : FinNFA :=
  ⟨A.numStates, A.accept, A.trans.map (fun t => (t.2.2, t.2.1, t.1)), A.init⟩

/-- Alphabet image NFA accepting `{u.map f | u ∈ A.accepts}`. -/
def mapAlpha (f : ℕ → ℕ) (A : FinNFA) : FinNFA :=
  ⟨A.numStates, A.init, A.trans.map (fun t => (t.1, f t.2.1, t.2.2)), A.accept⟩

/-- Alphabet preimage NFA over symbols `< K` accepting
`{w | (∀ a ∈ w, a < K) ∧ w.map f ∈ A.accepts}`. -/
def preimageAlpha (K : ℕ) (f : ℕ → ℕ) (A : FinNFA) : FinNFA :=
  ⟨A.numStates, A.init,
    (List.range K).flatMap (fun a =>
      (A.trans.filter (fun t => decide (t.2.1 = f a))).map (fun t => (t.1, a, t.2.2))),
    A.accept⟩


/-! ### Correctness Proofs for All `FinNFA` Operations -/

/-- Membership in `validInit`. -/
theorem mem_validInit {A : FinNFA} {q : ℕ} :
    q ∈ A.validInit ↔ q ∈ A.init ∧ q < A.numStates := by
  simp [validInit]

/-- Membership in `validAccept`. -/
theorem mem_validAccept {A : FinNFA} {q : ℕ} :
    q ∈ A.validAccept ↔ q ∈ A.accept ∧ q < A.numStates := by
  simp [validAccept]

/-- Membership in `validTrans`. -/
theorem mem_validTrans {A : FinNFA} {t : ℕ × ℕ × ℕ} :
    t ∈ A.validTrans ↔ t ∈ A.trans ∧ t.1 < A.numStates ∧ t.2.2 < A.numStates := by
  simp [validTrans]

/-- `empty` accepts the empty language `0`. -/
@[simp]
theorem accepts_empty : empty.accepts = 0 := by
  ext w; simp [mem_accepts, empty]

/-- `nil` accepts `1 = {[]}`. -/
@[simp]
theorem accepts_nil : nil.accepts = 1 := by
  ext w
  rw [mem_accepts, Language.mem_one]
  cases w with
  | nil => simp [nil]
  | cons a ws => simp [nil, Step]

/-- `singleton a` accepts `{[a]}`. -/
@[simp]
theorem accepts_singleton (a : ℕ) : (singleton a).accepts = {[a]} := by
  ext w
  rw [mem_accepts]
  change _ ↔ w = [a]
  cases w with
  | nil => simp [singleton]
  | cons x xs =>
    cases xs with
    | nil => simp [singleton, Step, eq_comm]
    | cons y ys => simp [singleton, Step]

/-- `allBelow K` accepts all words whose symbols are `< K`. -/
theorem mem_accepts_allBelow (K : ℕ) (w : List ℕ) :
    w ∈ (allBelow K).accepts ↔ ∀ a ∈ w, a < K := by
  have hreach : ∀ u : List ℕ, (allBelow K).Reach 0 u 0 ↔ ∀ a ∈ u, a < K := by
    intro u
    induction u with
    | nil => simp [allBelow]
    | cons a us ih =>
      simp only [reach_cons, allBelow, Step, List.mem_map, List.mem_range, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨r, ⟨_, hr, b, hb, heq⟩, hru⟩
        have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hr0 : r = 0 := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        subst hba; subst hr0
        exact ⟨hb, ih.mp hru⟩
      · rintro ⟨ha, hus⟩
        exact ⟨0, ⟨by omega, by omega, a, ha, rfl⟩, ih.mpr hus⟩
  rw [mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [allBelow, List.mem_singleton] at hp hq
    subst hp; subst hq
    exact (hreach w).mp hr
  · intro hw
    exact ⟨0, by simp [allBelow], 0, by simp [allBelow], (hreach w).mpr hw⟩

/-- `word w` accepts `{w}`. -/
@[simp]
theorem accepts_word (w : List ℕ) : (word w).accepts = {w} := by
  have hreach : ∀ (i : ℕ) (hi : i ≤ w.length) (u : List ℕ) (q : ℕ),
      (word w).Reach i u q ↔ q = i + u.length ∧ u = (w.drop i).take u.length := by
    intro i hi u
    induction u generalizing i with
    | nil =>
      intro q
      simp only [reach_nil, word, List.length_nil, Nat.add_zero, List.take_zero, and_true]
      exact ⟨fun h => h.2.symm, fun h => ⟨by omega, h.symm⟩⟩
    | cons a us ih =>
      intro q
      simp only [reach_cons, word, Step, List.mem_map, List.mem_range, List.length_cons]
      constructor
      · rintro ⟨r, ⟨_, _, j, hj, heq⟩, hr⟩
        have hji : j = i := (Prod.mk.inj heq).1
        have ha : w.getD j 0 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hr_eq : r = j + 1 := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        subst hji; subst hr_eq
        obtain ⟨hq, hus⟩ := (ih (j + 1) (by omega) q).mp hr
        refine ⟨by omega, ?_⟩
        have hdrop : w.drop j = w[j]'hj :: w.drop (j + 1) := List.drop_eq_getElem_cons hj
        rw [hdrop, List.take_succ_cons]
        have hget : w.getD j 0 = w[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
        rw [hget] at ha
        rw [ha, ← hus]
      · rintro ⟨hq, hu⟩
        have hi_lt : i < w.length := by
          by_contra hge
          have : w.drop i = [] := List.drop_eq_nil_of_le (by omega)
          simp [this] at hu
        have hdrop : w.drop i = w[i]'hi_lt :: w.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
        rw [hdrop, List.take_succ_cons] at hu
        have ha : a = w[i]'hi_lt := (List.cons.inj hu).1
        have hus : us = (w.drop (i + 1)).take us.length := (List.cons.inj hu).2
        refine ⟨i + 1, ⟨by omega, by omega, i, hi_lt, ?_⟩,
          (ih (i + 1) (by omega) q).mpr ⟨by omega, hus⟩⟩
        simp [List.getD_eq_getElem?_getD, hi_lt, ha]
  ext u
  rw [mem_accepts]
  change _ ↔ u = w
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [word, List.mem_singleton] at hp hq
    subst hp; subst hq
    obtain ⟨hlen, htake⟩ := (hreach 0 (Nat.zero_le _) u w.length).mp hr
    simp only [Nat.zero_add, List.drop_zero] at hlen htake
    rw [htake, ← hlen, List.take_length]
  · rintro rfl
    exact ⟨0, by simp [word], u.length, by simp [word],
      (hreach 0 (Nat.zero_le _) u u.length).mpr ⟨by simp, by simp⟩⟩

/-- `union A B` accepts `A.accepts + B.accepts`. -/
@[simp]
theorem accepts_union (A B : FinNFA) : (A.union B).accepts = A.accepts + B.accepts := by
  have hreachA : ∀ p w q, p < A.numStates → ((A.union B).Reach p w q ↔ A.Reach p w q) := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q hp
      simp [union, hp, Nat.lt_add_right]
    | cons a ws ih =>
      intro q hp
      simp only [reach_cons, union, Step, List.mem_append, List.mem_map, mem_validTrans]
      constructor
      · rintro ⟨r, ⟨_, _, ⟨htr, _, hrA⟩ | ⟨⟨t1, t2, t3⟩, ⟨_, _, _⟩, heq⟩⟩, hr⟩
        · exact ⟨r, ⟨hp, hrA, htr⟩, (ih r q hrA).mp hr⟩
        · have : t1 + A.numStates = p := (Prod.mk.inj heq).1
          omega
      · rintro ⟨r, ⟨hpA, hrA, htr⟩, hr⟩
        exact ⟨r, ⟨by omega, by omega, Or.inl ⟨htr, hpA, hrA⟩⟩, (ih r q hrA).mpr hr⟩
  have hreachB : ∀ p w q, p < B.numStates →
      ((A.union B).Reach (p + A.numStates) w q ↔
        ∃ q', q = q' + A.numStates ∧ B.Reach p w q') := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q hp
      simp only [reach_nil, union]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨p, rfl, hp, rfl⟩
      · rintro ⟨q', rfl, _, rfl⟩
        exact ⟨by omega, rfl⟩
    | cons a ws ih =>
      intro q hp
      simp only [reach_cons, union, Step, List.mem_append, List.mem_map, mem_validTrans]
      constructor
      · rintro ⟨r, ⟨_, _, ⟨_, hpA, _⟩ | ⟨⟨t1, t2, t3⟩, ⟨htB, ht1, ht2⟩, heq⟩⟩, hr⟩
        · omega
        · have hp_eq : t1 = p := by
            have := (Prod.mk.inj heq).1
            omega
          have ha_eq : t2 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hr_eq : r = t3 + A.numStates := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
          subst hp_eq; subst ha_eq; subst hr_eq
          obtain ⟨q', hq', hrB⟩ := (ih t3 q ht2).mp hr
          exact ⟨q', hq', t3, ⟨hp, ht2, htB⟩, hrB⟩
      · rintro ⟨q', rfl, r, ⟨hpB, hrB, htr⟩, hr⟩
        refine ⟨r + A.numStates, ⟨by omega, by omega, Or.inr ⟨(p, a, r), ⟨htr, hpB, hrB⟩, rfl⟩⟩,
          (ih r (q' + A.numStates) hrB).mpr ⟨q', rfl, hr⟩⟩
  ext w
  rw [mem_accepts, Language.mem_add, mem_accepts, mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [union, List.mem_append, List.mem_map, mem_validInit, mem_validAccept] at hp hq
    rcases hp with ⟨hpA, hpAlt⟩ | ⟨p', ⟨hp'B, hp'Blt⟩, rfl⟩
    · have hrA := (hreachA p w q hpAlt).mp hr
      have hqAlt : q < A.numStates := hrA.lt_right
      rcases hq with ⟨hqA, _⟩ | ⟨q', _, hqe⟩
      · exact Or.inl ⟨p, hpA, q, hqA, hrA⟩
      · omega
    · obtain ⟨q', rfl, hrB⟩ := (hreachB p' w q hp'Blt).mp hr
      rcases hq with ⟨_, hqlt⟩ | ⟨q'', ⟨hq''B, _⟩, hqe⟩
      · omega
      · have : q'' = q' := by omega
        subst this
        exact Or.inr ⟨p', hp'B, q'', hq''B, hrB⟩
  · rintro (⟨p, hp, q, hq, hr⟩ | ⟨p, hp, q, hq, hr⟩)
    · refine ⟨p, ?_, q, ?_, (hreachA p w q hr.lt_left).mpr hr⟩
      · simp [union, mem_validInit, hp, hr.lt_left]
      · simp [union, mem_validAccept, hq, hr.lt_right]
    · refine ⟨p + A.numStates, ?_, q + A.numStates, ?_,
        (hreachB p w (q + A.numStates) hr.lt_left).mpr ⟨q, rfl, hr⟩⟩
      · simp only [union, List.mem_append, List.mem_map, mem_validInit]
        exact Or.inr ⟨p, ⟨hp, hr.lt_left⟩, rfl⟩
      · simp only [union, List.mem_append, List.mem_map, mem_validAccept]
        exact Or.inr ⟨q, ⟨hq, hr.lt_right⟩, rfl⟩

/-- `bigUnion As` accepts `⋃ A ∈ As, A.accepts`. -/
theorem mem_accepts_bigUnion (As : List FinNFA) (w : List ℕ) :
    w ∈ (bigUnion As).accepts ↔ ∃ A ∈ As, w ∈ A.accepts := by
  induction As with
  | nil => simp [bigUnion]
  | cons A As ih =>
    simp only [bigUnion, List.foldr_cons, accepts_union, Language.mem_add, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

private theorem pair_encode_lt {m n p q : ℕ} (hp : p < m) (hq : q < n) :
    p * n + q < m * n := by
  calc p * n + q < p * n + n := Nat.add_lt_add_left hq _
    _ = (p + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hp

private theorem pair_encode_inj {n p₁ p₂ q₁ q₂ : ℕ} (hq₁ : q₁ < n) (hq₂ : q₂ < n)
    (heq : p₁ * n + q₁ = p₂ * n + q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hn : 0 < n := by omega
  have hdiv : (p₁ * n + q₁) / n = (p₂ * n + q₂) / n := congrArg (· / n) heq
  have hmod : (p₁ * n + q₁) % n = (p₂ * n + q₂) % n := congrArg (· % n) heq
  rw [Nat.mul_comm p₁ n, Nat.mul_comm p₂ n] at hdiv hmod
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hq₁, Nat.div_eq_of_lt hq₂,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmod
  exact ⟨hdiv, hmod⟩

/-- `inter A B` accepts `A.accepts ⊓ B.accepts`. -/
@[simp]
theorem accepts_inter (A B : FinNFA) : (A.inter B).accepts = A.accepts ⊓ B.accepts := by
  have hreach : ∀ (p₁ p₂ : ℕ) (w : List ℕ) (q : ℕ),
      p₁ < A.numStates → p₂ < B.numStates →
      ((A.inter B).Reach (p₁ * B.numStates + p₂) w q ↔
        ∃ q₁ q₂, q = q₁ * B.numStates + q₂ ∧ A.Reach p₁ w q₁ ∧ B.Reach p₂ w q₂) := by
    intro p₁ p₂ w
    induction w generalizing p₁ p₂ with
    | nil =>
      intro q hp₁ hp₂
      simp only [reach_nil, inter]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨p₁, p₂, rfl, ⟨hp₁, rfl⟩, ⟨hp₂, rfl⟩⟩
      · rintro ⟨q₁, q₂, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
        exact ⟨pair_encode_lt hp₁ hp₂, rfl⟩
    | cons a ws ih =>
      intro q hp₁ hp₂
      simp only [reach_cons, inter, Step, List.mem_flatMap, List.mem_map, List.mem_filter,
        mem_validTrans, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨_, _, ⟨u1, c1, v1⟩, ⟨ht1, ht1a, ht1b⟩,
            ⟨u2, c2, v2⟩, ⟨⟨ht2, ht2a, ht2b⟩, hsym⟩, heq⟩, hr⟩
        have hsrc : u1 * B.numStates + u2 = p₁ * B.numStates + p₂ := (Prod.mk.inj heq).1
        have ha : c1 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hr_eq : r = v1 * B.numStates + v2 :=
          (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        obtain ⟨hp1_eq, hp2_eq⟩ := pair_encode_inj ht2a hp₂ hsrc
        subst hp1_eq; subst hp2_eq; subst ha; subst hsym; subst hr_eq
        obtain ⟨q₁, q₂, hq_eq, hrA, hrB⟩ := (ih v1 v2 q ht1b ht2b).mp hr
        exact ⟨q₁, q₂, hq_eq, ⟨v1, ⟨hp₁, ht1b, ht1⟩, hrA⟩, ⟨v2, ⟨hp₂, ht2b, ht2⟩, hrB⟩⟩
      · rintro ⟨q₁, q₂, rfl, ⟨r₁, ⟨_, hr₁lt, htr₁⟩, hrA⟩, ⟨r₂, ⟨_, hr₂lt, htr₂⟩, hrB⟩⟩
        refine ⟨r₁ * B.numStates + r₂,
          ⟨pair_encode_lt hp₁ hp₂, pair_encode_lt hr₁lt hr₂lt,
            (p₁, a, r₁), ⟨htr₁, hp₁, hr₁lt⟩, (p₂, a, r₂), ⟨⟨htr₂, hp₂, hr₂lt⟩, rfl⟩, rfl⟩,
          (ih r₁ r₂ (q₁ * B.numStates + q₂) hr₁lt hr₂lt).mpr ⟨q₁, q₂, rfl, hrA, hrB⟩⟩
  ext w
  rw [mem_accepts, Language.mem_inf, mem_accepts, mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [inter, List.mem_flatMap, List.mem_map, mem_validInit, mem_validAccept] at hp hq
    obtain ⟨p₁, ⟨hp₁, hp₁lt⟩, p₂, ⟨hp₂, hp₂lt⟩, rfl⟩ := hp
    obtain ⟨q₁, ⟨hq₁, hq₁lt⟩, q₂, ⟨hq₂, hq₂lt⟩, rfl⟩ := hq
    obtain ⟨r₁, r₂, heq, hrA, hrB⟩ := (hreach p₁ p₂ w _ hp₁lt hp₂lt).mp hr
    obtain ⟨h1, h2⟩ := pair_encode_inj hq₂lt hrB.lt_right heq
    subst h1; subst h2
    exact ⟨⟨p₁, hp₁, q₁, hq₁, hrA⟩, ⟨p₂, hp₂, q₂, hq₂, hrB⟩⟩
  · rintro ⟨⟨p₁, hp₁, q₁, hq₁, hrA⟩, ⟨p₂, hp₂, q₂, hq₂, hrB⟩⟩
    refine ⟨p₁ * B.numStates + p₂, ?_, q₁ * B.numStates + q₂, ?_,
      (hreach p₁ p₂ w _ hrA.lt_left hrB.lt_left).mpr ⟨q₁, q₂, rfl, hrA, hrB⟩⟩
    · simp only [inter, List.mem_flatMap, List.mem_map, mem_validInit]
      exact ⟨p₁, ⟨hp₁, hrA.lt_left⟩, p₂, ⟨hp₂, hrB.lt_left⟩, rfl⟩
    · simp only [inter, List.mem_flatMap, List.mem_map, mem_validAccept]
      exact ⟨q₁, ⟨hq₁, hrA.lt_right⟩, q₂, ⟨hq₂, hrB.lt_right⟩, rfl⟩

/-- `reverse A` accepts `A.accepts.reverse`. -/
@[simp]
theorem accepts_reverse (A : FinNFA) : A.reverse.accepts = A.accepts.reverse := by
  have hreach : ∀ p w q, A.reverse.Reach p w q ↔ A.Reach q w.reverse p := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q
      simp only [List.reverse_nil, reach_nil, reverse]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2.symm⟩⟩
    | cons a ws ih =>
      intro q
      simp only [List.reverse_cons, reach_cons, reach_append, reverse, Step, List.mem_map]
      constructor
      · rintro ⟨r, ⟨hp, hr, ⟨u, b, v⟩, htr, heq⟩, hrew⟩
        have hv : v = p := (Prod.mk.inj heq).1
        have hb : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hu : u = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst hv; subst hb; subst hu
        exact ⟨u, (ih u q).mp hrew, v, ⟨hr, hp, htr⟩, hp, rfl⟩
      · rintro ⟨r, hrw, r', ⟨hr, hr', htr⟩, _, rfl⟩
        exact ⟨r, ⟨hr', hr, (r, a, r'), htr, rfl⟩, (ih r q).mpr hrw⟩
  ext w
  rw [mem_accepts, Language.mem_reverse, mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    exact ⟨q, hq, p, hp, (hreach p w q).mp hr⟩
  · rintro ⟨p, hp, q, hq, hr⟩
    exact ⟨q, hq, p, hp, (hreach q w p).mpr hr⟩

/-- `mapAlpha f A` accepts `{u.map f | u ∈ A.accepts}`. -/
theorem mem_accepts_mapAlpha (f : ℕ → ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (A.mapAlpha f).accepts ↔ ∃ u ∈ A.accepts, u.map f = w := by
  have hreach : ∀ p w q, (A.mapAlpha f).Reach p w q ↔ ∃ u, u.map f = w ∧ A.Reach p u q := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q
      simp only [reach_nil, mapAlpha]
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨u, hu, hr⟩
        cases u with
        | nil => exact hr
        | cons _ _ => simp at hu
    | cons a ws ih =>
      intro q
      simp only [reach_cons, mapAlpha, Step, List.mem_map]
      constructor
      · rintro ⟨r, ⟨hp, hr, ⟨u, b, v⟩, htr, heq⟩, hrw⟩
        have hu : u = p := (Prod.mk.inj heq).1
        have hfb : f b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hv : v = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst hu; subst hv
        obtain ⟨us, hus, hrus⟩ := (ih v q).mp hrw
        exact ⟨b :: us, by simp [hfb, hus], v, ⟨hp, hr, htr⟩, hrus⟩
      · rintro ⟨u, hu, hr⟩
        cases u with
        | nil => simp at hu
        | cons b us =>
          simp only [List.map_cons, List.cons.injEq] at hu
          obtain ⟨r, ⟨hp, hrlt, htr⟩, hrus⟩ := hr
          exact ⟨r, ⟨hp, hrlt, (p, b, r), htr, by simp [hu.1]⟩, (ih r q).mpr ⟨us, hu.2, hrus⟩⟩
  rw [mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    obtain ⟨u, hu, hru⟩ := (hreach p w q).mp hr
    exact ⟨u, ⟨p, hp, q, hq, hru⟩, hu⟩
  · rintro ⟨u, ⟨p, hp, q, hq, hru⟩, rfl⟩
    exact ⟨p, hp, q, hq, (hreach p (u.map f) q).mpr ⟨u, rfl, hru⟩⟩

/-- `preimageAlpha K f A` accepts `{w | (∀ a ∈ w, a < K) ∧ w.map f ∈ A.accepts}`. -/
theorem mem_accepts_preimageAlpha (K : ℕ) (f : ℕ → ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (A.preimageAlpha K f).accepts ↔ (∀ a ∈ w, a < K) ∧ w.map f ∈ A.accepts := by
  have hreach : ∀ p w q,
      (A.preimageAlpha K f).Reach p w q ↔ (∀ a ∈ w, a < K) ∧ A.Reach p (w.map f) q := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q
      simp [preimageAlpha]
    | cons a ws ih =>
      intro q
      simp only [reach_cons, preimageAlpha, Step, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq, List.map_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨r, ⟨hp, hrlt, b, hb, ⟨u, c, v⟩, ⟨htr, hsym⟩, heq⟩, hrw⟩
        have ht1 : u = p := (Prod.mk.inj heq).1
        have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have ht2 : v = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst ht1; subst hba; subst ht2; subst hsym
        obtain ⟨hws, hrA⟩ := (ih v q).mp hrw
        exact ⟨⟨hb, hws⟩, v, ⟨hp, hrlt, htr⟩, hrA⟩
      · rintro ⟨⟨ha, hws⟩, r, ⟨hp, hrlt, htr⟩, hrA⟩
        exact ⟨r, ⟨hp, hrlt, a, ha, (p, f a, r), ⟨htr, rfl⟩, rfl⟩, (ih r q).mpr ⟨hws, hrA⟩⟩
  rw [mem_accepts, mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    obtain ⟨hw, hrA⟩ := (hreach p w q).mp hr
    exact ⟨hw, p, hp, q, hq, hrA⟩
  · rintro ⟨hw, p, hp, q, hq, hrA⟩
    exact ⟨p, hp, q, hq, (hreach p w q).mpr ⟨hw, hrA⟩⟩


/-! ### Primitive Recursiveness of Core `FinNFA` Operations -/

/-- Projection `FinNFA.numStates` is primitive recursive. -/
theorem primrec_numStates : Primrec FinNFA.numStates :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd))

/-- Projection `FinNFA.init` is primitive recursive. -/
theorem primrec_init : Primrec FinNFA.init :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := equivProd))

/-- Projection `FinNFA.trans` is primitive recursive. -/
theorem primrec_trans : Primrec FinNFA.trans :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := equivProd))

/-- Projection `FinNFA.accept` is primitive recursive. -/
theorem primrec_accept : Primrec FinNFA.accept :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := equivProd))

/-- Constructor `FinNFA.mk` is primitive recursive. -/
theorem primrec_mk {α : Type*} [Primcodable α]
    {n : α → ℕ} {i : α → List ℕ} {t : α → List (ℕ × ℕ × ℕ)} {ac : α → List ℕ}
    (hn : Primrec n) (hi : Primrec i) (ht : Primrec t) (hac : Primrec ac) :
    Primrec fun a => FinNFA.mk (n a) (i a) (t a) (ac a) :=
  (Primrec.of_equiv_symm (e := equivProd)).comp (hn.pair (hi.pair (ht.pair hac)))

/-- `bitAt` is primitive recursive. -/
theorem primrec₂_bitAt : Primrec₂ bitAt :=
  (Primrec.beq.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 2))
    (Primrec.const 1)).to₂

/-- `maskOfPred` is primitive recursive in its bound and bit predicate. -/
theorem primrec_maskOfPred {α : Type*} [Primcodable α]
    {n : α → ℕ} {p : α → ℕ → Bool} (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec fun a => maskOfPred (n a) (p a) := by
  have hrec := Primrec.nat_rec' hn (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec_ite_bool
        (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (primrec₂_nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0))).to₂
  refine hrec.of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp only [maskOfPred, ih]

/-- `bfsStep` is primitive recursive. -/
theorem primrec₂_bfsStep : Primrec₂ bfsStep :=
  (Primrec.list_append.comp Primrec.snd
    (Primrec.list_map
      (primrec_list_filter Primrec.fst
        (Primrec.list_any (Primrec.snd.comp Primrec.fst)
          (Primrec.eq.decide.comp Primrec.snd
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂).to₂)
      (Primrec.snd.comp Primrec.snd).to₂)).to₂

/-- `bfsReach` is primitive recursive. -/
theorem primrec_bfsReach {α : Type*} [Primcodable α]
    {k : α → ℕ} {edges : α → List (ℕ × ℕ)} {S : α → List ℕ}
    (hk : Primrec k) (he : Primrec edges) (hS : Primrec S) :
    Primrec fun a => bfsReach (k a) (edges a) (S a) :=
  Primrec.nat_rec' hk hS
    (primrec₂_bfsStep.comp (he.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂

/-- `validInit` is primitive recursive. -/
theorem primrec_validInit : Primrec validInit :=
  primrec_list_filter primrec_init
    (Primrec.nat_lt.decide.comp Primrec.snd (primrec_numStates.comp Primrec.fst)).to₂

/-- `validAccept` is primitive recursive. -/
theorem primrec_validAccept : Primrec validAccept :=
  primrec_list_filter primrec_accept
    (Primrec.nat_lt.decide.comp Primrec.snd (primrec_numStates.comp Primrec.fst)).to₂

/-- `validTrans` is primitive recursive. -/
theorem primrec_validTrans : Primrec validTrans :=
  primrec_list_filter primrec_trans
    (Primrec.and.comp
      (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
        (primrec_numStates.comp Primrec.fst))
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (primrec_numStates.comp Primrec.fst))).to₂

/-- `singleton` is primitive recursive. -/
theorem primrec_singleton : Primrec singleton :=
  primrec_mk (Primrec.const 2) (Primrec.const [0])
    (Primrec.list_cons.comp
      ((Primrec.const 0).pair (Primrec.id.pair (Primrec.const 1)))
      (Primrec.const []))
    (Primrec.const [1])

/-- `allBelow` is primitive recursive. -/
theorem primrec_allBelow : Primrec allBelow :=
  primrec_mk (Primrec.const 1) (Primrec.const [0])
    (Primrec.list_map Primrec.list_range
      ((Primrec.const 0).pair (Primrec.snd.pair (Primrec.const 0))).to₂)
    (Primrec.const [0])

/-- `word` is primitive recursive. -/
theorem primrec_word : Primrec word :=
  primrec_mk (Primrec.succ.comp Primrec.list_length) (Primrec.const [0])
    (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.snd.pair
        ((primrec_list_getD Primrec.fst Primrec.snd (Primrec.const 0)).pair
          (Primrec.succ.comp Primrec.snd))).to₂)
    (Primrec.list_cons.comp Primrec.list_length (Primrec.const []))

/-- `union` is primitive recursive. -/
theorem primrec₂_union : Primrec₂ union :=
  (primrec_mk
    (Primrec.nat_add.comp (primrec_numStates.comp Primrec.fst) (primrec_numStates.comp Primrec.snd))
    (Primrec.list_append.comp (primrec_validInit.comp Primrec.fst)
      (Primrec.list_map (primrec_validInit.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.snd
          (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))).to₂))
    (Primrec.list_append.comp (primrec_validTrans.comp Primrec.fst)
      (Primrec.list_map (primrec_validTrans.comp Primrec.snd)
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
            (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
              (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))))).to₂))
    (Primrec.list_append.comp (primrec_validAccept.comp Primrec.fst)
      (Primrec.list_map (primrec_validAccept.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.snd
          (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))).to₂))).to₂

/-- `bigUnion` is primitive recursive. -/
theorem primrec_bigUnion : Primrec bigUnion :=
  Primrec.list_foldr Primrec.id (Primrec.const empty)
    (primrec₂_union.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- `inter` is primitive recursive. -/
theorem primrec₂_inter : Primrec₂ inter :=
  (primrec_mk
    (Primrec.nat_mul.comp (primrec_numStates.comp Primrec.fst) (primrec_numStates.comp Primrec.snd))
    (Primrec.list_flatMap (primrec_validInit.comp Primrec.fst)
      (Primrec.list_map (primrec_validInit.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (primrec_numStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd).to₂).to₂)
    (Primrec.list_flatMap (primrec_validTrans.comp Primrec.fst)
      (Primrec.list_map
        (primrec_list_filter (primrec_validTrans.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.eq.decide.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂)
        ((Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              (primrec_numStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
                (primrec_numStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂).to₂)
    (Primrec.list_flatMap (primrec_validAccept.comp Primrec.fst)
      (Primrec.list_map (primrec_validAccept.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (primrec_numStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd).to₂).to₂)).to₂

/-- `reverse` is primitive recursive. -/
theorem primrec_reverse : Primrec reverse :=
  primrec_mk primrec_numStates primrec_accept
    (Primrec.list_map primrec_trans
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          (Primrec.fst.comp Primrec.snd))).to₂)
    primrec_init

/-- `mapAlpha` is primitive recursive in `f` and `A`. -/
theorem primrec_mapAlpha {α : Type*} [Primcodable α]
    {f : α → ℕ → ℕ} {A : α → FinNFA} (hf : Primrec₂ f) (hA : Primrec A) :
    Primrec fun a => (A a).mapAlpha (f a) :=
  primrec_mk (primrec_numStates.comp hA) (primrec_init.comp hA)
    (Primrec.list_map (primrec_trans.comp hA)
      ((Primrec.fst.comp Primrec.snd).pair
        ((hf.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
    (primrec_accept.comp hA)

/-- `preimageAlpha` is primitive recursive in `K`, `f`, and `A`. -/
theorem primrec_preimageAlpha {α : Type*} [Primcodable α]
    {K : α → ℕ} {f : α → ℕ → ℕ} {A : α → FinNFA}
    (hK : Primrec K) (hf : Primrec₂ f) (hA : Primrec A) :
    Primrec fun a => (A a).preimageAlpha (K a) (f a) :=
  primrec_mk (primrec_numStates.comp hA) (primrec_init.comp hA)
    (Primrec.list_flatMap (Primrec.list_range.comp hK)
      (Primrec.list_map
        (primrec_list_filter (primrec_trans.comp (hA.comp Primrec.fst))
          (Primrec.eq.decide.comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (hf.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).to₂)
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.snd.comp Primrec.fst).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂).to₂)
    (primrec_accept.comp hA)

end FinNFA

end Papers.arxiv_2507_15733

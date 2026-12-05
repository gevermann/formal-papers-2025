module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2508_11302.Defs

import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking

/-!
# Sharpness of the Neighborhood-Intersection Bound for Spanning Path-Cycle Systems

This module formalizes the neighborhood-intersection sharpness construction from Yoshimi Egawa,
Mikio Kano, and Kenta Ozeki, *Spanning path-cycle systems with given end-vertices in regular graphs
(full version)* (`arXiv:2508.11302v1`), in Lean with standard Lean axioms.

For every integer $r \ge 4$, we construct an infinite family of $K_{1, r}$-free,
$r$-edge-connected, $r$-regular finite simple graphs $G$, each equipped with an even-sized
independent vertex subset $W$ satisfying $|N_G(v) \cap W| \le 2$ for every vertex $v$ such that $G$
admits no spanning path-cycle system with respect to $W$. This establishes that the condition
$|N_G(v) \cap W| \le 1$ in the existence theorem for spanning path-cycle systems cannot be relaxed
to $|N_G(v) \cap W| \le 2$.

## Main declarations

- `Papers.arxiv_2508_11302.infinite_counterexamples_neighborSet_inter_le_two`: for every
  $r \ge 4$, infinitely many orders $n \in \mathbb{N}$ admit a $K_{1, r}$-free, $r$-edge-connected,
  $r$-regular graph $G$ on `Fin n` and an even-sized independent set $W$ with
  $|N_G(v) \cap W| \le 2$ for all $v$ and `¬ HasSpanningPathCycleSystem G W`.

## Source correspondence

- Section 3, Proposition 9 (`\label{prop-2}`, lines 539–809 of `arXiv:2508.11302v1`):
  `infinite_counterexamples_neighborSet_inter_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

open scoped BigOperators

/-! ### 1. Arithmetic Parameters, Modular Helpers, and Block Equivalences -/

private def prop9B (r m : ℕ) : ℕ := m * (r - 1) + 1

private def prop9N (r m : ℕ) : ℕ := prop9B r m * (r - 1)

private lemma prop9B_pos (r m : ℕ) : 0 < prop9B r m := by unfold prop9B; omega

private lemma prop9N_pos {r : ℕ} (hr : 4 ≤ r) (m : ℕ) : 0 < prop9N r m :=
  Nat.mul_pos (prop9B_pos r m) (by omega)

private lemma prop9B_dvd_prop9N (r m : ℕ) : prop9B r m ∣ prop9N r m := ⟨r - 1, rfl⟩

private lemma sub_one_dvd_prop9N (r m : ℕ) : r - 1 ∣ prop9N r m :=
  ⟨prop9B r m, (Nat.mul_comm _ _).symm⟩

private lemma two_mul_lt_prop9B {r m : ℕ} (_ : 4 ≤ r) (hm : 2 ≤ m) :
    2 * (r - 1) < prop9B r m := by
  unfold prop9B
  have := Nat.mul_le_mul_right (r - 1) hm
  omega

private lemma r_lt_prop9N {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : r < prop9N r m := by
  have hb := two_mul_lt_prop9B hr hm
  unfold prop9N
  have := Nat.mul_le_mul (by omega : 7 ≤ prop9B r m) (by omega : 3 ≤ r - 1)
  have := Nat.mul_le_mul_left (prop9B r m) (by omega : 3 ≤ r - 1)
  omega

private lemma mod_eq_sub_of_lt_two_mul {a M : ℕ} (h1 : M ≤ a) (h2 : a < 2 * M) :
    a % M = a - M := by
  conv_lhs => rw [show a = a - M + M by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_inj {M x d₁ d₂ : ℕ} (hd₁ : d₁ < M) (hd₂ : d₂ < M)
    (h : (x + d₁) % M = (x + d₂) % M) : d₁ = d₂ := by
  let u := x % M
  have hu : u < M := Nat.mod_lt x (by omega)
  have h' : (u + d₁) % M = (u + d₂) % M := by
    dsimp only [u]; rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  by_cases h1 : u + d₁ < M <;> by_cases h2 : u + d₂ < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'; omega
  · rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_lt_two_mul (by omega) (by omega)] at h'; omega
  · rw [mod_eq_sub_of_lt_two_mul (by omega) (by omega), Nat.mod_eq_of_lt h2] at h'; omega
  · rw [mod_eq_sub_of_lt_two_mul (by omega) (by omega),
      mod_eq_sub_of_lt_two_mul (by omega) (by omega)] at h'; omega

private def nextY {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) (d : ℕ) : Fin (prop9N r m) :=
  ⟨(i.1 + d) % prop9N r m, Nat.mod_lt _ (prop9N_pos hr m)⟩

private def prevX {r m : ℕ} (hr : 4 ≤ r) (j : Fin (prop9N r m)) (d : ℕ) : Fin (prop9N r m) :=
  ⟨(j.1 + prop9N r m - d) % prop9N r m, Nat.mod_lt _ (prop9N_pos hr m)⟩

private lemma nextY_zero {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) :
    nextY hr i 0 = i := by ext; simp [nextY, Nat.mod_eq_of_lt i.2]

private lemma nextY_add {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) (a b : ℕ) :
    nextY hr (nextY hr i a) b = nextY hr i (a + b) := by
  ext; simp only [nextY, Nat.mod_add_mod, Nat.add_assoc]

private lemma nextY_eq_nextY_imp {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m))
    {d₁ d₂ : ℕ} (hd₁ : d₁ < prop9N r m) (hd₂ : d₂ < prop9N r m)
    (h : nextY hr i d₁ = nextY hr i d₂) : d₁ = d₂ :=
  add_mod_inj hd₁ hd₂ (congrArg Fin.val h)

private lemma nextY_prevX {r m : ℕ} (hr : 4 ≤ r) (j : Fin (prop9N r m)) {d : ℕ}
    (hd : d ≤ prop9N r m) : nextY hr (prevX hr j d) d = j := by
  ext; simp only [nextY, prevX, Nat.mod_add_mod]
  rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma prevX_nextY {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) {d : ℕ}
    (hd : d ≤ prop9N r m) : prevX hr (nextY hr i d) d = i := by
  ext; simp only [nextY, prevX]
  rw [Nat.add_sub_assoc hd _, Nat.mod_add_mod, ← Nat.add_sub_assoc hd,
    show i.1 + d + prop9N r m - d = i.1 + prop9N r m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma nextY_eq_iff {r m : ℕ} (hr : 4 ≤ r) {i j : Fin (prop9N r m)} {d : ℕ}
    (hd : d ≤ prop9N r m) : nextY hr i d = j ↔ i = prevX hr j d :=
  ⟨fun h ↦ by rw [← h, prevX_nextY hr i hd], fun h ↦ by rw [h, nextY_prevX hr j hd]⟩

private def succN {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) : Fin (prop9N r m) :=
  nextY hr i 1

private lemma succN_injective {r m : ℕ} (hr : 4 ≤ r) :
    Function.Injective (succN (r := r) (m := m) hr) := fun i₁ i₂ h ↦ by
  have hd : 1 ≤ prop9N r m := prop9N_pos hr m
  rw [← prevX_nextY hr i₁ hd, ← prevX_nextY hr i₂ hd]
  exact congrArg (fun x ↦ prevX hr x 1) h

private lemma succN_ne_self {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (i : Fin (prop9N r m)) :
    succN hr i ≠ i := fun h ↦ by
  have hN := r_lt_prop9N hr hm
  have := nextY_eq_nextY_imp hr i (by omega) (by omega) (h.trans (nextY_zero hr i).symm)
  omega

private def succB {r m : ℕ} (k : Fin (prop9B r m)) : Fin (prop9B r m) :=
  ⟨(k.1 + 1) % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩

private def aBlock {r m : ℕ} (i : Fin (prop9N r m)) : Fin (prop9B r m) :=
  ⟨i.1 % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩

private lemma aBlock_succN {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) :
    aBlock (succN hr i) = succB (aBlock i) := by
  ext; simp only [aBlock, succN, nextY, succB]
  rw [Nat.mod_mod_of_dvd _ (prop9B_dvd_prop9N r m), Nat.mod_add_mod]

private def equivX {r m : ℕ} :
    Fin (prop9B r m) × Fin (r - 1) ≃ Fin (prop9N r m) where
  toFun p := ⟨p.1.1 + p.2.1 * prop9B r m, by
    calc p.1.1 + p.2.1 * prop9B r m
      _ < prop9B r m + p.2.1 * prop9B r m := Nat.add_lt_add_right p.1.2 _
      _ = (p.2.1 + 1) * prop9B r m := by ring
      _ ≤ (r - 1) * prop9B r m := Nat.mul_le_mul_right _ p.2.2
      _ = prop9N r m := Nat.mul_comm _ _⟩
  invFun i := (⟨i.1 % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩,
    ⟨i.1 / prop9B r m, Nat.div_lt_of_lt_mul (by
      have hlt : i.1 < prop9B r m * (r - 1) := i.2
      exact Nat.mul_comm (prop9B r m) (r - 1) ▸ hlt)⟩)
  left_inv := fun ⟨k, _⟩ ↦ by
    ext
    · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
    · dsimp; rw [Nat.add_mul_div_right _ _ (prop9B_pos r m), Nat.div_eq_of_lt k.2, zero_add]
  right_inv i := by ext; dsimp; rw [add_comm, mul_comm, Nat.div_add_mod]

private lemma aBlock_equivX {r m : ℕ} (k : Fin (prop9B r m)) (j : Fin (r - 1)) :
    aBlock (equivX (k, j)) = k :=
  congrArg Prod.fst (equivX.symm_apply_apply (k, j))

private lemma aBlock_eq_iff {r m : ℕ} {i : Fin (prop9N r m)} {k : Fin (prop9B r m)} :
    aBlock i = k ↔ ∃ j : Fin (r - 1), equivX (k, j) = i := by
  refine ⟨fun h ↦ ⟨(equivX.symm i).2, ?_⟩, fun ⟨j, hj⟩ ↦ hj ▸ aBlock_equivX k j⟩
  have h1 : (equivX.symm i).1 = k := h
  rw [← h1, Prod.mk.eta, equivX.apply_symm_apply]

private lemma equivX_mod_sub_one {r m : ℕ} (k : Fin (prop9B r m)) (j : Fin (r - 1)) :
    (equivX (k, j)).1 % (r - 1) = (k.1 + j.1) % (r - 1) := by
  change (k.1 + j.1 * prop9B r m) % (r - 1) = (k.1 + j.1) % (r - 1)
  unfold prop9B
  rw [show k.1 + j.1 * (m * (r - 1) + 1) = k.1 + j.1 + j.1 * m * (r - 1) by ring,
    Nat.add_mul_mod_self_right]

private def baseEquivY {r m : ℕ} (hr : 4 ≤ r) :
    Fin (prop9B r m) × Fin (r - 1) ≃ Fin (prop9N r m) where
  toFun p := ⟨p.1.1 * (r - 1) + p.2.1, by
    calc p.1.1 * (r - 1) + p.2.1
      _ < p.1.1 * (r - 1) + (r - 1) := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * (r - 1) := by ring
      _ ≤ prop9B r m * (r - 1) := Nat.mul_le_mul_right _ p.1.2⟩
  invFun j := (⟨j.1 / (r - 1), Nat.div_lt_of_lt_mul (by
      have hlt : j.1 < prop9B r m * (r - 1) := j.2
      exact Nat.mul_comm (prop9B r m) (r - 1) ▸ hlt)⟩,
    ⟨j.1 % (r - 1), Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨q, rem⟩ ↦ by
    ext
    · dsimp; rw [mul_comm q.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt rem.2, add_zero]
    · dsimp; rw [mul_comm q.1, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.2]
  right_inv j := by ext; dsimp; rw [mul_comm (j.1 / (r - 1)), Nat.div_add_mod]

private def swapB {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (p : Fin (prop9B r m) × Fin (r - 1)) : Fin (prop9B r m) × Fin (r - 1) :=
  have := two_mul_lt_prop9B hr hm
  if h0 : p.1.1 < r - 1 then
    (⟨p.2.1, by have := p.2.2; omega⟩, ⟨p.1.1, h0⟩)
  else if _ : p.1.1 < 2 * (r - 1) then
    (⟨(r - 1) + p.2.1, by have := p.2.2; omega⟩, ⟨p.1.1 - (r - 1), by omega⟩)
  else p

private lemma swapB_involutive {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    Function.Involutive (swapB (r := r) (m := m) hr hm) := by
  intro ⟨q, rem⟩
  unfold swapB; dsimp only
  by_cases h0 : q.1 < r - 1
  · have hr0 : rem.1 < r - 1 := rem.2
    simp only [h0, hr0, ↓reduceDIte]
  · by_cases h1 : q.1 < 2 * (r - 1)
    · have hr_not : ¬ (r - 1 + rem.1 < r - 1) := by omega
      have hr_lt : r - 1 + rem.1 < 2 * (r - 1) := by have := rem.2; omega
      simp only [h0, h1, hr_not, hr_lt, ↓reduceDIte]
      ext <;> dsimp <;> omega
    · simp only [h0, h1, ↓reduceDIte]

private def equivY {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    Fin (prop9B r m) × Fin (r - 1) ≃ Fin (prop9N r m) :=
  Equiv.trans ⟨swapB hr hm, swapB hr hm, swapB_involutive hr hm, swapB_involutive hr hm⟩
    (baseEquivY hr)

private def bBlock {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (j : Fin (prop9N r m)) : Fin (prop9B r m) :=
  ((equivY hr hm).symm j).1

private lemma bBlock_equivY {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (t : Fin (r - 1)) :
    bBlock hr hm (equivY hr hm (k, t)) = k :=
  congrArg Prod.fst ((equivY hr hm).symm_apply_apply (k, t))

private lemma bBlock_eq_iff {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    {j : Fin (prop9N r m)} {k : Fin (prop9B r m)} :
    bBlock hr hm j = k ↔ ∃ t : Fin (r - 1), equivY hr hm (k, t) = j := by
  refine ⟨fun h ↦ ⟨((equivY hr hm).symm j).2, ?_⟩,
    fun ⟨t, ht⟩ ↦ ht ▸ bBlock_equivY hr hm k t⟩
  have h1 : ((equivY hr hm).symm j).1 = k := h
  rw [← h1, Prod.mk.eta, (equivY hr hm).apply_symm_apply]

private def specialB0 {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : Fin (prop9B r m) :=
  ⟨r - 2, by have := two_mul_lt_prop9B hr hm; omega⟩

private def specialB1 {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : Fin (prop9B r m) :=
  ⟨(r - 1) + (r - 2), by have := two_mul_lt_prop9B hr hm; omega⟩

private lemma specialB0_ne_specialB1 {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    specialB0 hr hm ≠ specialB1 hr hm := fun h ↦ by
  have := congrArg Fin.val h; simp only [specialB0, specialB1] at this; omega

private lemma swapB_snd_val_of_lt {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (t : Fin (r - 1)) (hk : k.1 < r - 1) :
    (swapB hr hm (k, t)).2.1 = k.1 := by
  unfold swapB; dsimp only; split_ifs; rfl

private lemma swapB_snd_val_of_mid {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (t : Fin (r - 1)) (hk0 : ¬ k.1 < r - 1) (hk1 : k.1 < 2 * (r - 1)) :
    (swapB hr hm (k, t)).2.1 = k.1 - (r - 1) := by
  unfold swapB; dsimp only; split_ifs; rfl

private lemma mod_eq_sub_two_of_bBlock_special {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    {j : Fin (prop9N r m)}
    (hj : bBlock hr hm j = specialB0 hr hm ∨ bBlock hr hm j = specialB1 hr hm) :
    j.1 % (r - 1) = r - 2 := by
  have hbase : ∀ p : Fin (prop9B r m) × Fin (r - 1),
      (baseEquivY hr p).1 % (r - 1) = p.2.1 := fun p ↦ by
    change (p.1.1 * (r - 1) + p.2.1) % (r - 1) = p.2.1
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  rcases hj with h0 | h1
  · obtain ⟨t, rfl⟩ := (bBlock_eq_iff hr hm).mp h0
    change (baseEquivY hr (swapB hr hm (specialB0 hr hm, t))).1 % (r - 1) = r - 2
    rw [hbase, swapB_snd_val_of_lt hr hm _ t (by simp [specialB0]; omega)]
    rfl
  · obtain ⟨t, rfl⟩ := (bBlock_eq_iff hr hm).mp h1
    change (baseEquivY hr (swapB hr hm (specialB1 hr hm, t))).1 % (r - 1) = r - 2
    rw [hbase, swapB_snd_val_of_mid hr hm _ t (by simp [specialB1]) (by simp [specialB1]; omega)]
    simp only [specialB1]; omega

/-! ### 2. Structured Vertex Type and Counterexample Graph -/

private inductive Prop9Vert (r m : ℕ) : Type
  | x (i : Fin (prop9N r m))
  | y (j : Fin (prop9N r m))
  | capA (k : Fin (prop9B r m)) (c : Bool)
  | capB (k : Fin (prop9B r m)) (c : Bool)
  deriving DecidableEq

private def prop9VertEquivSum (r m : ℕ) :
    Prop9Vert r m ≃
      (Fin (prop9N r m) ⊕ Fin (prop9N r m)) ⊕
        ((Fin (prop9B r m) × Bool) ⊕ (Fin (prop9B r m) × Bool)) where
  toFun
    | .x i => .inl (.inl i)
    | .y j => .inl (.inr j)
    | .capA k c => .inr (.inl (k, c))
    | .capB k c => .inr (.inr (k, c))
  invFun
    | .inl (.inl i) => .x i
    | .inl (.inr j) => .y j
    | .inr (.inl (k, c)) => .capA k c
    | .inr (.inr (k, c)) => .capB k c
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (i | j) | (⟨k, c⟩ | ⟨k, c⟩) <;> rfl

private instance instFintypeProp9Vert (r m : ℕ) : Fintype (Prop9Vert r m) :=
  Fintype.ofEquiv _ (prop9VertEquivSum r m).symm

private lemma card_prop9Vert (r m : ℕ) :
    Fintype.card (Prop9Vert r m) = 2 * prop9N r m + 4 * prop9B r m := by
  rw [Fintype.card_congr (prop9VertEquivSum r m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

private def prop9CircAdj {r m : ℕ} (hr : 4 ≤ r) (i j : Fin (prop9N r m)) : Prop :=
  ∃ d : Fin (r - 2), nextY hr i d.1 = j

private instance instDecidableProp9CircAdj {r m : ℕ} (hr : 4 ≤ r) (i j : Fin (prop9N r m)) :
    Decidable (prop9CircAdj hr i j) := by unfold prop9CircAdj; infer_instance

private def prop9Adj {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (u v : Prop9Vert r m) : Prop :=
  match u, v with
  | .x i, .y j => prop9CircAdj hr i j
  | .y j, .x i => prop9CircAdj hr i j
  | .x i, .capA k _ => aBlock i = k
  | .capA k _, .x i => aBlock i = k
  | .capA k₁ c₁, .capA k₂ c₂ => k₁ = k₂ ∧ c₁ ≠ c₂
  | .y j, .capB k _ => bBlock hr hm j = k
  | .capB k _, .y j => bBlock hr hm j = k
  | .capB k₁ c₁, .capB k₂ c₂ => k₁ = k₂ ∧ c₁ ≠ c₂
  | _, _ => False

private instance instDecidableRelProp9Adj {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    DecidableRel (prop9Adj hr hm) := fun u v ↦ by
  cases u <;> cases v <;> unfold prop9Adj <;> infer_instance

private def prop9Graph {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : SimpleGraph (Prop9Vert r m) where
  Adj := prop9Adj hr hm
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [prop9Adj] at h ⊢ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [prop9Adj] at h⟩

@[simp]
private lemma prop9Graph_adj {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (u v : Prop9Vert r m) :
    (prop9Graph hr hm).Adj u v ↔ prop9Adj hr hm u v := Iff.rfl

private instance instDecidableRelProp9Graph {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    DecidableRel (prop9Graph hr hm).Adj := instDecidableRelProp9Adj hr hm

/-! ### 3. Explicit Neighborhoods, Regularity, and $K_{1, r}$-Freeness -/

private def xCircFinset {r m : ℕ} (hr : 4 ≤ r) (i : Fin (prop9N r m)) : Finset (Prop9Vert r m) :=
  (Finset.univ : Finset (Fin (r - 2))).image fun d ↦ Prop9Vert.y (nextY hr i d.1)

private def yCircFinset {r m : ℕ} (hr : 4 ≤ r) (j : Fin (prop9N r m)) : Finset (Prop9Vert r m) :=
  (Finset.univ : Finset (Fin (r - 2))).image fun d ↦ Prop9Vert.x (prevX hr j d.1)

private def aFiberFinset {r m : ℕ} (k : Fin (prop9B r m)) : Finset (Prop9Vert r m) :=
  (Finset.univ : Finset (Fin (r - 1))).image fun j ↦ Prop9Vert.x (equivX (k, j))

private def bFiberFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (k : Fin (prop9B r m)) :
    Finset (Prop9Vert r m) :=
  (Finset.univ : Finset (Fin (r - 1))).image fun t ↦ Prop9Vert.y (equivY hr hm (k, t))

private lemma card_xCircFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (i : Fin (prop9N r m)) :
    (xCircFinset hr i).card = r - 2 := by
  have hN := r_lt_prop9N hr hm
  rw [xCircFinset, Finset.card_image_of_injective _ fun d₁ d₂ h ↦
    Fin.ext (nextY_eq_nextY_imp hr i (by omega) (by omega) (Prop9Vert.y.inj h))]
  simp

private lemma card_yCircFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (j : Fin (prop9N r m)) :
    (yCircFinset hr j).card = r - 2 := by
  have hN := r_lt_prop9N hr hm
  rw [yCircFinset, Finset.card_image_of_injective]
  · simp
  · intro d₁ d₂ h
    have h1 := nextY_prevX hr j (d := d₁.1) (by omega)
    have h2 := nextY_prevX hr j (d := d₂.1) (by omega)
    rw [Prop9Vert.x.inj h] at h1
    exact Fin.ext (nextY_eq_nextY_imp hr _ (by omega) (by omega) (h1.trans h2.symm))

private lemma card_aFiberFinset {r m : ℕ} (k : Fin (prop9B r m)) :
    (aFiberFinset k).card = r - 1 := by
  rw [aFiberFinset, Finset.card_image_of_injective _ fun _ _ h ↦
    (Prod.mk.inj (equivX.injective (Prop9Vert.x.inj h))).2]
  simp

private lemma card_bFiberFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (k : Fin (prop9B r m)) :
    (bFiberFinset hr hm k).card = r - 1 := by
  rw [bFiberFinset, Finset.card_image_of_injective _ fun _ _ h ↦
    (Prod.mk.inj ((equivY hr hm).injective (Prop9Vert.y.inj h))).2]
  simp

private lemma neighborFinset_x {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (i : Fin (prop9N r m)) :
    (prop9Graph hr hm).neighborFinset (.x i) =
      xCircFinset hr i ∪ {.capA (aBlock i) false, .capA (aBlock i) true} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, prop9Graph_adj, Finset.mem_union]
  cases v with
  | x _ => simp [prop9Adj, xCircFinset]
  | y j => simp [prop9Adj, prop9CircAdj, xCircFinset]
  | capA k c => cases c <;> simp [prop9Adj, xCircFinset, eq_comm]
  | capB _ _ => simp [prop9Adj, xCircFinset]

private lemma neighborFinset_y {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (j : Fin (prop9N r m)) :
    (prop9Graph hr hm).neighborFinset (.y j) =
      yCircFinset hr j ∪ {.capB (bBlock hr hm j) false, .capB (bBlock hr hm j) true} := by
  have hN := r_lt_prop9N hr hm
  ext v; rw [SimpleGraph.mem_neighborFinset, prop9Graph_adj, Finset.mem_union]
  cases v with
  | x i =>
    simp only [prop9Adj, prop9CircAdj, yCircFinset, Finset.mem_image, Finset.mem_univ, true_and,
      Prop9Vert.x.injEq, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false]
    exact exists_congr fun d ↦ by rw [nextY_eq_iff hr (by omega), eq_comm]
  | y _ => simp [prop9Adj, yCircFinset]
  | capA _ _ => simp [prop9Adj, yCircFinset]
  | capB k c => cases c <;> simp [prop9Adj, yCircFinset, eq_comm]

private lemma neighborFinset_capA {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (c : Bool) :
    (prop9Graph hr hm).neighborFinset (.capA k c) = aFiberFinset k ∪ {.capA k (!c)} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, prop9Graph_adj, Finset.mem_union]
  cases v with
  | x i => simp [prop9Adj, aFiberFinset, aBlock_eq_iff]
  | y _ => simp [prop9Adj, aFiberFinset]
  | capA k' c' => cases c <;> cases c' <;> simp [prop9Adj, aFiberFinset, eq_comm]
  | capB _ _ => simp [prop9Adj, aFiberFinset]

private lemma neighborFinset_capB {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (c : Bool) :
    (prop9Graph hr hm).neighborFinset (.capB k c) = bFiberFinset hr hm k ∪ {.capB k (!c)} := by
  ext v; rw [SimpleGraph.mem_neighborFinset, prop9Graph_adj, Finset.mem_union]
  cases v with
  | x _ => simp [prop9Adj, bFiberFinset]
  | y j => simp [prop9Adj, bFiberFinset, bBlock_eq_iff hr hm]
  | capA _ _ => simp [prop9Adj, bFiberFinset]
  | capB k' c' => cases c <;> cases c' <;> simp [prop9Adj, bFiberFinset, eq_comm]

private lemma prop9Graph_isRegularOfDegree {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    (prop9Graph hr hm).IsRegularOfDegree r := by
  intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | x i =>
    rw [neighborFinset_x hr hm i, Finset.card_union_of_disjoint, card_xCircFinset hr hm i,
      Finset.card_pair (by simp)]; · omega
    simp [Finset.disjoint_left, xCircFinset]
  | y j =>
    rw [neighborFinset_y hr hm j, Finset.card_union_of_disjoint, card_yCircFinset hr hm j,
      Finset.card_pair (by simp)]; · omega
    simp [Finset.disjoint_left, yCircFinset]
  | capA k c =>
    rw [neighborFinset_capA hr hm k c, Finset.card_union_of_disjoint, card_aFiberFinset k,
      Finset.card_singleton]; · omega
    simp [Finset.disjoint_left, aFiberFinset]
  | capB k c =>
    rw [neighborFinset_capB hr hm k c, Finset.card_union_of_disjoint, card_bFiberFinset hr hm k,
      Finset.card_singleton]; · omega
    simp [Finset.disjoint_left, bFiberFinset]

private lemma prop9Graph_isStarFree {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    IsStarFree (prop9Graph hr hm) r := by
  rw [isStarFree_iff_forall_finset (by omega)]
  intro v s hs hcard hind
  have hsub : s ⊆ (prop9Graph hr hm).neighborFinset v := by
    rwa [← Finset.coe_subset, SimpleGraph.coe_neighborFinset]
  have hdeg : ((prop9Graph hr hm).neighborFinset v).card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, prop9Graph_isRegularOfDegree hr hm v]
  have heq : s = (prop9Graph hr hm).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hex : ∃ u₁ u₂, (prop9Graph hr hm).Adj v u₁ ∧ (prop9Graph hr hm).Adj v u₂ ∧
      (prop9Graph hr hm).Adj u₁ u₂ := by
    cases v with
    | x i =>
      exact ⟨.capA (aBlock i) false, .capA (aBlock i) true,
        by simp [prop9Adj], by simp [prop9Adj], by simp [prop9Adj]⟩
    | y j =>
      exact ⟨.capB (bBlock hr hm j) false, .capB (bBlock hr hm j) true,
        by simp [prop9Adj], by simp [prop9Adj], by simp [prop9Adj]⟩
    | capA k c =>
      exact ⟨.capA k (!c), .x (equivX (k, ⟨0, by omega⟩)), by cases c <;> simp [prop9Adj],
        by simp [prop9Adj, aBlock_equivX], by simp [prop9Adj, aBlock_equivX]⟩
    | capB k c =>
      exact ⟨.capB k (!c), .y (equivY hr hm (k, ⟨0, by omega⟩)), by cases c <;> simp [prop9Adj],
        by simp [prop9Adj, bBlock_equivY], by simp [prop9Adj, bBlock_equivY]⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hadj⟩ := hex
  exact hind (by rw [heq, SimpleGraph.coe_neighborFinset]; exact hu₁)
    (by rw [heq, SimpleGraph.coe_neighborFinset]; exact hu₂) hadj.ne hadj

/-! ### 4. Terminal Set $W$, Neighborhood Bound $\le 2$, and Absence of Spanning Systems -/

private def isX1 {r m : ℕ} (i : Fin (prop9N r m)) : Prop :=
  i.1 % (r - 1) = 0 ∨ i.1 % (r - 1) = 1

private instance instDecidablePredIsX1 {r m : ℕ} : DecidablePred (isX1 (r := r) (m := m)) :=
  fun i ↦ by unfold isX1; infer_instance

private def prop9WFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : Finset (Prop9Vert r m) :=
  ((Finset.univ : Finset (Fin (prop9N r m))).filter isX1).image Prop9Vert.x ∪
    {.capB (specialB0 hr hm) false, .capB (specialB1 hr hm) false}

private def prop9W {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) : Set (Prop9Vert r m) :=
  (prop9WFinset hr hm : Set (Prop9Vert r m))

private lemma card_filter_isX1 {r m : ℕ} (hr : 4 ≤ r) :
    ((Finset.univ : Finset (Fin (prop9N r m))).filter isX1).card = 2 * prop9B r m := by
  have hbij : ((Finset.univ : Finset (Fin (prop9B r m) × Bool))).card =
      ((Finset.univ : Finset (Fin (prop9N r m))).filter isX1).card := by
    refine Finset.card_bij
      (fun p _ ↦ baseEquivY hr (p.1, ⟨if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩))
      ?_ ?_ ?_
    · rintro ⟨q, flag⟩ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isX1, baseEquivY, Equiv.coe_fn_mk]
      rw [mul_comm q.1, Nat.mul_add_mod]
      cases flag <;> simp [Nat.mod_eq_of_lt (by omega : 1 < r - 1)]
    · rintro ⟨q₁, f₁⟩ _ ⟨q₂, f₂⟩ _ heq
      obtain ⟨hq, hf⟩ := Prod.mk.inj ((baseEquivY hr).injective heq)
      subst hq; cases f₁ <;> cases f₂ <;> simp at hf ⊢
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isX1] at hi
      let p := (baseEquivY hr).symm i
      have hp : p.2.1 = i.1 % (r - 1) := rfl
      rcases hi with h0 | h1
      · refine ⟨(p.1, false), Finset.mem_univ _, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h2 : p.2 = ⟨0, by omega⟩ := Fin.ext (hp.trans h0)
        rw [← h2, Prod.mk.eta, (baseEquivY hr).apply_symm_apply]
      · refine ⟨(p.1, true), Finset.mem_univ _, ?_⟩
        simp only [↓reduceIte]
        have h2 : p.2 = ⟨1, by omega⟩ := Fin.ext (hp.trans h1)
        rw [← h2, Prod.mk.eta, (baseEquivY hr).apply_symm_apply]
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma card_prop9WFinset {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    (prop9WFinset hr hm).card = 2 * prop9B r m + 2 := by
  unfold prop9WFinset
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Prop9Vert.x.inj h), card_filter_isX1 hr,
      Finset.card_pair (by simp [specialB0_ne_specialB1 hr hm])]
  · simp [Finset.disjoint_left]

private lemma even_ncard_prop9W {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    Even (prop9W hr hm).ncard := by
  rw [prop9W, Set.ncard_coe_finset, card_prop9WFinset hr hm]; exact ⟨prop9B r m + 1, by ring⟩

private lemma isIndepSet_prop9W {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    (prop9Graph hr hm).IsIndepSet (prop9W hr hm) := by
  intro u hu v hv _ hadj
  simp only [prop9W, Finset.mem_coe, prop9WFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with ⟨_, _, rfl⟩ | rfl | rfl <;>
    rcases hv with ⟨_, _, rfl⟩ | rfl | rfl <;> simp [prop9Adj] at hadj

private lemma mem_prop9WFinset_x {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (i : Fin (prop9N r m)) :
    Prop9Vert.x i ∈ prop9WFinset hr hm ↔ isX1 i := by simp [prop9WFinset]

private lemma notMem_prop9WFinset_y {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) (j : Fin (prop9N r m)) :
    Prop9Vert.y j ∉ prop9WFinset hr hm := by simp [prop9WFinset]

private lemma notMem_prop9WFinset_capA {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (c : Bool) : Prop9Vert.capA k c ∉ prop9WFinset hr hm := by
  simp [prop9WFinset]

private lemma mem_prop9WFinset_capB {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (k : Fin (prop9B r m)) (c : Bool) :
    Prop9Vert.capB k c ∈ prop9WFinset hr hm ↔
      c = false ∧ (k = specialB0 hr hm ∨ k = specialB1 hr hm) := by
  simp only [prop9WFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, reduceCtorEq, Finset.mem_insert, Finset.mem_singleton, Prop9Vert.capB.injEq]
  tauto

private lemma prevX_add_mod_sub_one {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (j : Fin (prop9N r m)) (d : Fin (r - 2)) :
    ((prevX hr j d.1).1 + d.1) % (r - 1) = j.1 % (r - 1) := by
  have hN := r_lt_prop9N hr hm
  have h1 : ((prevX hr j d.1).1 + d.1) % prop9N r m = j.1 :=
    congrArg Fin.val (nextY_prevX hr j (by omega))
  rw [← Nat.mod_mod_of_dvd _ (sub_one_dvd_prop9N r m), h1]

private lemma card_le_two_of_subset_x_isX1 {r m : ℕ} {S : Finset (Prop9Vert r m)}
    (hmem : ∀ u ∈ S, ∃ i : Fin (prop9N r m), u = .x i ∧ isX1 i)
    (hinj : ∀ i₁ i₂ : Fin (prop9N r m), .x i₁ ∈ S → .x i₂ ∈ S →
      i₁.1 % (r - 1) = i₂.1 % (r - 1) → i₁ = i₂) : S.card ≤ 2 := by
  have hle : S.card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ match u with | .x i => if i.1 % (r - 1) = 0 then 0 else 1 | _ => 0)
      (fun _ _ ↦ Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
    obtain ⟨i₁, rfl, hi₁⟩ := hmem u₁ hu₁
    obtain ⟨i₂, rfl, hi₂⟩ := hmem u₂ hu₂
    dsimp at heq
    have hrem : i₁.1 % (r - 1) = i₂.1 % (r - 1) := by
      rcases hi₁ with h1 | h1 <;> rcases hi₂ with h2 | h2 <;> simp [h1, h2] at heq ⊢
    rw [hinj i₁ i₂ hu₁ hu₂ hrem]
  simpa using hle

private lemma ncard_neighborSet_inter_prop9W_le_two {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (v : Prop9Vert r m) :
    ((prop9Graph hr hm).neighborSet v ∩ prop9W hr hm).ncard ≤ 2 := by
  rw [prop9W, ← SimpleGraph.coe_neighborFinset, ← Finset.coe_inter, Set.ncard_coe_finset]
  cases v with
  | x i =>
    have hempty : (prop9Graph hr hm).neighborFinset (.x i) ∩ prop9WFinset hr hm = ∅ := by
      ext u
      simp only [Finset.mem_inter, neighborFinset_x, Finset.mem_union, xCircFinset,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (⟨_, rfl⟩ | rfl | rfl)
      · exact notMem_prop9WFinset_y hr hm _
      · exact notMem_prop9WFinset_capA hr hm _ _
      · exact notMem_prop9WFinset_capA hr hm _ _
    rw [hempty, Finset.card_empty]; omega
  | capB k c =>
    refine (Finset.card_le_card (t := {.capB k (!c)}) fun u hu ↦ ?_).trans (by simp)
    simp only [Finset.mem_inter, neighborFinset_capB, Finset.mem_union, bFiberFinset,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢
    rcases hu.1 with ⟨_, rfl⟩ | rfl
    · exact False.elim (notMem_prop9WFinset_y hr hm _ hu.2)
    · rfl
  | capA k c =>
    refine card_le_two_of_subset_x_isX1 ?_ ?_
    · intro u hu
      rw [Finset.mem_inter, neighborFinset_capA, Finset.mem_union, Finset.mem_singleton] at hu
      rcases hu.1 with huA | rfl
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp huA
        exact ⟨_, rfl, (mem_prop9WFinset_x hr hm _).mp hu.2⟩
      · exact False.elim (notMem_prop9WFinset_capA hr hm _ _ hu.2)
    · intro i₁ i₂ hi₁ hi₂ hrem
      obtain ⟨j₁, rfl⟩ := aBlock_eq_iff.mp
        (by simpa [SimpleGraph.mem_neighborFinset, prop9Adj] using (Finset.mem_inter.mp hi₁).1)
      obtain ⟨j₂, rfl⟩ := aBlock_eq_iff.mp
        (by simpa [SimpleGraph.mem_neighborFinset, prop9Adj] using (Finset.mem_inter.mp hi₂).1)
      rw [equivX_mod_sub_one k j₁, equivX_mod_sub_one k j₂] at hrem
      rw [Fin.ext (add_mod_inj j₁.2 j₂.2 hrem)]
  | y j =>
    by_cases hbj : bBlock hr hm j = specialB0 hr hm ∨ bBlock hr hm j = specialB1 hr hm
    · have hjmod := mod_eq_sub_two_of_bBlock_special hr hm hbj
      refine (Finset.card_le_card
        (t := {.x (prevX hr j (r - 3)), .capB (bBlock hr hm j) false}) fun u hu ↦ ?_).trans
        (Finset.card_insert_le _ _)
      simp only [Finset.mem_inter, neighborFinset_y, Finset.mem_union, yCircFinset,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hu ⊢
      rcases hu.1 with ⟨d, rfl⟩ | rfl | rfl
      · left
        have hx1 := (mem_prop9WFinset_x hr hm _).mp hu.2
        have hsum := prevX_add_mod_sub_one hr hm j d
        rw [hjmod, ← Nat.mod_add_mod] at hsum
        have hd_lt := d.2
        have hd_eq : d.1 = r - 3 := by
          rcases hx1 with h0 | h1
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hsum; omega
          · rw [h1, Nat.mod_eq_of_lt (by omega)] at hsum; omega
        rw [hd_eq]
      · right; rfl
      · have := (mem_prop9WFinset_capB hr hm _ _).mp hu.2; simp at this
    · refine card_le_two_of_subset_x_isX1 ?_ ?_
      · intro u hu
        simp only [Finset.mem_inter, neighborFinset_y, Finset.mem_union, yCircFinset,
          Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hu
        rcases hu.1 with ⟨_, rfl⟩ | rfl | rfl
        · exact ⟨_, rfl, (mem_prop9WFinset_x hr hm _).mp hu.2⟩
        · exact False.elim (hbj ((mem_prop9WFinset_capB hr hm _ _).mp hu.2).2)
        · have := (mem_prop9WFinset_capB hr hm _ _).mp hu.2; simp at this
      · intro i₁ i₂ hi₁ hi₂ hrem
        have hN := r_lt_prop9N hr hm
        obtain ⟨d₁, hd₁⟩ : prop9CircAdj hr i₁ j := by
          simpa [SimpleGraph.mem_neighborFinset, prop9Adj] using (Finset.mem_inter.mp hi₁).1
        obtain ⟨d₂, hd₂⟩ : prop9CircAdj hr i₂ j := by
          simpa [SimpleGraph.mem_neighborFinset, prop9Adj] using (Finset.mem_inter.mp hi₂).1
        have hprev₁ : i₁ = prevX hr j d₁.1 := (nextY_eq_iff hr (by omega)).mp hd₁
        have hprev₂ : i₂ = prevX hr j d₂.1 := (nextY_eq_iff hr (by omega)).mp hd₂
        subst hprev₁ hprev₂
        have hcomb : ((prevX hr j d₁.1).1 % (r - 1) + d₁.1) % (r - 1) =
            ((prevX hr j d₁.1).1 % (r - 1) + d₂.1) % (r - 1) := by
          rw [Nat.mod_add_mod, hrem, Nat.mod_add_mod]
          exact (prevX_add_mod_sub_one hr hm j d₁).trans (prevX_add_mod_sub_one hr hm j d₂).symm
        rw [Fin.ext (add_mod_inj (by omega) (by omega) hcomb)]

private lemma not_hasSpanningPathCycleSystem_prop9W {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    ¬ HasSpanningPathCycleSystem (prop9Graph hr hm) (prop9W hr hm) := by
  intro hsys
  obtain ⟨F, hFG, hFdeg⟩ :=
    (hasSpanningPathCycleSystem_iff_exists_degree_subgraph
      (prop9Graph hr hm) (prop9W hr hm)).mp hsys
  classical
  let _ : DecidableRel F.Adj := Classical.decRel F.Adj
  have hdeg : ∀ v : Prop9Vert r m, F.degree v = pathCycleDegree (prop9W hr hm) v := fun v ↦ by
    rw [← F.ncard_neighborSet v, hFdeg v]
  let T : Finset (Prop9Vert r m) :=
    (Finset.univ : Finset (Fin (prop9N r m))).image Prop9Vert.y ∪
      (Finset.univ : Finset (Fin (prop9B r m) × Bool)).image (fun p ↦ Prop9Vert.capA p.1 p.2)
  have hcardT : T.card = prop9N r m + 2 * prop9B r m := by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Prop9Vert.y.inj h),
        Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
          cases p₁; cases p₂; injection h with h1 h2; subst h1 h2; rfl)]
      simp [mul_comm]
    · simp [Finset.disjoint_left]
  have hcardTc : Tᶜ.card = prop9N r m + 2 * prop9B r m := by
    have htot := Finset.card_add_card_compl T
    rw [hcardT, card_prop9Vert r m] at htot; omega
  have hT_notW : ∀ v ∈ T, v ∉ prop9W hr hm := by
    intro v hv
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨j, rfl⟩ | ⟨⟨k, c⟩, rfl⟩
    · exact notMem_prop9WFinset_y hr hm j
    · exact notMem_prop9WFinset_capA hr hm k c
  have hsumT : ∑ v ∈ T, F.degree v = 2 * (prop9N r m + 2 * prop9B r m) := by
    have h2 : ∀ v ∈ T, F.degree v = 2 := fun v hv ↦ by
      rw [hdeg v, pathCycleDegree_of_notMem (hT_notW v hv)]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hcardT, mul_comm]
  have hmem_capA : ∀ (k : Fin (prop9B r m)) (c : Bool), Prop9Vert.capA k c ∈ T := fun k c ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, c), Finset.mem_univ _, rfl⟩)
  have hindT : (F.induce (T : Set (Prop9Vert r m))).edgeFinset.card ≤ prop9B r m := by
    let capEdges : Finset (Sym2 (T : Set (Prop9Vert r m))) :=
      (Finset.univ : Finset (Fin (prop9B r m))).image fun k ↦
        s(⟨.capA k false, hmem_capA k false⟩, ⟨.capA k true, hmem_capA k true⟩)
    refine (Finset.card_le_card (t := capEdges) fun e he ↦ ?_).trans
      (Finset.card_image_le.trans (by simp))
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadjG : prop9Adj hr hm u.1 v.1 :=
        hFG (by simpa [SimpleGraph.mem_edgeFinset] using he)
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      have hu' : u ∈ T := hu; have hv' : v ∈ T := hv
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu' hv'
      rcases hu' with ⟨_, rfl⟩ | ⟨⟨ku, cu⟩, rfl⟩ <;>
        rcases hv' with ⟨_, rfl⟩ | ⟨⟨kv, cv⟩, rfl⟩
      · cases hadjG
      · cases hadjG
      · cases hadjG
      · obtain ⟨rfl, hne⟩ : ku = kv ∧ cu ≠ cv := hadjG
        simp only [capEdges, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨ku, ?_⟩
        cases cu <;> cases cv
        · exact False.elim (hne rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hne rfl)
  have hW_sub_Tc : prop9WFinset hr hm ⊆ Tᶜ := fun v hv ↦
    Finset.mem_compl.mpr fun hvT ↦ hT_notW v hvT hv
  have hsumTc : ∑ v ∈ Tᶜ, F.degree v = 2 * prop9N r m + 2 * prop9B r m - 2 := by
    rw [← Finset.sum_sdiff hW_sub_Tc]
    have h1 : ∀ v ∈ prop9WFinset hr hm, F.degree v = 1 := fun v hv ↦ by
      have hvW : v ∈ prop9W hr hm := Finset.mem_coe.mpr hv
      rw [hdeg v, pathCycleDegree_of_mem hvW]
    have h2 : ∀ v ∈ Tᶜ \ prop9WFinset hr hm, F.degree v = 2 := fun v hv ↦ by
      have hvnotW : v ∉ prop9W hr hm :=
        fun hW ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_coe.mp hW)
      rw [hdeg v, pathCycleDegree_of_notMem hvnotW]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, mul_one, Finset.card_sdiff_of_subset hW_sub_Tc, hcardTc,
      card_prop9WFinset hr hm]
    have := r_lt_prop9N hr hm; omega
  have hidT := F.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset T
  have hidTc := F.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset Tᶜ
  rw [F.edgeBoundaryFinset_compl T] at hidTc
  have := r_lt_prop9N hr hm; omega

/-! ### 5. Edge-Connectivity of the Counterexample Graph -/

private def crossPair {r m : ℕ} (hr : 4 ≤ r) (S₀ : Finset (Prop9Vert r m)) :
    Finset (Fin (prop9N r m) × Fin (r - 2)) :=
  Finset.univ.filter fun p ↦
    (Prop9Vert.x p.1 ∈ S₀ ∧ Prop9Vert.y (nextY hr p.1 p.2.1) ∉ S₀) ∨
      (Prop9Vert.y (nextY hr p.1 p.2.1) ∈ S₀ ∧ Prop9Vert.x p.1 ∉ S₀)

private lemma mem_crossPair_iff {r m : ℕ} {hr : 4 ≤ r} {S₀ : Finset (Prop9Vert r m)}
    {p : Fin (prop9N r m) × Fin (r - 2)} :
    p ∈ crossPair hr S₀ ↔ (Prop9Vert.x p.1 ∈ S₀ ↔ Prop9Vert.y (nextY hr p.1 p.2.1) ∉ S₀) := by
  simp only [crossPair, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private def crossPairEdge {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    Fin (prop9N r m) × Fin (r - 2) ↪ Sym2 (Prop9Vert r m) where
  toFun p := s(Prop9Vert.x p.1, Prop9Vert.y (nextY hr p.1 p.2.1))
  inj' := fun ⟨i₁, _⟩ ⟨_, _⟩ heq ↦ by
    have hN := r_lt_prop9N hr hm
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · injection hx with hi; subst hi
      exact Prod.ext rfl (Fin.ext (nextY_eq_nextY_imp hr i₁ (by omega) (by omega)
        (Prop9Vert.y.inj hy)))
    · cases hxy

private lemma map_crossPair_subset_edgeBoundary {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m)) :
    (crossPair hr S₀).map (crossPairEdge hr hm) ⊆ (prop9Graph hr hm).edgeBoundaryFinset S₀ := by
  intro e he
  obtain ⟨⟨i, d⟩, hp, rfl⟩ := Finset.mem_map.mp he
  change s(Prop9Vert.x i, Prop9Vert.y (nextY hr i d.1)) ∈
    (prop9Graph hr hm).edgeBoundaryFinset S₀
  exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨⟨d, rfl⟩, by simpa [crossPair] using hp⟩

private lemma card_crossPair_ge_of_adj_ne {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m)) {i : Fin (prop9N r m)}
    (hi : Prop9Vert.x i ∈ S₀ ↔ Prop9Vert.x (succN hr i) ∉ S₀) :
    r - 2 ≤ (crossPair hr S₀).card := by
  have hN := r_lt_prop9N hr hm
  have hne_succ : succN hr i ≠ i := succN_ne_self hr hm i
  let shortPair : Fin (r - 3) → Fin (prop9N r m) × Fin (r - 2) := fun s ↦
    if (i, ⟨s.1 + 1, by omega⟩) ∈ crossPair hr S₀ then (i, ⟨s.1 + 1, by omega⟩)
    else (succN hr i, ⟨s.1, by omega⟩)
  have hnext_eq : ∀ s : Fin (r - 3), nextY hr (succN hr i) s.1 = nextY hr i (s.1 + 1) := fun s ↦ by
    rw [succN, nextY_add, Nat.add_comm 1 s.1]
  have hshort_mem : ∀ s : Fin (r - 3), shortPair s ∈ crossPair hr S₀ := fun s ↦ by
    dsimp [shortPair]; split_ifs with h1; · exact h1
    rw [mem_crossPair_iff] at h1 ⊢; rw [hnext_eq s]; tauto
  have hshort_inj : Function.Injective shortPair := fun s₁ s₂ heq ↦ by
    dsimp [shortPair] at heq; split_ifs at heq with h1 h2 h2
    · injection heq with _ hd; injection hd with hd'; omega
    · injection heq with hx _; exact False.elim (hne_succ hx.symm)
    · injection heq with hx _; exact False.elim (hne_succ hx)
    · injection heq with _ hd; exact Fin.ext (Fin.mk.inj hd)
  let shortSet : Finset (Fin (prop9N r m) × Fin (r - 2)) := Finset.univ.image shortPair
  have hshort_card : shortSet.card = r - 3 := by
    rw [Finset.card_image_of_injective _ hshort_inj, Finset.card_univ, Fintype.card_fin]
  have hshort_sub : shortSet ⊆ crossPair hr S₀ := fun p hp ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp; exact hshort_mem s
  have hnot_short : ∀ p ∈ shortSet,
      (p.1 = i ∧ 1 ≤ p.2.1) ∨ (p.1 = succN hr i ∧ p.2.1 < r - 3) := fun p hp ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp; dsimp [shortPair]; split_ifs
    · exact Or.inl ⟨rfl, Nat.le_add_left 1 s.1⟩
    · exact Or.inr ⟨rfl, s.2⟩
  have hex_extra : ∃ p ∈ crossPair hr S₀, p ∉ shortSet := by
    by_contra! hall
    have hsame : ∀ x : Fin (prop9N r m), ∀ d : Fin (r - 2),
        ¬ ((x = i ∧ 1 ≤ d.1) ∨ (x = succN hr i ∧ d.1 < r - 3)) →
          (Prop9Vert.x x ∈ S₀ ↔ Prop9Vert.y (nextY hr x d.1) ∈ S₀) := fun x d hnot ↦ by
      by_contra hdiff
      exact hnot (hnot_short (x, d) (hall (x, d) (mem_crossPair_iff.mpr (by tauto))))
    have hstep0 : Prop9Vert.y (nextY hr i (r - 2)) ∈ S₀ ↔ Prop9Vert.x (succN hr i) ∈ S₀ := by
      have h1 := hsame (succN hr i) ⟨r - 3, by omega⟩ (by simp [hne_succ])
      have h2 : nextY hr (succN hr i) (r - 3) = nextY hr i (r - 2) := by
        rw [succN, nextY_add]; congr 1; omega
      rwa [h2, iff_comm] at h1
    have hind : ∀ t : ℕ, r - 2 ≤ t → t ≤ prop9N r m →
        (Prop9Vert.y (nextY hr i t) ∈ S₀ ↔ Prop9Vert.x (succN hr i) ∈ S₀) := by
      intro t ht_lo ht_hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht_lo
      induction k with
      | zero => simpa using hstep0
      | succ k ih =>
        have hlt : r - 2 + k < prop9N r m := by omega
        let xm := nextY hr i (r - 2 + k)
        have hxm_ne_i : xm ≠ i := fun hx ↦ by
          have := nextY_eq_nextY_imp hr i hlt (by omega) (hx.trans (nextY_zero hr i).symm); omega
        have hxm_ne_succ : xm ≠ succN hr i := fun hx ↦ by
          have := nextY_eq_nextY_imp hr i hlt (by omega) hx; omega
        have hd0 := hsame xm ⟨0, by omega⟩ (by simp [hxm_ne_i, hxm_ne_succ])
        have hd1 := hsame xm ⟨1, by omega⟩ (by simp [hxm_ne_i, hxm_ne_succ])
        rw [nextY_zero hr xm] at hd0
        rw [nextY_add, Nat.add_assoc] at hd1
        exact hd1.symm.trans (hd0.trans (ih (by omega) (by omega)))
    have hN_step := hind (prop9N r m) (by omega) le_rfl
    have hNi : nextY hr i (prop9N r m) = i := by
      ext; simp [nextY, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rw [hNi] at hN_step
    have hi0 := hsame i ⟨0, by omega⟩ (by simp [hne_succ.symm])
    rw [nextY_zero hr i] at hi0
    have := hi0.trans hN_step; tauto
  obtain ⟨p, hp_mem, hp_not⟩ := hex_extra
  have hcard_ins : (insert p shortSet).card = r - 2 := by
    rw [Finset.card_insert_of_notMem hp_not, hshort_card]; omega
  calc r - 2 = (insert p shortSet).card := hcard_ins.symm
    _ ≤ (crossPair hr S₀).card := Finset.card_le_card (Finset.insert_subset hp_mem hshort_sub)

private lemma forall_x_iff_of_forall_succN {r m : ℕ} (hr : 4 ≤ r) {P : Fin (prop9N r m) → Prop}
    (hstep : ∀ i : Fin (prop9N r m), P i ↔ P (succN hr i)) (i : Fin (prop9N r m)) :
    P i ↔ P ⟨0, prop9N_pos hr m⟩ := by
  have hind : ∀ k : ℕ, (hk : k < prop9N r m) → (P ⟨k, hk⟩ ↔ P ⟨0, prop9N_pos hr m⟩) := by
    intro k; induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      have hk' : k < prop9N r m := by omega
      have hsucc : succN hr ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        ext; simp [succN, nextY, Nat.mod_eq_of_lt hk]
      rw [← hsucc, ← hstep ⟨k, hk'⟩]; exact ih hk'
  exact hind i.1 i.2

private def isXOrY {r m : ℕ} : Prop9Vert r m → Bool
  | .x _ => true
  | .y _ => true
  | _ => false

private lemma exists_y_opposite_of_x_const {r m : ℕ}
    {S₀ : Finset (Prop9Vert r m)} {i₀ : Fin (prop9N r m)}
    (hx_const : ∀ i : Fin (prop9N r m), Prop9Vert.x i ∈ S₀ ↔ Prop9Vert.x i₀ ∈ S₀)
    {u v : Prop9Vert r m} (hu_xy : isXOrY u = true) (hv_xy : isXOrY v = true)
    (hu : u ∈ S₀) (hv : v ∉ S₀) :
    ∃ j : Fin (prop9N r m), Prop9Vert.y j ∈ S₀ ↔ Prop9Vert.x i₀ ∉ S₀ := by
  by_cases hx0 : Prop9Vert.x i₀ ∈ S₀
  · cases v with
    | x i => exact False.elim (hv ((hx_const i).mpr hx0))
    | y j => exact ⟨j, by simp [hv, hx0]⟩
    | capA _ _ => simp [isXOrY] at hv_xy
    | capB _ _ => simp [isXOrY] at hv_xy
  · cases u with
    | x i => exact False.elim (hx0 ((hx_const i).mp hu))
    | y j => exact ⟨j, by simp [hu, hx0]⟩
    | capA _ _ => simp [isXOrY] at hu_xy
    | capB _ _ => simp [isXOrY] at hu_xy

private lemma card_crossPair_ge_of_xy_split {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m))
    {u v : Prop9Vert r m} (hu_xy : isXOrY u = true) (hv_xy : isXOrY v = true)
    (hu : u ∈ S₀) (hv : v ∉ S₀) : r - 2 ≤ (crossPair hr S₀).card := by
  by_cases hstep : ∃ i : Fin (prop9N r m),
      (Prop9Vert.x i ∈ S₀ ↔ Prop9Vert.x (succN hr i) ∉ S₀)
  · obtain ⟨i, hi⟩ := hstep; exact card_crossPair_ge_of_adj_ne hr hm S₀ hi
  · have hx_const : ∀ i : Fin (prop9N r m),
        Prop9Vert.x i ∈ S₀ ↔ Prop9Vert.x ⟨0, prop9N_pos hr m⟩ ∈ S₀ :=
      forall_x_iff_of_forall_succN hr fun i ↦ by by_contra hne; exact hstep ⟨i, by tauto⟩
    obtain ⟨j, hj⟩ := exists_y_opposite_of_x_const hx_const hu_xy hv_xy hu hv
    have hN := r_lt_prop9N hr hm
    let S := (Finset.univ : Finset (Fin (r - 2))).image fun d ↦ (prevX hr j d.1, d)
    have hsub : S ⊆ crossPair hr S₀ := fun p hp ↦ by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_crossPair_iff]; dsimp only
      rw [nextY_prevX hr j (by omega), hx_const (prevX hr j d.1)]; tauto
    have hcard : S.card = r - 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    calc r - 2 = S.card := hcard.symm
      _ ≤ (crossPair hr S₀).card := Finset.card_le_card hsub

private lemma notMem_crossPair_map_of_capA {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m)) (k : Fin (prop9B r m)) (c : Bool) (v : Prop9Vert r m) :
    s(Prop9Vert.capA k c, v) ∉ (crossPair hr S₀).map (crossPairEdge hr hm) := fun hmem ↦ by
  obtain ⟨⟨i, d⟩, _, heq⟩ := Finset.mem_map.mp hmem
  change s(Prop9Vert.x i, Prop9Vert.y (nextY hr i d.1)) = s(.capA k c, v) at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]

private lemma notMem_crossPair_map_of_capB {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m)) (k : Fin (prop9B r m)) (c : Bool) (v : Prop9Vert r m) :
    s(Prop9Vert.capB k c, v) ∉ (crossPair hr S₀).map (crossPairEdge hr hm) := fun hmem ↦ by
  obtain ⟨⟨i, d⟩, _, heq⟩ := Finset.mem_map.mp hmem
  change s(Prop9Vert.x i, Prop9Vert.y (nextY hr i d.1)) = s(.capB k c, v) at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]

private def IsCapMono {r m : ℕ} (hr : 4 ≤ r) (S₀ : Finset (Prop9Vert r m))
    (capVert : Bool → Prop9Vert r m) (fibVert : Fin (r - 1) → Prop9Vert r m) : Prop :=
  (∀ idx : Fin (r - 1), fibVert idx ∈ S₀ ↔ fibVert ⟨0, by omega⟩ ∈ S₀) ∧
    (capVert false ∈ S₀ ↔ fibVert ⟨0, by omega⟩ ∈ S₀) ∧
    (capVert true ∈ S₀ ↔ fibVert ⟨0, by omega⟩ ∈ S₀)

private lemma le_card_edgeBoundary_of_cap_split {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m)) (hcross : r - 2 ≤ (crossPair hr S₀).card)
    (capVert : Bool → Prop9Vert r m) (fibVert : Fin (r - 1) → Prop9Vert r m)
    (hc_ne : capVert false ≠ capVert true)
    (hf_inj : Function.Injective fibVert)
    (hcf_ne : ∀ c idx, capVert c ≠ fibVert idx)
    (hadj : ∀ c idx, (prop9Graph hr hm).Adj (capVert c) (fibVert idx))
    (hnot_cross : ∀ c v, s(capVert c, v) ∉ (crossPair hr S₀).map (crossPairEdge hr hm))
    (hsplit : ¬ IsCapMono hr S₀ capVert fibVert) :
    r ≤ ((prop9Graph hr hm).edgeBoundaryFinset S₀).card := by
  have hex : ∃ e₁ e₂ : Sym2 (Prop9Vert r m),
      e₁ ≠ e₂ ∧
      e₁ ∈ (prop9Graph hr hm).edgeBoundaryFinset S₀ ∧
      e₂ ∈ (prop9Graph hr hm).edgeBoundaryFinset S₀ ∧
      e₁ ∉ (crossPair hr S₀).map (crossPairEdge hr hm) ∧
      e₂ ∉ (crossPair hr S₀).map (crossPairEdge hr hm) := by
    let idx0 : Fin (r - 1) := ⟨0, by omega⟩
    let idx1 : Fin (r - 1) := ⟨1, by omega⟩
    by_cases hfib : ∀ idx : Fin (r - 1), fibVert idx ∈ S₀ ↔ fibVert idx0 ∈ S₀
    · have hcap : ∃ c : Bool, ¬ (capVert c ∈ S₀ ↔ fibVert idx0 ∈ S₀) := by
        by_contra! hall; exact hsplit ⟨hfib, hall false, hall true⟩
      obtain ⟨c, hc⟩ := hcap
      refine ⟨s(capVert c, fibVert idx0), s(capVert c, fibVert idx1), ?_, ?_, ?_,
        hnot_cross c _, hnot_cross c _⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, hf⟩ | ⟨hcf, _⟩
        · have := hf_inj hf; simp [idx0, idx1] at this
        · exact hcf_ne c idx1 hcf
      · exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj c idx0, by tauto⟩
      · have := hfib idx1
        exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj c idx1, by tauto⟩
    · push Not at hfib
      obtain ⟨idx, hidx⟩ := hfib
      let vf := if (capVert false ∈ S₀ ↔ fibVert idx0 ∈ S₀) then fibVert idx else fibVert idx0
      let vt := if (capVert true ∈ S₀ ↔ fibVert idx0 ∈ S₀) then fibVert idx else fibVert idx0
      refine ⟨s(capVert false, vf), s(capVert true, vt), ?_, ?_, ?_,
        hnot_cross false _, hnot_cross true _⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hc, _⟩ | ⟨hcf, _⟩
        · exact hc_ne hc
        · dsimp [vt] at hcf; split_ifs at hcf <;> exact hcf_ne false _ hcf
      · rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]; dsimp [vf]
        split_ifs with hf <;> [exact ⟨hadj false idx, by tauto⟩; exact ⟨hadj false idx0, by tauto⟩]
      · rw [SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]; dsimp [vt]
        split_ifs with ht <;> [exact ⟨hadj true idx, by tauto⟩; exact ⟨hadj true idx0, by tauto⟩]
  obtain ⟨e₁, e₂, hne, he₁, he₂, hn₁, hn₂⟩ := hex
  let base := (crossPair hr S₀).map (crossPairEdge hr hm)
  have hins : insert e₁ (insert e₂ base) ⊆ (prop9Graph hr hm).edgeBoundaryFinset S₀ :=
    Finset.insert_subset he₁ (Finset.insert_subset he₂ (map_crossPair_subset_edgeBoundary hr hm S₀))
  have hnot_ins : e₁ ∉ insert e₂ base := by rw [Finset.mem_insert, not_or]; exact ⟨hne, hn₁⟩
  have hcard : (insert e₁ (insert e₂ base)).card = (crossPair hr S₀).card + 2 := by
    rw [Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hn₂, Finset.card_map]
  have hle := Finset.card_le_card hins; omega

private lemma exists_succB_transition {r m : ℕ} {P : Fin (prop9B r m) → Prop}
    {u v : Fin (prop9B r m)} (hu : P u) (hv : ¬ P v) :
    ∃ k : Fin (prop9B r m), P k ∧ ¬ P (succB k) := by
  by_contra! hall
  have hstep : ∀ s : ℕ, P ⟨(u.1 + s) % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩ := by
    intro s; induction s with
    | zero =>
      have : (⟨(u.1 + 0) % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩ : Fin (prop9B r m)) = u := by
        ext; simp [Nat.mod_eq_of_lt u.2]
      rwa [this]
    | succ s ih =>
      have hnext := hall _ ih
      have heq : succB ⟨(u.1 + s) % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩ =
          ⟨(u.1 + (s + 1)) % prop9B r m, Nat.mod_lt _ (prop9B_pos r m)⟩ := by
        ext; simp only [succB, Nat.mod_add_mod, Nat.add_assoc]
      rwa [heq] at hnext
  have htarget := hstep (v.1 + prop9B r m - u.1)
  have heq_v : (⟨(u.1 + (v.1 + prop9B r m - u.1)) % prop9B r m,
      Nat.mod_lt _ (prop9B_pos r m)⟩ : Fin (prop9B r m)) = v := by
    ext; dsimp
    rw [show u.1 + (v.1 + prop9B r m - u.1) = v.1 + prop9B r m by have := u.2; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  rw [heq_v] at htarget; exact hv htarget

private lemma le_card_crossPair_of_caps_mono {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (S₀ : Finset (Prop9Vert r m))
    {u v : Prop9Vert r m} (hu_xy : isXOrY u = true) (hv_xy : isXOrY v = true)
    (hu : u ∈ S₀) (hv : v ∉ S₀)
    (hcapA : ∀ k : Fin (prop9B r m), ∀ j : Fin (r - 1),
      Prop9Vert.x (equivX (k, j)) ∈ S₀ ↔ Prop9Vert.x (equivX (k, ⟨0, by omega⟩)) ∈ S₀)
    (hcapB : ∀ k : Fin (prop9B r m), ∀ t : Fin (r - 1),
      Prop9Vert.y (equivY hr hm (k, t)) ∈ S₀ ↔ Prop9Vert.y (equivY hr hm (k, ⟨0, by omega⟩)) ∈ S₀) :
    r ≤ (crossPair hr S₀).card := by
  let i₀ : Fin (prop9N r m) := ⟨0, prop9N_pos hr m⟩
  by_cases hx_mono : ∀ i : Fin (prop9N r m), Prop9Vert.x i ∈ S₀ ↔ Prop9Vert.x i₀ ∈ S₀
  · obtain ⟨j₀, hj₀⟩ := exists_y_opposite_of_x_const hx_mono hu_xy hv_xy hu hv
    let kB := bBlock hr hm j₀
    obtain ⟨t₀, ht₀⟩ := (bBlock_eq_iff hr hm).mp (rfl : bBlock hr hm j₀ = kB)
    have hy_kB : ∀ t : Fin (r - 1),
        Prop9Vert.y (equivY hr hm (kB, t)) ∈ S₀ ↔ Prop9Vert.x i₀ ∉ S₀ := fun t ↦ by
      have h2 := hcapB kB t₀; rw [ht₀] at h2
      exact (hcapB kB t).trans (h2.symm.trans hj₀)
    have hN := r_lt_prop9N hr hm
    let f : Fin (r - 1) × Fin (r - 2) → Fin (prop9N r m) × Fin (r - 2) :=
      fun q ↦ (prevX hr (equivY hr hm (kB, q.1)) q.2.1, q.2)
    have hf_inj : Function.Injective f := fun ⟨t₁, d₁⟩ ⟨t₂, d₂⟩ heq ↦ by
      obtain ⟨hx_eq, hd_eq⟩ := Prod.mk.inj heq; subst hd_eq
      have hy_eq : equivY hr hm (kB, t₁) = equivY hr hm (kB, t₂) := by
        rw [← nextY_prevX hr (equivY hr hm (kB, t₁)) (d := d₁.1) (by omega),
          ← nextY_prevX hr (equivY hr hm (kB, t₂)) (d := d₁.1) (by omega), hx_eq]
      exact Prod.ext ((Prod.mk.inj ((equivY hr hm).injective hy_eq)).2) rfl
    let S := (Finset.univ : Finset (Fin (r - 1) × Fin (r - 2))).image f
    have hsub : S ⊆ crossPair hr S₀ := fun p hp ↦ by
      obtain ⟨⟨t, d⟩, _, rfl⟩ := Finset.mem_image.mp hp
      rw [mem_crossPair_iff]; dsimp [f]
      rw [nextY_prevX hr _ (by omega), hx_mono _, hy_kB t]; tauto
    have hcard : S.card = (r - 1) * (r - 2) := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hge_r : r ≤ (r - 1) * (r - 2) := by
      have := Nat.mul_le_mul_right (r - 1) (by omega : 2 ≤ r - 2)
      rw [mul_comm (r - 2)] at this; omega
    calc r ≤ (r - 1) * (r - 2) := hge_r
      _ = S.card := hcard.symm
      _ ≤ (crossPair hr S₀).card := Finset.card_le_card hsub
  · push Not at hx_mono
    obtain ⟨i₁, hi₁⟩ := hx_mono
    let P : Fin (prop9B r m) → Prop :=
      fun k ↦ Prop9Vert.x (equivX (k, ⟨0, by omega⟩)) ∈ S₀
    have hx_iff_P : ∀ i : Fin (prop9N r m), Prop9Vert.x i ∈ S₀ ↔ P (aBlock i) := fun i ↦ by
      obtain ⟨j, hj⟩ := aBlock_eq_iff.mp (rfl : aBlock i = aBlock i)
      have h1 := hcapA (aBlock i) j; rwa [hj] at h1
    have hex_split : ∃ k₁ k₂ : Fin (prop9B r m),
        (P k₁ ∧ ¬ P (succB k₁)) ∧ (¬ P k₂ ∧ P (succB k₂)) := by
      rw [hx_iff_P i₁, hx_iff_P i₀] at hi₁
      rcases hi₁ with ⟨h1, h0⟩ | ⟨h1, h0⟩
      · obtain ⟨k₁, hk₁⟩ := exists_succB_transition h1 h0
        obtain ⟨k₂, hk₂⟩ := exists_succB_transition (P := fun k ↦ ¬ P k) h0 (not_not.mpr h1)
        exact ⟨k₁, k₂, hk₁, hk₂.1, not_not.mp hk₂.2⟩
      · obtain ⟨k₁, hk₁⟩ := exists_succB_transition h0 h1
        obtain ⟨k₂, hk₂⟩ := exists_succB_transition (P := fun k ↦ ¬ P k) h1 (not_not.mpr h0)
        exact ⟨k₁, k₂, hk₁, hk₂.1, not_not.mp hk₂.2⟩
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := hex_split
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hk₂.1 (h ▸ hk₁.1)
    let stepCross : Fin (prop9N r m) → Fin (prop9N r m) × Fin (r - 2) := fun x ↦
      if (x, ⟨1, by omega⟩) ∈ crossPair hr S₀ then (x, ⟨1, by omega⟩)
      else (succN hr x, ⟨0, by omega⟩)
    have hstepCross_inj : Function.Injective stepCross := fun x₁ x₂ heq ↦ by
      dsimp [stepCross] at heq; split_ifs at heq with h1 h2 h2
      · exact (Prod.mk.inj heq).1
      · have := congrArg (fun p ↦ p.2.1) heq; simp at this
      · have := congrArg (fun p ↦ p.2.1) heq; simp at this
      · exact succN_injective hr (Prod.mk.inj heq).1
    let vertOf : Bool × Fin (r - 1) → Fin (prop9N r m) :=
      fun q ↦ equivX (if q.1 then k₁ else k₂, q.2)
    have hvertOf_inj : Function.Injective vertOf := fun ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq ↦ by
      obtain ⟨hk_eq, hj_eq⟩ := Prod.mk.inj (equivX.injective heq); subst hj_eq
      cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (hk_ne hk_eq.symm) |
        exact False.elim (hk_ne hk_eq)
    let S := (Finset.univ : Finset (Bool × Fin (r - 1))).image (stepCross ∘ vertOf)
    have hsub : S ⊆ crossPair hr S₀ := fun p hp ↦ by
      obtain ⟨⟨b, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
      dsimp only [Function.comp_apply, stepCross]
      let x := vertOf (b, j)
      have hx_opp : Prop9Vert.x x ∈ S₀ ↔ Prop9Vert.x (succN hr x) ∉ S₀ := by
        rw [hx_iff_P x, hx_iff_P (succN hr x), aBlock_succN hr x,
          show aBlock x = (if b then k₁ else k₂) from aBlock_equivX (if b then k₁ else k₂) j]
        cases b <;> simp [hk₁.1, hk₁.2, hk₂.1, hk₂.2]
      split_ifs with h1; · exact h1
      rw [mem_crossPair_iff] at h1 ⊢; dsimp only at h1 ⊢
      rw [nextY_zero hr (succN hr x)]
      change Prop9Vert.x (succN hr x) ∈ S₀ ↔ Prop9Vert.y (succN hr x) ∉ S₀
      change ¬ (Prop9Vert.x x ∈ S₀ ↔ Prop9Vert.y (succN hr x) ∉ S₀) at h1; tauto
    have hcard : S.card = 2 * (r - 1) := by
      rw [Finset.card_image_of_injective _ (hstepCross_inj.comp hvertOf_inj),
        Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    calc r ≤ 2 * (r - 1) := by omega
      _ = S.card := hcard.symm
      _ ≤ (crossPair hr S₀).card := Finset.card_le_card hsub

private lemma le_sum_sdiff_of_cap {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    {S₀ : Finset (Prop9Vert r m)} {u partner : Prop9Vert r m} {fib : Finset (Prop9Vert r m)}
    (hu : u ∈ S₀) (hne : u ≠ partner) (hcard : fib.card = r - 1)
    (hnbr_u : (prop9Graph hr hm).neighborFinset u = fib ∪ {partner})
    (hnbr_p : (prop9Graph hr hm).neighborFinset partner = fib ∪ {u})
    (hfib_disj : ∀ w ∈ fib, w ∉ S₀) :
    r ≤ ∑ v ∈ S₀, ((prop9Graph hr hm).neighborFinset v \ S₀).card := by
  let f : Prop9Vert r m → ℕ := fun v ↦ ((prop9Graph hr hm).neighborFinset v \ S₀).card
  change r ≤ ∑ v ∈ S₀, f v
  by_cases hp : partner ∈ S₀
  · have hpair_sub : ({u, partner} : Finset _) ⊆ S₀ := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hu
      · rw [Finset.mem_singleton.mp hw']; exact hp
    have hfu : r - 1 ≤ f u := hcard ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_sdiff.mpr ⟨hnbr_u ▸ Finset.mem_union_left _ hw, hfib_disj w hw⟩
    have hfp : r - 1 ≤ f partner := hcard ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_sdiff.mpr ⟨hnbr_p ▸ Finset.mem_union_left _ hw, hfib_disj w hw⟩
    calc r ≤ (r - 1) + (r - 1) := by omega
      _ ≤ f u + f partner := Nat.add_le_add hfu hfp
      _ = ∑ v ∈ ({u, partner} : Finset _), f v := (Finset.sum_pair hne).symm
      _ ≤ ∑ v ∈ S₀, f v := Finset.sum_le_sum_of_subset hpair_sub
  · have hsdiff : (prop9Graph hr hm).neighborFinset u \ S₀ =
        (prop9Graph hr hm).neighborFinset u := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro w hw; rw [hnbr_u, Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with hw | rfl <;> [exact hfib_disj w hw; exact hp]
    have hfu : f u = r := by
      dsimp [f]
      rw [hsdiff, SimpleGraph.card_neighborFinset_eq_degree, prop9Graph_isRegularOfDegree hr hm u]
    calc r = f u := hfu.symm
      _ ≤ ∑ v ∈ S₀, f v := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu

private lemma le_card_edgeBoundary_of_xy_disjoint {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    {S₀ : Finset (Prop9Vert r m)} (hS₀ : S₀.Nonempty)
    (hx : ∀ i : Fin (prop9N r m), Prop9Vert.x i ∉ S₀)
    (hy : ∀ j : Fin (prop9N r m), Prop9Vert.y j ∉ S₀) :
    r ≤ ((prop9Graph hr hm).edgeBoundaryFinset S₀).card := by
  rw [(prop9Graph hr hm).card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S₀]
  obtain ⟨u, hu⟩ := hS₀
  cases u with
  | x i => exact False.elim (hx i hu)
  | y j => exact False.elim (hy j hu)
  | capA k c =>
    refine le_sum_sdiff_of_cap hr hm hu (by cases c <;> simp) (card_aFiberFinset k)
      (neighborFinset_capA hr hm k c) (by simpa [Bool.not_not] using neighborFinset_capA hr hm k !c)
      fun w hw ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw; exact hx _
  | capB k c =>
    refine le_sum_sdiff_of_cap hr hm hu (by cases c <;> simp) (card_bFiberFinset hr hm k)
      (neighborFinset_capB hr hm k c) (by simpa [Bool.not_not] using neighborFinset_capB hr hm k !c)
      fun w hw ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw; exact hy _

private lemma prop9Graph_isEdgeConnected {r m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m) :
    (prop9Graph hr hm).IsEdgeConnected r := by
  rw [SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset]
  intro S₀ hS₀ hS₀c
  by_cases hxy_in : ∃ u : Prop9Vert r m, isXOrY u = true ∧ u ∈ S₀
  · by_cases hxy_out : ∃ v : Prop9Vert r m, isXOrY v = true ∧ v ∉ S₀
    · obtain ⟨u, hu_xy, hu⟩ := hxy_in
      obtain ⟨v, hv_xy, hv⟩ := hxy_out
      have hcross_ge := card_crossPair_ge_of_xy_split hr hm S₀ hu_xy hv_xy hu hv
      by_cases hcapA_mono : ∀ k : Fin (prop9B r m),
          IsCapMono hr S₀ (Prop9Vert.capA k) (fun j ↦ Prop9Vert.x (equivX (k, j)))
      · by_cases hcapB_mono : ∀ k : Fin (prop9B r m),
            IsCapMono hr S₀ (Prop9Vert.capB k) (fun t ↦ Prop9Vert.y (equivY hr hm (k, t)))
        · calc r ≤ (crossPair hr S₀).card :=
                le_card_crossPair_of_caps_mono hr hm S₀ hu_xy hv_xy hu hv
                  (fun k ↦ (hcapA_mono k).1) (fun k ↦ (hcapB_mono k).1)
            _ = ((crossPair hr S₀).map (crossPairEdge hr hm)).card := (Finset.card_map _).symm
            _ ≤ ((prop9Graph hr hm).edgeBoundaryFinset S₀).card :=
                Finset.card_le_card (map_crossPair_subset_edgeBoundary hr hm S₀)
        · push Not at hcapB_mono; obtain ⟨k, hk⟩ := hcapB_mono
          exact le_card_edgeBoundary_of_cap_split hr hm S₀ hcross_ge
            (Prop9Vert.capB k) (fun t ↦ Prop9Vert.y (equivY hr hm (k, t))) (by simp)
            (fun _ _ h ↦ (Prod.mk.inj ((equivY hr hm).injective (Prop9Vert.y.inj h))).2)
            (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [prop9Adj, bBlock_equivY])
            (notMem_crossPair_map_of_capB hr hm S₀ k) hk
      · push Not at hcapA_mono; obtain ⟨k, hk⟩ := hcapA_mono
        exact le_card_edgeBoundary_of_cap_split hr hm S₀ hcross_ge
          (Prop9Vert.capA k) (fun j ↦ Prop9Vert.x (equivX (k, j))) (by simp)
          (fun _ _ h ↦ (Prod.mk.inj (equivX.injective (Prop9Vert.x.inj h))).2)
          (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [prop9Adj, aBlock_equivX])
          (notMem_crossPair_map_of_capA hr hm S₀ k) hk
    · push Not at hxy_out
      rw [← (prop9Graph hr hm).edgeBoundaryFinset_compl S₀]
      exact le_card_edgeBoundary_of_xy_disjoint hr hm hS₀c
        (fun i hi ↦ absurd (hxy_out (.x i) rfl) (by simpa using hi))
        (fun j hj ↦ absurd (hxy_out (.y j) rfl) (by simpa using hj))
  · push Not at hxy_in
    exact le_card_edgeBoundary_of_xy_disjoint hr hm hS₀
      (fun i ↦ hxy_in (.x i) rfl) (fun j ↦ hxy_in (.y j) rfl)

/-! ### 6. Isomorphism Transport to `Fin n` and Main Infinite-Family Theorem -/

private lemma exists_counterexample_on_fin {r m n : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (hn : Fintype.card (Prop9Vert r m) = n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected r ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        Even W.ncard ∧
        G.IsIndepSet W ∧
        (∀ v : Fin n, (G.neighborSet v ∩ W).ncard ≤ 2) ∧
        ¬ HasSpanningPathCycleSystem G W := by
  classical
  let e : Prop9Vert r m ≃ Fin n := Fintype.equivFinOfCardEq hn
  let G : SimpleGraph (Fin n) := (prop9Graph hr hm).comap e.symm
  let iso : G ≃g prop9Graph hr hm := SimpleGraph.Iso.comap e.symm (prop9Graph hr hm)
  let W : Set (Fin n) := e '' prop9W hr hm
  refine ⟨G, inferInstance, ?_, ?_, ?_, W, ?_, ?_, ?_, ?_⟩
  · intro ⟨emb⟩; exact prop9Graph_isStarFree hr hm ⟨iso.toEmbedding.comp emb⟩
  · exact (SimpleGraph.Iso.isEdgeConnected_iff iso).mp (prop9Graph_isEdgeConnected hr hm)
  · intro i
    rw [← G.ncard_neighborSet i]
    have hnbr : G.neighborSet i = e '' (prop9Graph hr hm).neighborSet (e.symm i) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, G, SimpleGraph.comap_adj, Set.mem_image]
      constructor
      · exact fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩
      · rintro ⟨u, hu, rfl⟩; simpa using hu
    rw [hnbr, Set.ncard_image_of_injective _ e.injective, (prop9Graph hr hm).ncard_neighborSet,
      prop9Graph_isRegularOfDegree hr hm]
  · rw [Set.ncard_image_of_injective _ e.injective]; exact even_ncard_prop9W hr hm
  · intro i hi j hj hij hadj
    obtain ⟨u, hu, rfl⟩ := hi; obtain ⟨v, hv, rfl⟩ := hj
    have hadj₀ : (prop9Graph hr hm).Adj u v := by
      have h : (prop9Graph hr hm).Adj (e.symm (e u)) (e.symm (e v)) := hadj
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h
    exact isIndepSet_prop9W hr hm hu hv (fun h ↦ hij (congrArg e h)) hadj₀
  · intro i
    have heq : G.neighborSet i ∩ W =
        e '' ((prop9Graph hr hm).neighborSet (e.symm i) ∩ prop9W hr hm) := by
      ext j
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, G, SimpleGraph.comap_adj, W,
        Set.mem_image]
      constructor
      · rintro ⟨hadj, ⟨u, hu, rfl⟩⟩
        have hadj' : (prop9Graph hr hm).Adj (e.symm i) u := by rwa [e.symm_apply_apply] at hadj
        exact ⟨u, ⟨hadj', hu⟩, rfl⟩
      · rintro ⟨u, ⟨hadj, hu⟩, rfl⟩
        have hadj' : (prop9Graph hr hm).Adj (e.symm i) (e.symm (e u)) := by
          rwa [e.symm_apply_apply]
        exact ⟨hadj', ⟨u, hu, rfl⟩⟩
    rw [heq, Set.ncard_image_of_injective _ e.injective]
    exact ncard_neighborSet_inter_prop9W_le_two hr hm (e.symm i)
  · intro hsys
    obtain ⟨F, hFG, hFdeg⟩ := (hasSpanningPathCycleSystem_iff_exists_degree_subgraph G W).mp hsys
    let F₀ : SimpleGraph (Prop9Vert r m) := F.comap e
    have hF₀_le : F₀ ≤ prop9Graph hr hm := fun u v hadj ↦ by
      have h : (prop9Graph hr hm).Adj (e.symm (e u)) (e.symm (e v)) := hFG hadj
      rwa [e.symm_apply_apply, e.symm_apply_apply] at h
    have hF₀_deg : ∀ u : Prop9Vert r m,
        (F₀.neighborSet u).ncard = pathCycleDegree (prop9W hr hm) u := by
      intro u
      have hnbr : F₀.neighborSet u = e.symm '' F.neighborSet (e u) := by
        ext v
        simp only [SimpleGraph.mem_neighborSet, F₀, SimpleGraph.comap_adj, Set.mem_image]
        exact ⟨fun h ↦ ⟨e v, h, e.symm_apply_apply v⟩, fun ⟨_, hj, hje⟩ ↦ by subst hje; simpa⟩
      have hmem : e u ∈ W ↔ u ∈ prop9W hr hm := e.injective.mem_set_image
      rw [hnbr, Set.ncard_image_of_injective _ e.symm.injective, hFdeg (e u)]
      by_cases hu : u ∈ prop9W hr hm
      · rw [pathCycleDegree_of_mem (hmem.mpr hu), pathCycleDegree_of_mem hu]
      · rw [pathCycleDegree_of_notMem (mt hmem.mp hu), pathCycleDegree_of_notMem hu]
    exact not_hasSpanningPathCycleSystem_prop9W hr hm
      ((hasSpanningPathCycleSystem_iff_exists_degree_subgraph _ _).mpr ⟨F₀, hF₀_le, hF₀_deg⟩)

/-- For every integer $r \ge 4$, infinitely many vertex orders $n \in \mathbb{N}$ admit a
$K_{1, r}$-free, $r$-edge-connected, $r$-regular simple graph $G$ on `Fin n` and an even-sized
independent set $W \subseteq V(G)$ satisfying $|N_G(v) \cap W| \le 2$ for every vertex $v$ such
that $G$ has no spanning path-cycle system with respect to $W$. -/
theorem infinite_counterexamples_neighborSet_inter_le_two
    {r : ℕ} (hr : 4 ≤ r) :
    {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsStarFree G r ∧
      G.IsEdgeConnected r ∧
      G.IsRegularOfDegree r ∧
      ∃ W : Set (Fin n),
        Even W.ncard ∧
        G.IsIndepSet W ∧
        (∀ v : Fin n, (G.neighborSet v ∩ W).ncard ≤ 2) ∧
        ¬ HasSpanningPathCycleSystem G W}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ Fintype.card (Prop9Vert r (k + 2))
  have hf_strict : StrictMono f := fun k₁ k₂ hk ↦ by
    dsimp [f]; rw [card_prop9Vert, card_prop9Vert]
    have hb : prop9B r (k₁ + 2) < prop9B r (k₂ + 2) := by
      unfold prop9B
      have := Nat.mul_lt_mul_of_pos_right (by omega : k₁ + 2 < k₂ + 2) (by omega : 0 < r - 1)
      omega
    have hN : prop9N r (k₁ + 2) < prop9N r (k₂ + 2) :=
      Nat.mul_lt_mul_of_pos_right hb (by omega)
    omega
  refine (Set.infinite_range_of_injective hf_strict.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact exists_counterexample_on_fin hr (by omega : 2 ≤ k + 2) rfl

end Papers.arxiv_2508_11302

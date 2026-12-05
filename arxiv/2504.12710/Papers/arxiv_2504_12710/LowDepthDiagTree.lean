module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.LowDepthAux

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Depth `d`-ary Linear-Combination Tree and Case 2 Diagonal Unitary Synthesis

This module constructs the reusable parallel `d`-ary linear-combination tree over prime qudit
dimension `d` (Section 3.4 of arXiv:2504.12710) and establishes the large-ancilla regime (Case 2,
`m ≥ 4 * d^(n - 1)`) of low-depth diagonal unitary synthesis.

## Main results

* `tracks_adjoint` — exact uncomputation tracking for `QuditCircuit.adjoint`.
* `exists_prefixTree_circuit` — parallel `k`-level `d`-ary linear-combination tree using at most
  `3 * d^k` ancillas, depth `≤ 4 * k * max 1 (Nat.clog 2 d) + 1`, and size `≤ 5 * d^k`.
* `lowDepth_diagUnitary_case2` — for `2 ≤ n` and `4 * d^(n - 1) ≤ m`, any `n`-qudit diagonal
  unitary is implemented with clean ancillas in depth `≤ 34 * n * max 1 (Nat.clog 2 d)` and size
  `≤ 30 * d^(n - 1)`.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Tracking utilities and elementary `Nat.clog` / geometric bounds -/

/-- Exact uncomputation tracking: if a zero-phase circuit `C` maps wire state `st₀` to `st₁`, then
its 3-layer-per-gate `adjoint` maps `st₁` cleanly back to `st₀` with zero phase. -/
theorem tracks_adjoint {d n m : ℕ} [NeZero d] {C : QuditCircuit d (n + m)}
    {st₀ st₁ : Fin (n + m) → (Fin n → ZMod d)} (h : Tracks C st₀ st₁ 0) :
    Tracks C.adjoint st₁ st₀ 0 := by
  refine tracks_of_forall fun x ↦ ?_
  have hx := h.apply x
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hx ⊢
  rw [QuditCircuit.eval_adjoint, ← hx, ← Cslib.Quantum.unitaryEquiv_mul,
    inv_mul_cancel, Cslib.Quantum.unitaryEquiv_one]

/-- Geometric-series bound `∑_{i=0}^k d^i ≤ 2 * d^k` for `d ≥ 2`. -/
theorem geom_sum_pow_le {d : ℕ} (hd : 1 < d) :
    ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), d ^ i) ≤ 2 * d ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := geom_sum_pow_le hd k
    have hpow : d ^ (k + 1) = d * d ^ k := by rw [pow_succ']
    have h2 : 2 * d ^ k ≤ d * d ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Geometric-series identity `(d - 1) * ∑_{i=0}^{k-1} d^i = d^k - 1`. -/
theorem mul_geom_sum_pow_eq (d : ℕ) (hd : 1 < d) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, d ^ i * (d - 1)) = d ^ k - 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_geom_sum_pow_eq d hd k]
    have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have hmul : d ^ k * (d - 1) = d ^ (k + 1) - d ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have hle : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    omega

/-- Upper bound `Nat.clog 2 (d ^ k) ≤ k * Nat.clog 2 d`. -/
theorem clog_pow_le {d : ℕ} (k : ℕ) : Nat.clog 2 (d ^ k) ≤ k * Nat.clog 2 d := by
  refine Nat.clog_le_of_le_pow ?_
  calc d ^ k ≤ (2 ^ Nat.clog 2 d) ^ k :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by omega : 1 < 2) d) k
    _ = 2 ^ (k * Nat.clog 2 d) := by rw [← pow_mul, mul_comm]

/-- Upper bound `Nat.clog 2 (d + 1) ≤ Nat.clog 2 d + 1` for `d ≥ 1`. -/
theorem clog_add_one_le {d : ℕ} (hd : 1 ≤ d) : Nat.clog 2 (d + 1) ≤ Nat.clog 2 d + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 := Nat.le_pow_clog (by omega : 1 < 2) d
  rw [pow_succ]
  omega

/-- Tracking a `flatMap` of zero-phase circuits whose updates commute along a list. -/
theorem tracks_flatMap_zero {ι : Type*} {d n m : ℕ} [NeZero d] :
    ∀ (L : List ι) (C : ι → QuditCircuit d (n + m))
      (st : List ι → Fin (n + m) → Fin n → ZMod d),
      (∀ (a : ι) (l : List ι), Tracks (C a) (st (a :: l)) (st l) 0) →
      Tracks (L.flatMap C) (st L) (st []) 0
  | [], _, _, _ => tracks_nil _
  | a :: l, C, st, hstep => by
    rw [List.flatMap_cons]
    refine tracks_congr (tracks_append (hstep a l) (tracks_flatMap_zero l C st hstep)) rfl ?_
    simp

/-- Helper: `foldl` of disjoint `Function.update`s acts independently on each updated coordinate. -/
private theorem foldl_update_apply {α β : Type*} [DecidableEq α] :
    ∀ (L : List (α × β)) (f : α → β),
      (L.map Prod.fst).Nodup →
      ∀ (w : α),
        L.foldl (fun g p ↦ Function.update g p.1 p.2) f w =
          match L.find? (fun p ↦ decide (p.1 = w)) with
          | some p => p.2
          | none => f w
  | [], f, _, w => by simp
  | (a, b) :: l, f, hnd, w => by
    have hnd' := List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    rw [List.foldl_cons, foldl_update_apply l (Function.update f a b) hnd'.2 w]
    by_cases hwa : a = w
    · subst hwa
      have hnone : l.find? (fun p ↦ decide (p.1 = a)) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [decide_eq_true_eq]
        intro hpa
        exact hnd'.1 (List.mem_map.mpr ⟨p, hp, hpa⟩)
      simp [hnone]
    · simp [hwa, Ne.symm hwa]

/-- Specialized `foldl` tracking for a list of `SUM` pairs with pairwise disjoint supports. -/
private theorem foldl_sum_disjoint_apply {d n m : ℕ}
    (pairs : List (Fin (n + m) × Fin (n + m)))
    (hdisj : pairs.Pairwise fun p q ↦
      Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2})
    (st : Fin (n + m) → Fin n → ZMod d) :
    pairs.foldl (fun s p ↦ Function.update s p.2 (s p.2 + s p.1)) st =
      pairs.foldl (fun s p ↦ Function.update s p.2 (st p.2 + st p.1)) st := by
  induction pairs generalizing st with
  | nil => rfl
  | cons p ps ih =>
    have hpw := List.pairwise_cons.mp hdisj
    rw [List.foldl_cons, List.foldl_cons, ih hpw.2]
    have hcongr : ∀ (l : List (Fin (n + m) × Fin (n + m)))
        (s₁ s₂ : Fin (n + m) → Fin n → ZMod d) (init : Fin (n + m) → Fin n → ZMod d),
        (∀ q ∈ l, s₁ q.1 = s₂ q.1 ∧ s₁ q.2 = s₂ q.2) →
        l.foldl (fun s q ↦ Function.update s q.2 (s₁ q.2 + s₁ q.1)) init =
        l.foldl (fun s q ↦ Function.update s q.2 (s₂ q.2 + s₂ q.1)) init := by
      intro l
      induction l with
      | nil => intro _ _ _ _; rfl
      | cons q qs ihq =>
        intro s₁ s₂ init hq
        have hq0 := hq q List.mem_cons_self
        rw [List.foldl_cons, List.foldl_cons, hq0.1, hq0.2]
        exact ihq s₁ s₂ _ fun r hr ↦ hq r (List.mem_cons_of_mem _ hr)
    refine hcongr ps _ st _ fun q hq ↦ ?_
    have hd := hpw.1 q hq
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton] at hd
    have hq1 : q.1 ≠ p.2 := fun h ↦ hd (Or.inr rfl) (Or.inl h.symm)
    have hq2 : q.2 ≠ p.2 := fun h ↦ hd (Or.inr rfl) (Or.inr h.symm)
    exact ⟨Function.update_of_ne hq1 _ _, Function.update_of_ne hq2 _ _⟩

private theorem foldl_sum_eq_foldl_map {α β : Type*} [DecidableEq α] [Add β]
    (l : List (α × α)) (ref init : α → β) :
    l.foldl (fun s p ↦ Function.update s p.2 (ref p.2 + ref p.1)) init =
      (l.map fun p ↦ (p.2, ref p.2 + ref p.1)).foldl
        (fun s q ↦ Function.update s q.1 q.2) init := by
  induction l generalizing init with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldl_cons]; exact ih _

/-! ### 2. Reusable `k`-level `d`-ary linear-combination tree -/

/-- Exact cardinality of Bank 1: `∑_{r=0}^{k-1} d^r * (d - 1) = d^k - 1`. -/
private theorem card_bank1_idx {d : ℕ} [NeZero d] (hd : 1 < d) (k : ℕ) :
    Fintype.card (Σ r : Fin k, (Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0}) = d ^ k - 1 := by
  rw [Fintype.card_sigma]
  have hterm : ∀ r : Fin k,
      Fintype.card ((Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0}) = d ^ r.1 * (d - 1) := fun r ↦ by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hsub : Fintype.card {a : ZMod d // a ≠ 0} = d - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    rw [hsub]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ d ^ r * (d - 1)) k]
  exact mul_geom_sum_pow_eq d hd k

/-- Exact cardinality of Bank 2: `∑_{r=0}^k d^r ≤ 2 * d^k`. -/
private theorem card_bank2_idx_le {d : ℕ} [NeZero d] (hd : 1 < d) (k : ℕ) :
    Fintype.card (Σ r : Fin (k + 1), Fin r.1 → ZMod d) ≤ 2 * d ^ k := by
  rw [Fintype.card_sigma]
  have hterm : ∀ r : Fin (k + 1), Fintype.card (Fin r.1 → ZMod d) = d ^ r.1 := fun r ↦ by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun r ↦ d ^ r) (k + 1)]
  exact geom_sum_pow_le hd k

/-- Extend a length-`r` prefix `c : Fin r → ZMod d` by zeros to a length-`n` vector (`r ≤ n`). -/
def padPrefix {d n r : ℕ} (_hr : r ≤ n) (c : Fin r → ZMod d) : Fin n → ZMod d :=
  fun j ↦ if hj : j.1 < r then c ⟨j.1, hj⟩ else 0

theorem padPrefix_apply {d n r : ℕ} (hr : r ≤ n) (c : Fin r → ZMod d) (j : Fin n) :
    padPrefix hr c j = if hj : j.1 < r then c ⟨j.1, hj⟩ else 0 := by
  simp only [padPrefix]

theorem padPrefix_zero {d n : ℕ} (h0 : 0 ≤ n) (c : Fin 0 → ZMod d) :
    padPrefix h0 c = 0 := by
  ext j; simp [padPrefix]

theorem padPrefix_snoc {d n r : ℕ} (hr : r + 1 ≤ n) (c : Fin r → ZMod d) (a : ZMod d) :
    padPrefix hr (Fin.snoc c a) =
      padPrefix (by omega : r ≤ n) c + a • Pi.single ⟨r, by omega⟩ 1 := by
  ext j
  simp only [padPrefix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hjr : j.1 < r
  · have hj1 : j.1 < r + 1 := by omega
    have hne : j ≠ ⟨r, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp only at this; omega
    simp only [hj1, hjr, ↓reduceDIte, hne, ↓reduceIte, mul_zero, add_zero]
    rw [show (⟨j.1, hj1⟩ : Fin (r + 1)) = (⟨j.1, hjr⟩ : Fin r).castSucc from rfl, Fin.snoc_castSucc]
  · by_cases hjeq : j.1 = r
    · have hj1 : j.1 < r + 1 := by omega
      have hje : j = ⟨r, by omega⟩ := Fin.ext hjeq
      simp only [hj1, hjr, ↓reduceDIte]
      simp only [hje, ↓reduceIte, mul_one, zero_add]
      exact Fin.snoc_last (α := fun _ ↦ ZMod d) a c
    · have hj1 : ¬ j.1 < r + 1 := by omega
      have hne : j ≠ ⟨r, by omega⟩ := fun h ↦ hjeq (congr_arg Fin.val h)
      simp only [hj1, hjr, ↓reduceDIte, hne, ↓reduceIte, mul_zero, add_zero]

theorem padPrefix_snoc_one_mem {d n : ℕ} [NeZero d] (m : Fin n) (c : Fin m.1 → ZMod d) :
    padPrefix (by omega : m.1 + 1 ≤ n) (Fin.snoc c 1) ∈ projRepsAt d n m := by
  rw [mem_projRepsAt]
  constructor
  · simp only [padPrefix, show m.1 < m.1 + 1 by omega, ↓reduceDIte]
    rw [show (⟨m.1, by omega⟩ : Fin (m.1 + 1)) = Fin.last m.1 from rfl, Fin.snoc_last]
  · intro j hj
    have hnot : ¬ j.1 < m.1 + 1 := by
      have : m.1 < j.1 := hj; omega
    simp [padPrefix, hnot]

theorem padPrefix_snoc_one_bijective {d n : ℕ} [NeZero d] (m : Fin n) :
    Function.Bijective (fun c : Fin m.1 → ZMod d ↦
      (⟨padPrefix (by omega : m.1 + 1 ≤ n) (Fin.snoc c 1), padPrefix_snoc_one_mem m c⟩ :
        {v // v ∈ projRepsAt d n m})) := by
  constructor
  · intro c₁ c₂ h
    have hv := congr_arg Subtype.val h
    ext i
    have hi := congr_fun hv ⟨i.1, by omega⟩
    simp only [padPrefix, show i.1 < m.1 + 1 by omega, ↓reduceDIte] at hi
    rw [show (⟨i.1, by omega⟩ : Fin (m.1 + 1)) = i.castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
    exact hi
  · rintro ⟨v, hv⟩
    rw [mem_projRepsAt] at hv
    refine ⟨fun i ↦ v ⟨i.1, lt_trans i.2 m.2⟩, Subtype.ext ?_⟩
    ext j
    simp only [padPrefix]
    by_cases hjm : j.1 < m.1
    · simp only [show j.1 < m.1 + 1 by omega, ↓reduceDIte]
      rw [show (⟨j.1, by omega⟩ : Fin (m.1 + 1)) = (⟨j.1, hjm⟩ : Fin m.1).castSucc from rfl,
        Fin.snoc_castSucc]
    · by_cases hje : j.1 = m.1
      · simp only [show j.1 < m.1 + 1 by omega, ↓reduceDIte]
        rw [show (⟨j.1, by omega⟩ : Fin (m.1 + 1)) = Fin.last m.1 from Fin.ext hje,
          Fin.snoc_last, show j = m from Fin.ext hje, hv.1]
      · simp only [show ¬ j.1 < m.1 + 1 by omega, ↓reduceDIte]
        have hlt : m < j := Fin.mk_lt_mk.mpr (by omega)
        exact (hv.2 j hlt).symm

/-- **Reusable `k`-level `d`-ary linear-combination tree**: for prime `d`, `k ≤ n`, and
`3 * d^k ≤ m`, builds a zero-phase circuit `Ctree` touching only data wires `< k` and ancillas in
`[n, n + 3 * d^k)` with depth `≤ 4 * k * max 1 (Nat.clog 2 d) + 1` and size `≤ 5 * d^k`,
computing every prefix combination `∑_{i < r} c_i x_i` (`0 ≤ r ≤ k`, `c : Fin r → ZMod d`) onto
distinct ancilla wires `nodeWire r c`, while leaving all data wires `0..n-1` and all ancillas
`≥ n + 3 * d^k` untouched. -/
theorem exists_prefixTree_circuit {d n m k : ℕ} [Fact (Nat.Prime d)]
    (hkn : k ≤ n) (hm : 3 * d ^ k ≤ m) :
    ∃ (nodeWire : (r : Fin (k + 1)) → (Fin r.1 → ZMod d) → Fin (n + m))
      (Ctree : QuditCircuit d (n + m))
      (stTree : Fin (n + m) → Fin n → ZMod d),
      Function.Injective (fun p : Σ r : Fin (k + 1), Fin r.1 → ZMod d ↦ nodeWire p.1 p.2) ∧
      (∀ (r : Fin (k + 1)) (c : Fin r.1 → ZMod d),
        n ≤ (nodeWire r c).1 ∧ (nodeWire r c).1 < n + 3 * d ^ k) ∧
      SupportIn (Finset.univ.filter fun w : Fin (n + m) ↦
        w.1 < k ∨ (n ≤ w.1 ∧ w.1 < n + 3 * d ^ k)) Ctree ∧
      QuditCircuit.depth Ctree ≤ 4 * k * max 1 (Nat.clog 2 d) + 1 ∧
      QuditCircuit.size Ctree ≤ 5 * d ^ k ∧
      Tracks Ctree (initWireState d n m) stTree 0 ∧
      (∀ i : Fin n, stTree ⟨i.1, by omega⟩ = Pi.single i 1) ∧
      (∀ w : Fin (n + m), n + 3 * d ^ k ≤ w.1 → stTree w = 0) ∧
      (∀ (r : Fin (k + 1)) (c : Fin r.1 → ZMod d),
        stTree (nodeWire r c) = padPrefix (by omega : r.1 ≤ n) c) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  let S_all : Finset (Fin (n + m)) :=
    Finset.univ.filter fun w : Fin (n + m) ↦ w.1 < k ∨ (n ≤ w.1 ∧ w.1 < n + 3 * d ^ k)
  -- Allocate Bank 1 (`d^k - 1` wires in `[n, n + d^k)`) and Bank 2 (`≤ 2 * d^k` wires in
  -- `[n + d^k, n + 3 * d^k)`).
  let Bank1 := Σ r : Fin k, (Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0}
  let Bank2 := Σ r : Fin (k + 1), Fin r.1 → ZMod d
  let e1 : Bank1 ≃ Fin (d ^ k - 1) := Fintype.equivFinOfCardEq (card_bank1_idx hd k)
  let e2 : Bank2 ≃ Fin (Fintype.card Bank2) := Fintype.equivFin Bank2
  have hcard2 : Fintype.card Bank2 ≤ 2 * d ^ k := card_bank2_idx_le hd k
  let copyWire : Bank1 → Fin (n + m) := fun p ↦
    ⟨n + (e1 p).1, by
      have hp := (e1 p).2
      have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
      omega⟩
  let nodeWireIdx : Bank2 → Fin (n + m) := fun p ↦
    ⟨n + d ^ k + (e2 p).1, by have hp := (e2 p).2; omega⟩
  let nodeWire : (r : Fin (k + 1)) → (Fin r.1 → ZMod d) → Fin (n + m) :=
    fun r c ↦ nodeWireIdx ⟨r, c⟩
  have hcopy_inj : Function.Injective copyWire := fun p₁ p₂ h ↦ by
    apply e1.injective; apply Fin.ext
    have hv := congr_arg Fin.val h; dsimp [copyWire] at hv; omega
  have hnode_inj : Function.Injective nodeWireIdx := fun p₁ p₂ h ↦ by
    apply e2.injective; apply Fin.ext
    have hv := congr_arg Fin.val h; dsimp [nodeWireIdx] at hv; omega
  have hcopy_range : ∀ p : Bank1, n ≤ (copyWire p).1 ∧ (copyWire p).1 < n + d ^ k := fun p ↦ by
    dsimp [copyWire]; have := (e1 p).2; have : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega); omega
  have hnode_range : ∀ p : Bank2,
      n + d ^ k ≤ (nodeWireIdx p).1 ∧ (nodeWireIdx p).1 < n + 3 * d ^ k := fun p ↦ by
    dsimp [nodeWireIdx]; have := (e2 p).2; omega
  have hcopy_ne_node : ∀ (p : Bank1) (q : Bank2), copyWire p ≠ nodeWireIdx q := fun p q h ↦ by
    have h1 := hcopy_range p; have h2 := hnode_range q
    have hv := congr_arg Fin.val h; omega
  -- Phase A: Parallel fanout of data wires `0..k-1` into Bank 1, followed by depth-1 `quditMul`.
  let bank1List : (r : Fin k) → List (Fin (n + m)) := fun r ↦
    ((Finset.univ : Finset ((Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0})).toList).map
      fun ca ↦ copyWire ⟨r, ca⟩
  have hbank1_nd : ∀ r : Fin k, (bank1List r).Nodup := fun r ↦
    (Finset.nodup_toList _).map fun _ _ h ↦ by
      have := hcopy_inj h; exact eq_of_heq (Sigma.mk.inj this).2
  have hbank1_not_src : ∀ r : Fin k, (⟨r.1, by omega⟩ : Fin (n + m)) ∉ bank1List r := fun r h ↦ by
    rcases List.mem_map.mp h with ⟨ca, _, heq⟩
    have := hcopy_range ⟨r, ca⟩
    have hv := congr_arg Fin.val heq; dsimp only at hv; omega
  have hbank1_len : ∀ r : Fin k, (bank1List r).length = d ^ r.1 * (d - 1) := fun r ↦ by
    simp only [bank1List, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hsub : Fintype.card {a : ZMod d // a ≠ 0} = d - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    rw [hsub]
  let fan1Circ : Fin k → QuditCircuit d (n + m) := fun r ↦
    fanoutTree ⟨r.1, by omega⟩ (bank1List r) (hbank1_not_src r) (hbank1_nd r)
  let fan1Supp : Fin k → Finset (Fin (n + m)) := fun r ↦
    insert ⟨r.1, by omega⟩ (bank1List r).toFinset
  have hfan1_disj :
      (List.finRange k).Pairwise fun r₁ r₂ ↦ Disjoint (fan1Supp r₁) (fan1Supp r₂) := by
    refine (List.nodup_finRange k).imp ?_
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [fan1Supp, Finset.mem_insert, List.mem_toFinset, bank1List, List.mem_map] at hw1 hw2
    rcases hw1 with rfl | ⟨ca₁, _, rfl⟩ <;> rcases hw2 with h2 | ⟨ca₂, _, h2⟩
    · exact hne (Fin.ext (by simpa using congr_arg Fin.val h2))
    · have := hcopy_range ⟨r₂, ca₂⟩; have hv := congr_arg Fin.val h2; dsimp only at hv; omega
    · have := hcopy_range ⟨r₁, ca₁⟩; have hv := congr_arg Fin.val h2; dsimp only at hv; omega
    · exact hne (Sigma.mk.inj (hcopy_inj h2)).1.symm
  let Cfan1_pair := parallelCombineWithSupp (List.finRange k) fan1Supp fan1Circ
    (fun r _ ↦ supportIn_fanoutTree _ _ _ _) hfan1_disj
  let Cfan1 : QuditCircuit d (n + m) := Cfan1_pair.1
  have hCfan1_supp : SupportIn S_all Cfan1 := by
    refine supportIn_mono ?_ Cfan1_pair.2
    intro w hw
    have hmem_fold : ∀ (L : List (Fin k)),
        w ∈ L.foldr (fun r s ↦ fan1Supp r ∪ s) ∅ → ∃ r ∈ L, w ∈ fan1Supp r := by
      intro L; induction L with
      | nil => simp
      | cons a l ih =>
        intro h; rw [List.foldr_cons, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact ⟨a, List.mem_cons_self, h1⟩
        · rcases ih h2 with ⟨b, hb, hwb⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hwb⟩
    rcases hmem_fold _ hw with ⟨r, _, hrw⟩
    simp only [fan1Supp, Finset.mem_insert, List.mem_toFinset, bank1List, List.mem_map] at hrw
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hrw with rfl | ⟨ca, _, rfl⟩
    · exact Or.inl r.2
    · have := hcopy_range ⟨r, ca⟩; exact Or.inr ⟨this.1, by omega⟩
  have hCfan1_depth : QuditCircuit.depth Cfan1 ≤ k * Nat.clog 2 d := by
    refine depth_parallelCombineWithSupp_le _ _ _ _ _ _ fun r _ ↦ ?_
    refine le_trans (depth_fanoutTree_le _ _ _ _) ?_
    rw [hbank1_len r]
    have hle : d ^ r.1 * (d - 1) + 1 ≤ d ^ k := by
      have h1 : 1 ≤ d ^ r.1 := Nat.one_le_pow r.1 d (by omega)
      have hmul : d ^ r.1 * (d - 1) = d ^ (r.1 + 1) - d ^ r.1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have hpow1 : d ^ r.1 ≤ d ^ (r.1 + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      have hpow2 : d ^ (r.1 + 1) ≤ d ^ k := Nat.pow_le_pow_right (by omega) r.2
      omega
    exact le_trans (Nat.clog_mono_right 2 hle) (clog_pow_le k)
  have hCfan1_size : QuditCircuit.size Cfan1 = d ^ k - 1 := by
    rw [size_parallelCombineWithSupp]
    have h1 : ∀ r : Fin k, QuditCircuit.size (fan1Circ r) = d ^ r.1 * (d - 1) := fun r ↦ by
      rw [size_fanoutTree, hbank1_len r]
    simp_rw [h1]
    have hto : (List.finRange k).toFinset = Finset.univ := by ext x; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange k), hto,
      Fin.sum_univ_eq_sum_range (fun r ↦ d ^ r * (d - 1)) k]
    exact mul_geom_sum_pow_eq d hd k
  -- Compute state after `Cfan1`: Bank 1 wire `copyWire ⟨r, c, a⟩` holds `e_r`.
  let stAfterFan1 : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ p : Bank1, copyWire p = w then Pi.single ⟨h.choose.1.1, by omega⟩ 1
    else initWireState d n m w
  have hCfan1_tracks : Tracks Cfan1 (initWireState d n m) stAfterFan1 0 := by
    refine tracks_of_eval_eq (eval_parallelCombineWithSupp_eq_flatMap _ _ _ _ _).symm ?_
    let stRem : List (Fin k) → Fin (n + m) → Fin n → ZMod d := fun L w ↦
      if h : ∃ p : Bank1, copyWire p = w then
        if h.choose.1 ∈ L then 0 else Pi.single ⟨h.choose.1.1, by omega⟩ 1
      else initWireState d n m w
    have hstart : stRem (List.finRange k) = initWireState d n m := by
      ext w j
      simp only [stRem]
      split_ifs with h1 h2
      · have hr := hcopy_range h1.choose
        rw [← h1.choose_spec, initWireState_apply]
        simp [show ¬ (copyWire h1.choose).1 < n by omega]
      · exact absurd (List.mem_finRange _) h2
      · rfl
    have hend : stRem [] = stAfterFan1 := by
      ext w j; simp [stRem, stAfterFan1]
    rw [← hstart, ← hend]
    have hstep : ∀ (L : List (Fin k)), L.Nodup →
        Tracks (L.flatMap fan1Circ) (stRem L) (stRem []) 0 := by
      intro L
      induction L with
      | nil => intro _; exact tracks_nil _
      | cons a l ihl =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        have hzero : ∀ w ∈ bank1List a, stRem (a :: l) w = 0 := fun w hw ↦ by
          rcases List.mem_map.mp hw with ⟨ca, _, rfl⟩
          have hex : ∃ p : Bank1, copyWire p = copyWire ⟨a, ca⟩ := ⟨⟨a, ca⟩, rfl⟩
          have hch : hex.choose = ⟨a, ca⟩ := hcopy_inj hex.choose_spec
          simp [stRem, hex, hch]
        have htr := tracks_fanoutTree ⟨a.1, by omega⟩ (bank1List a)
          (hbank1_not_src a) (hbank1_nd a) (stRem (a :: l)) hzero
        have hst_eq : (fun w ↦ if w ∈ bank1List a then stRem (a :: l) ⟨a.1, by omega⟩
            else stRem (a :: l) w) = stRem l := by
          have hsrc_val : stRem (a :: l) ⟨a.1, by omega⟩ = Pi.single ⟨a.1, by omega⟩ 1 := by
            have hnot : ¬ ∃ p : Bank1, copyWire p = ⟨a.1, by omega⟩ := by
              rintro ⟨p, hp⟩
              have := hcopy_range p; have hv := congr_arg Fin.val hp; dsimp only at hv; omega
            simp [stRem, hnot, initWireState_apply, show a.1 < n by omega]
          ext w j
          by_cases hw : w ∈ bank1List a
          · rcases List.mem_map.mp hw with ⟨ca, _, rfl⟩
            have hex : ∃ p : Bank1, copyWire p = copyWire ⟨a, ca⟩ := ⟨⟨a, ca⟩, rfl⟩
            have hch : hex.choose = ⟨a, ca⟩ := hcopy_inj hex.choose_spec
            simp [hw, hsrc_val, stRem, hex, hch, hnd'.1]
          · simp only [hw, ↓reduceIte, stRem]
            by_cases h1 : ∃ p : Bank1, copyWire p = w
            · have hne : h1.choose.1 ≠ a := by
                intro heq
                apply hw
                rw [← h1.choose_spec, List.mem_map]
                cases hcp : h1.choose with
                | mk r' ca' =>
                  rw [hcp] at heq; dsimp only at heq; subst heq
                  exact ⟨ca', Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
              simp only [h1, ↓reduceDIte, List.mem_cons, hne, false_or]
            · simp only [h1, ↓reduceDIte]
        rw [hst_eq] at htr
        refine tracks_congr (tracks_append htr (ihl hnd'.2)) rfl (by simp)
    exact hstep (List.finRange k) (List.nodup_finRange k)
  -- Phase B: Depth-1 `quditMul` layer scaling every Bank 1 wire `copyWire ⟨r, c, a⟩` by `a`.
  let allBank1 : List Bank1 := (Finset.univ : Finset Bank1).toList
  let allBank1Wires : List (Fin (n + m)) := allBank1.map copyWire
  have hallBank1_nd : allBank1Wires.Nodup := (Finset.nodup_toList _).map hcopy_inj
  let mulScale : Fin (n + m) → (ZMod d)ˣ := fun w ↦
    if h : ∃ p : Bank1, copyWire p = w then Units.mk0 h.choose.2.2.1 h.choose.2.2.2 else 1
  let Lmul : QuditLayer d (n + m) :=
    ⟨allBank1Wires.map fun w ↦ QuditGate.single w (quditMul (mulScale w)), by
      rw [List.pairwise_map]
      exact hallBank1_nd.imp fun h ↦ by simp [h]⟩
  have hLmul_supp : SupportIn S_all [Lmul] := by
    rw [supportIn_iff]
    intro L hL g hg
    rcases List.mem_singleton.mp hL with rfl
    rcases List.mem_map.mp hg with ⟨w, hw, rfl⟩
    rcases List.mem_map.mp hw with ⟨p, _, rfl⟩
    have hr := hcopy_range p
    intro u hu
    simp only [QuditGate.support_single, Finset.mem_singleton] at hu
    subst hu
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨hr.1, by omega⟩
  have hLmul_size : QuditCircuit.size [Lmul] = d ^ k - 1 := by
    simp only [QuditCircuit.size_cons, QuditCircuit.size_nil, add_zero, Lmul, List.length_map,
      allBank1Wires, allBank1, Finset.length_toList, Finset.card_univ]
    exact card_bank1_idx hd k
  let stAfterMul : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ p : Bank1, copyWire p = w then
      h.choose.2.2.1 • Pi.single ⟨h.choose.1.1, by omega⟩ 1
    else initWireState d n m w
  have hLmul_tracks : Tracks [Lmul] stAfterFan1 stAfterMul 0 := by
    have htr := tracks_mulLayer stAfterFan1 allBank1Wires hallBank1_nd mulScale
    refine tracks_congr htr ?_ rfl
    have hfold_upd : ∀ (L : List (Fin (n + m))) (s : Fin (n + m) → Fin n → ZMod d),
        L.Nodup →
        L.foldl (fun st w ↦ Function.update st w ((mulScale w : ZMod d) • st w)) s =
        fun w ↦ if w ∈ L then (mulScale w : ZMod d) • s w else s w := by
      intro L
      induction L with
      | nil => intro s _; ext w j; simp
      | cons a l ihl =>
        intro s hnd
        have hnd' := List.nodup_cons.mp hnd
        rw [List.foldl_cons, ihl _ hnd'.2]
        ext w j
        by_cases hwa : w = a
        · subst hwa; simp [hnd'.1]
        · by_cases hwl : w ∈ l <;> simp [hwa, hwl]
    rw [hfold_upd allBank1Wires stAfterFan1 hallBank1_nd]
    ext w j
    by_cases hw : ∃ p : Bank1, copyWire p = w
    · have hmem : w ∈ allBank1Wires :=
        List.mem_map.mpr ⟨hw.choose, Finset.mem_toList.mpr (Finset.mem_univ _), hw.choose_spec⟩
      simp [hw, hmem, mulScale, stAfterFan1, stAfterMul]
    · have hnot : w ∉ allBank1Wires := fun h ↦ by
        rcases List.mem_map.mp h with ⟨p, _, hp⟩; exact hw ⟨p, hp⟩
      simp [hw, hnot, stAfterFan1, stAfterMul]
  -- Phase C: `k` stages `r = 0..k-1`, building Bank 2 levels `0..k` inductively!
  have hpad_bank2_eq : ∀ p₁ p₂ : Bank2, p₁ = p₂ →
      padPrefix (by omega : p₁.1.1 ≤ n) p₁.2 = padPrefix (by omega : p₂.1.1 ≤ n) p₂.2 := by
    rintro p _ rfl; rfl
  let stAtLevel : (lvl : ℕ) → lvl ≤ k → Fin (n + m) → Fin n → ZMod d := fun lvl _ w ↦
    if h : ∃ p : Bank2, nodeWireIdx p = w ∧ p.1.1 ≤ lvl then
      padPrefix (by omega : h.choose.1.1 ≤ n) h.choose.2
    else stAfterMul w
  have hstAt0 : stAtLevel 0 (Nat.zero_le k) = stAfterMul := by
    ext w j
    simp only [stAtLevel]
    split_ifs with h
    · have h0 : h.choose.1.1 = 0 := by have := h.choose_spec.2; omega
      have hpad : padPrefix (by omega : h.choose.1.1 ≤ n) h.choose.2 j = 0 := by
        simp only [padPrefix, show ¬ j.1 < h.choose.1.1 by omega, ↓reduceDIte]
      rw [hpad]
      have hnot1 : ¬ ∃ p : Bank1, copyWire p = w := fun ⟨p, hp⟩ ↦
        hcopy_ne_node p h.choose (hp.trans h.choose_spec.1.symm)
      have hlt_n : ¬ w.1 < n := by
        rw [← h.choose_spec.1]; have := hnode_range h.choose; omega
      simp [stAfterMul, hnot1, initWireState_apply, hlt_n]
    · rfl
  -- Single stage `r : Fin k`: transition `stAtLevel r → stAtLevel (r + 1)`.
  have hstage : ∀ r : Fin k,
      ∃ Cstage : QuditCircuit d (n + m),
        SupportIn S_all Cstage ∧
        QuditCircuit.depth Cstage ≤ Nat.clog 2 d + 2 ∧
        QuditCircuit.size Cstage = d ^ (r.1 + 1) + d ^ r.1 * (d - 1) ∧
        Tracks Cstage (stAtLevel r.1 (by omega)) (stAtLevel (r.1 + 1) (by omega)) 0 := by
    intro r
    let rFin : Fin (k + 1) := ⟨r.1, by omega⟩
    let rNext : Fin (k + 1) := ⟨r.1 + 1, by omega⟩
    have hsn_inj : ∀ (c₁ c₂ : Fin r.1 → ZMod d) (a₁ a₂ : ZMod d),
        nodeWire rNext (Fin.snoc c₁ a₁) = nodeWire rNext (Fin.snoc c₂ a₂) →
        c₁ = c₂ ∧ a₁ = a₂ := fun c₁ c₂ a₁ a₂ h ↦ by
      have hs := hnode_inj (a₁ := ⟨rNext, Fin.snoc c₁ a₁⟩) (a₂ := ⟨rNext, Fin.snoc c₂ a₂⟩) h
      have hsn : Fin.snoc c₁ a₁ = Fin.snoc c₂ a₂ :=
        eq_of_heq (α := Fin (r.1 + 1) → ZMod d) (Sigma.mk.inj hs).2
      refine ⟨?_, ?_⟩
      · ext i; simpa using congr_fun hsn i.castSucc
      · simpa using congr_fun hsn (Fin.last r.1)
    -- Substep C1: parallel fanout from each `nodeWire rFin c` to its `d` children.
    let childList : (Fin r.1 → ZMod d) → List (Fin (n + m)) := fun c ↦
      ((Finset.univ : Finset (ZMod d)).toList).map fun a ↦ nodeWire rNext (Fin.snoc c a)
    have hchild_nd : ∀ c, (childList c).Nodup := fun c ↦
      (Finset.nodup_toList _).map fun a₁ a₂ h ↦ (hsn_inj c c a₁ a₂ h).2
    have hchild_not_src : ∀ c, nodeWire rFin c ∉ childList c := fun c h ↦ by
      rcases List.mem_map.mp h with ⟨a, _, heq⟩
      have h1 := (Sigma.mk.inj (hnode_inj heq)).1
      have hv := congr_arg Fin.val h1; dsimp [rFin, rNext] at hv; omega
    have hchild_len : ∀ c, (childList c).length = d := fun c ↦ by
      simp [childList, ZMod.card]
    let fanC : (Fin r.1 → ZMod d) → QuditCircuit d (n + m) := fun c ↦
      fanoutTree (nodeWire rFin c) (childList c) (hchild_not_src c) (hchild_nd c)
    let fanS : (Fin r.1 → ZMod d) → Finset (Fin (n + m)) := fun c ↦
      insert (nodeWire rFin c) (childList c).toFinset
    let allC : List (Fin r.1 → ZMod d) := (Finset.univ : Finset (Fin r.1 → ZMod d)).toList
    have hfanC_disj : allC.Pairwise fun c₁ c₂ ↦ Disjoint (fanS c₁) (fanS c₂) := by
      refine (Finset.nodup_toList _).imp ?_
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [fanS, Finset.mem_insert, List.mem_toFinset, childList, List.mem_map] at hw1 hw2
      rcases hw1 with h1 | ⟨a₁, _, h1⟩ <;> rcases hw2 with h2 | ⟨a₂, _, h2⟩
      · have heq := h1.symm.trans h2
        exact hne (eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨rFin, c₁⟩) (a₂ := ⟨rFin, c₂⟩) heq)).2)
      · have heq := h2.trans h1
        have hv := congr_arg Fin.val (Sigma.mk.inj (hnode_inj heq)).1
        dsimp [rFin, rNext] at hv; omega
      · have heq := h1.trans h2
        have hv := congr_arg Fin.val (Sigma.mk.inj (hnode_inj heq)).1
        dsimp [rFin, rNext] at hv; omega
      · exact hne (hsn_inj c₁ c₂ a₁ a₂ (h1.trans h2.symm)).1
    let CfanC_pair := parallelCombineWithSupp allC fanS fanC
      (fun c _ ↦ supportIn_fanoutTree _ _ _ _) hfanC_disj
    let CfanC := CfanC_pair.1
    have hCfanC_supp : SupportIn S_all CfanC := by
      refine supportIn_mono ?_ CfanC_pair.2
      intro w hw
      have hmem_fold : ∀ (L : List (Fin r.1 → ZMod d)),
          w ∈ L.foldr (fun c s ↦ fanS c ∪ s) ∅ → ∃ c ∈ L, w ∈ fanS c := by
        intro L; induction L with
        | nil => simp
        | cons a l ih =>
          intro h; rw [List.foldr_cons, Finset.mem_union] at h
          rcases h with h1 | h2
          · exact ⟨a, List.mem_cons_self, h1⟩
          · rcases ih h2 with ⟨b, hb, hwb⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hwb⟩
      rcases hmem_fold _ hw with ⟨c, _, hcw⟩
      simp only [fanS, Finset.mem_insert, List.mem_toFinset, childList, List.mem_map] at hcw
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcw with rfl | ⟨a, _, rfl⟩
      · have hr2 := hnode_range ⟨rFin, c⟩; dsimp only [nodeWire]; exact Or.inr ⟨by omega, hr2.2⟩
      · have hr2 := hnode_range ⟨rNext, Fin.snoc c a⟩; dsimp only [nodeWire]
        exact Or.inr ⟨by omega, hr2.2⟩
    have hCfanC_depth : QuditCircuit.depth CfanC ≤ Nat.clog 2 d + 1 := by
      refine depth_parallelCombineWithSupp_le _ _ _ _ _ _ fun c _ ↦ ?_
      refine le_trans (depth_fanoutTree_le _ _ _ _) ?_
      rw [hchild_len c]
      exact clog_add_one_le (by omega)
    have hCfanC_size : QuditCircuit.size CfanC = d ^ (r.1 + 1) := by
      rw [size_parallelCombineWithSupp]
      have h1 : ∀ c, QuditCircuit.size (fanC c) = d := fun c ↦ by rw [size_fanoutTree, hchild_len c]
      simp_rw [h1, List.map_const', List.sum_replicate, smul_eq_mul]
      simp [allC, Finset.length_toList, ZMod.card, pow_succ]
    -- State after C1: children `(rNext, Fin.snoc c a)` hold `padPrefix c`.
    let stMid : Fin (n + m) → Fin n → ZMod d := fun w ↦
      if h : ∃ p : (Fin r.1 → ZMod d) × ZMod d, nodeWire rNext (Fin.snoc p.1 p.2) = w then
        padPrefix (by omega : r.1 ≤ n) h.choose.1
      else stAtLevel r.1 (by omega) w
    have hCfanC_tracks : Tracks CfanC (stAtLevel r.1 (by omega)) stMid 0 := by
      refine tracks_of_eval_eq (eval_parallelCombineWithSupp_eq_flatMap _ _ _ _ _).symm ?_
      let stRem : List (Fin r.1 → ZMod d) → Fin (n + m) → Fin n → ZMod d := fun L w ↦
        if h : ∃ p : (Fin r.1 → ZMod d) × ZMod d, nodeWire rNext (Fin.snoc p.1 p.2) = w then
          if h.choose.1 ∈ L then 0 else padPrefix (by omega : r.1 ≤ n) h.choose.1
        else stAtLevel r.1 (by omega) w
      have hstart : stRem allC = stAtLevel r.1 (by omega) := by
        ext w j; simp only [stRem]
        split_ifs with h1 h2
        · have hnot : ¬ ∃ q : Bank2, nodeWireIdx q = w ∧ q.1.1 ≤ r.1 := by
            rintro ⟨q, hqw, hqr⟩
            have heq := hnode_inj (hqw.trans h1.choose_spec.symm)
            have hv := congr_arg Fin.val (Sigma.mk.inj heq).1; dsimp [rNext] at hv; omega
          have hnot1 : ¬ ∃ p : Bank1, copyWire p = w := fun ⟨p, hp⟩ ↦
            hcopy_ne_node p ⟨rNext, Fin.snoc h1.choose.1 h1.choose.2⟩
              (hp.trans h1.choose_spec.symm)
          have hlt_n : ¬ w.1 < n := by
            rw [← h1.choose_spec]
            have := hnode_range ⟨rNext, Fin.snoc h1.choose.1 h1.choose.2⟩
            dsimp only [nodeWire]; omega
          simp [stAtLevel, hnot, stAfterMul, hnot1, initWireState_apply, hlt_n]
        · exact absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) h2
        · rfl
      have hend : stRem [] = stMid := by ext w j; simp [stRem, stMid]
      rw [← hstart, ← hend]
      have hstep : ∀ (L : List (Fin r.1 → ZMod d)), L.Nodup →
          Tracks (L.flatMap fanC) (stRem L) (stRem []) 0 := by
        intro L; induction L with
        | nil => intro _; exact tracks_nil _
        | cons c ls ihls =>
          intro hnd; have hnd' := List.nodup_cons.mp hnd
          rw [List.flatMap_cons]
          have hzero : ∀ w ∈ childList c, stRem (c :: ls) w = 0 := fun w hw ↦ by
            rcases List.mem_map.mp hw with ⟨a, _, rfl⟩
            have hex : ∃ p : (Fin r.1 → ZMod d) × ZMod d,
                nodeWire rNext (Fin.snoc p.1 p.2) = nodeWire rNext (Fin.snoc c a) := ⟨(c, a), rfl⟩
            have hch : hex.choose.1 = c := (hsn_inj _ _ _ _ hex.choose_spec).1
            simp only [stRem, hex, ↓reduceDIte, hch, List.mem_cons, true_or, ↓reduceIte]
          have htr := tracks_fanoutTree (nodeWire rFin c) (childList c)
            (hchild_not_src c) (hchild_nd c) (stRem (c :: ls)) hzero
          have hsrc_val : stRem (c :: ls) (nodeWire rFin c) = padPrefix (by omega : r.1 ≤ n) c := by
            have hnot : ¬ ∃ p : (Fin r.1 → ZMod d) × ZMod d,
                nodeWire rNext (Fin.snoc p.1 p.2) = nodeWire rFin c := by
              rintro ⟨p, hp⟩
              have hv := congr_arg Fin.val (Sigma.mk.inj (hnode_inj hp)).1
              dsimp [rFin, rNext] at hv; omega
            have hex : ∃ q : Bank2, nodeWireIdx q = nodeWire rFin c ∧ q.1.1 ≤ r.1 :=
              ⟨⟨rFin, c⟩, rfl, le_rfl⟩
            have hch : hex.choose = ⟨rFin, c⟩ := hnode_inj hex.choose_spec.1
            simp only [stRem, hnot, ↓reduceDIte, stAtLevel, hex]
            exact hpad_bank2_eq hex.choose ⟨rFin, c⟩ hch
          have hst_eq : (fun w ↦ if w ∈ childList c then stRem (c :: ls) (nodeWire rFin c)
              else stRem (c :: ls) w) = stRem ls := by
            ext w j
            by_cases hw : w ∈ childList c
            · rcases List.mem_map.mp hw with ⟨a, _, rfl⟩
              have hex : ∃ p : (Fin r.1 → ZMod d) × ZMod d,
                  nodeWire rNext (Fin.snoc p.1 p.2) = nodeWire rNext (Fin.snoc c a) :=
                ⟨(c, a), rfl⟩
              have hch : hex.choose.1 = c := (hsn_inj _ _ _ _ hex.choose_spec).1
              simp only [hw, ↓reduceIte]
              rw [hsrc_val]
              simp only [stRem, hex, ↓reduceDIte, hch, hnd'.1, ↓reduceIte]
            · simp only [hw, ↓reduceIte, stRem]
              by_cases h1 : ∃ p : (Fin r.1 → ZMod d) × ZMod d,
                  nodeWire rNext (Fin.snoc p.1 p.2) = w
              · have hne : h1.choose.1 ≠ c := by
                  intro heq; apply hw
                  rw [← h1.choose_spec, heq, List.mem_map]
                  exact ⟨h1.choose.2, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
                simp only [h1, ↓reduceDIte, List.mem_cons, hne, false_or]
              · simp only [h1, ↓reduceDIte]
          rw [hst_eq] at htr
          refine tracks_congr (tracks_append htr (ihls hnd'.2)) rfl (by simp)
      exact hstep allC (Finset.nodup_toList _)
    -- Substep C2: depth-1 `SUM` layer adding `copyWire ⟨r, c, a⟩` into `nodeWire rNext (snoc c a)`.
    let pairsIdx : List ((Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0}) :=
      (Finset.univ : Finset ((Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0})).toList
    let pairs : List (Fin (n + m) × Fin (n + m)) :=
      pairsIdx.map fun ca ↦ (copyWire ⟨r, ca⟩, nodeWire rNext (Fin.snoc ca.1 ca.2.1))
    have hpairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨ca, _, rfl⟩
      exact hcopy_ne_node ⟨r, ca⟩ ⟨rNext, Fin.snoc ca.1 ca.2.1⟩
    have hpairs_disj : pairs.Pairwise fun p q ↦
        Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2} := by
      rw [List.pairwise_map]
      refine (Finset.nodup_toList _).imp ?_
      intro ca₁ ca₂ hne
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      intro w hw1 hw2
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
      · have heq := h1.symm.trans h2
        exact hne (eq_of_heq (Sigma.mk.inj (hcopy_inj (a₁ := ⟨r, ca₁⟩) (a₂ := ⟨r, ca₂⟩) heq)).2)
      · exact hcopy_ne_node _ _ (h1.symm.trans h2)
      · exact hcopy_ne_node _ _ (h2.symm.trans h1)
      · have h2' := hsn_inj ca₁.1 ca₂.1 ca₁.2.1 ca₂.2.1 (h1.symm.trans h2)
        exact hne (Prod.ext h2'.1 (Subtype.ext h2'.2))
    let Lsum : QuditLayer d (n + m) :=
      ⟨pairs.attach.map fun ⟨p, hp⟩ ↦ QuditGate.sum p.1 p.2 (hpairs_ne p hp), by
        rw [List.pairwise_map, List.pairwise_iff_getElem]
        rw [List.pairwise_iff_getElem] at hpairs_disj
        intro i j hi hj hij
        simpa only [List.getElem_attach, QuditGate.support_sum] using
          hpairs_disj i j (by simpa using hi) (by simpa using hj) hij⟩
    have hLsum_supp : SupportIn S_all [Lsum] := by
      rw [supportIn_iff]
      intro L hL g hg
      rcases List.mem_singleton.mp hL with rfl
      rcases List.mem_map.mp hg with ⟨⟨p, hp⟩, _, rfl⟩
      rcases List.mem_map.mp hp with ⟨ca, _, rfl⟩
      intro w hw
      simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · have hr1 := hcopy_range ⟨r, ca⟩; exact Or.inr ⟨hr1.1, by omega⟩
      · have hr2 := hnode_range ⟨rNext, Fin.snoc ca.1 ca.2.1⟩; dsimp only [nodeWire]
        exact Or.inr ⟨by omega, hr2.2⟩
    have hLsum_size : QuditCircuit.size [Lsum] = d ^ r.1 * (d - 1) := by
      simp only [QuditCircuit.size_cons, QuditCircuit.size_nil, add_zero, Lsum, List.length_map,
        List.length_attach, pairs, pairsIdx, Finset.length_toList, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hsub : Fintype.card {a : ZMod d // a ≠ 0} = d - 1 := by
        rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
      rw [hsub]
    have hLsum_tracks : Tracks [Lsum] stMid (stAtLevel (r.1 + 1) (by omega)) 0 := by
      have htr := tracks_sumLayer stMid pairs hpairs_ne hpairs_disj
      refine tracks_congr htr ?_ rfl
      rw [foldl_sum_disjoint_apply pairs hpairs_disj stMid]
      have hmap_nd : (pairs.map Prod.snd).Nodup := by
        rw [List.pairwise_iff_getElem] at hpairs_disj
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        by_contra hne
        have hi : i.1 < pairs.length := by simpa using i.2
        have hj : j.1 < pairs.length := by simpa using j.2
        simp only [List.getElem_map] at hij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hd := hpairs_disj i.1 j.1 hi hj hlt
          rw [Finset.disjoint_left] at hd
          exact hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by rw [hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · have hd := hpairs_disj j.1 i.1 hj hi hgt
          rw [Finset.disjoint_left] at hd
          exact hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (by rw [← hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hupd := foldl_sum_eq_foldl_map pairs stMid stMid
      have hmap_nd2 : ((pairs.map fun p ↦ (p.2, stMid p.2 + stMid p.1)).map Prod.fst).Nodup := by
        rw [List.map_map]; exact hmap_nd
      rw [hupd]
      ext w j
      rw [foldl_update_apply _ stMid hmap_nd2 w]
      cases hfind : (pairs.map fun p ↦ (p.2, stMid p.2 + stMid p.1)).find?
          (fun q ↦ decide (q.1 = w)) with
      | some q =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hqw : q.1 = w := by simpa using List.find?_some hfind
        rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hp with ⟨ca, _, rfl⟩
        dsimp only at hqw ⊢
        subst hqw
        have hmid_tgt : stMid (nodeWire rNext (Fin.snoc ca.1 ca.2.1)) =
            padPrefix (by omega : r.1 ≤ n) ca.1 := by
          have hex : ∃ p' : (Fin r.1 → ZMod d) × ZMod d,
              nodeWire rNext (Fin.snoc p'.1 p'.2) = nodeWire rNext (Fin.snoc ca.1 ca.2.1) :=
            ⟨(ca.1, ca.2.1), rfl⟩
          have hch := (hsn_inj _ _ _ _ hex.choose_spec).1
          simp only [stMid, hex, ↓reduceDIte, hch]
        have hmid_ctrl : stMid (copyWire ⟨r, ca⟩) =
            ca.2.1 • Pi.single ⟨r.1, by omega⟩ 1 := by
          have hnot_sn : ¬ ∃ p' : (Fin r.1 → ZMod d) × ZMod d,
              nodeWire rNext (Fin.snoc p'.1 p'.2) = copyWire ⟨r, ca⟩ := by
            rintro ⟨p', hp'⟩
            exact hcopy_ne_node ⟨r, ca⟩ ⟨rNext, Fin.snoc p'.1 p'.2⟩ hp'.symm
          have hnot_lv : ¬ ∃ q : Bank2, nodeWireIdx q = copyWire ⟨r, ca⟩ ∧ q.1.1 ≤ r.1 := by
            rintro ⟨q, hq, _⟩
            exact hcopy_ne_node ⟨r, ca⟩ q hq.symm
          have hex1 : ∃ p' : Bank1, copyWire p' = copyWire ⟨r, ca⟩ := ⟨⟨r, ca⟩, rfl⟩
          have hch1 : hex1.choose = ⟨r, ca⟩ := hcopy_inj hex1.choose_spec
          have hbank1_val : ∀ p₁ p₂ : Bank1, p₁ = p₂ →
              p₁.2.2.1 • Pi.single (⟨p₁.1.1, by omega⟩ : Fin n) (1 : ZMod d) =
              p₂.2.2.1 • Pi.single (⟨p₂.1.1, by omega⟩ : Fin n) (1 : ZMod d) := by
            rintro p _ rfl; rfl
          simp only [stMid, hnot_sn, ↓reduceDIte, stAtLevel, hnot_lv, stAfterMul, hex1]
          exact hbank1_val hex1.choose ⟨r, ca⟩ hch1
        have hex_lv : ∃ q : Bank2,
            nodeWireIdx q = nodeWire rNext (Fin.snoc ca.1 ca.2.1) ∧ q.1.1 ≤ r.1 + 1 :=
          ⟨⟨rNext, Fin.snoc ca.1 ca.2.1⟩, rfl, le_rfl⟩
        have hch_lv : hex_lv.choose = ⟨rNext, Fin.snoc ca.1 ca.2.1⟩ :=
          hnode_inj hex_lv.choose_spec.1
        rw [hmid_tgt, hmid_ctrl]
        simp only [stAtLevel, hex_lv, ↓reduceDIte]
        rw [hpad_bank2_eq hex_lv.choose ⟨rNext, Fin.snoc ca.1 ca.2.1⟩ hch_lv]
        exact congr_fun (padPrefix_snoc (by omega : r.1 + 1 ≤ n) ca.1 ca.2.1).symm j
      | none =>
        have hnone : ∀ ca : (Fin r.1 → ZMod d) × {a : ZMod d // a ≠ 0},
            nodeWire rNext (Fin.snoc ca.1 ca.2.1) ≠ w := fun ca heq ↦ by
          have hmem : (nodeWire rNext (Fin.snoc ca.1 ca.2.1),
              stMid (nodeWire rNext (Fin.snoc ca.1 ca.2.1)) + stMid (copyWire ⟨r, ca⟩)) ∈
              pairs.map (fun p ↦ (p.2, stMid p.2 + stMid p.1)) :=
            List.mem_map.mpr ⟨(copyWire ⟨r, ca⟩, nodeWire rNext (Fin.snoc ca.1 ca.2.1)),
              List.mem_map.mpr ⟨ca, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
          have hfalse := List.find?_eq_none.mp hfind _ hmem
          simp [heq] at hfalse
        -- Either `w` is a `0`-child of level `r + 1`, or not in level `r + 1`.
        by_cases hch0 : ∃ c : Fin r.1 → ZMod d, nodeWire rNext (Fin.snoc c 0) = w
        · rcases hch0 with ⟨c, rfl⟩
          have hex_mid : ∃ p' : (Fin r.1 → ZMod d) × ZMod d,
              nodeWire rNext (Fin.snoc p'.1 p'.2) = nodeWire rNext (Fin.snoc c 0) := ⟨(c, 0), rfl⟩
          have hch_m := (hsn_inj _ _ _ _ hex_mid.choose_spec).1
          have hex_lv : ∃ q : Bank2,
              nodeWireIdx q = nodeWire rNext (Fin.snoc c 0) ∧ q.1.1 ≤ r.1 + 1 :=
            ⟨⟨rNext, Fin.snoc c 0⟩, rfl, le_rfl⟩
          have hch_lv : hex_lv.choose = ⟨rNext, Fin.snoc c 0⟩ := hnode_inj hex_lv.choose_spec.1
          simp only [stMid, hex_mid, ↓reduceDIte, hch_m, stAtLevel, hex_lv]
          rw [hpad_bank2_eq hex_lv.choose ⟨rNext, Fin.snoc c 0⟩ hch_lv]
          simp [padPrefix_snoc]
        · have hnot_sn : ¬ ∃ p' : (Fin r.1 → ZMod d) × ZMod d,
              nodeWire rNext (Fin.snoc p'.1 p'.2) = w := by
            rintro ⟨⟨c, a⟩, hca⟩
            by_cases ha : a = 0
            · subst ha; exact hch0 ⟨c, hca⟩
            · exact hnone (c, ⟨a, ha⟩) hca
          have hequiv : (∃ q : Bank2, nodeWireIdx q = w ∧ q.1.1 ≤ r.1) ↔
              (∃ q : Bank2, nodeWireIdx q = w ∧ q.1.1 ≤ r.1 + 1) := by
            constructor
            · rintro ⟨q, hq, hle⟩; exact ⟨q, hq, by omega⟩
            · rintro ⟨q, hq, hle⟩
              by_cases hqeq : q.1.1 = r.1 + 1
              · exfalso
                rcases q with ⟨q1, q2⟩
                dsimp only at hqeq
                have hq1 : q1 = rNext := Fin.ext hqeq
                subst hq1
                have hsn_eq : Fin.snoc (Fin.init q2) (q2 (Fin.last r.1)) = q2 :=
                  Fin.snoc_init_self q2
                exact hnot_sn ⟨(Fin.init q2, q2 (Fin.last r.1)), by simpa [hsn_eq] using hq⟩
              · exact ⟨q, hq, by omega⟩
          simp only [stMid, hnot_sn, ↓reduceDIte, stAtLevel]
          by_cases h1 : ∃ q : Bank2, nodeWireIdx q = w ∧ q.1.1 ≤ r.1
          · have h2 := hequiv.mp h1
            have hch : h1.choose = h2.choose :=
              hnode_inj (h1.choose_spec.1.trans h2.choose_spec.1.symm)
            simp only [h1, h2, ↓reduceDIte]
            exact congr_fun (hpad_bank2_eq h1.choose h2.choose hch) j
          · have h2 : ¬ ∃ q : Bank2, nodeWireIdx q = w ∧ q.1.1 ≤ r.1 + 1 :=
              fun h ↦ h1 (hequiv.mpr h)
            simp [h1, h2]
    refine ⟨CfanC ++ [Lsum], supportIn_append hCfanC_supp hLsum_supp, ?_, ?_, ?_⟩
    · simp only [QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
      omega
    · simp only [QuditCircuit.size_append, hCfanC_size, hLsum_size]
    · exact tracks_congr (tracks_append hCfanC_tracks hLsum_tracks) rfl (by simp)
  -- Chain stages `r = 0..k-1` by induction on `t ≤ k`.
  have hchain : ∀ t : ℕ, (ht : t ≤ k) →
      ∃ Ct : QuditCircuit d (n + m),
        SupportIn S_all Ct ∧
        QuditCircuit.depth Ct ≤ t * (Nat.clog 2 d + 2) ∧
        QuditCircuit.size Ct ≤ 3 * d ^ t ∧
        Tracks Ct (stAtLevel 0 (Nat.zero_le k)) (stAtLevel t ht) 0 := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨[], supportIn_nil _, by simp, by simp, tracks_nil _⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨Cprev, hSp, hDp, hZp, hTp⟩
      rcases hstage ⟨t, by omega⟩ with ⟨Cst, hSs, hDs, hZs, hTs⟩
      refine ⟨Cprev ++ Cst, supportIn_append hSp hSs, ?_, ?_,
        tracks_congr (tracks_append hTp hTs) rfl (by simp)⟩
      · simp only [QuditCircuit.depth_append]
        have : (t + 1) * (Nat.clog 2 d + 2) = t * (Nat.clog 2 d + 2) + (Nat.clog 2 d + 2) := by ring
        omega
      · simp only [QuditCircuit.size_append, hZs]
        have hpow : d ^ (t + 1) = d * d ^ t := by rw [pow_succ']
        have hmul : d ^ t * (d - 1) = d ^ (t + 1) - d ^ t := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
        have hle1 : d ^ t ≤ d ^ (t + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ t)
        have hle2 : 2 * d ^ t ≤ d ^ (t + 1) := by
          rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
        omega
  rcases hchain k le_rfl with ⟨Cstages, hSst, hDst, hZst, hTst⟩
  let Ctree := Cfan1 ++ [Lmul] ++ Cstages
  let stTree := stAtLevel k le_rfl
  refine ⟨nodeWire, Ctree, stTree, hnode_inj, fun r c ↦ ?_,
    supportIn_append (supportIn_append hCfan1_supp hLmul_supp) hSst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr2 := hnode_range ⟨r, c⟩; dsimp only [nodeWire]; exact ⟨by omega, hr2.2⟩
  · simp only [Ctree, QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
    have hlog : 1 ≤ max 1 (Nat.clog 2 d) := le_max_left _ _
    have hlog2 : Nat.clog 2 d ≤ max 1 (Nat.clog 2 d) := le_max_right _ _
    have hmul_le : k * Nat.clog 2 d + k * (Nat.clog 2 d + 2) ≤ 4 * k * max 1 (Nat.clog 2 d) := by
      have : k * Nat.clog 2 d + k * (Nat.clog 2 d + 2) = 2 * k * Nat.clog 2 d + 2 * k := by ring
      rw [this]
      nlinarith
    omega
  · simp only [Ctree, QuditCircuit.size_append, hCfan1_size, hLmul_size]
    omega
  · rw [hstAt0] at hTst
    exact tracks_congr (tracks_append (tracks_append hCfan1_tracks hLmul_tracks) hTst) rfl (by simp)
  · intro i
    have hnot2 : ¬ ∃ p : Bank2, nodeWireIdx p = ⟨i.1, by omega⟩ ∧ p.1.1 ≤ k := by
      rintro ⟨p, hp, _⟩; have hr := hnode_range p; have hv := congr_arg Fin.val hp
      dsimp only at hv; omega
    have hnot1 : ¬ ∃ p : Bank1, copyWire p = ⟨i.1, by omega⟩ := by
      rintro ⟨p, hp⟩; have hr := hcopy_range p; have hv := congr_arg Fin.val hp
      dsimp only at hv; omega
    simp [stTree, stAtLevel, hnot2, stAfterMul, hnot1, initWireState_apply, i.2]
  · intro w hw
    have hnot2 : ¬ ∃ p : Bank2, nodeWireIdx p = w ∧ p.1.1 ≤ k := by
      rintro ⟨p, rfl, _⟩; have hr := hnode_range p; omega
    have hnot1 : ¬ ∃ p : Bank1, copyWire p = w := by
      rintro ⟨p, rfl⟩; have hr := hcopy_range p; omega
    simp [stTree, stAtLevel, hnot2, stAfterMul, hnot1, initWireState_apply,
      show ¬ w.1 < n by omega]
  · intro r c
    have hex : ∃ p : Bank2, nodeWireIdx p = nodeWire r c ∧ p.1.1 ≤ k :=
      ⟨⟨r, c⟩, rfl, Nat.lt_succ_iff.mp r.2⟩
    have hch : hex.choose = ⟨r, c⟩ := hnode_inj hex.choose_spec.1
    simp only [stTree, stAtLevel, hex, ↓reduceDIte]
    exact hpad_bank2_eq hex.choose ⟨r, c⟩ hch

/-! ### 3. Case 2: Large-ancilla diagonal unitary synthesis (`m ≥ 4 * d^(n - 1)`) -/

/-- **Low-depth diagonal unitary synthesis — Case 2 (large ancilla regime, Section 3.4)**:
For prime `d`, `2 ≤ n`, and `m ≥ 4 * d^(n - 1)` clean ancillas, any `n`-qudit diagonal unitary `U`
is implemented on the data register in depth `≤ 34 * n * max 1 (Nat.clog 2 d)` and size
`≤ 30 * d^(n - 1)`. -/
theorem lowDepth_diagUnitary_case2 {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 2 ≤ n) (hm : 4 * d ^ (n - 1) ≤ m)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C ≤ 34 * n * max 1 (Nat.clog 2 d) ∧
      QuditCircuit.size C ≤ 30 * d ^ (n - 1) := by
  classical
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  rcases exists_projRep_phase_decomp φ with ⟨θ, _, hdecomp⟩
  -- Build the `(n - 1)`-level tree in ancillas `[n, n + 3 * d^(n - 1))`.
  rcases exists_prefixTree_circuit (d := d) (n := n) (m := m) (k := n - 1)
      (by omega) (by omega) with
    ⟨nodeWire, Ctree, stTree, hnode_inj, hnode_rng, _, hDtree, hZtree, hTtree,
      hdataTree, hfreeTree, hnodeVal⟩
  -- Fold global phase `φ 0` into the `r = 0` phase gate `θ (Pi.single 0 1)` with zero extra gates!
  let θ' : (Fin n → ZMod d) → ZMod d → ℝ := fun v z ↦
    if v = Pi.single ⟨0, by omega⟩ 1 then θ v z + φ 0 else θ v z
  -- Step 1: Parallel `phaseLayer` applying all `projRepsAt d n r` for `r < n - 1` simultaneously!
  let PrefIdx := Σ r : Fin (n - 1), Fin r.1 → ZMod d
  let prefWire : PrefIdx → Fin (n + m) := fun ⟨r, c⟩ ↦
    nodeWire ⟨r.1 + 1, by omega⟩ (Fin.snoc c 1)
  have hpref_inj : Function.Injective prefWire := fun ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h ↦ by
    have hs := hnode_inj (a₁ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₁ 1⟩)
      (a₂ := ⟨⟨r₂.1 + 1, by omega⟩, Fin.snoc c₂ 1⟩) h
    have hr : r₁ = r₂ := Fin.ext (by
      have hv := congr_arg Fin.val (Sigma.mk.inj hs).1; dsimp only at hv; omega)
    subst hr
    have hs' := hnode_inj (a₁ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₁ 1⟩)
      (a₂ := ⟨⟨r₁.1 + 1, by omega⟩, Fin.snoc c₂ 1⟩) h
    have hsn : Fin.snoc c₁ 1 = Fin.snoc c₂ 1 :=
      eq_of_heq (α := Fin (r₁.1 + 1) → ZMod d) (Sigma.mk.inj hs').2
    have hc : c₁ = c₂ := funext fun i ↦ by simpa using congr_fun hsn i.castSucc
    subst hc; rfl
  let prefList : List PrefIdx := (Finset.univ : Finset PrefIdx).toList
  let prefWires : List (Fin (n + m)) := prefList.map prefWire
  have hpref_nd : prefWires.Nodup := (Finset.nodup_toList _).map hpref_inj
  let prefVec : PrefIdx → Fin n → ZMod d := fun ⟨r, c⟩ ↦
    padPrefix (by omega : r.1 + 1 ≤ n) (Fin.snoc c 1)
  let prefAngle : Fin (n + m) → ZMod d → ℝ := fun w z ↦
    if h : ∃ p : PrefIdx, prefWire p = w then θ' (prefVec h.choose) z else 0
  let Lpref : QuditLayer d (n + m) :=
    ⟨prefWires.map fun w ↦ QuditGate.single w (phaseGate (prefAngle w)), by
      rw [List.pairwise_map]; exact hpref_nd.imp fun h ↦ by simp [h]⟩
  have hLpref_size : QuditCircuit.size [Lpref] ≤ d ^ (n - 1) := by
    simp only [QuditCircuit.size_cons, QuditCircuit.size_nil, add_zero, Lpref, List.length_map,
      prefWires, prefList, Finset.length_toList, Finset.card_univ, PrefIdx, Fintype.card_sigma]
    have ht : ∀ r : Fin (n - 1), Fintype.card (Fin r.1 → ZMod d) = d ^ r.1 := fun r ↦ by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp_rw [ht, Fin.sum_univ_eq_sum_range (fun r ↦ d ^ r) (n - 1)]
    have hmul := mul_geom_sum_pow_eq d hd (n - 1)
    have hle : ∑ i ∈ Finset.range (n - 1), d ^ i ≤ ∑ i ∈ Finset.range (n - 1), d ^ i * (d - 1) :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpref_val : ∀ p : PrefIdx, stTree (prefWire p) = prefVec p := fun ⟨r, c⟩ ↦
    hnodeVal ⟨r.1 + 1, by omega⟩ (Fin.snoc c 1)
  have hLpref_tracks : Tracks [Lpref] stTree stTree
      (fun x ↦ ∑ r : Fin (n - 1), ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
        θ' v (dotProduct v x)) := by
    refine tracks_congr (tracks_phaseLayer stTree prefWires hpref_nd prefAngle) rfl ?_
    ext x
    have hmap : prefWires.map (fun w ↦ prefAngle w (dotProduct (stTree w) x)) =
        prefList.map (fun p ↦ θ' (prefVec p) (dotProduct (prefVec p) x)) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have hex : ∃ q : PrefIdx, prefWire q = prefWire p := ⟨p, rfl⟩
      have hch : hex.choose = p := hpref_inj hex.choose_spec
      simp only [Function.comp_apply, prefAngle, hex, ↓reduceDIte, hch, hpref_val]
    rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
    have hto : prefList.toFinset = Finset.univ := by ext p; simp [prefList]
    rw [hto, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let eb : (Fin r.1 → ZMod d) ≃ {v // v ∈ projRepsAt d n ⟨r.1, by omega⟩} :=
      Equiv.ofBijective (fun c ↦ ⟨padPrefix (n := n) (by omega : r.1 + 1 ≤ n) (Fin.snoc c 1),
        padPrefix_snoc_one_mem (n := n) ⟨r.1, by omega⟩ c⟩)
        (padPrefix_snoc_one_bijective (n := n) ⟨r.1, by omega⟩)
    rw [← Finset.sum_attach (projRepsAt d n ⟨r.1, by omega⟩)]
    exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
  -- Step 2: Fan out wire `n - 1` onto `d^(n - 1)` ancillas in `[n + 3*d^(n-1), n + 4*d^(n-1))`.
  let LastIdx := Fin (n - 1) → ZMod d
  let eLast : LastIdx ≃ Fin (d ^ (n - 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])
  let copyLast : LastIdx → Fin (n + m) := fun c ↦
    ⟨n + 3 * d ^ (n - 1) + (eLast c).1, by have := (eLast c).2; omega⟩
  have hcopyLast_inj : Function.Injective copyLast := fun c₁ c₂ h ↦ by
    apply eLast.injective; apply Fin.ext
    have hv := congr_arg Fin.val h; dsimp [copyLast] at hv; omega
  let lastList : List LastIdx := (Finset.univ : Finset LastIdx).toList
  let lastCopyWires : List (Fin (n + m)) := lastList.map copyLast
  have hlastCopy_nd : lastCopyWires.Nodup := (Finset.nodup_toList _).map hcopyLast_inj
  have hlastCopy_not_src : (⟨n - 1, by omega⟩ : Fin (n + m)) ∉ lastCopyWires := fun h ↦ by
    rcases List.mem_map.mp h with ⟨c, _, heq⟩
    have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
  let CfanLast : QuditCircuit d (n + m) :=
    fanoutTree ⟨n - 1, by omega⟩ lastCopyWires hlastCopy_not_src hlastCopy_nd
  have hCfanLast_depth : QuditCircuit.depth CfanLast ≤ (n - 1) * Nat.clog 2 d + 1 := by
    refine le_trans (depth_fanoutTree_le _ _ _ _) ?_
    have hlen : lastCopyWires.length = d ^ (n - 1) := by
      simp [lastCopyWires, lastList, LastIdx, Finset.length_toList, ZMod.card]
    rw [hlen]
    exact le_trans (clog_add_one_le (Nat.one_le_pow _ _ (by omega)))
      (Nat.add_le_add_right (clog_pow_le (n - 1)) 1)
  have hCfanLast_size : QuditCircuit.size CfanLast = d ^ (n - 1) := by
    rw [size_fanoutTree]
    simp [lastCopyWires, lastList, LastIdx, Finset.length_toList, ZMod.card]
  have hlastCopy_zero : ∀ w ∈ lastCopyWires, stTree w = 0 := fun w hw ↦ by
    rcases List.mem_map.mp hw with ⟨c, _, rfl⟩
    exact hfreeTree (copyLast c) (by dsimp [copyLast]; omega)
  let stFanLast : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if w ∈ lastCopyWires then Pi.single ⟨n - 1, by omega⟩ 1 else stTree w
  have hCfanLast_tracks : Tracks CfanLast stTree stFanLast 0 := by
    refine tracks_congr (tracks_fanoutTree _ _ _ _ stTree hlastCopy_zero) ?_ rfl
    ext w j; simp [stFanLast, hdataTree ⟨n - 1, by omega⟩]
  -- Step 3: Depth-1 `SUM` layer adding `copyLast c` into `nodeWire (n - 1) c`.
  let lastPairs : List (Fin (n + m) × Fin (n + m)) :=
    lastList.map fun c ↦ (copyLast c, nodeWire ⟨n - 1, by omega⟩ c)
  have hlast_ne : ∀ p ∈ lastPairs, p.1 ≠ p.2 := fun p hp ↦ by
    rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
    intro heq
    have hr := hnode_rng ⟨n - 1, by omega⟩ c
    have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
  have hlast_disj : lastPairs.Pairwise fun p q ↦
      Disjoint ({p.1, p.2} : Finset (Fin (n + m))) {q.1, q.2} := by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {c₁ c₂} hne ↦ ?_
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    intro w hw1 hw2
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact hne (hcopyLast_inj (h1.symm.trans h2))
    · have hr := hnode_rng ⟨n - 1, by omega⟩ c₂
      have hv := congr_arg Fin.val (h1.symm.trans h2); dsimp [copyLast] at hv; omega
    · have hr := hnode_rng ⟨n - 1, by omega⟩ c₁
      have hv := congr_arg Fin.val (h2.symm.trans h1); dsimp [copyLast] at hv; omega
    · exact hne (eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨n - 1, by omega⟩, c₁⟩)
        (a₂ := ⟨⟨n - 1, by omega⟩, c₂⟩) (h1.symm.trans h2))).2)
  let LaddLast : QuditLayer d (n + m) :=
    ⟨lastPairs.attach.map fun ⟨p, hp⟩ ↦ QuditGate.sum p.1 p.2 (hlast_ne p hp), by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      rw [List.pairwise_iff_getElem] at hlast_disj
      intro i j hi hj hij
      simpa only [List.getElem_attach, QuditGate.support_sum] using
        hlast_disj i j (by simpa using hi) (by simpa using hj) hij⟩
  have hLaddLast_size : QuditCircuit.size [LaddLast] = d ^ (n - 1) := by
    simp [LaddLast, lastPairs, lastList, LastIdx, Finset.length_toList, ZMod.card]
  let lastVec : LastIdx → Fin n → ZMod d := fun c ↦
    padPrefix (by omega : (n - 1) + 1 ≤ n) (Fin.snoc c 1)
  let stLast : Fin (n + m) → Fin n → ZMod d := fun w ↦
    if h : ∃ c : LastIdx, nodeWire ⟨n - 1, by omega⟩ c = w then lastVec h.choose
    else stFanLast w
  have hLaddLast_tracks : Tracks [LaddLast] stFanLast stLast 0 := by
    have htr := tracks_sumLayer stFanLast lastPairs hlast_ne hlast_disj
    refine tracks_congr htr ?_ rfl
    rw [foldl_sum_disjoint_apply lastPairs hlast_disj stFanLast]
    have hmap_nd : (lastPairs.map Prod.snd).Nodup := by
      rw [List.map_map]
      exact (Finset.nodup_toList _).map fun c₁ c₂ h ↦
        eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨n - 1, by omega⟩, c₁⟩)
          (a₂ := ⟨⟨n - 1, by omega⟩, c₂⟩) h)).2
    have hupd := foldl_sum_eq_foldl_map lastPairs stFanLast stFanLast
    have hmap_nd2 : ((lastPairs.map fun p ↦ (p.2, stFanLast p.2 + stFanLast p.1)).map
        Prod.fst).Nodup := by
      rw [List.map_map]; exact hmap_nd
    rw [hupd]
    ext w j
    rw [foldl_update_apply _ stFanLast hmap_nd2 w]
    cases hfind : (lastPairs.map fun p ↦ (p.2, stFanLast p.2 + stFanLast p.1)).find?
        (fun q ↦ decide (q.1 = w)) with
    | some q =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hqw : q.1 = w := by simpa using List.find?_some hfind
      rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨c, _, rfl⟩
      dsimp only at hqw ⊢; subst hqw
      have hnot_copy : nodeWire ⟨n - 1, by omega⟩ c ∉ lastCopyWires := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨c', _, heq⟩
        have hr := hnode_rng ⟨n - 1, by omega⟩ c
        have hv := congr_arg Fin.val heq; dsimp [copyLast] at hv; omega
      have hmem_copy : copyLast c ∈ lastCopyWires :=
        List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      have hex : ∃ c' : LastIdx, nodeWire ⟨n - 1, by omega⟩ c' = nodeWire ⟨n - 1, by omega⟩ c :=
        ⟨c, rfl⟩
      have hch : hex.choose = c :=
        eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨n - 1, by omega⟩, hex.choose⟩)
          (a₂ := ⟨⟨n - 1, by omega⟩, c⟩) hex.choose_spec)).2
      simp only [stFanLast, hnot_copy, hmem_copy, ↓reduceIte, hnodeVal, stLast, hex, ↓reduceDIte,
        hch, lastVec, padPrefix_snoc, one_smul]
    | none =>
      have hnot : ¬ ∃ c : LastIdx, nodeWire ⟨n - 1, by omega⟩ c = w := by
        rintro ⟨c, rfl⟩
        have hmem : (nodeWire ⟨n - 1, by omega⟩ c,
            stFanLast (nodeWire ⟨n - 1, by omega⟩ c) + stFanLast (copyLast c)) ∈
            lastPairs.map (fun p ↦ (p.2, stFanLast p.2 + stFanLast p.1)) :=
          List.mem_map.mpr ⟨(copyLast c, nodeWire ⟨n - 1, by omega⟩ c),
            List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
        have hfalse := List.find?_eq_none.mp hfind _ hmem
        simp at hfalse
      simp [stLast, hnot]
  -- Step 4: Depth-1 `phaseLayer` applying all `projRepsAt d n (n - 1)`.
  let lastTargetWires : List (Fin (n + m)) := lastList.map fun c ↦ nodeWire ⟨n - 1, by omega⟩ c
  have hlastTarget_nd : lastTargetWires.Nodup :=
    (Finset.nodup_toList _).map fun c₁ c₂ h ↦
      eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨n - 1, by omega⟩, c₁⟩)
        (a₂ := ⟨⟨n - 1, by omega⟩, c₂⟩) h)).2
  let lastAngle : Fin (n + m) → ZMod d → ℝ := fun w z ↦
    if h : ∃ c : LastIdx, nodeWire ⟨n - 1, by omega⟩ c = w then θ' (lastVec h.choose) z else 0
  let Llast : QuditLayer d (n + m) :=
    ⟨lastTargetWires.map fun w ↦ QuditGate.single w (phaseGate (lastAngle w)), by
      rw [List.pairwise_map]; exact hlastTarget_nd.imp fun h ↦ by simp [h]⟩
  have hLlast_size : QuditCircuit.size [Llast] = d ^ (n - 1) := by
    simp [Llast, lastTargetWires, lastList, LastIdx, Finset.length_toList, ZMod.card]
  have hLlast_tracks : Tracks [Llast] stLast stLast
      (fun x ↦ ∑ v ∈ projRepsAt d n ⟨n - 1, by omega⟩, θ' v (dotProduct v x)) := by
    refine tracks_congr (tracks_phaseLayer stLast lastTargetWires hlastTarget_nd lastAngle) rfl ?_
    ext x
    have hmap : lastTargetWires.map (fun w ↦ lastAngle w (dotProduct (stLast w) x)) =
        lastList.map (fun c ↦ θ' (lastVec c) (dotProduct (lastVec c) x)) := by
      rw [List.map_map]
      refine List.map_congr_left fun c _ ↦ ?_
      have hex : ∃ c' : LastIdx, nodeWire ⟨n - 1, by omega⟩ c' = nodeWire ⟨n - 1, by omega⟩ c :=
        ⟨c, rfl⟩
      have hch : hex.choose = c :=
        eq_of_heq (Sigma.mk.inj (hnode_inj (a₁ := ⟨⟨n - 1, by omega⟩, hex.choose⟩)
          (a₂ := ⟨⟨n - 1, by omega⟩, c⟩) hex.choose_spec)).2
      simp only [Function.comp_apply, lastAngle, stLast, hex, ↓reduceDIte, hch]
    rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
    have hto : lastList.toFinset = Finset.univ := by ext c; simp [lastList]
    rw [hto]
    let eb : LastIdx ≃ {v // v ∈ projRepsAt d n ⟨n - 1, by omega⟩} :=
      Equiv.ofBijective (fun c ↦ ⟨lastVec c, padPrefix_snoc_one_mem ⟨n - 1, by omega⟩ c⟩)
        (padPrefix_snoc_one_bijective ⟨n - 1, by omega⟩)
    rw [← Finset.sum_attach (projRepsAt d n ⟨n - 1, by omega⟩)]
    exact Equiv.sum_comp eb fun v ↦ θ' v.1 (dotProduct v.1 x)
  -- Assemble compute + phase + uncompute!
  let Ccomp := CfanLast ++ [LaddLast]
  let Cfull := Ctree ++ [Lpref] ++ Ccomp ++ [Llast] ++ Ccomp.adjoint ++ Ctree.adjoint
  have hTcomp : Tracks Ccomp stTree stLast 0 :=
    tracks_congr (tracks_append hCfanLast_tracks hLaddLast_tracks) rfl (by simp)
  have hTfull : Tracks Cfull (initWireState d n m) (initWireState d n m) φ := by
    have h1 := tracks_append hTtree hLpref_tracks
    have h2 := tracks_append h1 hTcomp
    have h3 := tracks_append h2 hLlast_tracks
    have h4 := tracks_append h3 (tracks_adjoint hTcomp)
    have h5 := tracks_append h4 (tracks_adjoint hTtree)
    refine tracks_congr h5 rfl ?_
    ext x
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_zero]
    -- Combine `r < n - 1` and `r = n - 1` into `∑ v ∈ projReps d n, θ' v (v ⬝ x) = φ x`.
    have hpart : (∑ r : Fin (n - 1), ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩,
          θ' v (dotProduct v x)) +
        ∑ v ∈ projRepsAt d n ⟨n - 1, by omega⟩, θ' v (dotProduct v x) =
        ∑ r : Fin n, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x) := by
      have hfin : ∑ r : Fin n, ∑ v ∈ projRepsAt d n r, θ' v (dotProduct v x) =
          ∑ r : Fin ((n - 1) + 1),
            ∑ v ∈ projRepsAt d n ⟨r.1, by omega⟩, θ' v (dotProduct v x) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun r ↦ by simp
      rw [hfin, Fin.sum_univ_castSucc]
      rfl
    rw [hpart, ← Finset.sum_biUnion (projRepsAt_pairwiseDisjoint d n hd),
      ← projReps_eq_biUnion_projRepsAt d n]
    have h0mem : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ZMod d) ∈ projReps d n := by
      rw [projReps_eq_biUnion_projRepsAt, Finset.mem_biUnion]
      refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [mem_projRepsAt]
      exact ⟨by simp, fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hj) _⟩
    have hθ'_sum : ∑ v ∈ projReps d n, θ' v (dotProduct v x) =
        φ 0 + ∑ v ∈ projReps d n, θ v (dotProduct v x) := by
      rw [← Finset.add_sum_erase _ _ h0mem,
        ← Finset.add_sum_erase _ (fun v ↦ θ v (dotProduct v x)) h0mem]
      have hrest : ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ' v (dotProduct v x) =
          ∑ v ∈ (projReps d n).erase (Pi.single ⟨0, by omega⟩ 1), θ v (dotProduct v x) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [θ', (Finset.mem_erase.mp hv).1]
      rw [hrest]
      simp [θ']
      ring
    rw [hθ'_sum, ← hdecomp x]
  refine ⟨Cfull, tracks_of_implementsDiag hTfull, ?_, ?_⟩
  · have hDcomp : QuditCircuit.depth Ccomp ≤ (n - 1) * Nat.clog 2 d + 2 := by
      simp only [Ccomp, QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
      omega
    have hlog1 : 1 ≤ max 1 (Nat.clog 2 d) := le_max_left _ _
    have hlog2 : Nat.clog 2 d ≤ max 1 (Nat.clog 2 d) := le_max_right _ _
    have hDa1 := QuditCircuit.depth_adjoint Ccomp
    have hDa2 := QuditCircuit.depth_adjoint Ctree
    simp only [Cfull, QuditCircuit.depth_append, QuditCircuit.depth_cons, QuditCircuit.depth_nil]
    have hmul1 : (n - 1) * Nat.clog 2 d ≤ n * max 1 (Nat.clog 2 d) :=
      Nat.mul_le_mul (Nat.sub_le n 1) hlog2
    have hmul2 : 4 * (n - 1) * max 1 (Nat.clog 2 d) ≤ 4 * n * max 1 (Nat.clog 2 d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.sub_le n 1))
    have h1 : 1 ≤ n * max 1 (Nat.clog 2 d) := Nat.mul_pos (by omega) (by omega)
    have hlin : 4 * (4 * n * max 1 (Nat.clog 2 d)) + 4 * (n * max 1 (Nat.clog 2 d)) +
        14 * (n * max 1 (Nat.clog 2 d)) = 34 * n * max 1 (Nat.clog 2 d) := by ring
    omega
  · have hZcomp : QuditCircuit.size Ccomp = 2 * d ^ (n - 1) := by
      simp only [Ccomp, QuditCircuit.size_append, hCfanLast_size, hLaddLast_size]; ring
    have hZa1 := QuditCircuit.size_adjoint_le Ccomp
    have hZa2 := QuditCircuit.size_adjoint_le Ctree
    simp only [Cfull, QuditCircuit.size_append, hLlast_size]
    omega

end

end Papers.arxiv_2504_12710

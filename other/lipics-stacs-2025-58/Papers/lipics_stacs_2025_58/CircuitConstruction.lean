module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_stacs_2025_58.BinomialInversion
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.Periodicity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Symmetric Circuit Construction for Periodic Functions (Proposition 19)

This file formalizes Proposition 19 of `lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`):
given distinct primes `p ≠ q`, `k_p ≥ 1`, `k_q : ℕ`, `d = p ^ k_p - 1 < n / 2`, and
`l = q ^ k_q - 1 < n / 2`, every symmetric Boolean function on `n` bits with period
`p ^ k_p * q ^ k_q` is computed by a symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit of size
`O(d * C(n, d) + d * l ^ 2 * C(n, l))`. We also include an explicit counterexample witness for the
edge case `k_p = 0` (`d = 0`).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section ConstructiveCircuit

private theorem prop19_sigma_sum_eq {l n : ℕ} {C R Q : Type*}
    [Fintype C] [Fintype R] [Semiring Q]
    (W : Fin (l + 1) → C → R → Q)
    (B : C → Finset (Fin n) → R → Q) :
    (∑ gate : (u : Fin (l + 1)) × {T : Finset (Fin n) // T.card = u.1} × C × R,
      W gate.1 gate.2.2.1 gate.2.2.2 * B gate.2.2.1 gate.2.1.1 gate.2.2.2) =
    ∑ u : Fin (l + 1), ∑ c : C, ∑ r : R,
      W u c r * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard u.1, B c T r := by
  classical
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard u.1)]
  refine Fintype.sum_equiv
    { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, T.2⟩⟩
      invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.1 T.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private theorem prop19_weight_sum_swap {l M : ℕ} {C R Q : Type*}
    [Fintype C] [Fintype R] [CommRing Q]
    (β : Fin M → Fin (l + 1) → Q)
    (α : Fin M → ∀ t : Fin (l + 1), Fin (t.1 + 1) → C → R → Q)
    (S : ℕ → C → R → Q) :
    (∑ u : Fin (l + 1), ∑ c : C, ∑ r : R,
      (∑ a : Fin M, ∑ t : Fin (l + 1),
        if h : u.1 ≤ t.1 then β a t * α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r else 0) *
        S u.1 c r) =
    ∑ a : Fin M, ∑ t : Fin (l + 1), β a t *
      ∑ u : Fin (t.1 + 1), ∑ c : C, ∑ r : R, α a t u c r * S u.1 c r := by
  have hW : ∀ u : Fin (l + 1), ∑ c : C, ∑ r : R,
      (∑ a : Fin M, ∑ t : Fin (l + 1),
        if h : u.1 ≤ t.1 then β a t * α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r else 0) *
        S u.1 c r =
      ∑ a : Fin M, ∑ t : Fin (l + 1),
        if h : u.1 ≤ t.1 then
          β a t * ∑ c : C, ∑ r : R, α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r * S u.1 c r
        else 0 := by
    intro u
    have hswap1 : ∀ c : C, (∑ r : R,
        (∑ a : Fin M, ∑ t : Fin (l + 1),
          if h : u.1 ≤ t.1 then β a t * α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r else 0) *
          S u.1 c r) =
        ∑ a : Fin M, ∑ t : Fin (l + 1), ∑ r : R,
          (if h : u.1 ≤ t.1 then β a t * α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r else 0) *
            S u.1 c r := by
      intro c
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun c _ ↦ hswap1 c, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : u.1 ≤ t.1
    · simp only [dite_true, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    · simp [h]
  rw [Finset.sum_congr rfl fun u _ ↦ hW u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  let G : ℕ → Q := fun u ↦ if hu : u ≤ t.1 then
    β a t * ∑ c : C, ∑ r : R, α a t ⟨u, Nat.lt_succ_of_le hu⟩ c r * S u c r
    else 0
  have hL : (∑ u : Fin (l + 1),
      if h : u.1 ≤ t.1 then
        β a t * ∑ c : C, ∑ r : R, α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r * S u.1 c r
      else 0) = ∑ u ∈ Finset.range (l + 1), G u := by
    rw [← Fin.sum_univ_eq_sum_range G]
  have hR : (∑ u : Fin (t.1 + 1), β a t *
      (∑ c : C, ∑ r : R, α a t u c r * S u.1 c r)) =
      ∑ u ∈ Finset.range (t.1 + 1), G u := by
    rw [← Fin.sum_univ_eq_sum_range G]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [G, Nat.lt_succ_iff.1 u.2]
  rw [hL, hR]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : t.1 + 1 ≤ l + 1)) fun u _ hu ↦ ?_
  rw [Finset.mem_range] at hu
  simp [G, show ¬ u ≤ t.1 by omega]

private theorem choose_le_choose_of_lt_half {n j d : ℕ} (hjd : j ≤ d) (hd : 2 * d < n) :
    n.choose j ≤ n.choose d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjd
  clear hjd
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : j + k < n - (j + k) := by omega
    have hstep : n.choose (j + k) ≤ n.choose (j + k + 1) := by
      have hmul := Nat.choose_succ_right_eq n (j + k)
      nlinarith
    exact (ih (by omega)).trans hstep

/-- Concrete `d`-hypergraph combining base-`p` digit binomials and subset sum on `T`. -/
private noncomputable def prop19Hypergraph {p k_p n : ℕ} (c : Fin k_p → ZMod p)
    (T : Finset (Fin n)) : LabeledHypergraph p (Fin n) :=
  (∑ i : Fin k_p, c i • binomHypergraph p n (p ^ i.1)) + subsetSumHypergraph p T

private theorem prop19Hypergraph_isBounded_strong {p k_p n : ℕ} (hp : p.Prime) (hk : 1 ≤ k_p)
    (c : Fin k_p → ZMod p) (T : Finset (Fin n)) :
    (prop19Hypergraph c T).IsBounded (p ^ k_p - 1) := by
  refine LabeledHypergraph.IsBounded.add ?_ (subsetSumHypergraph_isBounded ?_ T)
  · have hsum_bd : ∀ s : Finset (Fin k_p),
        (∑ i ∈ s, c i • binomHypergraph p n (p ^ i.1)).IsBounded (p ^ k_p - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [LabeledHypergraph.isBounded_zero]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact LabeledHypergraph.IsBounded.add
          (LabeledHypergraph.IsBounded.smul _
            (binomHypergraph_isBounded (by
              have hlt : p ^ i.1 < p ^ k_p := Nat.pow_lt_pow_right hp.one_lt i.2
              omega))) ih
    exact hsum_bd Finset.univ
  · have hp2 : 2 ≤ p ^ k_p := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
    omega

private theorem prop19Hypergraph_eval {p k_p n : ℕ} [hp : Fact p.Prime] (c : Fin k_p → ZMod p)
    (T : Finset (Fin n)) (x : Fin n → Bool) :
    (prop19Hypergraph c T).eval x =
      (∑ i : Fin k_p, c i *
        (((Finset.univ.filter fun v : Fin n ↦ x v = true).card.choose (p ^ i.1) : ℕ) : ZMod p)) +
        (((T ∩ Finset.univ.filter fun v : Fin n ↦ x v = true).card : ℕ) : ZMod p) := by
  rw [prop19Hypergraph, LabeledHypergraph.eval_add, LabeledHypergraph.eval_finset_sum,
    subsetSumHypergraph_eval]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LabeledHypergraph.eval_smul, binomHypergraph_eval (Nat.one_le_pow i.1 p hp.out.pos)]

private theorem perm_smul_prop19Hypergraph {p k_p n : ℕ} (π : Equiv.Perm (Fin n))
    (c : Fin k_p → ZMod p) (T : Finset (Fin n)) :
    π • prop19Hypergraph c T = prop19Hypergraph c (T.map π.toEmbedding) := by
  rw [prop19Hypergraph, prop19Hypergraph, LabeledHypergraph.perm_smul_add,
    LabeledHypergraph.perm_smul_finset_sum, perm_smul_subsetSumHypergraph]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LabeledHypergraph.perm_smul_smul, perm_smul_binomHypergraph]

private theorem exists_span_mod_pow_mul_choose {p q k_p n : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hpq : p ≠ q) (_hk_p : 1 ≤ k_p) (a : Fin (p ^ k_p)) :
    ∀ t : ℕ, t ≤ n →
      ∃ α : Fin (t + 1) → (Fin k_p → ZMod p) → ZMod p → ZMod q,
        ∀ x : Fin n → Bool,
          let m := (Finset.univ.filter fun v : Fin n ↦ x v = true).card
          (∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
              α u c r *
                ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r) =
            if m % p ^ k_p = a.1 then ((m.choose t : ℕ) : ZMod q) else 0 := by
  classical
  let v₀ : Fin k_p → ZMod p := fun i ↦ ((a.1.choose (p ^ i.1) : ℕ) : ZMod p)
  have hpkq : ((p ^ k_p : ℕ) : ZMod q) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero k_p (natCast_zmod_ne_zero_of_prime_ne hpq)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htn
    by_cases ht0 : t = 0
    · subst ht0
      let φ₀ : ZMod p → ZMod q := fun r ↦ if r = 0 then 1 else if r = 1 then -1 else 0
      have hφ₀_sum : ∑ r : ZMod p, φ₀ r = 0 := by
        have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
        rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
          (Finset.mem_erase.2 ⟨h01.symm, Finset.mem_univ 1⟩)]
        have hrest : (∑ r ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, φ₀ r) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr1 : r ≠ 1 := (Finset.mem_erase.1 hr).1
          have hr0 : r ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
          simp [φ₀, hr0, hr1]
        simp [φ₀, h01.symm, hrest]
      let scale : ZMod q := ((p ^ k_p : ℕ) : ZMod q)⁻¹
      refine ⟨fun _ c r' ↦ scale * φ₀ (r' - ∑ i : Fin k_p, c i * v₀ i), fun x ↦ ?_⟩
      dsimp only
      let A := Finset.univ.filter fun v : Fin n ↦ x v = true
      let m := A.card
      let vx : Fin k_p → ZMod p := fun i ↦ ((m.choose (p ^ i.1) : ℕ) : ZMod p)
      have hpow0 :
          (Finset.univ.powersetCard ((0 : Fin 1) : ℕ) : Finset (Finset (Fin n))) = {∅} := by
        simp
      rw [Fin.sum_univ_one]
      have heval0 : ∀ c : Fin k_p → ZMod p,
          (prop19Hypergraph c (∅ : Finset (Fin n))).eval x = ∑ i : Fin k_p, c i * vx i := by
        intro c
        rw [prop19Hypergraph_eval]
        simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, add_zero]
        rfl
      simp_rw [hpow0, Finset.sum_singleton, heval0]
      have hrew : (∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
          (scale * φ₀ (r' - ∑ i : Fin k_p, c i * v₀ i)) *
            bVal (∑ i : Fin k_p, c i * vx i) r') =
          scale * ∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
            φ₀ r * bVal ((∑ i : Fin k_p, c i * vx i) + 0) (r + ∑ i : Fin k_p, c i * v₀ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        let sft : ZMod p ≃ ZMod p :=
          { toFun := fun r ↦ r + ∑ i : Fin k_p, c i * v₀ i
            invFun := fun r' ↦ r' - ∑ i : Fin k_p, c i * v₀ i
            left_inv := fun r ↦ add_sub_cancel_right r _
            right_inv := fun r' ↦ sub_add_cancel r' _ }
        refine (Fintype.sum_equiv sft _ _ fun r ↦ ?_).symm
        dsimp only [sft, Equiv.coe_fn_mk]
        rw [add_sub_cancel_right, add_zero, mul_assoc]
      rw [hrew, fourier_modP_indicator v₀ vx 0 φ₀ hφ₀_sum]
      have hv_iff : vx = v₀ ↔ m % p ^ k_p = a.1 := by
        have ha_mod : a.1 % p ^ k_p = a.1 := Nat.mod_eq_of_lt a.2
        rw [← ha_mod, mod_pow_eq_iff_choose_pow m a.1, funext_iff]
      by_cases hv : vx = v₀
      · rw [ite_eq_left hv, ite_eq_left (hv_iff.1 hv)]
        simp only [φ₀, scale, ite_true, mul_one, Nat.choose_zero_right, Nat.cast_one]
        exact inv_mul_cancel₀ hpkq
      · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (hv_iff.2 h)), mul_zero]
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.2 ht0
      obtain ⟨φ, hφ_sum, hφ_lead⟩ := exists_zeroSum_coeff_ne_zero (q := q) hpq ht1
      let lead : ZMod q := ∑ s ∈ Finset.range (t + 1),
        (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) * φ (s : ZMod p)
      let lower : ℕ → ZMod q := fun k ↦
        ((n - k).choose (t - k) : ZMod q) *
          ∑ s ∈ Finset.range (k + 1),
            (-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) * φ (s : ZMod p)
      have htop_scale : ((p ^ k_p : ℕ) : ZMod q) * lead ≠ 0 := mul_ne_zero hpkq hφ_lead
      let invTop : ZMod q := (((p ^ k_p : ℕ) : ZMod q) * lead)⁻¹
      choose α_ih hα_ih using fun k : ℕ ↦ fun hk : k < t ↦
        ih k hk (hk.le.trans htn)
      let α : Fin (t + 1) → (Fin k_p → ZMod p) → ZMod p → ZMod q := fun u c r' ↦
        (if _h : u.1 = t then invTop * φ (r' - ∑ i : Fin k_p, c i * v₀ i) else 0) -
          ∑ k : Fin t,
            if hku : u.1 ≤ k.1 then
              (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
            else 0
      refine ⟨α, fun x ↦ ?_⟩
      dsimp only
      let A := Finset.univ.filter fun v : Fin n ↦ x v = true
      let m := A.card
      let vx : Fin k_p → ZMod p := fun i ↦ ((m.choose (p ^ i.1) : ℕ) : ZMod p)
      have hv_iff : vx = v₀ ↔ m % p ^ k_p = a.1 := by
        have ha_mod : a.1 % p ^ k_p = a.1 := Nat.mod_eq_of_lt a.2
        rw [← ha_mod, mod_pow_eq_iff_choose_pow m a.1, funext_iff]
      have hm_le : m ≤ n := by simpa [m, A] using Finset.card_le_univ A
      have hmain : (∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
          (if _h : u.1 = t then invTop * φ (r' - ∑ i : Fin k_p, c i * v₀ i) else 0) *
            ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') =
          invTop * if m % p ^ k_p = a.1 then
            ((p ^ k_p : ℕ) : ZMod q) *
              (lead * ((m.choose t : ℕ) : ZMod q) +
                ∑ k : Fin t, lower k.1 * ((m.choose k.1 : ℕ) : ZMod q))
          else 0 := by
        rw [Finset.sum_eq_single (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))]
        · simp only [dite_true]
          have hrew : (∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
              (invTop * φ (r' - ∑ i : Fin k_p, c i * v₀ i)) *
                ∑ T ∈ Finset.univ.powersetCard t, bVal ((prop19Hypergraph c T).eval x) r') =
              invTop * ∑ T ∈ Finset.univ.powersetCard t, ∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
                φ r * bVal ((∑ i : Fin k_p, c i * vx i) + ((T ∩ A).card : ZMod p))
                  (r + ∑ i : Fin k_p, c i * v₀ i) := by
            have h1 : (∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                (invTop * φ (r' - ∑ i : Fin k_p, c i * v₀ i)) *
                  ∑ T ∈ Finset.univ.powersetCard t, bVal ((prop19Hypergraph c T).eval x) r') =
                ∑ c : Fin k_p → ZMod p, ∑ T ∈ Finset.univ.powersetCard t, ∑ r' : ZMod p,
                  invTop * (φ (r' - ∑ i : Fin k_p, c i * v₀ i) *
                    bVal ((prop19Hypergraph c T).eval x) r') := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp_rw [Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
            rw [h1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            let sft : ZMod p ≃ ZMod p :=
              { toFun := fun r ↦ r + ∑ i : Fin k_p, c i * v₀ i
                invFun := fun r' ↦ r' - ∑ i : Fin k_p, c i * v₀ i
                left_inv := fun r ↦ add_sub_cancel_right r _
                right_inv := fun r' ↦ sub_add_cancel r' _ }
            refine (Fintype.sum_equiv sft _ _ fun r ↦ ?_).symm
            dsimp only [sft, Equiv.coe_fn_mk]
            rw [add_sub_cancel_right, prop19Hypergraph_eval]
          rw [hrew]
          have hT_eval : ∀ T : Finset (Fin n),
              (∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
                φ r * bVal ((∑ i : Fin k_p, c i * vx i) + ((T ∩ A).card : ZMod p))
                  (r + ∑ i : Fin k_p, c i * v₀ i)) =
              if m % p ^ k_p = a.1 then ((p ^ k_p : ℕ) : ZMod q) * φ ((T ∩ A).card : ZMod p)
              else 0 := by
            intro T
            rw [fourier_modP_indicator v₀ vx ((T ∩ A).card : ZMod p) φ hφ_sum]
            by_cases hv : vx = v₀
            · rw [ite_eq_left hv, ite_eq_left (hv_iff.1 hv)]
            · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (hv_iff.2 h))]
          simp_rw [hT_eval]
          by_cases hma : m % p ^ k_p = a.1
          · simp only [hma, ite_true]
            have hT_pow := eval_sum_powersetCard A (fun s ↦ φ (s : ZMod p)) (n := n) (t := t)
            rw [← Finset.mul_sum]
            have hsum_phi : (∑ T ∈ Finset.univ.powersetCard t, φ ((T ∩ A).card : ZMod p)) =
                ∑ s ∈ Finset.range (t + 1),
                  φ (s : ZMod p) * ((m.choose s * (n - m).choose (t - s) : ℕ) : ZMod q) := by
              rw [hT_pow]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [nsmul_eq_mul, mul_comm]
            rw [hsum_phi, choose_mul_choose_sdiff_zmod (fun s ↦ φ (s : ZMod p)) hm_le]
            rw [Finset.sum_range_succ,
              Fin.sum_univ_eq_sum_range (fun k ↦ lower k * ((m.choose k : ℕ) : ZMod q))]
            simp only [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]
            rw [add_comm]
            congr 2
            congr 1
            · rw [mul_comm]
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [lower]
              rw [Nat.cast_mul]
              ring
          · simp [hma]
        · intro u _ hu
          have hne : u.1 ≠ t := fun h ↦ hu (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsub : (∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
          (∑ k : Fin t,
            if hku : u.1 ≤ k.1 then
              (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
            else 0) *
            ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') =
          invTop * ((p ^ k_p : ℕ) : ZMod q) *
            ∑ k : Fin t, lower k.1 *
              if m % p ^ k_p = a.1 then ((m.choose k.1 : ℕ) : ZMod q) else 0 := by
        have h1 : ∀ u : Fin (t + 1), (∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
            (∑ k : Fin t,
              if hku : u.1 ≤ k.1 then
                (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                  α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
              else 0) *
              ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') =
            ∑ k : Fin t, if hku : u.1 ≤ k.1 then
              (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                  α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r' *
                    ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r'
            else 0 := by
          intro u
          have hs1 : ∀ c : Fin k_p → ZMod p, (∑ r' : ZMod p,
              (∑ k : Fin t,
                if hku : u.1 ≤ k.1 then
                  (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                    α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
                else 0) *
                ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') =
              ∑ k : Fin t, ∑ r' : ZMod p,
                (if hku : u.1 ≤ k.1 then
                  (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                    α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
                else 0) *
                  ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r' := by
            intro c
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
          rw [Finset.sum_congr rfl fun c _ ↦ hs1 c, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hku : u.1 ≤ k.1
          · simp only [dite_true, hku, mul_assoc, Finset.mul_sum]
          · simp [hku]
        rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsplit_u : (∑ u : Fin (t + 1), if hku : u.1 ≤ k.1 then
            (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
              ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r' *
                  ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r'
            else 0) =
            (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
              ∑ u : Fin (k.1 + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                α_ih k.1 k.2 u c r' *
                  ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r' := by
          let G : ℕ → ZMod q := fun u ↦ if hu : u ≤ k.1 then
            (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
              ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                α_ih k.1 k.2 ⟨u, Nat.lt_succ_of_le hu⟩ c r' *
                  ∑ T ∈ Finset.univ.powersetCard u, bVal ((prop19Hypergraph c T).eval x) r'
            else 0
          have hL : (∑ u : Fin (t + 1), if hku : u.1 ≤ k.1 then
              (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                  α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r' *
                    ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r'
              else 0) = ∑ u ∈ Finset.range (t + 1), G u := by
            rw [← Fin.sum_univ_eq_sum_range G]
          have hR : (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
              ∑ u : Fin (k.1 + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
                α_ih k.1 k.2 u c r' *
                  ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r' =
              ∑ u ∈ Finset.range (k.1 + 1), G u := by
            rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range G]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [G, Nat.lt_succ_iff.1 u.2]
          rw [hL, hR]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : k.1 + 1 ≤ t + 1)) fun u _ hu ↦ ?_
          rw [Finset.mem_range] at hu
          simp [G, show ¬ u ≤ k.1 by omega]
        rw [hsplit_u, hα_ih k.1 k.2 x]
        ring
      have htot : (∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
          α u c r' * ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') =
          (∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
            (if _h : u.1 = t then invTop * φ (r' - ∑ i : Fin k_p, c i * v₀ i) else 0) *
              ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r') -
          ∑ u : Fin (t + 1), ∑ c : Fin k_p → ZMod p, ∑ r' : ZMod p,
            (∑ k : Fin t,
              if hku : u.1 ≤ k.1 then
                (invTop * ((p ^ k_p : ℕ) : ZMod q) * lower k.1) *
                  α_ih k.1 k.2 ⟨u.1, Nat.lt_succ_of_le hku⟩ c r'
              else 0) *
              ∑ T ∈ Finset.univ.powersetCard u.1, bVal ((prop19Hypergraph c T).eval x) r' := by
        simp only [α, sub_mul, Finset.sum_sub_distrib]
      rw [htot, hmain, hsub]
      change _ = if m % p ^ k_p = a.1 then ((m.choose t : ℕ) : ZMod q) else 0
      by_cases hma : m % p ^ k_p = a.1
      · simp only [hma, ite_true]
        have heq_cancel : invTop * (((p ^ k_p : ℕ) : ZMod q) * lead) = 1 :=
          inv_mul_cancel₀ htop_scale
        calc
          invTop * (((p ^ k_p : ℕ) : ZMod q) *
              (lead * ((m.choose t : ℕ) : ZMod q) +
                ∑ k : Fin t, lower k.1 * ((m.choose k.1 : ℕ) : ZMod q))) -
              invTop * ((p ^ k_p : ℕ) : ZMod q) *
                ∑ k : Fin t, lower k.1 * ((m.choose k.1 : ℕ) : ZMod q)
              = (invTop * (((p ^ k_p : ℕ) : ZMod q) * lead)) * ((m.choose t : ℕ) : ZMod q) := by
            ring
          _ = ((m.choose t : ℕ) : ZMod q) := by rw [heq_cancel, one_mul]
      · simp [hma]

private theorem hasPeriodOn_eq_mod {α : Type*} {n P : ℕ} {g : ℕ → α}
    (hg : HasPeriodOn n g P) : ∀ m ≤ n, g m = g (m % P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hlt : m < P
    · rw [Nat.mod_eq_of_lt hlt]
    · have hPm : P ≤ m := le_of_not_gt hlt
      have hsub : m - P + P = m := Nat.sub_add_cancel hPm
      have hlt' : m - P < m := Nat.sub_lt_self hg.1 hPm
      have hstep := hg.2 (m - P) (by omega)
      rw [hsub] at hstep
      have hmod : (m - P) % P = m % P := by
        conv_rhs => rw [← hsub, Nat.add_mod_right]
      rw [hstep, ih (m - P) hlt' (by omega), hmod]

private theorem hasPeriodOn_eq_of_mod_eq {α : Type*} {n P : ℕ} {g : ℕ → α}
    (hg : HasPeriodOn n g P) {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n)
    (hmod : m₁ % P = m₂ % P) : g m₁ = g m₂ := by
  rw [hasPeriodOn_eq_mod hg m₁ hm₁, hasPeriodOn_eq_mod hg m₂ hm₂, hmod]

private theorem exists_newton_binom_coeffs {q : ℕ} :
    ∀ k : ℕ, ∀ g : ℕ → ZMod q,
      ∃ β : ℕ → ZMod q, ∀ m ≤ k,
        (∑ t ∈ Finset.range (k + 1), β t * ((m.choose t : ℕ) : ZMod q)) = g m
  | 0, g => ⟨fun _ ↦ g 0, fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0
      simp⟩
  | k + 1, g => by
    obtain ⟨β₀, hβ₀⟩ := exists_newton_binom_coeffs k g
    let top : ZMod q := g (k + 1) - ∑ t ∈ Finset.range (k + 1),
      β₀ t * (((k + 1).choose t : ℕ) : ZMod q)
    let β : ℕ → ZMod q := fun t ↦ if t = k + 1 then top else β₀ t
    refine ⟨β, fun m hm ↦ ?_⟩
    rw [Finset.sum_range_succ]
    by_cases hmk : m ≤ k
    · have hch0 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hpre : (∑ t ∈ Finset.range (k + 1), β t * ((m.choose t : ℕ) : ZMod q)) =
          ∑ t ∈ Finset.range (k + 1), β₀ t * ((m.choose t : ℕ) : ZMod q) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hne : t ≠ k + 1 := Nat.ne_of_lt (Finset.mem_range.1 ht)
        simp [β, hne]
      rw [hpre, hβ₀ m hmk, hch0, Nat.cast_zero, mul_zero, add_zero]
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have hpre : (∑ t ∈ Finset.range (k + 1), β t * (((k + 1).choose t : ℕ) : ZMod q)) =
          ∑ t ∈ Finset.range (k + 1), β₀ t * (((k + 1).choose t : ℕ) : ZMod q) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hne : t ≠ k + 1 := Nat.ne_of_lt (Finset.mem_range.1 ht)
        simp [β, hne]
      rw [hpre]
      simp [β, top]

private theorem card_filter_comp_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    (Finset.univ.filter fun v : Fin n ↦ x (π v) = true).card =
      (Finset.univ.filter fun v : Fin n ↦ x v = true).card := by
  refine Finset.card_bij (fun v _ ↦ π v) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
  · intro v₁ _ v₂ _ h
    exact π.injective h
  · intro v hv
    refine ⟨π.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa using (Finset.mem_filter.1 hv).2

private theorem symm_fun_eq_hammingInput {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ π) = f x)
    (x : Fin n → Bool) :
    f x = f (hammingInput n (Finset.univ.filter fun v : Fin n ↦ x v = true).card) := by
  classical
  let A := Finset.univ.filter fun v : Fin n ↦ x v = true
  let m := A.card
  let B := Finset.univ.filter fun v : Fin n ↦ hammingInput n m v = true
  have hm_le : m ≤ n := by simpa [m, A] using Finset.card_le_univ A
  have hB_card : B.card = m := by
    have hBeq : B = Finset.univ.filter fun v : Fin n ↦ v.1 < m := by
      ext v
      simp [B, hammingInput_eq_true_iff]
    rw [hBeq]
    exact prefixSet_card hm_le
  have hA_comp : (Finset.univ \ A).card = (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hB_card]
  let e1 := Finset.equivOfCardEq hB_card.symm
  let e2 := Finset.equivOfCardEq hA_comp
  let πFun : Fin n → Fin n := fun v ↦
    if hv : v ∈ A then (e1 ⟨v, hv⟩).1 else (e2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩).1
  have hπ_inj : Function.Injective πFun := by
    intro v₁ v₂ heq
    by_cases hv₁ : v₁ ∈ A <;> by_cases hv₂ : v₂ ∈ A
    · simp only [πFun, dite_eq_left, hv₁, hv₂] at heq
      exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
    · have hB1 : πFun v₁ ∈ B := by
        simp only [πFun]
        rw [dite_eq_left hv₁]
        exact (e1 ⟨v₁, hv₁⟩).2
      have hB2 : πFun v₂ ∈ Finset.univ \ B := by
        simp only [πFun]
        rw [dite_eq_right hv₂]
        exact (e2 ⟨v₂, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv₂⟩⟩).2
      rw [heq] at hB1
      exact absurd hB1 (Finset.mem_sdiff.1 hB2).2
    · have hB1 : πFun v₁ ∈ Finset.univ \ B := by
        simp only [πFun]
        rw [dite_eq_right hv₁]
        exact (e2 ⟨v₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv₁⟩⟩).2
      have hB2 : πFun v₂ ∈ B := by
        simp only [πFun]
        rw [dite_eq_left hv₂]
        exact (e1 ⟨v₂, hv₂⟩).2
      rw [← heq] at hB2
      exact absurd hB2 (Finset.mem_sdiff.1 hB1).2
    · simp only [πFun] at heq
      rw [dite_eq_right hv₁, dite_eq_right hv₂] at heq
      exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).2 ⟨hπ_inj, rfl⟩)
  have hx_eq : x = hammingInput n m ∘ π := by
    ext v
    have hv_iff : x v = true ↔ hammingInput n m (π v) = true := by
      change x v = true ↔ hammingInput n m (πFun v) = true
      by_cases hv : v ∈ A
      · have hBmem : πFun v ∈ B := by
          simp only [πFun]
          rw [dite_eq_left hv]
          exact (e1 ⟨v, hv⟩).2
        have hxv : x v = true := (Finset.mem_filter.1 hv).2
        have hhv : hammingInput n m (πFun v) = true := (Finset.mem_filter.1 hBmem).2
        simp [hxv, hhv]
      · have hBmem : πFun v ∈ Finset.univ \ B := by
          simp only [πFun]
          rw [dite_eq_right hv]
          exact (e2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩).2
        have hxv : ¬ x v = true := fun h ↦ hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hhv : ¬ hammingInput n m (πFun v) = true :=
          fun h ↦ (Finset.mem_sdiff.1 hBmem).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        simp [hxv, hhv]
    cases hx : x v <;> cases hh : hammingInput n m (π v) <;> simp_all
  conv_lhs => rw [hx_eq, hf π (hammingInput n m)]

private theorem exists_period_q_coeffs {p q k_p k_q n : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (f : (Fin n → Bool) → Bool)
    (hf_per : HasPeriodOn n (fun m ↦ f (hammingInput n m)) (p ^ k_p * q ^ k_q)) :
    let l := q ^ k_q - 1
    ∃ β : Fin (p ^ k_p) → Fin (l + 1) → ZMod q,
      ∀ m ≤ n, ∀ a : Fin (p ^ k_p), m % p ^ k_p = a.1 →
        (∑ t : Fin (l + 1), β a t * ((m.choose t.1 : ℕ) : ZMod q)) =
          if f (hammingInput n m) then (1 : ZMod q) else 0 := by
  classical
  intro l
  have hqk_pos : 1 ≤ q ^ k_q := Nat.one_le_pow k_q q hq.out.pos
  have hl_succ : l + 1 = q ^ k_q := Nat.sub_add_cancel hqk_pos
  have hcop : Nat.Coprime (p ^ k_p) (q ^ k_q) :=
    ((hp.out.coprime_iff_not_dvd).2 fun hdvd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 hdvd)).pow k_p k_q
  let g_fn : Fin (p ^ k_p) → ℕ → ZMod q := fun a b ↦
    if h : ∃ m ≤ n, m % p ^ k_p = a.1 ∧ m % q ^ k_q = b then
      if f (hammingInput n h.choose) then 1 else 0
    else 0
  choose β₀ hβ₀ using fun a : Fin (p ^ k_p) ↦ exists_newton_binom_coeffs (q := q) l (g_fn a)
  refine ⟨fun a t ↦ β₀ a t.1, fun m hm a hma ↦ ?_⟩
  let P : ℕ → ZMod q := fun m' ↦
    ∑ t ∈ Finset.range (l + 1), β₀ a t * ((m'.choose t : ℕ) : ZMod q)
  have hP_per : HasPeriodOn n P (q ^ k_q) := by
    refine HasPeriodOn.finset_sum _ _ hqk_pos fun t ht ↦ ?_
    have ht_lt : t < q ^ k_q := hl_succ ▸ Finset.mem_range.1 ht
    exact (HasPeriodOn.const n (β₀ a t) hqk_pos).mul (choose_zmod_hasPeriodOn ht_lt)
  have hmod_le : m % q ^ k_q ≤ l := by
    have := Nat.mod_lt m hqk_pos
    omega
  have hP_eq : ∑ t : Fin (l + 1), β₀ a t.1 * ((m.choose t.1 : ℕ) : ZMod q) = P m := by
    dsimp only [P]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ β₀ a t * ((m.choose t : ℕ) : ZMod q))]
  rw [hP_eq, hasPeriodOn_eq_mod hP_per m hm]
  dsimp only [P]
  rw [hβ₀ a (m % q ^ k_q) hmod_le]
  have hex : ∃ m' ≤ n, m' % p ^ k_p = a.1 ∧ m' % q ^ k_q = m % q ^ k_q :=
    ⟨m, hm, hma, rfl⟩
  dsimp only [g_fn]
  rw [dite_eq_left hex]
  obtain ⟨hm'_le, hm'_a, hm'_b⟩ := hex.choose_spec
  have hmodP : hex.choose % (p ^ k_p * q ^ k_q) = m % (p ^ k_p * q ^ k_q) := by
    have h1 : hex.choose ≡ m [MOD p ^ k_p] := by
      change hex.choose % p ^ k_p = m % p ^ k_p
      rw [hm'_a, hma]
    have h2 : hex.choose ≡ m [MOD q ^ k_q] := hm'_b
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
  rw [hasPeriodOn_eq_of_mod_eq hf_per hm'_le hm hmodP]

private abbrev Prop19AndGate (n d : ℕ) : Type :=
  {E : Finset (Fin n) // 1 ≤ E.card ∧ E.card ≤ d}

private abbrev Prop19ModPGate (p k_p l n : ℕ) : Type :=
  (u : Fin (l + 1)) × {T : Finset (Fin n) // T.card = u.1} × (Fin k_p → ZMod p) × ZMod p

private theorem card_prop19AndGate_le {n d : ℕ} (hd : 2 * d < n) :
    Fintype.card (Prop19AndGate n d) ≤ d * n.choose d := by
  classical
  let S : Finset (Finset (Fin n)) :=
    (Finset.Icc 1 d).biUnion fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j
  have hcard_eq : Fintype.card (Prop19AndGate n d) = S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun E ↦ ⟨E.1, Finset.mem_biUnion.2 ⟨E.1.card, Finset.mem_Icc.2 E.2,
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩⟩
        invFun := fun E ↦ ⟨E.1, by
          obtain ⟨j, hj, hmem⟩ := Finset.mem_biUnion.1 E.2
          rw [(Finset.mem_powersetCard.1 hmem).2]
          exact Finset.mem_Icc.1 hj⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard_eq]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ j ∈ Finset.Icc 1 d, ((Finset.univ : Finset (Fin n)).powersetCard j).card
      = ∑ j ∈ Finset.Icc 1 d, n.choose j := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp
    _ ≤ ∑ _j ∈ Finset.Icc 1 d, n.choose d :=
        Finset.sum_le_sum fun j hj ↦ choose_le_choose_of_lt_half (Finset.mem_Icc.1 hj).2 hd
    _ = d * n.choose d := by simp [Nat.card_Icc]

private theorem card_prop19ModPGate_le {p k_p l n : ℕ} [hp : Fact p.Prime] (hl : 2 * l < n) :
    Fintype.card (Prop19ModPGate p k_p l n) ≤ (l + 1) * (p ^ k_p * p) * n.choose l := by
  classical
  have h1 : Fintype.card (Prop19ModPGate p k_p l n) =
      ∑ u : Fin (l + 1), n.choose u.1 * (p ^ k_p * p) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    have hT : Fintype.card {T : Finset (Fin n) // T.card = u.1} = n.choose u.1 := by
      have heq : Fintype.card {T : Finset (Fin n) // T.card = u.1} =
          ((Finset.univ : Finset (Fin n)).powersetCard u.1).card := by
        rw [← Fintype.card_coe ((Finset.univ : Finset (Fin n)).powersetCard u.1)]
        exact Fintype.card_congr
          { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, T.2⟩⟩
            invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.1 T.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hT]
  rw [h1]
  calc
    ∑ u : Fin (l + 1), n.choose u.1 * (p ^ k_p * p)
      ≤ ∑ _u : Fin (l + 1), n.choose l * (p ^ k_p * p) := by
        refine Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ ?_
        exact choose_le_choose_of_lt_half (Nat.lt_succ_iff.1 u.2) hl
    _ = (l + 1) * (p ^ k_p * p) * n.choose l := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        ring

/-- **Proposition 19**: Every symmetric function on `Fin n` with period `p ^ k_p * q ^ k_q`
(`p ≠ q` primes, `k_p ≥ 1`, `d = p ^ k_p - 1 < n / 2`, `l = q ^ k_q - 1 < n / 2`) is computed by a
symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit of size at most
`(4 * p + 2) * (d * C(n, d) + d * l ^ 2 * C(n, l))`. -/
theorem proposition_19 {p q k_p k_q n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hk_p : 1 ≤ k_p) (hd_half : 2 * (p ^ k_p - 1) < n)
    (hl_half : 2 * (q ^ k_q - 1) < n)
    (f : (Fin n → Bool) → Bool)
    (hf_symm : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ π) = f x)
    (hf_per : HasPeriodOn n (fun m ↦ f (hammingInput n m)) (p ^ k_p * q ^ k_q)) :
    let d := p ^ k_p - 1
    let l := q ^ k_q - 1
    ∃ C : ModModAndCircuit p q d n,
      C.IsSymmetric ∧
      (∀ x : Fin n → Bool, C.eval x = f x) ∧
      C.size ≤ (4 * p + 2) * (d * n.choose d + d * l ^ 2 * n.choose l) := by
  classical
  dsimp only
  let d := p ^ k_p - 1
  let l := q ^ k_q - 1
  have hd_pos : 1 ≤ d := by
    have : 2 ≤ p ^ k_p := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
    omega
  have hl_le : l ≤ n := by omega
  obtain ⟨β, hβ⟩ := exists_period_q_coeffs hpq f hf_per
  choose α hα using fun (a : Fin (p ^ k_p)) (t : Fin (l + 1)) ↦
    exists_span_mod_pow_mul_choose (p := p) (q := q) (n := n) hpq hk_p a t.1
      ((Nat.lt_succ_iff.1 t.2).trans hl_le)
  let W : Fin (l + 1) → (Fin k_p → ZMod p) → ZMod p → ZMod q := fun u c r ↦
    ∑ a : Fin (p ^ k_p), ∑ t : Fin (l + 1),
      if h : u.1 ≤ t.1 then β a t * α a t ⟨u.1, Nat.lt_succ_of_le h⟩ c r else 0
  let eAnd : Prop19AndGate n d ≃ Fin (Fintype.card (Prop19AndGate n d)) :=
    Fintype.equivFin (Prop19AndGate n d)
  let eModP : Prop19ModPGate p k_p l n ≃ Fin (Fintype.card (Prop19ModPGate p k_p l n)) :=
    Fintype.equivFin (Prop19ModPGate p k_p l n)
  let C : ModModAndCircuit p q d n :=
    { numAnd := Fintype.card (Prop19AndGate n d)
      numModP := Fintype.card (Prop19ModPGate p k_p l n)
      andWires := fun g i ↦ if i ∈ (eAnd.symm g).1 then 1 else 0
      and_deg_le := fun g ↦ by
        have hsum : (∑ i : Fin n, if i ∈ (eAnd.symm g).1 then 1 else 0) = (eAnd.symm g).1.card := by
          rw [← Finset.sum_filter]
          simp
        rw [hsum]
        exact (eAnd.symm g).2.2
      modPWires := fun j g ↦
        let gate := eModP.symm j
        ((prop19Hypergraph gate.2.2.1 gate.2.1.1).lam (eAnd.symm g).1).val
      modPAcc := fun j ↦ {(eModP.symm j).2.2.2}
      outWires := fun j ↦
        let gate := eModP.symm j
        (W gate.1 gate.2.2.1 gate.2.2.2).val
      outAcc := {1} }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro π
    let permAnd : Prop19AndGate n d ≃ Prop19AndGate n d :=
      { toFun := fun E ↦ ⟨E.1.map π.toEmbedding, by simpa [Finset.card_map] using E.2⟩
        invFun := fun E ↦ ⟨E.1.map π.symm.toEmbedding, by simpa [Finset.card_map] using E.2⟩
        left_inv := fun E ↦ Subtype.ext (by ext v; simp)
        right_inv := fun E ↦ Subtype.ext (by ext v; simp) }
    let permModP : Prop19ModPGate p k_p l n ≃ Prop19ModPGate p k_p l n :=
      { toFun := fun j ↦ ⟨j.1, ⟨j.2.1.1.map π.toEmbedding, by simp [j.2.1.2]⟩, j.2.2⟩
        invFun := fun j ↦ ⟨j.1, ⟨j.2.1.1.map π.symm.toEmbedding, by simp [j.2.1.2]⟩, j.2.2⟩
        left_inv := fun j ↦ Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (by ext v; simp)) rfl))
        right_inv := fun j ↦
          Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (by ext v; simp)) rfl)) }
    let π₁ : Equiv.Perm (Fin C.numAnd) := eAnd.symm.trans (permAnd.trans eAnd)
    let π₂ : Equiv.Perm (Fin C.numModP) := eModP.symm.trans (permModP.trans eModP)
    refine ⟨π₁, π₂, ?_, ?_, ?_, ?_⟩
    · intro g i
      have hsym : eAnd.symm (π₁ g) = permAnd (eAnd.symm g) := by simp [π₁]
      change (if π i ∈ (eAnd.symm (π₁ g)).1 then 1 else 0) =
        if i ∈ (eAnd.symm g).1 then 1 else 0
      rw [hsym]
      simp [permAnd]
    · intro j g
      have h1 : eAnd.symm (π₁ g) = permAnd (eAnd.symm g) := by simp [π₁]
      have h2 : eModP.symm (π₂ j) = permModP (eModP.symm j) := by simp [π₂]
      change ((prop19Hypergraph (eModP.symm (π₂ j)).2.2.1 (eModP.symm (π₂ j)).2.1.1).lam
          (eAnd.symm (π₁ g)).1).val =
        ((prop19Hypergraph (eModP.symm j).2.2.1 (eModP.symm j).2.1.1).lam (eAnd.symm g).1).val
      rw [h1, h2]
      dsimp only [permAnd, permModP, Equiv.coe_fn_mk]
      rw [← perm_smul_prop19Hypergraph, LabeledHypergraph.perm_smul_lam]
      congr 2
      ext v
      simp
    · intro j
      have h2 : eModP.symm (π₂ j) = permModP (eModP.symm j) := by simp [π₂]
      change {(eModP.symm (π₂ j)).2.2.2} = {(eModP.symm j).2.2.2}
      rw [h2]
      rfl
    · intro j
      have h2 : eModP.symm (π₂ j) = permModP (eModP.symm j) := by simp [π₂]
      change (W (eModP.symm (π₂ j)).1 (eModP.symm (π₂ j)).2.2.1 (eModP.symm (π₂ j)).2.2.2).val =
        (W (eModP.symm j).1 (eModP.symm j).2.2.1 (eModP.symm j).2.2.2).val
      rw [h2]
      rfl
  · intro x
    have hand_iff : ∀ g : Fin C.numAnd,
        C.evalAnd g x = true ↔ ∀ i ∈ (eAnd.symm g).1, x i = true := by
      intro g
      simp only [ModModAndCircuit.evalAnd_eq, C, decide_eq_true_eq]
      constructor
      · intro h i hi; exact h i (by simp [hi])
      · intro h i hi
        have hi' : i ∈ (eAnd.symm g).1 := by
          by_contra hnot; simp [hnot] at hi
        exact h i hi'
    have hmodP_val : ∀ j : Fin C.numModP,
        C.sumModP j x = (prop19Hypergraph (eModP.symm j).2.2.1 (eModP.symm j).2.1.1).eval x := by
      intro j
      let gate := eModP.symm j
      let G := prop19Hypergraph gate.2.2.1 gate.2.1.1
      have hG_bd : G.IsBounded d := prop19Hypergraph_isBounded_strong hp.out hk_p _ _
      simp only [ModModAndCircuit.sumModP_eq]
      have heq_and : (∑ g : Fin C.numAnd,
          ((C.modPWires j g : ℕ) : ZMod p) * if C.evalAnd g x then 1 else 0) =
          ∑ E : Prop19AndGate n d, G.lam E.1 * if ∀ i ∈ E.1, x i = true then 1 else 0 := by
        refine (Fintype.sum_equiv eAnd _ _ fun E ↦ ?_).symm
        have heq_w : (C.modPWires j (eAnd E) : ZMod p) = G.lam E.1 := by
          simp [C, gate, G]
        rw [heq_w]
        simp_rw [hand_iff (eAnd E), Equiv.symm_apply_apply]
      have hsum_all : G.eval x =
          ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin n) ↦ 1 ≤ E.card ∧ E.card ≤ d),
            G.lam E * if ∀ i ∈ E, x i = true then 1 else 0 := by
        rw [LabeledHypergraph.eval_eq_sum, ← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun E _ ↦ ?_
          by_cases hE : ∀ i ∈ E, x i = true <;> simp [hE]
        · intro E _ hnot
          rw [Finset.mem_filter] at hnot
          have hlam0 : G.lam E = 0 := by
            by_cases h0 : E = ∅
            · subst h0; exact G.lam_empty
            · have hpos : 1 ≤ E.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
              have hgt : d < E.card := by
                by_contra hle
                exact hnot ⟨Finset.mem_univ _, hpos, by omega⟩
              exact hG_bd E hgt
          simp [hlam0]
      have hevG : (prop19Hypergraph (eModP.symm j).2.2.1 (eModP.symm j).2.1.1).eval x = G.eval x :=
        rfl
      rw [heq_and, hevG, hsum_all]
      rw [← Finset.sum_coe_sort
        (Finset.univ.filter fun E : Finset (Fin n) ↦ 1 ≤ E.card ∧ E.card ≤ d)]
      let eSub : Prop19AndGate n d ≃
          ↥(Finset.univ.filter fun E : Finset (Fin n) ↦ 1 ≤ E.card ∧ E.card ≤ d) :=
        { toFun := fun E ↦ ⟨E.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, E.2⟩⟩
          invFun := fun E ↦ ⟨E.1, (Finset.mem_filter.1 E.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine Fintype.sum_equiv eSub
        (fun E ↦ G.lam E.1 * if ∀ i ∈ E.1, x i = true then 1 else 0)
        (fun E ↦ G.lam E.1 * if ∀ i ∈ E.1, x i = true then 1 else 0)
        fun _ ↦ rfl
    let A := Finset.univ.filter fun v : Fin n ↦ x v = true
    let m := A.card
    have hm_le : m ≤ n := by simpa [m, A] using Finset.card_le_univ A
    have hout_eq : C.sumOut x = if f x then (1 : ZMod q) else 0 := by
      simp only [ModModAndCircuit.sumOut_eq]
      have h1 : (∑ j : Fin C.numModP,
          (C.outWires j : ZMod q) * if C.evalModP j x then 1 else 0) =
          ∑ gate : Prop19ModPGate p k_p l n,
            W gate.1 gate.2.2.1 gate.2.2.2 *
              bVal ((prop19Hypergraph gate.2.2.1 gate.2.1.1).eval x) gate.2.2.2 := by
        refine (Fintype.sum_equiv eModP _ _ fun gate ↦ ?_).symm
        have hw : (C.outWires (eModP gate) : ZMod q) = W gate.1 gate.2.2.1 gate.2.2.2 := by
          dsimp only [C]
          simp only [ZMod.natCast_zmod_val]
          rw [Equiv.symm_apply_apply eModP gate]
        have hev_iff : C.evalModP (eModP gate) x = true ↔
            (prop19Hypergraph gate.2.2.1 gate.2.1.1).eval x = gate.2.2.2 := by
          have hmp := hmodP_val (eModP gate)
          rw [Equiv.symm_apply_apply eModP gate] at hmp
          simp only [ModModAndCircuit.evalModP_eq, decide_eq_true_eq]
          rw [hmp]
          dsimp only [C]
          rw [Equiv.symm_apply_apply eModP gate]
          exact Finset.mem_singleton
        have hev : (if C.evalModP (eModP gate) x then (1 : ZMod q) else 0) =
            bVal ((prop19Hypergraph gate.2.2.1 gate.2.1.1).eval x) gate.2.2.2 := by
          simp [hev_iff, bVal_eq]
        rw [hw, hev]
      rw [h1]
      rw [prop19_sigma_sum_eq W (fun c T r ↦ bVal ((prop19Hypergraph c T).eval x) r)]
      rw [prop19_weight_sum_swap β α
        (fun u c r ↦ ∑ T ∈ Finset.univ.powersetCard u, bVal ((prop19Hypergraph c T).eval x) r)]
      have h4 : ∀ a : Fin (p ^ k_p), (∑ t : Fin (l + 1), β a t *
          ∑ u : Fin (t.1 + 1), ∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
            α a t u c r * ∑ T ∈ Finset.univ.powersetCard u.1,
              bVal ((prop19Hypergraph c T).eval x) r) =
          if m % p ^ k_p = a.1 then (if f (hammingInput n m) then 1 else 0) else 0 := by
        intro a
        have hterm : ∀ t : Fin (l + 1),
            (∑ u : Fin (t.1 + 1), ∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
              α a t u c r * ∑ T ∈ Finset.univ.powersetCard u.1,
                bVal ((prop19Hypergraph c T).eval x) r) =
              if m % p ^ k_p = a.1 then ((m.choose t.1 : ℕ) : ZMod q) else 0 :=
          fun t ↦ hα a t x
        simp_rw [hterm]
        by_cases hma : m % p ^ k_p = a.1
        · simp only [hma, ite_true]
          exact hβ m hm_le a hma
        · simp [hma]
      rw [Finset.sum_congr rfl fun a _ ↦ h4 a]
      have hpk_pos : 0 < p ^ k_p := pow_pos hp.out.pos k_p
      let a₀ : Fin (p ^ k_p) := ⟨m % p ^ k_p, Nat.mod_lt m hpk_pos⟩
      rw [Finset.sum_eq_single a₀]
      · simp [a₀, symm_fun_eq_hammingInput f hf_symm x, m, A]
      · intro a _ hne
        have hma : m % p ^ k_p ≠ a.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [hma]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    simp only [ModModAndCircuit.eval_eq, C, Finset.mem_singleton, hout_eq]
    by_cases hfx : f x = true
    · simp [hfx]
    · simp [hfx, zero_ne_one]
  · change Fintype.card (Prop19AndGate n d) + Fintype.card (Prop19ModPGate p k_p l n) + 1 ≤ _
    have hAnd := card_prop19AndGate_le (n := n) (d := d) hd_half
    have hModP := card_prop19ModPGate_le (p := p) (k_p := k_p) (l := l) (n := n) hl_half
    have hchoose_pos : 1 ≤ n.choose d := Nat.choose_pos (by omega)
    have h1_le : 1 ≤ d * n.choose d := Nat.mul_pos hd_pos hchoose_pos
    have hd_succ : p ^ k_p = d + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p ^ k_p)).symm
    have hModP_bound : Fintype.card (Prop19ModPGate p k_p l n) ≤
        2 * p * (d * n.choose d) + 4 * p * (d * l ^ 2 * n.choose l) := by
      by_cases hl0 : l = 0
      · have hle : (l + 1) * (p ^ k_p * p) * n.choose l ≤ 2 * p * (d * n.choose d) := by
          rw [hl0, zero_add, one_mul, Nat.choose_zero_right, mul_one, hd_succ]
          have h1 : (d + 1) * p ≤ (2 * d) * p := Nat.mul_le_mul_right p (by omega)
          calc
            (d + 1) * p ≤ (2 * d) * p := h1
            _ = 2 * p * d := by ring
            _ ≤ 2 * p * (d * n.choose d) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d hchoose_pos)
        exact (hModP.trans hle).trans (Nat.le_add_right _ _)
      · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl0
        have hl_sq : l + 1 ≤ 2 * l ^ 2 := by nlinarith
        have hdp : p ^ k_p ≤ 2 * d := by omega
        have hle : (l + 1) * (p ^ k_p * p) * n.choose l ≤ 4 * p * (d * l ^ 2 * n.choose l) := by
          calc
            (l + 1) * (p ^ k_p * p) * n.choose l
              ≤ (2 * l ^ 2) * ((2 * d) * p) * n.choose l := by
                refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hl_sq (Nat.mul_le_mul_right p hdp))
            _ = 4 * p * (d * l ^ 2 * n.choose l) := by ring
        exact (hModP.trans hle).trans (Nat.le_add_left _ _)
    calc
      Fintype.card (Prop19AndGate n d) + Fintype.card (Prop19ModPGate p k_p l n) + 1
        ≤ d * n.choose d + (2 * p * (d * n.choose d) + 4 * p * (d * l ^ 2 * n.choose l)) +
            d * n.choose d := by omega
      _ = (2 * p + 2) * (d * n.choose d) + 4 * p * (d * l ^ 2 * n.choose l) := by ring
      _ ≤ (4 * p + 2) * (d * n.choose d) + (4 * p + 2) * (d * l ^ 2 * n.choose l) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = (4 * p + 2) * (d * n.choose d + d * l ^ 2 * n.choose l) := by rw [mul_add]

/-- Edge-case witness showing that the `k_p ≥ 1` hypothesis in `proposition_19` cannot be dropped:
when `p = 2, q = 3, k_p = 0, k_q = 1, d = 0, l = 2, n = 5`, the symmetric function
`f x = decide (wt(x) % 3 = 0)` has period `2 ^ 0 * 3 ^ 1 = 3` and satisfies `d, l < n / 2`, yet no
`MOD_3 ∘ MOD_2 ∘ AND_0` circuit computes `f`. -/
theorem proposition_19_counterexample_kp_zero :
    let f : (Fin 5 → Bool) → Bool :=
      fun x ↦ decide ((Finset.univ.filter fun v : Fin 5 ↦ x v = true).card % 3 = 0)
    (∀ (π : Equiv.Perm (Fin 5)) (x : Fin 5 → Bool), f (x ∘ π) = f x) ∧
    HasPeriodOn 5 (fun m ↦ f (hammingInput 5 m)) (2 ^ 0 * 3 ^ 1) ∧
    2 * (2 ^ 0 - 1) < 5 ∧
    2 * (3 ^ 1 - 1) < 5 ∧
    ¬ ∃ C : ModModAndCircuit 2 3 (2 ^ 0 - 1) 5, ∀ x : Fin 5 → Bool, C.eval x = f x := by
  dsimp only
  let f : (Fin 5 → Bool) → Bool :=
    fun x ↦ decide ((Finset.univ.filter fun v : Fin 5 ↦ x v = true).card % 3 = 0)
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · intro π x
    simp [card_filter_comp_perm]
  · refine ⟨by decide, fun m hm ↦ ?_⟩
    have hm5 : m + 3 ≤ 5 := by simpa using hm
    have h0 : (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 m v = true).card = m := by
      rw [show (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 m v = true) =
        Finset.univ.filter (fun v : Fin 5 ↦ v.1 < m) by ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card (by omega)
    have h3 : (Finset.univ.filter fun v : Fin 5 ↦
        hammingInput 5 (m + 2 ^ 0 * 3 ^ 1) v = true).card = m + 3 := by
      rw [show (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 (m + 2 ^ 0 * 3 ^ 1) v = true) =
        Finset.univ.filter (fun v : Fin 5 ↦ v.1 < m + 3) by ext v; simp [hammingInput_eq_true_iff]]
      exact prefixSet_card hm5
    dsimp only [f]
    rw [h0, h3]
    simp [Nat.add_mod_right]
  · rintro ⟨C, hC⟩
    have hand_const : ∀ (g : Fin C.numAnd) (x y : Fin 5 → Bool), C.evalAnd g x = C.evalAnd g y := by
      intro g x y
      have hw0 : ∀ i : Fin 5, C.andWires g i = 0 := fun i ↦ by
        have hle : (∑ j : Fin 5, C.andWires g j) ≤ 0 := C.and_deg_le g
        have hsum0 : (∑ j : Fin 5, C.andWires g j) = 0 := Nat.le_zero.1 hle
        have hmem := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (C.andWires g j))
          (Finset.mem_univ i)
        omega
      simp [ModModAndCircuit.evalAnd_eq, hw0]
    have heval_const : ∀ x y : Fin 5 → Bool, C.eval x = C.eval y := by
      intro x y
      have hsMod : ∀ j : Fin C.numModP, C.sumModP j x = C.sumModP j y := fun j ↦ by
        simp only [ModModAndCircuit.sumModP_eq]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [hand_const g x y]
      have heMod : ∀ j : Fin C.numModP, C.evalModP j x = C.evalModP j y := fun j ↦ by
        simp [ModModAndCircuit.evalModP_eq, hsMod j]
      have hsOut : C.sumOut x = C.sumOut y := by
        simp only [ModModAndCircuit.sumOut_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [heMod j]
      simp [ModModAndCircuit.eval_eq, hsOut]
    have h0 : C.eval (hammingInput 5 0) = true := by
      rw [hC]
      have hcard0 : (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 0 v = true).card = 0 := by
        have hemp : (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 0 v = true) = ∅ := by
          ext v; simp [hammingInput_eq_true_iff]
        simp [hemp]
      simp [hcard0]
    have h1 : C.eval (hammingInput 5 1) = false := by
      rw [hC]
      have hcard1 : (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 1 v = true).card = 1 := by
        rw [show (Finset.univ.filter fun v : Fin 5 ↦ hammingInput 5 1 v = true) =
          Finset.univ.filter (fun v : Fin 5 ↦ v.1 < 1) by ext v; simp [hammingInput_eq_true_iff]]
        exact prefixSet_card (by omega)
      simp [hcard1]
    exact Bool.noConfusion (h0.symm.trans ((heval_const _ _).trans h1))

end ConstructiveCircuit

end Papers.lipics_stacs_2025_58

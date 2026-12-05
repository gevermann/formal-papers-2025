module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.CarryTreeDefs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Correctness of the 1D Dynamic Draper Carry-Lookahead Tree

This module proves the full functional specification `carryTreeLayers_perm_spec` for the forward
Draper carry-lookahead tree (`P(1..L)`, `G(1..L)`, `C(L..1)`, `P(L..1)`) constructed in
`CarryTreeDefs`, establishing that every `rG` wire `k < m` receives `intGen g p 0 (k + 1)` while
all `rX` scratch ancillas are cleanly uncomputed to `false`, used for `lem_add` and `thm_QFT_1D`
in Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

## Main results

* `carryTreeLayers_perm_spec`: complete input-output permutation specification of the forward
  Draper carry-lookahead tree on clean `rX` ancillas.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum

/-- Largest `j ≤ t` such that `2 ^ j ∣ v` (for `v ≥ 1`). -/
private def maxPow2Div (t v : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | t' + 1 => if 2 ^ (t' + 1) ∣ v then t' + 1 else maxPow2Div t' v

private theorem maxPow2Div_succ_of_dvd {t v : ℕ} (h : 2 ^ (t + 1) ∣ v) :
    maxPow2Div (t + 1) v = t + 1 := by
  simp [maxPow2Div, h]

private theorem maxPow2Div_succ_of_not_dvd {t v : ℕ} (h : ¬ 2 ^ (t + 1) ∣ v) :
    maxPow2Div (t + 1) v = maxPow2Div t v := by
  simp [maxPow2Div, h]

private theorem maxPow2Div_eq_of_dvd_not_succ {t v : ℕ} (h1 : 2 ^ t ∣ v)
    (h2 : ¬ 2 ^ (t + 1) ∣ v) (T : ℕ) (hT : t ≤ T) :
    maxPow2Div T v = t := by
  induction T with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; rfl
  | succ T ih =>
    by_cases heq : t = T + 1
    · subst heq; exact maxPow2Div_succ_of_dvd h1
    · have hle : t ≤ T := by omega
      have hnd : ¬ 2 ^ (T + 1) ∣ v := fun hd =>
        h2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : t + 1 ≤ T + 1)) hd)
      rw [maxPow2Div_succ_of_not_dvd hnd, ih hle]

private theorem finRange_take_succ {α : Type*} (k : ℕ) (f : ℕ → α) :
    (List.finRange (k + 1)).map (fun i => f i.val) =
      ((List.finRange k).map fun i => f i.val) ++ [f k] := by
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  rfl

/-- State invariant after running `P`-rounds `1..t` on an initial state `x₀` whose `rX` wires are
all `false`. -/
private def pStateInv {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rX : ℕ)
    (hX : rX + 1 < s) (p : ℕ → Bool)
    (x₀ x : Fin (s * n) → Bool) (t : ℕ) : Prop :=
  (∀ q : Fin (s * n), (∀ k : ℕ, (hk : k < n) → q ≠ BlockToffoliSpec.wire k rX hk (by omega)) →
    x q = x₀ q) ∧
  (∀ k : ℕ, (hk : k < n) →
    (∀ (j q : ℕ), 1 ≤ j → j ≤ t → (q + 1) * 2 ^ j ≤ m → k ≠ pNodeBlock j q) →
    x (BlockToffoliSpec.wire k rX hk (by omega)) = false) ∧
  (∀ (j q : ℕ) (hj1 : 1 ≤ j), j ≤ t → (hq : (q + 1) * 2 ^ j ≤ m) →
    x (BlockToffoliSpec.wire (pNodeBlock j q) rX
        (lt_of_lt_of_le (pNodeBlock_bounds hj1 hq).2.2 hm) (by omega)) =
      intProp p (q * 2 ^ j) ((q + 1) * 2 ^ j))

private theorem pUp_invariant {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rP rX : ℕ)
    (hP : rP + 1 < s) (hX : rX + 1 < s) (hPX : rP ≠ rX)
    (p : ℕ → Bool) (x₀ : Fin (s * n) → Bool)
    (hp : ∀ k : ℕ, (hk : k < m) →
      x₀ (BlockToffoliSpec.wire k rP (lt_of_lt_of_le hk hm) (by omega)) = p k)
    (hxX : ∀ k : ℕ, (hk : k < n) → x₀ (BlockToffoliSpec.wire k rX hk (by omega)) = false)
    (t : ℕ) :
    pStateInv m hm rX hX p x₀
      (layersPerm ((List.finRange t).map fun i =>
        ⟨pRoundList hm rP rX hP hX hPX (i.val + 1) (by omega),
         pRoundList_disjoint hm rP rX hP hX hPX (i.val + 1) (by omega)⟩) x₀) t := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => rfl, fun k hk _ => hxX k hk, fun j q hj1 hj0 _ => by omega⟩
  | succ t ih =>
    have hsplit : ((List.finRange (t + 1)).map fun i =>
        (⟨pRoundList hm rP rX hP hX hPX (i.val + 1) (by omega),
          pRoundList_disjoint hm rP rX hP hX hPX (i.val + 1) (by omega)⟩ :
          DisjointToffoliLayer n s)) =
        ((List.finRange t).map fun i =>
          ⟨pRoundList hm rP rX hP hX hPX (i.val + 1) (by omega),
           pRoundList_disjoint hm rP rX hP hX hPX (i.val + 1) (by omega)⟩) ++
        [⟨pRoundList hm rP rX hP hX hPX (t + 1) (by omega),
          pRoundList_disjoint hm rP rX hP hX hPX (t + 1) (by omega)⟩] :=
      finRange_take_succ t fun i =>
        (⟨pRoundList hm rP rX hP hX hPX (i + 1) (by omega),
          pRoundList_disjoint hm rP rX hP hX hPX (i + 1) (by omega)⟩ : DisjointToffoliLayer n s)
    rw [hsplit, layersPerm_append, Equiv.trans_apply]
    set x := layersPerm ((List.finRange t).map fun i =>
        ⟨pRoundList hm rP rX hP hX hPX (i.val + 1) (by omega),
         pRoundList_disjoint hm rP rX hP hX hPX (i.val + 1) (by omega)⟩) x₀
    rw [layersPerm_singleton]
    set ts := pRoundList hm rP rX hP hX hPX (t + 1) (by omega)
    have hdisj := pRoundList_disjoint hm rP rX hP hX hPX (t + 1) (by omega)
    have hloc_val : ∀ (q : ℕ) (hq : (q + 1) * 2 ^ t ≤ m),
        let loc := pWireLoc rP rX t q
        x (BlockToffoliSpec.wire loc.1 loc.2
            (pWireLoc_fst_lt hm rP rX t q hq) (pWireLoc_snd_lt hP hX t q)) =
          intProp p (q * 2 ^ t) ((q + 1) * 2 ^ t) := by
      intro q hq
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [wire_pWireLoc_zero hm hP hX q hq]
        simp only [pow_zero, mul_one, intProp_succ]
        rw [ih.1 _ fun k hk => BlockToffoliSpec.wire_ne _ _ _ _ fun h =>
          hPX (congrArg Prod.snd h)]
        exact hp q (by omega)
      · rw [wire_pWireLoc_of_ne_zero hm hP hX ht0 q hq]
        exact ih.2.2 t q (by omega) le_rfl hq
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [toffoliListPerm_apply_of_forall_ne ts x q fun T hT => by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
        exact hq _ _, ih.1 q hq]
    · intro k hk hnone
      rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
        exact BlockToffoliSpec.wire_ne _ _ _ _ fun h =>
          hnone (t + 1) idx.val (by omega) le_rfl
            ((Nat.mul_le_mul_right _ idx.isLt).trans (Nat.div_mul_le_self _ _))
            (congrArg Prod.fst h)]
      exact ih.2.1 k hk fun j q hj1 hjt hq => hnone j q hj1 (by omega) hq
    · intro j q hj1 hjt hq
      by_cases hjeq : j = t + 1
      · subst hjeq
        have hqdiv : q < m / 2 ^ (t + 1) := by
          have hle : q + 1 ≤ m / 2 ^ (t + 1) :=
            (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hq
          omega
        let idx : Fin (m / 2 ^ (t + 1)) := ⟨q, hqdiv⟩
        let T := pRoundSpec hm rP rX hP hX hPX (t + 1) q (by omega) hq
        have hTmem : T ∈ ts := List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
        have hstep := toffoliListPerm_apply_mem_target ts hdisj hTmem x
        have h0 : x (BlockToffoliSpec.wire (pNodeBlock (t + 1) q) rX
            (lt_of_lt_of_le (pNodeBlock_bounds (by omega) hq).2.2 hm) (by omega)) = false :=
          ih.2.1 (pNodeBlock (t + 1) q) _ fun j' q' hj'1 hj't _ heq => by
            have := pNodeBlock_inj (by omega) hj'1 heq; omega
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
        have hq1 : (2 * q + 1) * 2 ^ t ≤ m := by
          calc (2 * q + 1) * 2 ^ t ≤ (2 * q + 2) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
            _ = (q + 1) * 2 ^ (t + 1) := by rw [hpow]; ring
            _ ≤ m := hq
        have hq2 : (2 * q + 1 + 1) * 2 ^ t ≤ m := by
          calc (2 * q + 1 + 1) * 2 ^ t = (q + 1) * 2 ^ (t + 1) := by rw [hpow]; ring
            _ ≤ m := hq
        have hv1 := hloc_val (2 * q) hq1
        have hv2 := hloc_val (2 * q + 1) hq2
        have hsplit_int : intProp p (q * 2 ^ (t + 1)) ((q + 1) * 2 ^ (t + 1)) =
            (intProp p (2 * q * 2 ^ t) ((2 * q + 1) * 2 ^ t) &&
             intProp p ((2 * q + 1) * 2 ^ t) ((2 * q + 1 + 1) * 2 ^ t)) := by
          have ha : q * 2 ^ (t + 1) = 2 * q * 2 ^ t := by rw [hpow]; ring
          have hb : (q + 1) * 2 ^ (t + 1) = (2 * q + 1 + 1) * 2 ^ t := by rw [hpow]; ring
          rw [ha, hb]
          exact intProp_add p (Nat.mul_le_mul_right _ (by omega))
            (Nat.mul_le_mul_right _ (by omega))
        have hw3 : BlockToffoliSpec.wire (n := n) (s := s) T.k₃ T.r₃
            (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) =
            BlockToffoliSpec.wire (pNodeBlock (t + 1) q) rX
              (lt_of_lt_of_le (pNodeBlock_bounds (by omega) hq).2.2 hm) (by omega) :=
          BlockToffoliSpec.wire_eq_of_eq (pRoundSpec_k₃ ..) (pRoundSpec_r₃ ..)
        have hw1 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
            (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) =
            BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q)).1 (pWireLoc rP rX t (2 * q)).2
              (pWireLoc_fst_lt hm rP rX t (2 * q) hq1) (pWireLoc_snd_lt hP hX t (2 * q)) :=
          BlockToffoliSpec.wire_eq_of_eq (by rw [pRoundSpec_k₁, Nat.add_sub_cancel])
            (by rw [pRoundSpec_r₁, Nat.add_sub_cancel])
        have hw2 : BlockToffoliSpec.wire (n := n) (s := s) T.k₂ T.r₂
            (by have := T.hk₂.2; have := T.hhi; omega) (by have := T.hr₂; omega) =
            BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q + 1)).1
              (pWireLoc rP rX t (2 * q + 1)).2
              (pWireLoc_fst_lt hm rP rX t (2 * q + 1) hq2) (pWireLoc_snd_lt hP hX t (2 * q + 1)) :=
          BlockToffoliSpec.wire_eq_of_eq (by rw [pRoundSpec_k₂, Nat.add_sub_cancel])
            (by rw [pRoundSpec_r₂, Nat.add_sub_cancel])
        rw [hw3, hw1, hw2, h0, Bool.false_xor, hv1, hv2, ← hsplit_int] at hstep
        exact hstep
      · rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
          exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have := pNodeBlock_inj hj1 (by omega) (congrArg Prod.fst h); omega]
        exact ih.2.2 j q hj1 (by omega) hq

/-- State invariant after `P(1..L)` followed by `G(1..t)`. -/
private def gStateInv {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG : ℕ) (hG : rG + 1 < s)
    (g p : ℕ → Bool) (xP x : Fin (s * n) → Bool) (t : ℕ) : Prop :=
  (∀ q : Fin (s * n),
    (∀ k : ℕ, (hk : k < m) → q ≠ BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) →
    x q = xP q) ∧
  (∀ k : ℕ, (hk : k < m) →
    x (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) =
      intGen g p (k + 1 - 2 ^ maxPow2Div t (k + 1)) (k + 1))

private theorem gUp_invariant {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (g p : ℕ → Bool) (hgp : ∀ k, (g k && p k) = false)
    (xP : Fin (s * n) → Bool)
    (hg0 : ∀ k : ℕ, (hk : k < m) →
      xP (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) = g k)
    (hpTree : ∀ (j q : ℕ), j ≤ Nat.log 2 m → (hq : (q + 1) * 2 ^ j ≤ m) →
      let loc := pWireLoc rP rX j q
      xP (BlockToffoliSpec.wire loc.1 loc.2
          (pWireLoc_fst_lt hm rP rX j q hq) (pWireLoc_snd_lt hP hX j q)) =
        intProp p (q * 2 ^ j) ((q + 1) * 2 ^ j))
    (t : ℕ) (htL : t ≤ Nat.log 2 m) :
    gStateInv m hm rG hG g p xP
      (layersPerm ((List.finRange t).map fun i =>
        ⟨gRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
         gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩) xP) t := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => rfl, fun k hk => ?_⟩
    simp [layersPerm_nil, maxPow2Div, intGen_succ, hg0 k hk]
  | succ t ih =>
    have ih' := ih (by omega)
    have hsplit : ((List.finRange (t + 1)).map fun i =>
        (⟨gRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
          gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩ :
          DisjointToffoliLayer n s)) =
        ((List.finRange t).map fun i =>
          ⟨gRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
           gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩) ++
        [⟨gRoundList hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega),
          gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega)⟩] :=
      finRange_take_succ t fun i =>
        (⟨gRoundList hm rG rP rX hG hP hX hGP hGX (i + 1) (by omega),
          gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i + 1) (by omega)⟩ :
          DisjointToffoliLayer n s)
    rw [hsplit, layersPerm_append, Equiv.trans_apply]
    set x := layersPerm ((List.finRange t).map fun i =>
        ⟨gRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
         gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩) xP
    rw [layersPerm_singleton]
    set ts := gRoundList hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega)
    have hdisj := gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega)
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [toffoliListPerm_apply_of_forall_ne ts x q fun T hT => by
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
        have hlt : (idx.val + 1) * 2 ^ (t + 1) - 1 < m := by
          have h1 : (idx.val + 1) * 2 ^ (t + 1) ≤ m :=
            (Nat.mul_le_mul_right (2 ^ (t + 1)) (Nat.succ_le_of_lt idx.isLt)).trans
              (Nat.div_mul_le_self m (2 ^ (t + 1)))
          have h2 : 1 ≤ (idx.val + 1) * 2 ^ (t + 1) :=
            Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
          omega
        exact hq _ hlt, ih'.1 q hq]
    · intro k hk
      by_cases hdvd : 2 ^ (t + 1) ∣ (k + 1)
      · obtain ⟨q1, hq1⟩ := hdvd
        have hq1_pos : 1 ≤ q1 := by
          by_contra h0
          have hq0 : q1 = 0 := by omega
          subst hq0; simp at hq1
        set q := q1 - 1
        have hk1 : k + 1 = (q + 1) * 2 ^ (t + 1) := by
          rw [hq1, mul_comm]; congr 1; omega
        have hqm : (q + 1) * 2 ^ (t + 1) ≤ m := by omega
        have hqdiv : q < m / 2 ^ (t + 1) := by
          have hle : q + 1 ≤ m / 2 ^ (t + 1) :=
            (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hqm
          omega
        let idx : Fin (m / 2 ^ (t + 1)) := ⟨q, hqdiv⟩
        let T := gRoundSpec hm rG rP rX hG hP hX hGP hGX (t + 1) q (by omega) hqm
        have hTmem : T ∈ ts := List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
        have hstep := toffoliListPerm_apply_mem_target ts hdisj hTmem x
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        have hmid_lt : (2 * q + 1) * 2 ^ t - 1 < m := by
          have : (2 * q + 1) * 2 ^ t < (q + 1) * 2 ^ (t + 1) := by
            rw [hpow]
            calc (2 * q + 1) * 2 ^ t < (2 * q + 2) * 2 ^ t :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpos
              _ = (q + 1) * (2 * 2 ^ t) := by ring
          omega
        have hk_eq : k = (q + 1) * 2 ^ (t + 1) - 1 := by omega
        have hmid_mp : maxPow2Div t ((2 * q + 1) * 2 ^ t) = t :=
          maxPow2Div_eq_of_dvd_not_succ (dvd_mul_left _ _) (fun h => by
            obtain ⟨c, hc⟩ := h
            rw [hpow] at hc
            have hc' : 2 * q + 1 = 2 * c :=
              Nat.eq_of_mul_eq_mul_right hpos (by rw [hc]; ring)
            omega) t le_rfl
        have hhi_mp : maxPow2Div t ((q + 1) * 2 ^ (t + 1)) = t := by
          cases t with
          | zero => rfl
          | succ t' =>
            have hd : 2 ^ (t' + 1) ∣ (q + 1) * 2 ^ (t' + 2) := by
              rw [pow_succ]; exact ⟨(q + 1) * 2, by ring⟩
            exact maxPow2Div_succ_of_dvd hd
        have hv1 : x (BlockToffoliSpec.wire ((2 * q + 1) * 2 ^ t - 1) rG
            (lt_of_lt_of_le hmid_lt hm) (by omega)) =
            intGen g p (q * 2 ^ (t + 1)) ((2 * q + 1) * 2 ^ t) := by
          rw [ih'.2 _ hmid_lt]
          have h1 : (2 * q + 1) * 2 ^ t - 1 + 1 = (2 * q + 1) * 2 ^ t := by
            have : 1 ≤ (2 * q + 1) * 2 ^ t := Nat.mul_pos (by omega) hpos
            omega
          rw [h1, hmid_mp]
          congr 1; rw [hpow]; have : (2 * q + 1) * 2 ^ t = 2 * q * 2 ^ t + 2 ^ t := by ring
          have : q * (2 * 2 ^ t) = 2 * q * 2 ^ t := by ring
          omega
        have hv3 : x (BlockToffoliSpec.wire ((q + 1) * 2 ^ (t + 1) - 1) rG
            (lt_of_lt_of_le (by omega : (q + 1) * 2 ^ (t + 1) - 1 < m) hm) (by omega)) =
            intGen g p ((2 * q + 1) * 2 ^ t) ((q + 1) * 2 ^ (t + 1)) := by
          rw [ih'.2 _ (by omega : (q + 1) * 2 ^ (t + 1) - 1 < m)]
          have h1 : (q + 1) * 2 ^ (t + 1) - 1 + 1 = (q + 1) * 2 ^ (t + 1) := by
            have : 1 ≤ (q + 1) * 2 ^ (t + 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
            omega
          rw [h1, hhi_mp]
          congr 1; rw [hpow]
          have : (q + 1) * (2 * 2 ^ t) = (2 * q + 1) * 2 ^ t + 2 ^ t := by ring
          omega
        have hq2 : (2 * q + 1 + 1) * 2 ^ t ≤ m := by
          calc (2 * q + 1 + 1) * 2 ^ t = (q + 1) * 2 ^ (t + 1) := by rw [hpow]; ring
            _ ≤ m := hqm
        have hv2 : x (BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q + 1)).1
            (pWireLoc rP rX t (2 * q + 1)).2
            (pWireLoc_fst_lt hm rP rX t (2 * q + 1) hq2)
            (pWireLoc_snd_lt hP hX t (2 * q + 1))) =
            intProp p ((2 * q + 1) * 2 ^ t) ((q + 1) * 2 ^ (t + 1)) := by
          rw [ih'.1 _ fun k' _ => BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            rcases pWireLoc_snd_eq_or rP rX t (2 * q + 1) with hsnd | hsnd
            · exact hGP ((congrArg Prod.snd h).symm.trans hsnd)
            · exact hGX ((congrArg Prod.snd h).symm.trans hsnd)]
          have htr := hpTree t (2 * q + 1) (by omega) hq2
          have heq : (2 * q + 1 + 1) * 2 ^ t = (q + 1) * 2 ^ (t + 1) := by rw [hpow]; ring
          simpa only [heq] using htr
        have hle1 : q * 2 ^ (t + 1) ≤ (2 * q + 1) * 2 ^ t := by
          rw [hpow]
          calc q * (2 * 2 ^ t) = 2 * q * 2 ^ t := by ring
            _ ≤ (2 * q + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
        have hle2 : (2 * q + 1) * 2 ^ t ≤ (q + 1) * 2 ^ (t + 1) := by
          rw [hpow]
          calc (2 * q + 1) * 2 ^ t ≤ (2 * q + 2) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
            _ = (q + 1) * (2 * 2 ^ t) := by ring
        have hxor := intGen_add_xor g p hgp hle1 hle2
        have hmp_new : maxPow2Div (t + 1) (k + 1) = t + 1 :=
          maxPow2Div_succ_of_dvd ⟨q1, hq1⟩
        rw [hmp_new]
        have hsub_eq : k + 1 - 2 ^ (t + 1) = q * 2 ^ (t + 1) := by
          rw [hk1]; have : (q + 1) * 2 ^ (t + 1) = q * 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
          omega
        rw [hsub_eq, hk1]
        have hstep' : toffoliListPerm ts x
            (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) =
            (intGen g p ((2 * q + 1) * 2 ^ t) ((q + 1) * 2 ^ (t + 1)) ^^
              (intGen g p (q * 2 ^ (t + 1)) ((2 * q + 1) * 2 ^ t) &&
               intProp p ((2 * q + 1) * 2 ^ t) ((q + 1) * 2 ^ (t + 1)))) := by
          have hk_wire : BlockToffoliSpec.wire (n := n) (s := s) k rG
              (lt_of_lt_of_le hk hm) (by omega) =
              BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
                (by have := T.hr₃; omega) :=
            BlockToffoliSpec.wire_eq_of_eq (hk_eq.trans (gRoundSpec_k₃ ..).symm)
              (gRoundSpec_r₃ ..).symm
          have hw1 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
              (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) =
              BlockToffoliSpec.wire ((2 * q + 1) * 2 ^ t - 1) rG
                (lt_of_lt_of_le hmid_lt hm) (by omega) :=
            BlockToffoliSpec.wire_eq_of_eq (by rw [gRoundSpec_k₁, Nat.add_sub_cancel])
              (gRoundSpec_r₁ ..)
          have hw2 : BlockToffoliSpec.wire (n := n) (s := s) T.k₂ T.r₂
              (by have := T.hk₂.2; have := T.hhi; omega) (by have := T.hr₂; omega) =
              BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q + 1)).1
                (pWireLoc rP rX t (2 * q + 1)).2
                (pWireLoc_fst_lt hm rP rX t (2 * q + 1) hq2)
                (pWireLoc_snd_lt hP hX t (2 * q + 1)) :=
            BlockToffoliSpec.wire_eq_of_eq (by rw [gRoundSpec_k₂, Nat.add_sub_cancel])
              (by rw [gRoundSpec_r₂, Nat.add_sub_cancel])
          have hw3 : BlockToffoliSpec.wire (n := n) (s := s) T.k₃ T.r₃
              (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega) =
              BlockToffoliSpec.wire ((q + 1) * 2 ^ (t + 1) - 1) rG
                (lt_of_lt_of_le (by omega) hm) (by omega) :=
            BlockToffoliSpec.wire_eq_of_eq (gRoundSpec_k₃ ..) (gRoundSpec_r₃ ..)
          rw [hk_wire, hstep, hw3, hw1, hw2, hv3, hv1, hv2]
        rw [hstep', ← hxor]
      · rw [maxPow2Div_succ_of_not_dvd hdvd]
        rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hT
          exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hf := congrArg Prod.fst h; rw [gRoundSpec_k₃] at hf
            have hpos : 1 ≤ (idx.val + 1) * 2 ^ (t + 1) :=
              Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
            exact hdvd ⟨idx.val + 1, by rw [mul_comm]; omega⟩]
        exact ih'.2 k hk

/-- State invariant after `P(1..L)`, `G(1..L)`, and `C(L..t + 1)`. -/
private def cStateInv {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG : ℕ) (hG : rG + 1 < s)
    (g p : ℕ → Bool) (xP x : Fin (s * n) → Bool) (t : ℕ) : Prop :=
  (∀ q : Fin (s * n),
    (∀ k : ℕ, (hk : k < m) → q ≠ BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) →
    x q = xP q) ∧
  (∀ k : ℕ, (hk : k < m) →
    x (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) =
      if 2 ^ t ∣ (k + 1) then intGen g p 0 (k + 1)
      else intGen g p (k + 1 - 2 ^ maxPow2Div (Nat.log 2 m) (k + 1)) (k + 1))

private theorem cDown_invariant {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX)
    (g p : ℕ → Bool) (hgp : ∀ k, (g k && p k) = false)
    (xP xG : Fin (s * n) → Bool)
    (hgInv : gStateInv m hm rG hG g p xP xG (Nat.log 2 m))
    (hpTree : ∀ (j q : ℕ), j ≤ Nat.log 2 m → (hq : (q + 1) * 2 ^ j ≤ m) →
      let loc := pWireLoc rP rX j q
      xP (BlockToffoliSpec.wire loc.1 loc.2
          (pWireLoc_fst_lt hm rP rX j q hq) (pWireLoc_snd_lt hP hX j q)) =
        intProp p (q * 2 ^ j) ((q + 1) * 2 ^ j)) :
    ∀ d : ℕ, d ≤ Nat.log 2 m →
      cStateInv m hm rG hG g p xP
        (layersPerm (((List.finRange (Nat.log 2 m)).reverse.take d).map fun i =>
          ⟨cRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
           cRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩) xG)
        (Nat.log 2 m - d) := by
  set L := Nat.log 2 m
  intro d hd
  induction d with
  | zero =>
    simp only [List.take_zero, List.map_nil, layersPerm_nil, Equiv.refl_apply, Nat.sub_zero]
    refine ⟨hgInv.1, fun k hk => ?_⟩
    rw [hgInv.2 k hk]
    split_ifs with hdvd
    · obtain ⟨c, hc⟩ := hdvd
      have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
      have hc1 : c = 1 := by
        by_cases hc0 : c = 0
        · subst hc0; simp at hc
        · by_contra hne
          have hge : 2 ≤ c := by omega
          have hle : 2 * 2 ^ L ≤ 2 ^ L * c := by
            rw [mul_comm (2 ^ L) c]; exact Nat.mul_le_mul_right _ hge
          have hlt2 : 2 ^ L * c < 2 * 2 ^ L := by rw [← hc, ← hpow]; omega
          omega
      subst hc1; rw [mul_one] at hc
      have hmp : maxPow2Div L (k + 1) = L := by
        have h1 : 2 ^ L ∣ (k + 1) := ⟨1, by rw [mul_one]; exact hc⟩
        exact maxPow2Div_eq_of_dvd_not_succ h1 (fun h => by
          obtain ⟨c', hc'⟩ := h
          have hc'ne : c' ≠ 0 := fun h0 => by subst h0; simp at hc'
          have hle : 2 ^ (L + 1) ≤ k + 1 := by
            calc 2 ^ (L + 1) = 2 ^ (L + 1) * 1 := (mul_one _).symm
              _ ≤ 2 ^ (L + 1) * c' := Nat.mul_le_mul_left _ (by omega)
              _ = k + 1 := hc'.symm
          omega) L le_rfl
      rw [hmp, hc, Nat.sub_self]
    · rfl
  | succ d ih =>
    have ih' := ih (by omega)
    have htake : (List.finRange L).reverse.take (d + 1) =
        (List.finRange L).reverse.take d ++ [⟨L - 1 - d, by omega⟩] := by
      have hlt : d < (List.finRange L).reverse.length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt]
      congr 2
      rw [List.getElem_reverse]
      apply Fin.ext
      simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast]
    rw [htake, List.map_append, List.map_singleton, layersPerm_append, Equiv.trans_apply]
    set x := layersPerm (((List.finRange L).reverse.take d).map fun i =>
        ⟨cRoundList hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega),
         cRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (i.val + 1) (by omega)⟩) xG
    rw [layersPerm_singleton]
    set t := L - 1 - d
    have ht_eq : L - d = t + 1 := by omega
    have hsub_eq : L - (d + 1) = t := by omega
    rw [hsub_eq]
    rw [ht_eq] at ih'
    set ts := cRoundList hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega)
    have hdisj := cRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t + 1) (by omega)
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [toffoliListPerm_apply_of_forall_ne ts x q fun T hT => by
        obtain ⟨q', hq'1, hq'm, rfl⟩ := mem_cRoundList_imp hT
        rw [Nat.add_sub_cancel] at hq'm
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        have hge : 1 ≤ (2 * q' + 1) * 2 ^ t := Nat.mul_pos (by omega) hpos
        exact hq _ (by rw [cRoundSpec_k₃, Nat.add_sub_cancel]; omega),
        ih'.1 q hq]
    · intro k hk
      by_cases hdvd1 : 2 ^ (t + 1) ∣ (k + 1)
      · have hdvd0 : 2 ^ t ∣ (k + 1) := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ t)) hdvd1
        rw [ite_eq_left hdvd0]
        rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
          obtain ⟨q', hq'1, hq'm, rfl⟩ := mem_cRoundList_imp hT
          exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
            have hf : k = (2 * q' + 1) * 2 ^ t - 1 := by
              have h0 := congrArg Prod.fst h; rwa [cRoundSpec_k₃, Nat.add_sub_cancel] at h0
            have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
            have hge : 1 ≤ (2 * q' + 1) * 2 ^ t := Nat.mul_pos (by omega) hpos
            have h1 : k + 1 = (2 * q' + 1) * 2 ^ t := by omega
            obtain ⟨c, hc⟩ := hdvd1
            have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
            have hc' : (2 * q' + 1) * 2 ^ t = (2 * c) * 2 ^ t := by
              calc (2 * q' + 1) * 2 ^ t = k + 1 := h1.symm
                _ = 2 ^ (t + 1) * c := hc
                _ = (2 * c) * 2 ^ t := by rw [hpow]; ring
            have hcancel : 2 * q' + 1 = 2 * c :=
              Nat.eq_of_mul_eq_mul_right hpos hc'
            omega]
        rw [ih'.2 k hk, ite_eq_left hdvd1]
      · by_cases hdvd0 : 2 ^ t ∣ (k + 1)
        · rw [ite_eq_left hdvd0]
          obtain ⟨u, hu⟩ := hdvd0
          have hu_odd : u % 2 = 1 := by
            by_contra hev
            have h2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
            obtain ⟨c, rfl⟩ := h2
            exact hdvd1 ⟨c, by rw [hu, pow_succ]; ring⟩
          set q := u / 2
          have hu_eq : u = 2 * q + 1 := by omega
          have hk1 : k + 1 = (2 * q + 1) * 2 ^ t := by rw [hu, hu_eq, mul_comm]
          by_cases hq0 : q = 0
          · rw [hq0, Nat.mul_zero, zero_add, one_mul] at hk1
            rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
              obtain ⟨q', hq'1, hq'm, rfl⟩ := mem_cRoundList_imp hT
              exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
                have hf : k = (2 * q' + 1) * 2 ^ t - 1 := by
                  have h0 := congrArg Prod.fst h; rwa [cRoundSpec_k₃, Nat.add_sub_cancel] at h0
                have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
                have hgt : 2 ^ t < (2 * q' + 1) * 2 ^ t := by
                  calc 2 ^ t = 1 * 2 ^ t := (one_mul _).symm
                    _ < (2 * q' + 1) * 2 ^ t :=
                      Nat.mul_lt_mul_of_pos_right (by omega) hpos
                omega]
            rw [ih'.2 k hk, ite_eq_right hdvd1]
            have hmp : maxPow2Div L (k + 1) = t :=
              maxPow2Div_eq_of_dvd_not_succ ⟨u, hu⟩ hdvd1 L (by omega)
            rw [hmp, hk1, Nat.sub_self]
          · have hq1 : 1 ≤ q := by omega
            have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
            have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
            have hnotlt : ¬ m < 2 ^ t := by
              have : 2 ^ t ≤ (2 * q + 1) * 2 ^ t := by
                calc 2 ^ t = 1 * 2 ^ t := (one_mul _).symm
                  _ ≤ (2 * q + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
              omega
            have hidx_lt : q - 1 < (if m < 2 ^ t then 0 else (m - 2 ^ t) / 2 ^ (t + 1)) := by
              rw [ite_eq_right hnotlt]
              have hqle : q ≤ (m - 2 ^ t) / 2 ^ (t + 1) := by
                rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
                have hcal : q * 2 ^ (t + 1) + 2 ^ t = (2 * q + 1) * 2 ^ t := by rw [hpow]; ring
                omega
              omega
            let idx : Fin (if m < 2 ^ t then 0 else (m - 2 ^ t) / 2 ^ (t + 1)) := ⟨q - 1, hidx_lt⟩
            have hqm : (2 * q + 1) * 2 ^ t ≤ m := by omega
            let T := cRoundSpec hm rG rP rX hG hP hX hGP hGX (t + 1) q (by omega) hq1 hqm
            have hTmem : T ∈ ts := by
              refine List.mem_map.mpr ⟨idx, List.mem_finRange idx, ?_⟩
              dsimp only [idx, T]
              have hqeq : q - 1 + 1 = q := by omega
              simp only [hqeq]
            have hstep := toffoliListPerm_apply_mem_target ts hdisj hTmem x
            have hprev_lt : 2 * q * 2 ^ t - 1 < m := by
              have : 2 * q * 2 ^ t < (2 * q + 1) * 2 ^ t :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpos
              omega
            have hprev_dvd : 2 ^ (t + 1) ∣ (2 * q * 2 ^ t - 1 + 1) := by
              have hge : 1 ≤ 2 * q * 2 ^ t := Nat.mul_pos (by omega) hpos
              rw [Nat.sub_add_cancel hge, hpow]; exact ⟨q, by ring⟩
            have hv1 : x (BlockToffoliSpec.wire (2 * q * 2 ^ t - 1) rG
                (lt_of_lt_of_le hprev_lt hm) (by omega)) = intGen g p 0 (2 * q * 2 ^ t) := by
              rw [ih'.2 _ hprev_lt, ite_eq_left hprev_dvd]
              have hge : 1 ≤ 2 * q * 2 ^ t := Nat.mul_pos (by omega) hpos
              rw [Nat.sub_add_cancel hge]
            have hv3 : x (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) =
                intGen g p (2 * q * 2 ^ t) (k + 1) := by
              rw [ih'.2 k hk, ite_eq_right hdvd1]
              have hmp : maxPow2Div L (k + 1) = t :=
                maxPow2Div_eq_of_dvd_not_succ ⟨u, hu⟩ hdvd1 L (by omega)
              rw [hmp]
              congr 1; rw [hk1]
              have : (2 * q + 1) * 2 ^ t = 2 * q * 2 ^ t + 2 ^ t := by ring
              omega
            have hv2 : x (BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q)).1
                (pWireLoc rP rX t (2 * q)).2
                (pWireLoc_fst_lt hm rP rX t (2 * q) hqm) (pWireLoc_snd_lt hP hX t (2 * q))) =
                intProp p (2 * q * 2 ^ t) ((2 * q + 1) * 2 ^ t) := by
              rw [ih'.1 _ fun k' _ => BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
                rcases pWireLoc_snd_eq_or rP rX t (2 * q) with hsnd | hsnd
                · exact hGP ((congrArg Prod.snd h).symm.trans hsnd)
                · exact hGX ((congrArg Prod.snd h).symm.trans hsnd)]
              exact hpTree t (2 * q) (by omega) hqm
            have hxor := intGen_add_xor g p hgp (i := 0) (m := 2 * q * 2 ^ t) (j := k + 1)
              (Nat.zero_le _) (by rw [hk1]; exact Nat.mul_le_mul_right _ (by omega))
            have hk_wire : BlockToffoliSpec.wire (n := n) (s := s) k rG
                (lt_of_lt_of_le hk hm) (by omega) =
                BlockToffoliSpec.wire T.k₃ T.r₃ (by have := T.hk₃.2; have := T.hhi; omega)
                  (by have := T.hr₃; omega) :=
              BlockToffoliSpec.wire_eq_of_eq
                (by rw [cRoundSpec_k₃, Nat.add_sub_cancel]; omega) (cRoundSpec_r₃ ..).symm
            have hw1 : BlockToffoliSpec.wire (n := n) (s := s) T.k₁ T.r₁
                (by have := T.hk₁.2; have := T.hhi; omega) (by have := T.hr₁; omega) =
                BlockToffoliSpec.wire (2 * q * 2 ^ t - 1) rG
                  (lt_of_lt_of_le hprev_lt hm) (by omega) :=
              BlockToffoliSpec.wire_eq_of_eq (by rw [cRoundSpec_k₁, Nat.add_sub_cancel])
                (cRoundSpec_r₁ ..)
            have hw2 : BlockToffoliSpec.wire (n := n) (s := s) T.k₂ T.r₂
                (by have := T.hk₂.2; have := T.hhi; omega) (by have := T.hr₂; omega) =
                BlockToffoliSpec.wire (pWireLoc rP rX t (2 * q)).1 (pWireLoc rP rX t (2 * q)).2
                  (pWireLoc_fst_lt hm rP rX t (2 * q) hqm) (pWireLoc_snd_lt hP hX t (2 * q)) :=
              BlockToffoliSpec.wire_eq_of_eq (by rw [cRoundSpec_k₂, Nat.add_sub_cancel])
                (by rw [cRoundSpec_r₂, Nat.add_sub_cancel])
            rw [hk_wire, hstep, ← hk_wire, hw1, hw2, hv3, hv1, hv2, ← hk1, ← hxor]
        · rw [ite_eq_right hdvd0]
          rw [toffoliListPerm_apply_of_forall_ne ts x _ fun T hT => by
            obtain ⟨q', hq'1, hq'm, rfl⟩ := mem_cRoundList_imp hT
            exact BlockToffoliSpec.wire_ne _ _ _ _ fun h => by
              have hf : k = (2 * q' + 1) * 2 ^ t - 1 := by
                have h0 := congrArg Prod.fst h; rwa [cRoundSpec_k₃, Nat.add_sub_cancel] at h0
              have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
              have hge : 1 ≤ (2 * q' + 1) * 2 ^ t := Nat.mul_pos (by omega) hpos
              exact hdvd0 ⟨2 * q' + 1, by rw [mul_comm]; omega⟩]
          rw [ih'.2 k hk, ite_eq_right hdvd1]

/-- Complete functional specification of the forward Draper carry-lookahead tree permutation:
on any input state `x₀` whose `rX` ancillas are `false`, whose `rG` wires hold `g k` and `rP` wires
hold `p k` (with `(g k && p k) = false`) for `k < m`, the forward tree transforms `rG` wire `k < m`
into `intGen g p 0 (k + 1)` while restoring every `rX` ancilla to `false` and leaving all other
wires untouched. -/
theorem carryTreeLayers_perm_spec {n s : ℕ} (m : ℕ) (hm : m ≤ n) (rG rP rX : ℕ)
    (hG : rG + 1 < s) (hP : rP + 1 < s) (hX : rX + 1 < s)
    (hGP : rG ≠ rP) (hGX : rG ≠ rX) (hPX : rP ≠ rX)
    (g p : ℕ → Bool) (hgp : ∀ k, (g k && p k) = false)
    (x₀ : Fin (s * n) → Bool)
    (hg0 : ∀ k : ℕ, (hk : k < m) →
      x₀ (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) = g k)
    (hp0 : ∀ k : ℕ, (hk : k < m) →
      x₀ (BlockToffoliSpec.wire k rP (lt_of_lt_of_le hk hm) (by omega)) = p k)
    (hxX : ∀ k : ℕ, (hk : k < n) → x₀ (BlockToffoliSpec.wire k rX hk (by omega)) = false) :
    layersPerm (carryTreeLayers m hm rG rP rX hG hP hX hGP hGX hPX) x₀ =
      fun q =>
        if h : q.val / s < m ∧ q.val % s = rG then intGen g p 0 (q.val / s + 1)
        else x₀ q := by
  set L := Nat.log 2 m
  let pUp : List (DisjointToffoliLayer n s) :=
    (List.finRange L).map fun t =>
      ⟨pRoundList hm rP rX hP hX hPX (t.val + 1) (by omega),
       pRoundList_disjoint hm rP rX hP hX hPX (t.val + 1) (by omega)⟩
  let gUp : List (DisjointToffoliLayer n s) :=
    (List.finRange L).map fun t =>
      ⟨gRoundList hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega),
       gRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega)⟩
  let cDown : List (DisjointToffoliLayer n s) :=
    (List.finRange L).reverse.map fun t =>
      ⟨cRoundList hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega),
       cRoundList_disjoint hm rG rP rX hG hP hX hGP hGX (t.val + 1) (by omega)⟩
  change layersPerm (pUp ++ gUp ++ cDown ++ pUp.reverse) x₀ = _
  rw [layersPerm_append, layersPerm_append, layersPerm_append, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.trans_apply]
  set xP := layersPerm pUp x₀
  set xG := layersPerm gUp xP
  set xC := layersPerm cDown xG
  have hpInv : pStateInv m hm rX hX p x₀ xP L :=
    pUp_invariant m hm rP rX hP hX hPX p x₀ hp0 hxX L
  have hpTree : ∀ (j q : ℕ), j ≤ L → (hq : (q + 1) * 2 ^ j ≤ m) →
      let loc := pWireLoc rP rX j q
      xP (BlockToffoliSpec.wire loc.1 loc.2
          (pWireLoc_fst_lt hm rP rX j q hq) (pWireLoc_snd_lt hP hX j q)) =
        intProp p (q * 2 ^ j) ((q + 1) * 2 ^ j) := by
    intro j q hj hq
    dsimp only
    by_cases hj0 : j = 0
    · subst hj0
      rw [wire_pWireLoc_zero hm hP hX q hq]
      simp only [pow_zero, mul_one, intProp_succ]
      rw [hpInv.1 _ fun k hk => BlockToffoliSpec.wire_ne _ _ _ _ fun h =>
        hPX (congrArg Prod.snd h)]
      exact hp0 q (by omega)
    · rw [wire_pWireLoc_of_ne_zero hm hP hX hj0 q hq]
      exact hpInv.2.2 j q (by omega) hj hq
  have hg0' : ∀ k : ℕ, (hk : k < m) →
      xP (BlockToffoliSpec.wire k rG (lt_of_lt_of_le hk hm) (by omega)) = g k := by
    intro k hk
    rw [hpInv.1 _ fun k' hk' => BlockToffoliSpec.wire_ne _ _ _ _ fun h =>
      hGX (congrArg Prod.snd h)]
    exact hg0 k hk
  have hgInv : gStateInv m hm rG hG g p xP xG L :=
    gUp_invariant m hm rG rP rX hG hP hX hGP hGX g p hgp xP hg0' hpTree L le_rfl
  have hcInv_raw := cDown_invariant m hm rG rP rX hG hP hX hGP hGX g p hgp xP xG hgInv hpTree
    L le_rfl
  have htakeL : (List.finRange L).reverse.take L = (List.finRange L).reverse := by
    apply List.take_of_length_le; simp
  rw [htakeL, Nat.sub_self] at hcInv_raw
  have hcInv : cStateInv m hm rG hG g p xP xC 0 := hcInv_raw
  have hxC_eq : ∀ q : Fin (s * n),
      xC q = if h : q.val / s < m ∧ q.val % s = rG then intGen g p 0 (q.val / s + 1) else xP q := by
    intro q
    by_cases hq : q.val / s < m ∧ q.val % s = rG
    · rw [dite_eq_left hq]
      have hqw : q = BlockToffoliSpec.wire (q.val / s) rG (lt_of_lt_of_le hq.1 hm) (by omega) := by
        apply Fin.ext; rw [BlockToffoliSpec.wire_val]
        have := Nat.div_add_mod q.val s; omega
      have hlhs : xC q =
          xC (BlockToffoliSpec.wire (q.val / s) rG (lt_of_lt_of_le hq.1 hm) (by omega)) :=
        congrArg xC hqw
      rw [hlhs, hcInv.2 (q.val / s) hq.1]; simp
    · rw [dite_eq_right hq]
      refine hcInv.1 q fun k hk heq => hq ?_
      have hv := (congrArg Fin.val heq).trans (BlockToffoliSpec.wire_val _ _ _ _)
      have hdiv : (s * k + rG) / s = k := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (s * k + rG) % s = rG := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hv, hdiv, hmod]; exact ⟨hk, rfl⟩
  let xTarget : Fin (s * n) → Bool := fun q =>
    if h : q.val / s < m ∧ q.val % s = rG then intGen g p 0 (q.val / s + 1) else x₀ q
  have hpUp_comm : layersPerm pUp xTarget = xC := by
    have hrec : ∀ (ls : List (DisjointToffoliLayer n s)),
        (∀ L' ∈ ls, ∀ T ∈ L'.specs, T.r₁ ≠ rG ∧ T.r₂ ≠ rG ∧ T.r₃ ≠ rG) →
        ∀ (u v : Fin (s * n) → Bool),
        (∀ q : Fin (s * n), q.val % s ≠ rG → u q = v q) →
        ∀ q : Fin (s * n),
          (q.val % s = rG → layersPerm ls u q = u q) ∧
          (q.val % s ≠ rG → layersPerm ls u q = layersPerm ls v q) := by
      intro ls hls
      induction ls with
      | nil => intro u v huv q; exact ⟨fun _ => rfl, fun hq => huv q hq⟩
      | cons L' rest ih =>
        intro u v huv q
        have hL' : ∀ T ∈ L'.specs, T.r₁ ≠ rG ∧ T.r₂ ≠ rG ∧ T.r₃ ≠ rG := hls L' List.mem_cons_self
        have hstep : ∀ (ts : List (BlockToffoliSpec n s)),
            (∀ T ∈ ts, T.r₁ ≠ rG ∧ T.r₂ ≠ rG ∧ T.r₃ ≠ rG) →
            ∀ (a b : Fin (s * n) → Bool),
            (∀ q' : Fin (s * n), q'.val % s ≠ rG → a q' = b q') →
            (∀ q' : Fin (s * n), q'.val % s = rG → toffoliListPerm ts a q' = a q') ∧
            (∀ q' : Fin (s * n), q'.val % s ≠ rG →
              toffoliListPerm ts a q' = toffoliListPerm ts b q') := by
          intro ts hts
          induction ts with
          | nil => intro a b hab; exact ⟨fun _ _ => rfl, hab⟩
          | cons T rs iht =>
            intro a b hab
            have hT := hts T List.mem_cons_self
            have hmod_wire : ∀ (k r : ℕ) (hk : k < n) (hr : r < s),
                (BlockToffoliSpec.wire k r hk hr : Fin (s * n)).val % s = r := fun k r _ hr => by
              rw [BlockToffoliSpec.wire_val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            have hstep_ab : ∀ q' : Fin (s * n), q'.val % s ≠ rG → T.perm a q' = T.perm b q' := by
              intro q' hq'
              by_cases hqt : q' = BlockToffoliSpec.wire T.k₃ T.r₃
                  (by have := T.hk₃.2; have := T.hhi; omega) (by have := T.hr₃; omega)
              · subst hqt
                rw [T.perm_apply_target, T.perm_apply_target,
                  hab _ (by rw [hmod_wire]; exact hT.2.2),
                  hab _ (by rw [hmod_wire]; exact hT.1),
                  hab _ (by rw [hmod_wire]; exact hT.2.1)]
              · rw [T.perm_apply_of_ne a hqt, T.perm_apply_of_ne b hqt, hab q' hq']
            have hnext := iht (fun U hU => hts U (List.mem_cons_of_mem _ hU))
              (T.perm a) (T.perm b) hstep_ab
            refine ⟨fun q' hq' => ?_, fun q' hq' => ?_⟩
            · simp only [toffoliListPerm_cons, Equiv.trans_apply]
              rw [hnext.1 q' hq', T.perm_apply_of_ne a fun heq => by
                have := congrArg (fun w : Fin (s * n) => w.val % s) heq
                rw [hq', hmod_wire] at this; exact hT.2.2 this.symm]
            · simp only [toffoliListPerm_cons, Equiv.trans_apply]; exact hnext.2 q' hq'
        have hL_res := hstep L'.specs hL' u v huv
        have hih := ih (fun X hX' => hls X (List.mem_cons_of_mem _ hX'))
          (toffoliListPerm L'.specs u) (toffoliListPerm L'.specs v) hL_res.2 q
        simp only [layersPerm_cons, Equiv.trans_apply]
        exact ⟨fun hq => by rw [hih.1 hq, hL_res.1 q hq], hih.2⟩
    have hpUp_noG : ∀ L' ∈ pUp, ∀ T ∈ L'.specs, T.r₁ ≠ rG ∧ T.r₂ ≠ rG ∧ T.r₃ ≠ rG := by
      intro L' hL' T hT
      obtain ⟨t', _, rfl⟩ := List.mem_map.mp hL'
      obtain ⟨q', _, rfl⟩ := List.mem_map.mp hT
      rw [pRoundSpec_r₁, pRoundSpec_r₂, pRoundSpec_r₃]
      refine ⟨?_, ?_, hGX.symm⟩ <;>
        (rcases pWireLoc_snd_eq_or rP rX _ _ with h | h <;> rw [h] <;>
          [exact hGP.symm; exact hGX.symm])
    have hcomm := hrec pUp hpUp_noG xTarget x₀ (fun q hq => by
      dsimp only [xTarget]; rw [dite_eq_right fun h => hq h.2])
    funext q
    rw [hxC_eq q]
    by_cases hq : q.val % s = rG
    · rw [(hcomm q).1 hq]
      dsimp only [xTarget]
      by_cases hlt : q.val / s < m
      · simp only [hlt, hq, and_self, ↓reduceDIte]
      · simp only [hlt, false_and, ↓reduceDIte]
        exact (hpInv.1 q fun k hk heq => by
          have := congrArg (fun w : Fin (s * n) => w.val % s) heq
          rw [BlockToffoliSpec.wire_val, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
          exact hGX this).symm
    · rw [(hcomm q).2 hq, dite_eq_right fun h => hq h.2]
  rw [← hpUp_comm, layersPerm_reverse, Equiv.symm_apply_apply]

end Papers.arxiv_2504_20832

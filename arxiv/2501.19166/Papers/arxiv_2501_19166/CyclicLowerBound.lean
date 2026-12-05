module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19166.SynchronizingThreshold

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cyclic Rank-`r` Lower-Bound Automata and Corollary 4.10

This module constructs the cyclic Černý type automaton `cyclicRankAutomaton n r` on `Fin n` (for
`1 ≤ r`, `r ∣ n`, `2 * r ≤ n`) with generators `g : i ↦ (i + 1) mod n` and `f : 0 ↦ r` (fixing
nonzero states). We prove unconditionally under standard Lean axioms that it has rank `r` and exact
reset threshold `r * (n / r - 1)^2 + (r - 1) = (n - r)^2 / r + (r - 1)` via an elementary
backward-preimage coset-arc potential argument.

Specializing to `r = 1` recovers Černý's 1964 lower bound `rt(C_n) = (n - 1)^2` and yields
**Corollary 4.10** (`C_1(n) = (n - 1)^2` for `n ≥ 2`). For general `r ≥ 1`, this simultaneously
establishes the lower bound `(n - r)^2 / r + r - 1 ≤ C_r(n)` (`paper.md:519`), repairing the
paper's faulty product-automaton argument (Eq. (38), disproved in `RankThreshold.lean`).

## Main definitions

- `cyclicShift`, `cyclicMerge`, `cyclicRankAutomaton`: the cyclic Černý type automaton on `Fin n`.
- `cernyAutomaton`: the `r = 1` classical Černý synchronizing automaton on `Fin n`.
- `cernyFunction` (`C_r(n)`, `paper.md:515`) and `cernyFunctionOne` (`C_1(n)`, Eq. (25)).

## Main results

- `cyclicRankAutomaton_rank_and_resetThreshold`: exact rank `r` and reset threshold
  `r * (n / r - 1)^2 + (r - 1)` for `cyclicRankAutomaton n r`.
- `cernyAutomaton_sync_and_resetThreshold`: exact reset threshold `(n - 1)^2` for `n ≥ 2`.
- `cernyFunctionOne_eq` (Corollary 4.10): `C_1(n) = (n - 1)^2` for `n ≥ 2`.
- `cernyFunction_lower_bound` (`paper.md:519`): `(n - r)^2 / r + (r - 1) ≤ C_r(n)`.
-/

public section

namespace Papers.arxiv_2501_19166

section CyclicRankAutomaton

/-- Cyclic shift permutation `i ↦ (i + 1) mod n` on `Fin n` (for `0 < n`). -/
def cyclicShift (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp
    by_cases h : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have hi : i.1 = n - 1 := by omega
      rw [show i.1 + 1 = n by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega), hi]
  right_inv i := by
    ext
    dsimp
    by_cases h0 : i.1 = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hlt : i.1 - 1 < n := by omega
      rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt i.2]

/-- Simple idempotent on `Fin n` sending `0 ↦ r` and fixing every nonzero state
(for `1 ≤ r` and `2 * r ≤ n`). -/
def cyclicMerge (n r : ℕ) (_hr : 1 ≤ r) (h2r : 2 * r ≤ n) : Function.End (Fin n) :=
  fun i ↦ if i.1 = 0 then ⟨r, by omega⟩ else i

/-- The cyclic Černý type automaton on `Fin n` with generators `{cyclicMerge n r, cyclicShift n}`.
For `r = 1` this is isomorphic to the classical `n`-state Černý automaton; for general `r ∣ n`
with `2 * r ≤ n`, it is a Černý type automaton of rank `r` with exact reset threshold
`r * (n / r - 1)^2 + r - 1 = (n - r)^2 / r + r - 1`. -/
def cyclicRankAutomaton (n r : ℕ) (hr : 1 ≤ r) (_hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    Automaton (Fin n) :=
  ⟨{cyclicMerge n r hr h2r, permToEndHom (cyclicShift n (by omega))}⟩

theorem cyclicShift_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    cyclicShift n hn i = ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := by rfl

theorem cyclicShift_inv_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    ((cyclicShift n hn)⁻¹) i = ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩ := by rfl

theorem cyclicMerge_apply (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n) (i : Fin n) :
    cyclicMerge n r hr h2r i = if i.1 = 0 then ⟨r, by omega⟩ else i := by rfl

theorem cyclicRankAutomaton_gens (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    (cyclicRankAutomaton n r hr hdvd h2r).gens =
      {cyclicMerge n r hr h2r, permToEndHom (cyclicShift n (by omega))} := by rfl

/-- Action of powers of `cyclicShift n`. -/
theorem cyclicShift_pow_apply (n : ℕ) (hn : 0 < n) (k : ℕ) (i : Fin n) :
    ((cyclicShift n hn) ^ k) i = ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩ := by
  induction k with
  | zero =>
    ext
    simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicShift_apply]
    ext
    change ((i.1 + k) % n + 1) % n = (i.1 + (k + 1)) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- `cyclicMerge n r` is a simple idempotent with excluded state `0` and duplicate state `r`. -/
theorem cyclicMerge_isSimpleIdempotent (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    IsSimpleIdempotent (cyclicMerge n r hr h2r) := by
  rw [isSimpleIdempotent_iff_exists_excluded_duplicate]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨r, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  refine ⟨⟨0, by omega⟩, ⟨r, by omega⟩, hne, ?_, ?_⟩
  · rw [cyclicMerge_apply]
    simp
  · intro s hs
    have hs0 : s.1 ≠ 0 := fun h0 ↦ hs (Fin.ext h0)
    rw [cyclicMerge_apply]
    simp [hs0]

theorem cyclicMerge_excludedState (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    excludedState (cyclicMerge_isSimpleIdempotent n r hr h2r) = ⟨0, by omega⟩ := by
  have hco := mapCoimage_simpleIdempotent (cyclicMerge_isSimpleIdempotent n r hr h2r)
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ mapCoimage (cyclicMerge n r hr h2r) := by
    rw [mem_mapCoimage_iff]
    intro hmem
    rcases mem_mapImage_iff.1 hmem with ⟨t, ht⟩
    rw [cyclicMerge_apply] at ht
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceIte] at ht
      have := congrArg Fin.val ht
      dsimp at this
      omega
    · simp only [ht0, ↓reduceIte] at ht
      exact ht0 (congrArg Fin.val ht)
  rw [hco, Set.mem_singleton_iff] at h0
  exact h0.symm

theorem cyclicMerge_duplicateState (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    duplicateState (cyclicMerge_isSimpleIdempotent n r hr h2r) = ⟨r, by omega⟩ := by
  have h := apply_excludedState (cyclicMerge_isSimpleIdempotent n r hr h2r)
  rw [cyclicMerge_excludedState n r hr h2r, cyclicMerge_apply] at h
  simpa using h.symm

/-- The cyclic group `⟨cyclicShift n⟩` is regular on `Fin n`. -/
theorem cyclicShift_zpowers_isRegular (n : ℕ) (hn : 0 < n) :
    IsRegularPermGroup (Subgroup.zpowers (cyclicShift n hn)) := by
  set g := cyclicShift n hn
  have hord : orderOf g = n := by
    rw [orderOf_eq_iff hn]
    refine ⟨?_, ?_⟩
    · ext i
      rw [cyclicShift_pow_apply, Equiv.Perm.one_apply]
      change (i.1 + n) % n = i.1
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · intro m hm_lt hm_pos hpow
      have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, hn⟩).1) hpow
      rw [cyclicShift_pow_apply, Equiv.Perm.one_apply] at h0
      dsimp at h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt hm_lt] at h0
      omega
  rw [isRegularPermGroup_iff]
  constructor
  · intro s σ hσ hs
    rcases Subgroup.mem_zpowers_iff.1 hσ with ⟨m, rfl⟩
    let k : ℕ := (m % (n : ℤ)).toNat
    have hk_lt : k < n := by
      have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      have h2 : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by omega)
      omega
    have hpow : g ^ m = g ^ k := by
      have hkz : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
      calc
        g ^ m = g ^ (m % (orderOf g : ℤ)) := (zpow_mod_orderOf g m).symm
        _ = g ^ (m % (n : ℤ)) := by rw [hord]
        _ = g ^ (k : ℤ) := by rw [← hkz]
        _ = g ^ k := zpow_natCast g k
    rw [hpow] at hs ⊢
    have hval := congrArg Fin.val hs
    rw [cyclicShift_pow_apply] at hval
    dsimp at hval
    have hk0 : k = 0 := by
      by_cases hsum : s.1 + k < n
      · rw [Nat.mod_eq_of_lt hsum] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
    rw [hk0, pow_zero]
  · intro s t
    let k : ℕ := (t.1 + n - s.1) % n
    refine ⟨g ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers g) k, ?_⟩
    rw [cyclicShift_pow_apply]
    ext
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s.1 + (t.1 + n - s.1) = t.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.2]

/-- The transition monoid of `cyclicRankAutomaton n r` equals
`cernyTypeMonoid (cyclicMerge n r) (Subgroup.zpowers (cyclicShift n))`. -/
theorem cyclicRankAutomaton_transitionMonoid (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n)
    (h2r : 2 * r ≤ n) :
    (cyclicRankAutomaton n r hr hdvd h2r).transitionMonoid =
      cernyTypeMonoid (cyclicMerge n r hr h2r) (Subgroup.zpowers (cyclicShift n (by omega))) := by
  set f := cyclicMerge n r hr h2r
  set g := cyclicShift n (by omega)
  have hord_pos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  rw [Automaton.transitionMonoid_eq, cyclicRankAutomaton_gens, cernyTypeMonoid_eq]
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro w (rfl | rfl)
    · exact Submonoid.subset_closure (Or.inl rfl)
    · exact Submonoid.subset_closure
        (Or.inr (permToEndHom_mem_permGroupToSubmonoid (Subgroup.mem_zpowers g)))
  · rw [Submonoid.closure_le]
    rintro w (rfl | hw)
    · exact Submonoid.subset_closure (Or.inl rfl)
    · rcases mem_permGroupToSubmonoid_iff.1 hw with ⟨σ, hσ, rfl⟩
      rcases Subgroup.mem_zpowers_iff.1 hσ with ⟨m, rfl⟩
      let k : ℕ := (m % (orderOf g : ℤ)).toNat
      have hpow : g ^ m = g ^ k := by
        have hkz : (k : ℤ) = m % (orderOf g : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
        rw [← zpow_natCast, hkz, zpow_mod_orderOf]
      rw [hpow, map_pow]
      exact (Submonoid.closure _).pow_mem (Submonoid.subset_closure (Or.inr rfl)) k

/-- The cyclic rank-`r` automaton is Černý type. -/
theorem cyclicRankAutomaton_isCernyType (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    IsCernyType (cyclicRankAutomaton n r hr hdvd h2r).transitionMonoid :=
  (isCernyType_iff).2 ⟨cyclicMerge n r hr h2r, Subgroup.zpowers (cyclicShift n (by omega)),
    cyclicMerge_isSimpleIdempotent n r hr h2r,
    cyclicShift_zpowers_isRegular n (by omega),
    cyclicRankAutomaton_transitionMonoid n r hr hdvd h2r⟩

/-- The canonical index `|G : ⟨y⟩|` of `cyclicRankAutomaton n r` equals `r`. -/
theorem cyclicRankAutomaton_cernyIndex (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    cernyIndex (cyclicMerge_isSimpleIdempotent n r hr h2r)
      (cyclicShift_zpowers_isRegular n (by omega)) = r := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set g := cyclicShift n (by omega)
  set G := Subgroup.zpowers g
  have hf := cyclicMerge_isSimpleIdempotent n r hr h2r
  have hG := cyclicShift_zpowers_isRegular n (by omega)
  have hy_eq : cernyGen hf hG = g ^ r := by
    apply (cernyGen_unique hf hG (G.pow_mem (Subgroup.mem_zpowers g) r) ?_).symm
    rw [cyclicMerge_excludedState, cyclicMerge_duplicateState, cyclicShift_pow_apply]
    ext
    change (0 + r) % n = r
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hord_g : orderOf g = n := by
    rw [← Nat.card_zpowers, hG.card_eq, Nat.card_fin]
  have hord_y : orderOf (cernyGen hf hG) = n / r := by
    rw [hy_eq, orderOf_pow, hord_g, Nat.gcd_eq_right hdvd]
  have hcard_H : Nat.card (cernySubgroup hf hG) = n / r := by
    rw [cernySubgroup_eq, Nat.card_zpowers, hord_y]
  have hcard_G : Nat.card G = n := by
    rw [hG.card_eq, Nat.card_fin]
  have hmul := Subgroup.card_mul_index ((cernySubgroup hf hG).subgroupOf G)
  have hcard_sub : Nat.card ((cernySubgroup hf hG).subgroupOf G) = n / r := by
    have heq : Nat.card ((cernySubgroup hf hG).subgroupOf G) = Nat.card (cernySubgroup hf hG) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (cernySubgroup_le hf hG))
    rw [heq, hcard_H]
  rw [cernyIndex_eq]
  rw [hcard_sub, hcard_G] at hmul
  have hdiv : n / r * r = n := Nat.div_mul_cancel hdvd
  have hpos : 0 < n / r := Nat.div_pos (by omega) hr
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hdiv.symm)

private lemma cyclicRank_div_params {n r : ℕ} (hr : 1 ≤ r) (hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    (n / r) * r = n ∧ 2 ≤ n / r := by
  have hqr : (n / r) * r = n := Nat.div_mul_cancel hdvd
  exact ⟨hqr, Nat.le_of_mul_le_mul_right (by omega : 2 * r ≤ (n / r) * r) hr⟩

/-- Upper-bound construction for `cyclicRankAutomaton n r`: produces a word in `{f, g}` of rank `r`
and length `≤ r * (n / r - 1)^2 + r - 1`. -/
private theorem cyclicRankAutomaton_upper (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n)
    (h2r : 2 * r ≤ n) :
    let A := cyclicRankAutomaton n r hr hdvd h2r
    A.rank = r ∧ A.resetThreshold ≤ r * (n / r - 1) ^ 2 + (r - 1) := by
  intro A
  set f := cyclicMerge n r hr h2r
  set g := cyclicShift n (by omega)
  set q := n / r
  obtain ⟨(hqr : q * r = n), (hq2 : 2 ≤ q)⟩ := cyclicRank_div_params hr hdvd h2r
  have hf := cyclicMerge_isSimpleIdempotent n r hr h2r
  have hG := cyclicShift_zpowers_isRegular n (by omega)
  have hfe : excludedState hf = ⟨0, by omega⟩ := cyclicMerge_excludedState n r hr h2r
  have hfd : duplicateState hf = ⟨r, by omega⟩ := cyclicMerge_duplicateState n r hr h2r
  set u : Function.End (Fin n) := (f * permToEndHom g) ^ (r - 1) * f
  -- First, `u` has coimage `{0, ..., r - 1}`.
  have hco_u_step : ∀ j ≤ r - 1,
      mapCoimage ((f * permToEndHom g) ^ j * f) = { s : Fin n | s.1 ≤ j } := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, one_mul, mapCoimage_simpleIdempotent hf, hfe]
      ext s
      simp [Fin.ext_iff]
    | succ j ih =>
      intro hj
      rw [pow_succ', mul_assoc, mul_assoc]
      have hco_g : mapCoimage (permToEndHom g * ((f * permToEndHom g) ^ j * f)) =
          { s : Fin n | 1 ≤ s.1 ∧ s.1 ≤ j + 1 } := by
        rw [mapCoimage_perm_mul, ih (by omega)]
        ext s
        constructor
        · rintro ⟨t, ht, rfl⟩
          rw [cyclicShift_apply]
          dsimp at ht ⊢
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · rintro ⟨hs1, hs2⟩
          refine ⟨⟨s.1 - 1, by omega⟩, by dsimp; omega, ?_⟩
          rw [cyclicShift_apply]
          ext
          dsimp
          rw [show s.1 - 1 + 1 = s.1 by omega, Nat.mod_eq_of_lt s.2]
      have hd_im : duplicateState hf ∈
          mapImage (permToEndHom g * ((f * permToEndHom g) ^ j * f)) := by
        by_contra hnot
        have hco : duplicateState hf ∈
            mapCoimage (permToEndHom g * ((f * permToEndHom g) ^ j * f)) :=
          mem_mapCoimage_iff.2 hnot
        rw [hco_g, hfd] at hco
        dsimp at hco
        omega
      rw [mapCoimage_simpleIdempotent_mul hf hd_im, hco_g, hfe]
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
      omega
  -- Inductive step: starting from `C_c = { s | s.1 < r ∨ n - (c - 1) * r ≤ s.1 }`,
  -- applying `u * g ^ (n - 2 * r + 1)` produces `C_{c + 1}` for `1 ≤ c ≤ q - 2`.
  have hstep_C : ∀ c, 1 ≤ c → c ≤ q - 2 → ∀ w : Function.End (Fin n),
      mapCoimage w = { s : Fin n | s.1 < r ∨ n - (c - 1) * r ≤ s.1 } →
      mapCoimage (u * permToEndHom (g ^ (n - 2 * r + 1)) * w) =
        { s : Fin n | s.1 < r ∨ n - c * r ≤ s.1 } := by
    intro c hc1 hc2 w hw
    have hcr_le : (c + 1) * r ≤ n - r := by
      have h1 : (c + 2) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
      have h2 : (c + 1) * r + r = (c + 2) * r := by ring
      omega
    have hco_shift : mapCoimage (permToEndHom (g ^ (n - 2 * r + 1)) * w) =
        { s : Fin n | n - (c + 1) * r + 1 ≤ s.1 ∧ s.1 ≤ n - r } := by
      rw [mapCoimage_perm_mul, hw]
      ext s
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [cyclicShift_pow_apply]
        dsimp at ht ⊢
        rcases ht with hlt | hge
        · have hbound : t.1 + (n - 2 * r + 1) < n := by omega
          rw [Nat.mod_eq_of_lt hbound]
          have : (c + 1) * r ≥ 2 * r := Nat.mul_le_mul_right r (by omega)
          omega
        · have hc_alg : (c - 1) * r + 2 * r = (c + 1) * r := by
            zify [hc1]; ring
          have hge_n : n ≤ t.1 + (n - 2 * r + 1) := by omega
          have hmod : (t.1 + (n - 2 * r + 1)) % n = t.1 - (2 * r - 1) := by
            have hd : t.1 + (n - 2 * r + 1) = (t.1 - (2 * r - 1)) + n := by omega
            rw [hd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
      · rintro ⟨hs1, hs2⟩
        by_cases htop : n - 2 * r + 1 ≤ s.1
        · refine ⟨⟨s.1 - (n - 2 * r + 1), by omega⟩, Or.inl (by dsimp; omega), ?_⟩
          rw [cyclicShift_pow_apply]
          ext
          dsimp
          rw [Nat.sub_add_cancel htop, Nat.mod_eq_of_lt s.2]
        · refine ⟨⟨s.1 + (2 * r - 1), by omega⟩, Or.inr ?_, ?_⟩
          · dsimp
            have : (c - 1) * r + 2 * r = (c + 1) * r := by zify [hc1]; ring
            omega
          · rw [cyclicShift_pow_apply]
            ext
            dsimp
            rw [show s.1 + (2 * r - 1) + (n - 2 * r + 1) = s.1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.2]
    set w0 := permToEndHom (g ^ (n - 2 * r + 1)) * w
    have hco_j : ∀ j ≤ r - 1,
        mapCoimage ((f * permToEndHom g) ^ j * f * w0) =
          { s : Fin n | s.1 ≤ j ∨ (n - (c + 1) * r + 1 + j ≤ s.1 ∧ s.1 ≤ n - r + j) } := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [pow_zero, one_mul]
        have hd_im : duplicateState hf ∈ mapImage w0 := by
          by_contra hnot
          have hco := mem_mapCoimage_iff.2 hnot
          rw [hco_shift, hfd] at hco
          dsimp at hco
          omega
        rw [mapCoimage_simpleIdempotent_mul hf hd_im, hco_shift, hfe]
        ext s
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
        omega
      | succ j ih =>
        intro hj
        rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
        have hco_g : mapCoimage (permToEndHom g * ((f * permToEndHom g) ^ j * (f * w0))) =
            { s : Fin n | (1 ≤ s.1 ∧ s.1 ≤ j + 1) ∨
              (n - (c + 1) * r + 1 + (j + 1) ≤ s.1 ∧ s.1 ≤ n - r + (j + 1)) } := by
          rw [mapCoimage_perm_mul, ← mul_assoc, ih (by omega)]
          ext s
          constructor
          · rintro ⟨t, ht, rfl⟩
            rw [cyclicShift_apply]
            dsimp at ht ⊢
            rcases ht with h1 | ⟨h2, h3⟩
            · rw [Nat.mod_eq_of_lt (by omega)]
              left; omega
            · rw [Nat.mod_eq_of_lt (by omega)]
              right; omega
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨⟨s.1 - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              rw [cyclicShift_apply]
              ext
              dsimp
              rw [show s.1 - 1 + 1 = s.1 by omega, Nat.mod_eq_of_lt s.2]
            · refine ⟨⟨s.1 - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              rw [cyclicShift_apply]
              ext
              dsimp
              rw [show s.1 - 1 + 1 = s.1 by omega, Nat.mod_eq_of_lt s.2]
        have hd_im : duplicateState hf ∈
            mapImage (permToEndHom g * ((f * permToEndHom g) ^ j * (f * w0))) := by
          by_contra hnot
          have hco := mem_mapCoimage_iff.2 hnot
          rw [hco_g, hfd] at hco
          dsimp at hco
          omega
        rw [mapCoimage_simpleIdempotent_mul hf hd_im, hco_g, hfe]
        ext s
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
        omega
    have hfinal := hco_j (r - 1) le_rfl
    rw [mul_assoc]
    change mapCoimage (u * w0) = _
    dsimp [u]
    rw [hfinal]
    ext s
    simp only [Set.mem_ofPred_eq]
    have hcr : (c + 1) * r = c * r + r := by ring
    have hs_lt : s.1 < n := s.2
    omega
  -- By induction on `t ≤ q - 2`, `(u * g^(n - 2r + 1))^t * u` has coimage `C_{t + 1}`.
  set stepW : Function.End (Fin n) := u * permToEndHom (g ^ (n - 2 * r + 1))
  have hco_iter : ∀ t ≤ q - 2,
      mapCoimage (stepW ^ t * u) = { s : Fin n | s.1 < r ∨ n - t * r ≤ s.1 } := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [pow_zero, one_mul, hco_u_step (r - 1) le_rfl]
      ext s
      simp only [Set.mem_ofPred_eq, Nat.zero_mul, Nat.sub_zero]
      have hs := s.2
      omega
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc]
      have hprev := ih (by omega)
      have h := hstep_C (t + 1) (by omega) (by omega) (stepW ^ t * u)
        (by simpa [Nat.add_sub_cancel] using hprev)
      simpa [stepW, mul_assoc] using h
  set W : Function.End (Fin n) := stepW ^ (q - 2) * u
  have hco_W : mapCoimage W = { s : Fin n | s.1 < r ∨ 2 * r ≤ s.1 } := by
    have h := hco_iter (q - 2) le_rfl
    have hsub : n - (q - 2) * r = 2 * r := by
      have : (q - 2) * r + 2 * r = q * r := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq2]
      omega
    rw [hsub] at h
    exact h
  have him_W : mapImage W = { s : Fin n | r ≤ s.1 ∧ s.1 < 2 * r } := by
    ext s
    rw [← not_iff_not, ← mem_mapCoimage_iff, hco_W]
    simp only [Set.mem_ofPred_eq]
    omega
  have hrk_W : mapRank W = r := by
    rw [mapRank_eq_ncard_mapImage, him_W]
    have hbij : Set.BijOn (fun i : Fin r ↦ (⟨r + i.1, by omega⟩ : Fin n)) Set.univ
        { s : Fin n | r ≤ s.1 ∧ s.1 < 2 * r } := by
      refine ⟨fun i _ ↦ ?_, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨by omega, by omega⟩
      · intro i _ j _ h
        ext
        have := congrArg Fin.val h
        dsimp at this
        omega
      · rintro s ⟨h1, h2⟩
        exact ⟨⟨s.1 - r, by omega⟩, trivial, Fin.ext (by dsimp; omega)⟩
    have hcard := hbij.ncard_eq
    rw [Set.ncard_univ, Nat.card_fin] at hcard
    exact hcard.symm
  have hf_mem_gens : f ∈ A.gens := by rw [cyclicRankAutomaton_gens]; exact Or.inl rfl
  have hg_mem_gens : permToEndHom g ∈ A.gens := by rw [cyclicRankAutomaton_gens]; exact Or.inr rfl
  have hf_cl : f ∈ Submonoid.closure A.gens := Submonoid.subset_closure hf_mem_gens
  have hg_cl : permToEndHom g ∈ Submonoid.closure A.gens := Submonoid.subset_closure hg_mem_gens
  have hfg_cl : f * permToEndHom g ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hf_cl hg_cl
  have hu_cl : u ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem ((Submonoid.closure A.gens).pow_mem hfg_cl _) hf_cl
  have hgp_cl : permToEndHom (g ^ (n - 2 * r + 1)) ∈ Submonoid.closure A.gens := by
    rw [map_pow]
    exact (Submonoid.closure A.gens).pow_mem hg_cl _
  have hstep_cl : stepW ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hu_cl hgp_cl
  have hW_cl : W ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem ((Submonoid.closure A.gens).pow_mem hstep_cl _) hu_cl
  have hW_mem : W ∈ A.transitionMonoid := Automaton.transitionMonoid_eq A ▸ hW_cl
  have hArk : A.rank = r := by
    rw [Automaton.rank_eq]
    have hle : monoidRank A.transitionMonoid ≤ r := hrk_W ▸ monoidRank_le hW_mem
    have hge : r ≤ monoidRank A.transitionMonoid := by
      rw [cyclicRankAutomaton_transitionMonoid]
      exact (cyclicRankAutomaton_cernyIndex n r hr hdvd h2r).symm.le.trans
        (cernyIndex_le_monoidRank hf hG)
    omega
  refine ⟨hArk, ?_⟩
  have hW_ideal : W ∈ minimalIdeal A.transitionMonoid :=
    mem_minimalIdeal_iff.2 ⟨hW_mem, hrk_W.trans (Automaton.rank_eq A ▸ hArk).symm⟩
  have hlen_f : genLength A.gens f ≤ 1 := genLength_le_one_of_mem hf_mem_gens
  have hlen_g : genLength A.gens (permToEndHom g) ≤ 1 := genLength_le_one_of_mem hg_mem_gens
  have hlen_u : genLength A.gens u ≤ 2 * r - 1 := by
    dsimp [u]
    have h1 := genLength_mul_le ((Submonoid.closure A.gens).pow_mem hfg_cl (r - 1)) hf_cl
    have h2 := genLength_pow_le hfg_cl (r - 1)
    have h3 := genLength_mul_le hf_cl hg_cl
    have h4 : (r - 1) * genLength A.gens (f * permToEndHom g) ≤ (r - 1) * 2 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hlen_gp : genLength A.gens (permToEndHom (g ^ (n - 2 * r + 1))) ≤ n - 2 * r + 1 := by
    rw [map_pow]
    have h1 := genLength_pow_le hg_cl (n - 2 * r + 1)
    have h2 : (n - 2 * r + 1) * genLength A.gens (permToEndHom g) ≤ (n - 2 * r + 1) * 1 :=
      Nat.mul_le_mul_left _ hlen_g
    omega
  have hlen_step : genLength A.gens stepW ≤ n := by
    dsimp [stepW]
    have h1 := genLength_mul_le hu_cl hgp_cl
    omega
  have hlen_W : genLength A.gens W ≤ (q - 2) * n + (2 * r - 1) := by
    dsimp [W]
    have h1 := genLength_mul_le ((Submonoid.closure A.gens).pow_mem hstep_cl (q - 2)) hu_cl
    have h2 := genLength_pow_le hstep_cl (q - 2)
    have h3 : (q - 2) * genLength A.gens stepW ≤ (q - 2) * n :=
      Nat.mul_le_mul_left _ hlen_step
    omega
  have halg : (q - 2) * n + (2 * r - 1) = r * (q - 1) ^ 2 + (r - 1) := by
    rw [← hqr]
    zify [hq2, hr, show 1 ≤ q by omega, show 1 ≤ 2 * r by omega]
    ring
  rw [Automaton.resetThreshold_eq]
  exact (rankThresholdOf_le hW_ideal).trans (hlen_W.trans halg.le)

/-- A contiguous `(+r)`-arc of length `c` starting at `a` inside `Fin n`. -/
private def cosetArc (n r : ℕ) (hn : 0 < n) (a : Fin n) (c : ℕ) : Set (Fin n) :=
  { s : Fin n | ∃ m < c, ((cyclicShift n hn) ^ (m * r)) a = s }

/-- Backward-preimage potential for the single token `(a, c)` in `Fin n`. -/
private def tokenPotential (n r q : ℕ) (a : Fin n) (c : ℕ) : ℕ :=
  if c = q then 0 else (a.1 + n - r) % n + (q - 1 - c) * (n - r)

/-- Lower bound for `cyclicRankAutomaton n r` via the backward-preimage coset-arc invariant
and potential function: every rank-`r` word in `{f, g}` has length `≥ r * (n / r - 1)^2 + r - 1`. -/
private theorem cyclicRankAutomaton_lower (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n)
    (h2r : 2 * r ≤ n) :
    r * (n / r - 1) ^ 2 + (r - 1) ≤
      (cyclicRankAutomaton n r hr hdvd h2r).resetThreshold := by
  set A := cyclicRankAutomaton n r hr hdvd h2r
  set f := cyclicMerge n r hr h2r
  have hn : 0 < n := by omega
  set g := cyclicShift n hn
  set q := n / r
  obtain ⟨(hqr : q * r = n), (hq2 : 2 ≤ q)⟩ := cyclicRank_div_params hr hdvd h2r
  have hArk : A.rank = r := (cyclicRankAutomaton_upper n r hr hdvd h2r).1
  have harc_mod : ∀ a c s, s ∈ cosetArc n r hn a c → s.1 % r = a.1 % r := by
    rintro a c s ⟨m, _, rfl⟩
    rw [cyclicShift_pow_apply]
    change (a.1 + m * r) % n % r = a.1 % r
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]
  have harc_preimage_g : ∀ a c,
      (permToEndHom g) ⁻¹' cosetArc n r hn a c = cosetArc n r hn (g⁻¹ a) c := by
    intro a c
    ext s
    change permToEndHom g s ∈ cosetArc n r hn a c ↔ s ∈ cosetArc n r hn (g⁻¹ a) c
    rw [permToEndHom_apply]
    simp only [cosetArc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm, hms⟩
      refine ⟨m, hm, ?_⟩
      apply g.injective
      rw [← hms]
      change g ((g ^ (m * r)) (g⁻¹ a)) = (g ^ (m * r)) a
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        show g * g ^ (m * r) * g⁻¹ = g ^ (m * r) by
          rw [← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]]
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m, hm, ?_⟩
      change (g ^ (m * r)) a = g ((g ^ (m * r)) (g⁻¹ a))
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        show g * g ^ (m * r) * g⁻¹ = g ^ (m * r) by
          rw [← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]]
  -- Core inductive lemma on minimal-length lists `l` in `A.gens` pulling `U` back to `Set.univ`.
  have hmin_bound : ∀ (l : List (Function.End (Fin n))) (U : Set (Fin n))
      (a : Fin r → Fin n) (c : Fin r → ℕ) (pstar : Fin r),
      (∀ x ∈ l, x ∈ A.gens) →
      l.prod ⁻¹' U = Set.univ →
      (∀ l' : List (Function.End (Fin n)), (∀ x ∈ l', x ∈ A.gens) →
        l'.prod ⁻¹' U = Set.univ → l.length ≤ l'.length) →
      (∀ p, 1 ≤ c p ∧ c p ≤ q) →
      (∀ p₁ p₂, (a p₁).1 % r = (a p₂).1 % r → p₁ = p₂) →
      U = ⋃ p : Fin r, cosetArc n r hn (a p) (c p) →
      (∑ p : Fin r, (q - c p)) + tokenPotential n r q (a pstar) (c pstar) ≤ l.length := by
    intro l
    induction l with
    | nil =>
      intro U a c pstar _ hU _ hc hdist hU_eq
      rw [List.prod_nil] at hU
      have hU_univ : U = Set.univ := hU
      have hc_eq : ∀ p, c p = q := by
        intro p
        by_contra hne
        have hlt : c p < q := by have := (hc p).2; omega
        let t : Fin n := (g ^ (c p * r)) (a p)
        have htU : t ∈ U := by rw [hU_univ]; trivial
        rw [hU_eq, Set.mem_iUnion] at htU
        rcases htU with ⟨p', hp'⟩
        have hmod_t : t.1 % r = (a p).1 % r := by
          dsimp [t]
          rw [cyclicShift_pow_apply]
          change ((a p).1 + c p * r) % n % r = (a p).1 % r
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]
        have hp_eq : p' = p := hdist p' p ((harc_mod _ _ _ hp').symm.trans hmod_t)
        subst p'
        rcases hp' with ⟨m, hm, hmt⟩
        have hval := congrArg Fin.val hmt
        dsimp [t] at hval
        rw [cyclicShift_pow_apply, cyclicShift_pow_apply] at hval
        dsimp at hval
        have hdiff_lt : (c p - m) * r < n := by
          have : (c p - m) * r < q * r := Nat.mul_lt_mul_of_pos_right (by omega) hr
          omega
        have hdiv : n ∣ (c p - m) * r := by
          have h1 : ((a p).1 + m * r) % n = ((a p).1 + c p * r) % n := hval
          have h2 : (a p).1 + c p * r = ((a p).1 + m * r) + (c p - m) * r := by
            have : m * r + (c p - m) * r = c p * r := by
              rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hm)]
            omega
          conv_rhs at h1 => rw [h2, Nat.add_mod]
          have hzero : ((c p - m) * r) % n = 0 := by
            have hlt1 : ((a p).1 + m * r) % n < n := Nat.mod_lt _ hn
            have hlt2 : ((c p - m) * r) % n < n := Nat.mod_lt _ hn
            by_cases hsum : ((a p).1 + m * r) % n + ((c p - m) * r) % n < n
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · have hsub : (((a p).1 + m * r) % n + ((c p - m) * r) % n) % n =
                  ((a p).1 + m * r) % n + ((c p - m) * r) % n - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h1
              omega
          exact Nat.dvd_of_mod_eq_zero hzero
        have hpos : 0 < (c p - m) * r := Nat.mul_pos (by omega) hr
        have hle := Nat.le_of_dvd hpos hdiv
        omega
      have hsum0 : ∑ p : Fin r, (q - c p) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by rw [hc_eq p, Nat.sub_self]
      have hpot0 : tokenPotential n r q (a pstar) (c pstar) = 0 := by
        simp [tokenPotential, hc_eq pstar]
      omega
    | cons x l' ih =>
      intro U a c pstar hl hU hmin hc hdist hU_eq
      have hx : x ∈ A.gens := hl x List.mem_cons_self
      have hl' : ∀ y ∈ l', y ∈ A.gens := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      have hU' : l'.prod ⁻¹' (x ⁻¹' U) = Set.univ := by
        ext s
        simp only [Set.mem_univ, iff_true]
        have hs := Set.ext_iff.1 hU s
        simp only [List.prod_cons, Set.mem_univ, iff_true] at hs
        exact hs
      have hmin' : ∀ l'' : List (Function.End (Fin n)), (∀ y ∈ l'', y ∈ A.gens) →
          l''.prod ⁻¹' (x ⁻¹' U) = Set.univ → l'.length ≤ l''.length := by
        intro l'' hl'' hU''
        have hpre : (x :: l'').prod ⁻¹' U = Set.univ := by
          ext s
          simp only [List.prod_cons, Set.mem_univ, iff_true]
          have hs := Set.ext_iff.1 hU'' s
          simp only [Set.mem_univ, iff_true] at hs
          exact hs
        have h := hmin (x :: l'')
          (fun y hy ↦ by rcases List.mem_cons.1 hy with rfl | h' <;> [exact hx; exact hl'' y h'])
          hpre
        simp only [List.length_cons] at h
        omega
      have hx_cases : x = f ∨ x = permToEndHom g := by
        rw [cyclicRankAutomaton_gens] at hx
        simpa using hx
      rcases hx_cases with rfl | rfl
      · -- Case `x = f`: minimality forces `0 ∉ U` and `r ∈ U`, hence `f ⁻¹' U = U ∪ {0}`.
        have hnot_sub : ¬ (f ⁻¹' U ⊆ U) := by
          intro hsub
          have hshort : l'.prod ⁻¹' U = Set.univ := by
            ext s
            simp only [Set.mem_univ, iff_true]
            have hs : l'.prod s ∈ f ⁻¹' U := by
              have h := Set.ext_iff.1 hU' s
              simp only [Set.mem_univ, iff_true] at h
              exact h
            exact hsub hs
          have hle := hmin l' hl' hshort
          simp only [List.length_cons] at hle
          omega
        have hr_mem : (⟨r, by omega⟩ : Fin n) ∈ U := by
          by_contra hr_not
          apply hnot_sub
          intro s hs
          change cyclicMerge n r hr h2r s ∈ U at hs
          rw [cyclicMerge_apply] at hs
          by_cases hs0 : s.1 = 0
          · simp only [hs0, ↓reduceIte] at hs
            exact absurd hs hr_not
          · simpa [hs0] using hs
        have h0_not : (⟨0, hn⟩ : Fin n) ∉ U := by
          intro h0_mem
          apply hnot_sub
          intro s hs
          change cyclicMerge n r hr h2r s ∈ U at hs
          by_cases hs0 : s.1 = 0
          · have : s = ⟨0, hn⟩ := Fin.ext hs0
            rwa [this]
          · rw [cyclicMerge_apply] at hs
            simpa [hs0] using hs
        have hpre_eq : f ⁻¹' U = U ∪ {⟨0, hn⟩} := by
          ext s
          change cyclicMerge n r hr h2r s ∈ U ↔ s ∈ U ∨ s = ⟨0, hn⟩
          rw [cyclicMerge_apply]
          by_cases hs0 : s.1 = 0
          · have hs_eq : s = ⟨0, hn⟩ := Fin.ext hs0
            simp [hs_eq, hr_mem]
          · have hne : s ≠ ⟨0, hn⟩ := fun h ↦ hs0 (congrArg Fin.val h)
            simp [hs0, hne]
        rw [hU_eq, Set.mem_iUnion] at hr_mem
        rcases hr_mem with ⟨p0, hp0_mem⟩
        have hp0_mod : (a p0).1 % r = 0 := by
          have h := harc_mod (a p0) (c p0) ⟨r, by omega⟩ hp0_mem
          dsimp at h
          rw [Nat.mod_self] at h
          exact h.symm
        have ha_p0 : a p0 = ⟨r, by omega⟩ := by
          rcases hp0_mem with ⟨m, hm, hmr⟩
          cases m with
          | zero => simpa using hmr
          | succ m' =>
            exfalso
            apply h0_not
            rw [hU_eq, Set.mem_iUnion]
            refine ⟨p0, m', by omega, ?_⟩
            have hstep : (g ^ r) ((g ^ (m' * r)) (a p0)) = ⟨r, by omega⟩ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, show r + m' * r = (m' + 1) * r by ring]
              exact hmr
            have h0r : (g ^ r) ⟨0, hn⟩ = ⟨r, by omega⟩ := by
              rw [cyclicShift_pow_apply]
              ext
              change (0 + r) % n = r
              rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            exact (g ^ r).injective (hstep.trans h0r.symm)
        have hc_p0_lt : c p0 < q := by
          by_contra hge
          have hceq : c p0 = q := by have := (hc p0).2; omega
          apply h0_not
          rw [hU_eq, Set.mem_iUnion]
          refine ⟨p0, q - 1, by omega, ?_⟩
          rw [ha_p0, cyclicShift_pow_apply]
          ext
          change (r + (q - 1) * r) % n = 0
          have hsum : r + (q - 1) * r = n := by
            rw [← hqr]
            zify [show 1 ≤ q by omega]
            ring
          rw [hsum, Nat.mod_self]
        let a' : Fin r → Fin n := Function.update a p0 ⟨0, hn⟩
        let c' : Fin r → ℕ := Function.update c p0 (c p0 + 1)
        have hc' : ∀ p, 1 ≤ c' p ∧ c' p ≤ q := by
          intro p
          by_cases hp : p = p0
          · subst hp; simp [c']; omega
          · simp [c', hp, hc p]
        have hdist' : ∀ p₁ p₂, (a' p₁).1 % r = (a' p₂).1 % r → p₁ = p₂ := by
          intro p₁ p₂ hmod
          have hm1 : (a' p₁).1 % r = (a p₁).1 % r := by
            by_cases h1 : p₁ = p0
            · subst h1; simp [a', hp0_mod]
            · simp [a', h1]
          have hm2 : (a' p₂).1 % r = (a p₂).1 % r := by
            by_cases h2 : p₂ = p0
            · subst h2; simp [a', hp0_mod]
            · simp [a', h2]
          exact hdist p₁ p₂ (hm1.symm.trans (hmod.trans hm2))
        have hpre_union : f ⁻¹' U = ⋃ p : Fin r, cosetArc n r hn (a' p) (c' p) := by
          rw [hpre_eq, hU_eq]
          ext s
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
          constructor
          · rintro (⟨p, hp⟩ | rfl)
            · by_cases hpp : p = p0
              · subst hpp
                refine ⟨p, ?_⟩
                rcases hp with ⟨m, hm, rfl⟩
                refine ⟨m + 1, by simp [c']; omega, ?_⟩
                simp only [a', Function.update_self]
                rw [ha_p0, cyclicShift_pow_apply, cyclicShift_pow_apply]
                ext
                change (0 + (m + 1) * r) % n = (r + m * r) % n
                congr 1; ring
              · refine ⟨p, ?_⟩
                simpa [a', c', hpp] using hp
            · refine ⟨p0, 0, by simp [c'], ?_⟩
              simp [a']
          · rintro ⟨p, hp⟩
            by_cases hpp : p = p0
            · subst hpp
              rcases hp with ⟨m, hm, rfl⟩
              simp only [a', c', Function.update_self] at hm ⊢
              cases m with
              | zero =>
                right
                simp
              | succ m' =>
                left
                refine ⟨p, m', by omega, ?_⟩
                rw [ha_p0, cyclicShift_pow_apply, cyclicShift_pow_apply]
                ext
                change (r + m' * r) % n = (0 + (m' + 1) * r) % n
                congr 1; ring
            · left
              refine ⟨p, ?_⟩
              simpa [a', c', hpp] using hp
        have hih := ih (f ⁻¹' U) a' c' pstar hl' hU' hmin' hc' hdist' hpre_union
        have hsum_eq : (∑ p : Fin r, (q - c p)) = (∑ p : Fin r, (q - c' p)) + 1 := by
          have h1 : ∀ p ∈ (Finset.univ : Finset (Fin r)), p ≠ p0 → q - c p = q - c' p := by
            intro p _ hne; simp [c', hne]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
            ← Finset.add_sum_erase _ (fun p ↦ q - c' p) (Finset.mem_univ p0)]
          have hrest : ∑ p ∈ Finset.univ.erase p0, (q - c p) =
              ∑ p ∈ Finset.univ.erase p0, (q - c' p) :=
            Finset.sum_congr rfl fun p hp ↦ h1 p (Finset.mem_univ p) (Finset.ne_of_mem_erase hp)
          rw [hrest]
          simp only [c', Function.update_self]
          omega
        have hpot_eq : tokenPotential n r q (a pstar) (c pstar) =
            tokenPotential n r q (a' pstar) (c' pstar) := by
          by_cases hps : pstar = p0
          · subst hps
            simp only [tokenPotential, a', c', Function.update_self, ha_p0]
            have hne_q : c pstar ≠ q := by omega
            simp only [hne_q, ↓reduceIte]
            have hdist_r : (r + n - r) % n = 0 := by
              rw [show r + n - r = n by omega, Nat.mod_self]
            rw [hdist_r, Nat.zero_add]
            by_cases hnext : c pstar + 1 = q
            · simp only [hnext, ↓reduceIte]
              have : q - 1 - c pstar = 0 := by omega
              rw [this, Nat.zero_mul]
            · simp only [hnext, ↓reduceIte]
              have hdist_0 : (0 + n - r) % n = n - r := by
                rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              rw [hdist_0]
              have hsub : q - 1 - c pstar = 1 + (q - 1 - (c pstar + 1)) := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
          · simp [a', c', hps]
        simp only [List.length_cons]
        omega
      · -- Case `x = g`: shifts every `a p ↦ g⁻¹ (a p)` and leaves `c` unchanged.
        let a' : Fin r → Fin n := fun p ↦ g⁻¹ (a p)
        have hdist' : ∀ p₁ p₂, (a' p₁).1 % r = (a' p₂).1 % r → p₁ = p₂ := by
          intro p₁ p₂ hmod
          apply hdist p₁ p₂
          have hshift : ∀ s : Fin n, ((g⁻¹ s).1 + 1) % r = s.1 % r := by
            intro s
            rw [cyclicShift_inv_apply]
            change ((s.1 + n - 1) % n + 1) % r = s.1 % r
            rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod,
              show s.1 + n - 1 + 1 = s.1 + q * r by omega, Nat.add_mul_mod_self_right]
          have h1 := congrArg (fun k ↦ (k + 1) % r) hmod
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
          conv_rhs at h1 => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hshift (a p₁), hshift (a p₂)] at h1
          exact h1
        have hpre_union : (permToEndHom g) ⁻¹' U = ⋃ p : Fin r, cosetArc n r hn (a' p) (c p) := by
          ext s
          rw [hU_eq]
          change permToEndHom g s ∈ ⋃ p : Fin r, cosetArc n r hn (a p) (c p) ↔
            s ∈ ⋃ p : Fin r, cosetArc n r hn (a' p) (c p)
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨p, hp⟩
            exact ⟨p, (Set.ext_iff.1 (harc_preimage_g (a p) (c p)) s).1 hp⟩
          · rintro ⟨p, hp⟩
            exact ⟨p, (Set.ext_iff.1 (harc_preimage_g (a p) (c p)) s).2 hp⟩
        have hih := ih ((permToEndHom g) ⁻¹' U) a' c pstar hl' hU' hmin' hc hdist' hpre_union
        have hpot_step : tokenPotential n r q (a pstar) (c pstar) ≤
            tokenPotential n r q (a' pstar) (c pstar) + 1 := by
          have ha'_eq : a' pstar = g⁻¹ (a pstar) := rfl
          rw [ha'_eq]
          dsimp only [tokenPotential]
          split_ifs with hcq
          · omega
          · set d := ((a pstar).1 + n - r) % n
            set d' := ((g⁻¹ (a pstar)).1 + n - r) % n
            have hstep_d : d ≤ d' + 1 := by
              by_cases hd0 : d = 0
              · omega
              · have hrel : d' = d - 1 := by
                  dsimp only [d, d']
                  rw [show g⁻¹ (a pstar) = (cyclicShift n hn)⁻¹ (a pstar) from rfl,
                    cyclicShift_inv_apply]
                  dsimp only
                  have ha_lt := (a pstar).2
                  by_cases ha0 : (a pstar).1 = 0
                  · have h1 : (0 + n - 1) % n = n - 1 := by
                      rw [Nat.zero_add]
                      exact Nat.mod_eq_of_lt (by omega)
                    rw [ha0, h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - r < n),
                      show n - 1 + n - r = (n - r - 1) + n by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  · have h1 : ((a pstar).1 + n - 1) % n = (a pstar).1 - 1 := by
                      rw [show (a pstar).1 + n - 1 = ((a pstar).1 - 1) + n by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [h1]
                    by_cases har : r < (a pstar).1
                    · have h2 : ((a pstar).1 + n - r) % n = (a pstar).1 - r := by
                        rw [show (a pstar).1 + n - r = ((a pstar).1 - r) + n by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      have h3 : ((a pstar).1 - 1 + n - r) % n = (a pstar).1 - 1 - r := by
                        rw [show (a pstar).1 - 1 + n - r = ((a pstar).1 - 1 - r) + n by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      rw [h2, h3]; omega
                    · have hlt_r : (a pstar).1 < r := by
                        by_contra hge
                        have heq : (a pstar).1 = r := by omega
                        have : d = 0 := by
                          dsimp [d]; rw [heq, show r + n - r = n by omega, Nat.mod_self]
                        exact hd0 this
                      have h2 : ((a pstar).1 + n - r) % n = (a pstar).1 + n - r :=
                        Nat.mod_eq_of_lt (by omega)
                      have h3 : ((a pstar).1 - 1 + n - r) % n = (a pstar).1 - 1 + n - r :=
                        Nat.mod_eq_of_lt (by omega)
                      rw [h2, h3]; omega
                omega
            calc
              d + (q - 1 - c pstar) * (n - r)
                  ≤ (d' + 1) + (q - 1 - c pstar) * (n - r) := Nat.add_le_add_right hstep_d _
              _ = d' + (q - 1 - c pstar) * (n - r) + 1 := Nat.add_right_comm d' 1 _
        simp only [List.length_cons]
        omega
  -- Apply `hmin_bound` to a minimal-length word achieving `A.resetThreshold`.
  rw [Automaton.resetThreshold_eq]
  rcases exists_mem_minimalIdeal_genLength_eq A.gens A.transitionMonoid with
    ⟨w, hw_ideal, hlen_w⟩
  rw [← hlen_w]
  rcases mem_minimalIdeal_iff.1 hw_ideal with ⟨hw_mem, hw_rk⟩
  rw [← Automaton.rank_eq, hArk] at hw_rk
  have hw_cl : w ∈ Submonoid.closure A.gens := (Automaton.transitionMonoid_eq A) ▸ hw_mem
  rcases exists_list_prod_of_mem_closure hw_cl with ⟨l, hllen, hl, hprod⟩
  rw [← hllen]
  have hcong : ∀ v ∈ A.transitionMonoid, ∀ s t : Fin n,
      s.1 % r = t.1 % r → (v s).1 % r = (v t).1 % r := by
    intro v hv
    rw [Automaton.transitionMonoid_eq] at hv
    refine Submonoid.closure_induction
      (motive := fun v _ ↦ ∀ s t : Fin n, s.1 % r = t.1 % r → (v s).1 % r = (v t).1 % r)
      ?_ ?_ ?_ hv
    · intro x hx s t hst
      rw [cyclicRankAutomaton_gens] at hx
      rcases (by simpa using hx : x = f ∨ x = permToEndHom g) with rfl | rfl
      · have hfmod : ∀ z : Fin n, (f z).1 % r = z.1 % r := by
          intro z
          dsimp only [f]
          rw [cyclicMerge_apply]
          split_ifs with hz0
          · simp [hz0]
          · rfl
        rw [hfmod s, hfmod t, hst]
      · rw [permToEndHom_apply, permToEndHom_apply, cyclicShift_apply, cyclicShift_apply]
        change (s.1 + 1) % n % r = (t.1 + 1) % n % r
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
          Nat.add_mod, hst, ← Nat.add_mod]
    · intro s t hst; exact hst
    · intro a b _ _ iha ihb s t hst
      exact iha (b s) (b t) (ihb s t hst)
  have hhit_coset : ∀ v ∈ A.transitionMonoid, ∀ j : Fin r, ∃ s : Fin n, (v s).1 % r = j.1 := by
    intro v hv
    rw [Automaton.transitionMonoid_eq] at hv
    refine Submonoid.closure_induction
      (motive := fun v _ ↦ ∀ j : Fin r, ∃ s : Fin n, (v s).1 % r = j.1)
      ?_ ?_ ?_ hv
    · intro x hx j
      rw [cyclicRankAutomaton_gens] at hx
      rcases (by simpa using hx : x = f ∨ x = permToEndHom g) with rfl | rfl
      · refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [f]
        rw [cyclicMerge_apply]
        split_ifs with hj0
        · dsimp at hj0
          simp [hj0.symm]
        · exact Nat.mod_eq_of_lt j.2
      · refine ⟨g⁻¹ ⟨j.1, by omega⟩, ?_⟩
        rw [permToEndHom_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        exact Nat.mod_eq_of_lt j.2
    · intro j
      exact ⟨⟨j.1, by omega⟩, Nat.mod_eq_of_lt j.2⟩
    · intro u v hu _ ihu ihv j
      rcases ihu j with ⟨t, ht⟩
      rcases ihv ⟨t.1 % r, Nat.mod_lt _ hr⟩ with ⟨s, hs⟩
      exact ⟨s, (hcong u (Automaton.transitionMonoid_eq A ▸ hu) (v s) t hs).trans ht⟩
  let T : Set (Fin n) := mapImage w
  have hT_card : T.ncard = r := by rw [← mapRank_eq_ncard_mapImage, hw_rk]
  have hex_a : ∀ p : Fin r, ∃ t ∈ T, t.1 % r = p.1 := by
    intro p
    rcases hhit_coset w hw_mem p with ⟨s, hs⟩
    exact ⟨w s, mem_mapImage_iff.2 ⟨s, rfl⟩, hs⟩
  choose a ha_mem ha_mod using hex_a
  have hdist : ∀ p₁ p₂, (a p₁).1 % r = (a p₂).1 % r → p₁ = p₂ := by
    intro p₁ p₂ h
    exact Fin.ext ((ha_mod p₁).symm.trans (h.trans (ha_mod p₂)))
  have hT_eq : T = ⋃ p : Fin r, cosetArc n r hn (a p) 1 := by
    have hsub : (⋃ p : Fin r, cosetArc n r hn (a p) 1) ⊆ T := by
      rw [Set.iUnion_subset_iff]
      intro p s hs
      rcases hs with ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simpa using ha_mem p
    have hcard_lhs : (⋃ p : Fin r, cosetArc n r hn (a p) 1).ncard = r := by
      have hrange : (⋃ p : Fin r, cosetArc n r hn (a p) 1) = Set.range a := by
        ext s
        simp only [Set.mem_iUnion, Set.mem_range, cosetArc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨p, m, hm, rfl⟩
          have hm0 : m = 0 := by omega
          subst hm0
          exact ⟨p, by simp⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p, 0, by omega, by simp⟩
      rw [hrange]
      have hinj : Function.Injective a := fun p₁ p₂ h ↦
        hdist p₁ p₂ (congrArg (fun s : Fin n ↦ s.1 % r) h)
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hT_card, hcard_lhs]) (Set.toFinite T)).symm
  have hl_pre : l.prod ⁻¹' T = Set.univ := by
    rw [hprod]
    ext s
    simp only [Set.mem_univ, iff_true]
    exact mem_mapImage_iff.2 ⟨s, rfl⟩
  have hl_min : ∀ l' : List (Function.End (Fin n)), (∀ x ∈ l', x ∈ A.gens) →
      l'.prod ⁻¹' T = Set.univ → l.length ≤ l'.length := by
    intro l' hl' hpre'
    have hsub_T : mapImage l'.prod ⊆ T := by
      intro s hs
      rcases mem_mapImage_iff.1 hs with ⟨t, rfl⟩
      have : t ∈ l'.prod ⁻¹' T := by rw [hpre']; trivial
      exact this
    have hrk_le : mapRank l'.prod ≤ r := by
      rw [mapRank_eq_ncard_mapImage, ← hT_card]
      exact Set.ncard_le_ncard hsub_T (Set.toFinite T)
    have hl'_mem : l'.prod ∈ A.transitionMonoid := by
      rw [Automaton.transitionMonoid_eq]
      exact (Submonoid.closure A.gens).list_prod_mem fun x hx ↦ Submonoid.subset_closure (hl' x hx)
    have hrk_ge : r ≤ mapRank l'.prod := by
      rw [← hArk, Automaton.rank_eq]
      exact monoidRank_le hl'_mem
    have hl'_ideal : l'.prod ∈ minimalIdeal A.transitionMonoid :=
      mem_minimalIdeal_iff.2 ⟨hl'_mem, by rw [← Automaton.rank_eq, hArk]; omega⟩
    have hrt_le : rankThresholdOf A.gens A.transitionMonoid ≤ l'.length :=
      (rankThresholdOf_le hl'_ideal).trans (genLength_le_of_list_prod hl' rfl)
    omega
  let pstar : Fin r := ⟨r - 1, by omega⟩
  have hbound := hmin_bound l T a (fun _ ↦ 1) pstar hl hl_pre hl_min
    (fun _ ↦ ⟨le_rfl, by omega⟩) hdist hT_eq
  have hsum_val : ∑ _p : Fin r, (q - 1) = r * (q - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnr_eq : n = (q - 1) * r + r := by
    rw [← hqr, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hdist_ge : r - 1 ≤ ((a pstar).1 + n - r) % n := by
    have hmod_r : ((a pstar).1 + n - r) % n % r = r - 1 := by
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have hrewrite : (a pstar).1 + n - r = (a pstar).1 + (q - 1) * r := by omega
      rw [hrewrite, Nat.add_mul_mod_self_right, ha_mod pstar]
    exact Nat.le_trans (by rw [← hmod_r]) (Nat.mod_le _ r)
  have hpot_ge : (r - 1) + (q - 2) * (n - r) ≤ tokenPotential n r q (a pstar) 1 := by
    dsimp [tokenPotential]
    have hne : (1 : ℕ) ≠ q := by omega
    simp only [hne, ↓reduceIte]
    have hsub : q - 1 - 1 = q - 2 := by omega
    rw [hsub]
    omega
  have halg : r * (q - 1) + ((r - 1) + (q - 2) * (n - r)) = r * (q - 1) ^ 2 + (r - 1) := by
    have hnr : n - r = r * (q - 1) := by
      have : n - r = (q - 1) * r := by omega
      rw [this, Nat.mul_comm]
    rw [hnr]
    zify [hq2, hr, show 1 ≤ q by omega]
    ring
  rw [hsum_val] at hbound
  omega

/-- Exact rank and reset threshold of `cyclicRankAutomaton n r`:
`A.rank = r` and `A.resetThreshold = r * (n / r - 1)^2 + (r - 1)`. -/
theorem cyclicRankAutomaton_rank_and_resetThreshold (n r : ℕ) (hr : 1 ≤ r) (hdvd : r ∣ n)
    (h2r : 2 * r ≤ n) :
    let A := cyclicRankAutomaton n r hr hdvd h2r
    A.rank = r ∧ A.resetThreshold = r * (n / r - 1) ^ 2 + (r - 1) := by
  have hup := cyclicRankAutomaton_upper n r hr hdvd h2r
  have hlo := cyclicRankAutomaton_lower n r hr hdvd h2r
  exact ⟨hup.1, le_antisymm hup.2 hlo⟩

/-- The classical `n`-state synchronizing Černý automaton (`r = 1`). -/
def cernyAutomaton (n : ℕ) (hn : 2 ≤ n) : Automaton (Fin n) :=
  cyclicRankAutomaton n 1 le_rfl (one_dvd n) (by omega)

/-- The classical `n`-state Černý automaton is Černý type. -/
theorem cernyAutomaton_isCernyType (n : ℕ) (hn : 2 ≤ n) :
    IsCernyType (cernyAutomaton n hn).transitionMonoid :=
  cyclicRankAutomaton_isCernyType n 1 le_rfl (one_dvd n) (by omega)

/-- The classical `n`-state Černý automaton is synchronizing and has exact reset threshold
`(n - 1)^2` (Černý 1964, cited at `paper.md:386`). -/
theorem cernyAutomaton_sync_and_resetThreshold (n : ℕ) (hn : 2 ≤ n) :
    (cernyAutomaton n hn).IsSynchronizing ∧
      (cernyAutomaton n hn).resetThreshold = (n - 1) ^ 2 := by
  have h := cyclicRankAutomaton_rank_and_resetThreshold n 1 le_rfl (one_dvd n) (by omega)
  refine ⟨?_, ?_⟩
  · rw [Automaton.isSynchronizing_iff, isSynchronizing_iff, ← Automaton.rank_eq]
    exact h.1
  · simpa [cernyAutomaton] using h.2

/-- The generalized Černý function `C_r(n)` (`paper.md:515`): the maximum rank threshold `rt(M)`
over all Černý type monoids `M` on `Fin n` with `monoidRank M = r`. -/
noncomputable def cernyFunction (r n : ℕ) : ℕ :=
  sSup { t : ℕ | ∃ M : Submonoid (Function.End (Fin n)),
    IsCernyType M ∧ monoidRank M = r ∧ monoidRankThreshold M = t }

/-- The synchronizing Černý function `C_1(n)` (`paper.md:383`, Eq. (25)): the maximum reset
threshold over all synchronizing Černý type monoids on `n` states. -/
noncomputable def cernyFunctionOne (n : ℕ) : ℕ :=
  cernyFunction 1 n

/-- The set of rank thresholds defining `cernyFunction r n` is finite and hence bounded above. -/
theorem cernyFunction_bddAbove (r n : ℕ) :
    BddAbove { t : ℕ | ∃ M : Submonoid (Function.End (Fin n)),
      IsCernyType M ∧ monoidRank M = r ∧ monoidRankThreshold M = t } := by
  have hfin_end : Finite (Function.End (Fin n)) := inferInstanceAs (Finite (Fin n → Fin n))
  have hfin_sub : Finite (Submonoid (Function.End (Fin n))) :=
    Finite.of_injective
      (fun M : Submonoid (Function.End (Fin n)) ↦ (M : Set (Function.End (Fin n))))
      (fun _ _ h ↦ SetLike.coe_injective h)
  have hsub : { t : ℕ | ∃ M : Submonoid (Function.End (Fin n)),
      IsCernyType M ∧ monoidRank M = r ∧ monoidRankThreshold M = t } ⊆
      Set.range (monoidRankThreshold (S := Fin n)) := by
    rintro t ⟨M, _, _, rfl⟩
    exact ⟨M, rfl⟩
  exact ((Set.finite_range _).subset hsub).bddAbove

/-- Any Černý type monoid `M` on `Fin n` of rank `r` satisfies `rt(M) ≤ C_r(n)`. -/
theorem monoidRankThreshold_le_cernyFunction {r n : ℕ} {M : Submonoid (Function.End (Fin n))}
    (hM : IsCernyType M) (hrk : monoidRank M = r) :
    monoidRankThreshold M ≤ cernyFunction r n :=
  le_csSup (cernyFunction_bddAbove r n) ⟨M, hM, hrk, rfl⟩

/-- If every Černý type monoid `M` on `Fin n` of rank `r` has `rt(M) ≤ b`, then `C_r(n) ≤ b`. -/
theorem cernyFunction_le {r n b : ℕ}
    (h : ∀ M : Submonoid (Function.End (Fin n)),
      IsCernyType M → monoidRank M = r → monoidRankThreshold M ≤ b) :
    cernyFunction r n ≤ b := by
  apply csSup_le'
  rintro t ⟨M, hM, hrk, rfl⟩
  exact h M hM hrk

/-- **Corollary 4.10** (`paper.md:388`): For every `n ≥ 2`, `C_1(n) = (n - 1)^2`. -/
theorem cernyFunctionOne_eq {n : ℕ} (hn : 2 ≤ n) :
    cernyFunctionOne n = (n - 1) ^ 2 := by
  apply le_antisymm
  · apply csSup_le'
    rintro t ⟨M, hCT, hrk, rfl⟩
    rcases isCernyType_iff.1 hCT with ⟨f, G, hf, hG, rfl⟩
    have hcyc : G = cernySubgroup hf hG :=
      (isSynchronizing_cernyTypeMonoid_iff hf hG).1 (isSynchronizing_iff.2 hrk)
    have hle := cernyType_sync_monoidRankThreshold_le hf hG hcyc
    simpa [Nat.card_fin] using hle
  · have hA := cernyAutomaton_sync_and_resetThreshold n hn
    have hCT : IsCernyType (cernyAutomaton n hn).transitionMonoid :=
      cyclicRankAutomaton_isCernyType n 1 le_rfl (one_dvd n) (by omega)
    have hArk : monoidRank (cernyAutomaton n hn).transitionMonoid = 1 :=
      isSynchronizing_iff.1 ((Automaton.isSynchronizing_iff _).1 hA.1)
    calc
      (n - 1) ^ 2 = (cernyAutomaton n hn).resetThreshold := hA.2.symm
      _ ≤ monoidRankThreshold (cernyAutomaton n hn).transitionMonoid :=
        automaton_resetThreshold_le_monoidRankThreshold (cernyAutomaton n hn)
      _ ≤ cernyFunctionOne n := monoidRankThreshold_le_cernyFunction hCT hArk

/-- **Lower bound on `C_r(n)`** (`paper.md:519`): For every `r ≥ 1`, `r ∣ n`, and `2 * r ≤ n`,
`(n - r)^2 / r + (r - 1) ≤ C_r(n)` (proved unconditionally via `cyclicRankAutomaton n r`,
avoiding the paper's refuted Eq. (38)). -/
theorem cernyFunction_lower_bound {n r : ℕ} (hr : 1 ≤ r) (hdvd : r ∣ n) (h2r : 2 * r ≤ n) :
    (n - r) ^ 2 / r + (r - 1) ≤ cernyFunction r n := by
  have hA := cyclicRankAutomaton_rank_and_resetThreshold n r hr hdvd h2r
  have hCT : IsCernyType (cyclicRankAutomaton n r hr hdvd h2r).transitionMonoid :=
    cyclicRankAutomaton_isCernyType n r hr hdvd h2r
  have hArk : monoidRank (cyclicRankAutomaton n r hr hdvd h2r).transitionMonoid = r := by
    rw [← Automaton.rank_eq]
    exact hA.1
  have hdiv : (n - r) ^ 2 / r = r * (n / r - 1) ^ 2 := by
    set q := n / r
    obtain ⟨(hqr : q * r = n), (hq2 : 2 ≤ q)⟩ := cyclicRank_div_params hr hdvd h2r
    have hnr : (n - r) ^ 2 = r * (r * (q - 1) ^ 2) := by
      rw [← hqr]
      zify [hq2, show 1 ≤ q by omega, show r ≤ q * r by omega]
      ring
    rw [hnr, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  calc
    r * (n / r - 1) ^ 2 + (r - 1) =
        (cyclicRankAutomaton n r hr hdvd h2r).resetThreshold := hA.2.symm
    _ ≤ monoidRankThreshold (cyclicRankAutomaton n r hr hdvd h2r).transitionMonoid :=
      automaton_resetThreshold_le_monoidRankThreshold _
    _ ≤ cernyFunction r n := monoidRankThreshold_le_cernyFunction hCT hArk

end CyclicRankAutomaton

end Papers.arxiv_2501_19166

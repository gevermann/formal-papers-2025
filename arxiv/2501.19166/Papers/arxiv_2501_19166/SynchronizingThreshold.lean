module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2501_19166.CernyType

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 Synchronizing Černý Type Thresholds (Lemma 4.6 – Theorem 4.9)

This module formalizes the synchronizing threshold results of Section 4 of Igor Rystsov,
*"Černý type automata and rank conjecture"* (`arXiv:2501.19166`,
`paper.md`): the powers of `f y f` (Lemma 4.6), the synchronizing
threshold for `{x} ∪ Y` with `x = (f y f)^k` (Theorem 4.7), the characterization of simple
singular generators in any generating set of a Černý type monoid (Lemma 4.8), and the
synchronizing monoid reset threshold bound `rt(M) ≤ (n - 1)^2` (Theorem 4.9).

## Main results

- `fyf_pow_apply_orbit` (Eq. (18)): explicit action of `(f * y * f)^k` on the `⟨y⟩`-orbit of
  `d_f` (and `fyf_pow_apply_not_orbit` outside that orbit).
- `fyf_pow_mul_pred` and `fyf_pow_mul_pred_add` (Lemma 4.6).
- `cernyType_fyf_pow_sync_and_rt_le` (Theorem 4.7).
- `exists_simpleSingular_gen_of_cernyType` (Lemma 4.8).
- `cernyType_sync_monoidRankThreshold_le` (Theorem 4.9).
-/

public section

namespace Papers.arxiv_2501_19166

section FYFOrbitAndPowers

variable {S : Type*}

/-- The order of the canonical generator `y = cernyGen hf hG` is at least `2`. -/
theorem orderOf_cernyGen_ge_two [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    2 ≤ orderOf (cernyGen hf hG) := by
  have hfin : IsOfFinOrder (cernyGen hf hG) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf (cernyGen hf hG) := hfin.orderOf_pos
  have hne1 : orderOf (cernyGen hf hG) ≠ 1 := by
    intro h1
    exact cernyGen_ne_one hf hG (orderOf_eq_one_iff.1 h1)
  omega

/-- Distinct natural powers `< orderOf y` of `y = cernyGen hf hG` map any state to distinct
states. -/
theorem cernyGen_pow_apply_injective {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (s : S) {i j : ℕ} (hi : i < orderOf (cernyGen hf hG))
    (hj : j < orderOf (cernyGen hf hG))
    (heq : ((cernyGen hf hG) ^ i) s = ((cernyGen hf hG) ^ j) s) :
    i = j := by
  set y := cernyGen hf hG
  have hyi : y ^ i ∈ G := G.pow_mem (cernyGen_mem hf hG) i
  have hyj : y ^ j ∈ G := G.pow_mem (cernyGen_mem hf hG) j
  have hpow : y ^ i = y ^ j := hG.eq_of_apply_eq hyi hyj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : y ^ (j - i) = 1 := by
      have : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt), mul_one, hpow]
      exact mul_left_cancel this
    have hdvd : orderOf y ∣ j - i := orderOf_dvd_of_pow_eq_one hsub
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hsub : y ^ (i - j) = 1 := by
      have : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt), mul_one, hpow]
      exact mul_left_cancel this
    have hdvd : orderOf y ∣ i - j := orderOf_dvd_of_pow_eq_one hsub
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- In the `⟨y⟩`-orbit of `duplicateState hf`, the `(orderOf y - 1)`-th power of `y` hits
`excludedState hf`. -/
theorem cernyGen_pow_pred_apply_duplicateState [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    ((cernyGen hf hG) ^ (orderOf (cernyGen hf hG) - 1)) (duplicateState hf) =
      excludedState hf := by
  set y := cernyGen hf hG
  have h2 : 2 ≤ orderOf y := orderOf_cernyGen_ge_two hf hG
  apply y.injective
  rw [cernyGen_apply_excludedState hf hG]
  have hstep : y ((y ^ (orderOf y - 1)) (duplicateState hf)) =
      (y ^ orderOf y) (duplicateState hf) := by
    have hexp : orderOf y = (orderOf y - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ', Equiv.Perm.mul_apply]
  rw [hstep, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- A power `(y ^ i) d_f` with `i < orderOf y` equals `e_f` iff `i = orderOf y - 1`. -/
theorem cernyGen_pow_apply_duplicateState_eq_excludedState_iff [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {i : ℕ} (hi : i < orderOf (cernyGen hf hG)) :
    ((cernyGen hf hG) ^ i) (duplicateState hf) = excludedState hf ↔
      i = orderOf (cernyGen hf hG) - 1 := by
  have h2 : 2 ≤ orderOf (cernyGen hf hG) := orderOf_cernyGen_ge_two hf hG
  constructor
  · intro heq
    exact cernyGen_pow_apply_injective hf hG (duplicateState hf) hi (by omega)
      (heq.trans (cernyGen_pow_pred_apply_duplicateState hf hG).symm)
  · rintro rfl
    exact cernyGen_pow_pred_apply_duplicateState hf hG

/-- Explicit action of `f * y * f` on the `⟨y⟩`-orbit of `d_f` (single step of Eq. (18)). -/
theorem fyf_apply_orbit_step [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {i : ℕ} (hi : i < orderOf (cernyGen hf hG)) :
    (f * permToEndHom (cernyGen hf hG) * f) (((cernyGen hf hG) ^ i) (duplicateState hf)) =
      ((cernyGen hf hG) ^ ((i + 1) % (orderOf (cernyGen hf hG) - 1))) (duplicateState hf) := by
  set y := cernyGen hf hG
  set q := orderOf y
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  rw [end_mul_apply, end_mul_apply, permToEndHom_apply]
  by_cases hi_end : i = q - 1
  · subst hi_end
    rw [cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf]
    have hmod : (q - 1 + 1) % (q - 1) = 1 % (q - 1) := by
      have : q - 1 + 1 = 1 + (q - 1) := by omega
      rw [this, Nat.add_mod_right]
    rw [hmod]
    by_cases hqeq : q = 2
    · have hyd : y (duplicateState hf) = excludedState hf := by
        have h := cernyGen_pow_pred_apply_duplicateState hf hG
        have h1 : orderOf y - 1 = 1 := by omega
        rw [h1, pow_one] at h
        exact h
      have hm0 : 1 % (q - 1) = 0 := by rw [hqeq]
      rw [hyd, apply_excludedState hf, hm0, pow_zero, Equiv.Perm.one_apply]
    · have hne : y (duplicateState hf) ≠ excludedState hf := by
        have h1 : 1 < q := by omega
        have hiff := cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG h1
        rw [pow_one] at hiff
        intro heq
        have h := hiff.1 heq
        change 1 = q - 1 at h
        omega
      have hm1 : 1 % (q - 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [apply_eq_self_of_ne_excludedState hf hne, hm1, pow_one]
  · have hne_e : (y ^ i) (duplicateState hf) ≠ excludedState hf := by
      intro heq
      exact hi_end ((cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG hi).1 heq)
    rw [apply_eq_self_of_ne_excludedState hf hne_e]
    have hstep : y ((y ^ i) (duplicateState hf)) = (y ^ (i + 1)) (duplicateState hf) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep]
    by_cases hi_prev : i + 1 = q - 1
    · rw [hi_prev, cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf,
        Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
    · have hlt : i + 1 < q - 1 := by omega
      have hne_next : (y ^ (i + 1)) (duplicateState hf) ≠ excludedState hf := by
        intro heq
        have h := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG
          (by omega : i + 1 < q)).1 heq
        change i + 1 = q - 1 at h
        omega
      rw [apply_eq_self_of_ne_excludedState hf hne_next, Nat.mod_eq_of_lt hlt]

/-- **Eq. (18)** (`paper.md:261`, generalized to the `⟨y⟩`-orbit of `d_f`): for every `k ≥ 1` and
`i < orderOf y`, `((f * y * f) ^ k) ((y ^ i) d_f) = (y ^ ((i + k) % (orderOf y - 1))) d_f`. -/
theorem fyf_pow_apply_orbit [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {k : ℕ} (hk : 1 ≤ k) {i : ℕ} (hi : i < orderOf (cernyGen hf hG)) :
    ((f * permToEndHom (cernyGen hf hG) * f) ^ k) (((cernyGen hf hG) ^ i) (duplicateState hf)) =
      ((cernyGen hf hG) ^ ((i + k) % (orderOf (cernyGen hf hG) - 1))) (duplicateState hf) := by
  set y := cernyGen hf hG
  set q := orderOf y
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one]
      exact fyf_apply_orbit_step hf hG hi
    | succ m' =>
      have hih := ih (by omega)
      rw [pow_succ', end_mul_apply, hih]
      have hlt : (i + (m' + 1)) % (q - 1) < q :=
        lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      rw [fyf_apply_orbit_step hf hG hlt]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Outside the `⟨y⟩`-orbit of `d_f`, `f * y * f` acts simply as `y`. -/
theorem fyf_pow_apply_not_orbit [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (k : ℕ) {s : S}
    (hs : ∀ i : ℕ, i < orderOf (cernyGen hf hG) → ((cernyGen hf hG) ^ i) (duplicateState hf) ≠ s) :
    ((f * permToEndHom (cernyGen hf hG) * f) ^ k) s = ((cernyGen hf hG) ^ k) s := by
  set y := cernyGen hf hG
  set q := orderOf y
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hnot_orbit : ∀ m : ℕ, ∀ i < q, (y ^ i) (duplicateState hf) ≠ (y ^ m) s := by
    intro m i hi heq
    have hinv : (y ^ (m % q)) s = (y ^ m) s := by
      have : y ^ m = y ^ (m % q) := pow_eq_pow_mod m (pow_orderOf_eq_one y)
      rw [this]
    have hshift : (y ^ ((i + (q - m % q)) % q)) (duplicateState hf) = s := by
      have hpow_mod : y ^ ((i + (q - m % q)) % q) = y ^ (i + (q - m % q)) :=
        (pow_eq_pow_mod _ (pow_orderOf_eq_one y)).symm
      rw [hpow_mod, show i + (q - m % q) = (q - m % q) + i by omega, pow_add,
        Equiv.Perm.mul_apply, heq, ← hinv, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m (by omega))),
        pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact hs ((i + (q - m % q)) % q) (Nat.mod_lt _ (by omega)) hshift
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', end_mul_apply, end_mul_apply, end_mul_apply, permToEndHom_apply, ih]
    have hne1 : (y ^ m) s ≠ excludedState hf := by
      intro h1
      exact hnot_orbit m (q - 1) (by omega)
        ((cernyGen_pow_pred_apply_duplicateState hf hG).trans h1.symm)
    rw [apply_eq_self_of_ne_excludedState hf hne1]
    have hstep : y ((y ^ m) s) = (y ^ (m + 1)) s := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep]
    have hne2 : (y ^ (m + 1)) s ≠ excludedState hf := by
      intro h2
      exact hnot_orbit (m + 1) (q - 1) (by omega)
        ((cernyGen_pow_pred_apply_duplicateState hf hG).trans h2.symm)
    exact apply_eq_self_of_ne_excludedState hf hne2

/-- When `G = ⟨y⟩`, `orderOf (cernyGen hf hG) = Nat.card S`. -/
theorem orderOf_cernyGen_eq_card {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) :
    orderOf (cernyGen hf hG) = Nat.card S := by
  have : Nonempty S := ⟨excludedState hf⟩
  rw [← Nat.card_zpowers, ← cernySubgroup_eq hf hG, ← hcyc, hG.card_eq]

/-- Every state in a cyclic Černý type monoid `G = ⟨y⟩` equals `(y ^ i) d_f` for a unique
`i < Nat.card S`. -/
theorem exists_lt_card_cernyGen_pow_eq [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) (s : S) :
    ∃ i < Nat.card S, ((cernyGen hf hG) ^ i) (duplicateState hf) = s := by
  have : Nonempty S := ⟨excludedState hf⟩
  set y := cernyGen hf hG
  have hord : orderOf y = Nat.card S := orderOf_cernyGen_eq_card hf hG hcyc
  have hord_pos : 0 < orderOf y := by
    have h2 : 2 ≤ orderOf y := orderOf_cernyGen_ge_two hf hG
    omega
  rcases hG.transitive (duplicateState hf) s with ⟨g, hg, hgs⟩
  rw [hcyc, cernySubgroup_eq] at hg
  rcases Subgroup.mem_zpowers_iff.1 hg with ⟨m, rfl⟩
  let i : ℕ := (m % (orderOf y : ℤ)).toNat
  have hi_lt : i < Nat.card S := by
    have hnonneg : 0 ≤ m % (orderOf y : ℤ) := Int.emod_nonneg m (by omega)
    have hlt_z : m % (orderOf y : ℤ) < (orderOf y : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega
  have hpow : y ^ m = y ^ i := by
    have hi_z : (i : ℤ) = m % (orderOf y : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    rw [← zpow_natCast, hi_z, zpow_mod_orderOf]
  exact ⟨i, hi_lt, by rw [← hpow]; exact hgs⟩

/-- **Lemma 4.6 (Part 1)** (`paper.md:252`): In a synchronizing Černý type monoid with `n` states
(`G = ⟨y⟩`), `(f * y * f) ^ (m * (n - 1)) = f` for all `m ≥ 1`. -/
theorem fyf_pow_mul_pred [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) {m : ℕ} (hm : 1 ≤ m) :
    (f * permToEndHom (cernyGen hf hG) * f) ^ (m * (Nat.card S - 1)) = f := by
  set y := cernyGen hf hG
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  have hord : orderOf y = Nat.card S := orderOf_cernyGen_eq_card hf hG hcyc
  have hk_pos : 1 ≤ m * (Nat.card S - 1) := Nat.mul_pos hm (by omega)
  funext s
  rcases exists_lt_card_cernyGen_pow_eq hf hG hcyc s with ⟨i, hi, rfl⟩
  rw [fyf_pow_apply_orbit hf hG hk_pos (hord.symm ▸ hi), hord, Nat.add_mul_mod_self_right]
  by_cases hi_end : i = Nat.card S - 1
  · subst hi_end
    rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← hord,
      cernyGen_pow_pred_apply_duplicateState hf hG, apply_excludedState hf]
  · have hlt : i < Nat.card S - 1 := by omega
    have hne : (y ^ i) (duplicateState hf) ≠ excludedState hf := by
      intro heq
      have h := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG
        (hord.symm ▸ hi)).1 heq
      change i = orderOf y - 1 at h
      omega
    rw [Nat.mod_eq_of_lt hlt, apply_eq_self_of_ne_excludedState hf hne]

/-- **Lemma 4.6 (Part 2)** (`paper.md:252`): In a synchronizing Černý type monoid with `n` states
(`G = ⟨y⟩`), `(f * y * f) ^ (m * (n - 1) + k) = (f * y * f) ^ k` for all `m ≥ 1` and `k ≥ 1`
(in particular for `1 ≤ k ≤ n - 2`). -/
theorem fyf_pow_mul_pred_add [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (f * permToEndHom (cernyGen hf hG) * f) ^ (m * (Nat.card S - 1) + k) =
      (f * permToEndHom (cernyGen hf hG) * f) ^ k := by
  rw [pow_add, fyf_pow_mul_pred hf hG hcyc hm]
  rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
  rw [Nat.add_comm 1 r, pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, hf.mul_self]

/-- For every `k ≥ 1`, `(f * y * f) ^ k` has coimage `{e_f}` and hence is simple singular. -/
theorem mapCoimage_fyf_pow [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {k : ℕ} (hk : 1 ≤ k) :
    mapCoimage ((f * permToEndHom (cernyGen hf hG) * f) ^ k) = {excludedState hf} := by
  set y := cernyGen hf hG
  set q := orderOf y
  have hq2 : 2 ≤ q := orderOf_cernyGen_ge_two hf hG
  have hpow_ne : ∀ s, ((f * permToEndHom y * f) ^ k) s ≠ excludedState hf := by
    intro s
    rcases Nat.exists_eq_add_of_le hk with ⟨r, rfl⟩
    rw [Nat.add_comm 1 r, pow_succ', mul_assoc, mul_assoc, end_mul_apply]
    intro heq
    have hmem : excludedState hf ∈ mapImage f :=
      mem_mapImage_iff.2 ⟨_, heq⟩
    exact (mem_mapCoimage_iff.1 (by rw [mapCoimage_simpleIdempotent hf]; exact rfl)) hmem
  ext s
  rw [mem_mapCoimage_iff, Set.mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hne
    apply hnot
    rw [mem_mapImage_iff]
    by_cases horb : ∃ i < q, (y ^ i) (duplicateState hf) = s
    · rcases horb with ⟨i, hi, rfl⟩
      have hi_lt : i < q - 1 := by
        by_contra hge
        have : i = q - 1 := by omega
        subst this
        exact hne (cernyGen_pow_pred_apply_duplicateState hf hG)
      let j : ℕ := (i + (q - 1) - k % (q - 1)) % (q - 1)
      have hj_lt : j < q := lt_trans (Nat.mod_lt _ (by omega)) (by omega)
      refine ⟨(y ^ j) (duplicateState hf), ?_⟩
      rw [fyf_pow_apply_orbit hf hG hk hj_lt]
      congr 1
      have hmod1 : (j + k) % (q - 1) = (i + (q - 1) - k % (q - 1) + k % (q - 1)) % (q - 1) := by
        dsimp [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod1, Nat.sub_add_cancel (by have := Nat.mod_lt k (by omega : 0 < q - 1); omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    · push Not at horb
      have hnot_pre : ∀ i < q, (y ^ i) (duplicateState hf) ≠ (y ^ (q - k % q)) s := by
        intro i hi heq
        have hback : (y ^ ((i + k % q) % q)) (duplicateState hf) = s := by
          have hpm : y ^ ((i + k % q) % q) = y ^ (i + k % q) :=
            (pow_eq_pow_mod _ (pow_orderOf_eq_one y)).symm
          rw [hpm, show i + k % q = k % q + i by omega, pow_add, Equiv.Perm.mul_apply, heq,
            ← Equiv.Perm.mul_apply, ← pow_add,
            Nat.add_sub_cancel' (Nat.le_of_lt (Nat.mod_lt k (by omega))),
            pow_orderOf_eq_one, Equiv.Perm.one_apply]
        exact horb ((i + k % q) % q) (Nat.mod_lt _ (by omega)) hback
      refine ⟨(y ^ (q - k % q)) s, ?_⟩
      rw [fyf_pow_apply_not_orbit hf hG k hnot_pre, ← Equiv.Perm.mul_apply, ← pow_add,
        pow_eq_pow_mod (k + (q - k % q)) (pow_orderOf_eq_one y)]
      have hdiv : (k + (q - k % q)) % q = 0 := by
        have hklt : k % q < q := Nat.mod_lt k (by omega)
        have h1 : k + (q - k % q) = (k / q + 1) * q := by
          have hdivmod : q * (k / q) + k % q = k := Nat.div_add_mod k q
          zify [Nat.le_of_lt hklt]
          linarith
        rw [h1, Nat.mul_mod_left]
      rw [hdiv, pow_zero, Equiv.Perm.one_apply]
  · rintro rfl hmem
    rcases mem_mapImage_iff.1 hmem with ⟨t, ht⟩
    exact hpow_ne t ht

/-- For every `k ≥ 1`, `(f * y * f) ^ k` is a simple singular map. -/
theorem fyf_pow_isSimpleSingular [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    {k : ℕ} (hk : 1 ≤ k) :
    IsSimpleSingular ((f * permToEndHom (cernyGen hf hG) * f) ^ k) := by
  rw [isSimpleSingular_iff, mapCorank_eq_ncard_mapCoimage, mapCoimage_fyf_pow hf hG hk,
    Set.ncard_singleton]

end FYFOrbitAndPowers

section Theorem47

variable {S : Type*}

/-- Image of the first-stage interval `{ (y ^ i) d_f | 0 ≤ i ≤ m }` under `x * y^(n - 1 - k)`
(Eq. (19), `paper.md:277`). -/
private theorem fyf_stage1_step [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) {k m : ℕ} (hk1 : 1 ≤ k) (hm1 : k + 1 ≤ m)
    (hm2 : m ≤ Nat.card S - 2) :
    let y := cernyGen hf hG
    let n := Nat.card S
    let x := (f * permToEndHom y * f) ^ k
    (x * permToEndHom (y ^ (n - 1 - k))) ''
        { s : S | ∃ i ≤ m, (y ^ i) (duplicateState hf) = s } =
      { s : S | ∃ i ≤ m - 1, (y ^ i) (duplicateState hf) = s } := by
  intro y n x
  have hord : orderOf y = n := orderOf_cernyGen_eq_card hf hG hcyc
  have hstep_apply : ∀ i ≤ m,
      (x * permToEndHom (y ^ (n - 1 - k))) ((y ^ i) (duplicateState hf)) =
        if i ≤ k then (y ^ i) (duplicateState hf)
        else (y ^ (i - 1)) (duplicateState hf) := by
    intro i hi
    rw [end_mul_apply, permToEndHom_apply, ← Equiv.Perm.mul_apply, ← pow_add,
      pow_eq_pow_mod (n - 1 - k + i) (hord ▸ pow_orderOf_eq_one y)]
    dsimp only [x]
    have hmod_lt : (n - 1 - k + i) % n < orderOf y := by
      rw [hord]
      exact Nat.mod_lt _ (by omega)
    rw [fyf_pow_apply_orbit hf hG hk1 hmod_lt, hord]
    split_ifs with hik
    · have hlt : n - 1 - k + i < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : n - 1 - k + i + k = i + (n - 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmodn : (n - 1 - k + i) % n = i - k - 1 := by
        have hdecomp : n - 1 - k + i = (i - k - 1) + n := by omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmodn]
      have hsum : i - k - 1 + k = i - 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
  ext s
  constructor
  · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
    rw [hstep_apply i hi]
    split_ifs with hik
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i - 1, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hik : i ≤ k
    · refine ⟨(y ^ i) (duplicateState hf), ⟨i, by omega, rfl⟩, ?_⟩
      rw [hstep_apply i (by omega)]
      simp [hik]
    · refine ⟨(y ^ (i + 1)) (duplicateState hf), ⟨i + 1, by omega, rfl⟩, ?_⟩
      rw [hstep_apply (i + 1) (by omega)]
      have hnot : ¬ i + 1 ≤ k := by omega
      simp [hnot]

/-- Image of the second-stage interval `{ (y ^ i) d_f | m ≤ i ≤ k }` under `x * y^(n - k)`
(`paper.md:284`). -/
private theorem fyf_stage2_step [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) {k m : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card S - 2)
    (hm : m < k) :
    let y := cernyGen hf hG
    let n := Nat.card S
    let x := (f * permToEndHom y * f) ^ k
    (x * permToEndHom (y ^ (n - k))) ''
        { s : S | ∃ i, m ≤ i ∧ i ≤ k ∧ (y ^ i) (duplicateState hf) = s } =
      { s : S | ∃ i, m + 1 ≤ i ∧ i ≤ k ∧ (y ^ i) (duplicateState hf) = s } := by
  intro y n x
  have hord : orderOf y = n := orderOf_cernyGen_eq_card hf hG hcyc
  have hstep_apply : ∀ i, m ≤ i → i ≤ k →
      (x * permToEndHom (y ^ (n - k))) ((y ^ i) (duplicateState hf)) =
        if i < k then (y ^ (i + 1)) (duplicateState hf)
        else (y ^ k) (duplicateState hf) := by
    intro i _ hik
    rw [end_mul_apply, permToEndHom_apply, ← Equiv.Perm.mul_apply, ← pow_add,
      pow_eq_pow_mod (n - k + i) (hord ▸ pow_orderOf_eq_one y)]
    dsimp only [x]
    have hmod_lt : (n - k + i) % n < orderOf y := by
      rw [hord]
      exact Nat.mod_lt _ (by omega)
    rw [fyf_pow_apply_orbit hf hG hk1 hmod_lt, hord]
    split_ifs with hlt
    · have hlt_n : n - k + i < n := by omega
      rw [Nat.mod_eq_of_lt hlt_n]
      have hsum : n - k + i + k = (i + 1) + (n - 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hieq : i = k := by omega
      subst hieq
      have hsum : n - i + i = n := by omega
      rw [hsum, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  ext s
  constructor
  · rintro ⟨t, ⟨i, hmi, hik, rfl⟩, rfl⟩
    rw [hstep_apply i hmi hik]
    split_ifs with hlt
    · exact ⟨i + 1, by omega, by omega, rfl⟩
    · exact ⟨k, by omega, le_rfl, rfl⟩
  · rintro ⟨i, hmi, hik, rfl⟩
    refine ⟨(y ^ (i - 1)) (duplicateState hf), ⟨i - 1, by omega, by omega, rfl⟩, ?_⟩
    rw [hstep_apply (i - 1) (by omega) (by omega)]
    have hlt : i - 1 < k := by omega
    simp [hlt, show i - 1 + 1 = i by omega]

/-- The explicit synchronizing word `w = (x * y^(n - k))^k * (x * y^(n - 1 - k))^(n - 2 - k) * x`
of Theorem 4.7 (`paper.md:288`, Eq. (20)) has rank `1` when `1 ≤ k ≤ n - 2`. -/
theorem mapRank_fyfSyncWord_eq_one [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card S - 2) :
    let y := cernyGen hf hG
    let n := Nat.card S
    let x := (f * permToEndHom y * f) ^ k
    mapRank ((x * permToEndHom (y ^ (n - k))) ^ k *
      (x * permToEndHom (y ^ (n - 1 - k))) ^ (n - 2 - k) * x) = 1 := by
  intro y n x
  have hord : orderOf y = n := orderOf_cernyGen_eq_card hf hG hcyc
  have him_x : mapImage x = { s : S | ∃ i ≤ n - 2, (y ^ i) (duplicateState hf) = s } := by
    ext s
    constructor
    · intro hs
      have hne : s ≠ excludedState hf := by
        intro hse
        have hco : excludedState hf ∈ mapCoimage x := by
          rw [mapCoimage_fyf_pow hf hG hk1]; exact rfl
        exact (mem_mapCoimage_iff.1 hco) (hse ▸ hs)
      rcases exists_lt_card_cernyGen_pow_eq hf hG hcyc s with ⟨i, hi, rfl⟩
      have hine : i ≠ n - 1 := by
        intro heq
        subst heq
        exact hne (hord ▸ cernyGen_pow_pred_apply_duplicateState hf hG)
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_contra hnot
      have hco : (y ^ i) (duplicateState hf) ∈ mapCoimage x := mem_mapCoimage_iff.2 hnot
      rw [mapCoimage_fyf_pow hf hG hk1, Set.mem_singleton_iff] at hco
      have h := (cernyGen_pow_apply_duplicateState_eq_excludedState_iff hf hG
        (hord.symm ▸ (by omega : i < n))).1 hco
      change i = orderOf y - 1 at h
      omega
  have hstage1 : ∀ t ≤ n - 2 - k,
      mapImage ((x * permToEndHom (y ^ (n - 1 - k))) ^ t * x) =
        { s : S | ∃ i ≤ n - 2 - t, (y ^ i) (duplicateState hf) = s } := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using him_x
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc, mapImage_mul, ih (by omega)]
      have hstep := fyf_stage1_step hf hG hcyc hk1 (m := n - 2 - t) (by omega) (by omega)
      have hsub : n - 2 - t - 1 = n - 2 - (t + 1) := by omega
      rw [hsub] at hstep
      exact hstep
  have him_w1 : mapImage ((x * permToEndHom (y ^ (n - 1 - k))) ^ (n - 2 - k) * x) =
      { s : S | ∃ i, 0 ≤ i ∧ i ≤ k ∧ (y ^ i) (duplicateState hf) = s } := by
    rw [hstage1 (n - 2 - k) le_rfl]
    have : n - 2 - (n - 2 - k) = k := by omega
    rw [this]
    ext s
    simp
  have hstage2 : ∀ t ≤ k,
      mapImage ((x * permToEndHom (y ^ (n - k))) ^ t *
        ((x * permToEndHom (y ^ (n - 1 - k))) ^ (n - 2 - k) * x)) =
        { s : S | ∃ i, t ≤ i ∧ i ≤ k ∧ (y ^ i) (duplicateState hf) = s } := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using him_w1
    | succ t ih =>
      intro ht
      rw [pow_succ', mul_assoc, mapImage_mul, ih (by omega)]
      exact fyf_stage2_step hf hG hcyc hk1 hk2 (by omega)
  have him_w : mapImage ((x * permToEndHom (y ^ (n - k))) ^ k *
      (x * permToEndHom (y ^ (n - 1 - k))) ^ (n - 2 - k) * x) =
      {(y ^ k) (duplicateState hf)} := by
    rw [mul_assoc, hstage2 k le_rfl]
    ext s
    constructor
    · rintro ⟨i, h1, h2, rfl⟩
      have : i = k := by omega
      subst this
      exact rfl
    · intro hs
      rw [Set.mem_singleton_iff.1 hs]
      exact ⟨k, le_rfl, le_rfl, rfl⟩
  rw [mapRank_eq_ncard_mapImage, him_w, Set.ncard_singleton]

/-- **Theorem 4.7** (`paper.md:268`): Let `A = (S, {x} ∪ Y)` be an automaton where
`x = (f * y * f) ^ k` (`k ≥ 1`) and `⟨Y⟩ = G = ⟨y⟩` is the regular cyclic group generated by `y`
satisfying Eq. (10). Then `A` has transition monoid `cernyTypeMonoid f G` (so `A` is a Černý type
synchronizing automaton) and `rt(A) ≤ (n - 1)^2`. -/
theorem cernyType_fyf_pow_sync_and_rt_le [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {Y : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG)
    (hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)))
    (hYgen : Submonoid.closure Y = permGroupToSubmonoid G)
    {k : ℕ} (hk : 1 ≤ k) :
    let x : Function.End S := (f * permToEndHom (cernyGen hf hG) * f) ^ k
    let A : Automaton S := ⟨{x} ∪ Y⟩
    A.transitionMonoid = cernyTypeMonoid f G ∧
      A.IsSynchronizing ∧
      A.resetThreshold ≤ (Nat.card S - 1) ^ 2 := by
  intro x A
  have : Nonempty S := ⟨excludedState hf⟩
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  set y := cernyGen hf hG
  set n := Nat.card S
  have hY_sub : Y ⊆ A.gens := Set.subset_union_right
  have hx_mem : x ∈ A.transitionMonoid := by
    rw [Automaton.transitionMonoid_eq]
    exact Submonoid.subset_closure (Or.inl rfl)
  have hG_le_A : permGroupToSubmonoid G ≤ A.transitionMonoid := by
    rw [← hYgen, Automaton.transitionMonoid_eq]
    exact Submonoid.closure_mono hY_sub
  have hf_mem_A : f ∈ A.transitionMonoid := by
    have hpow : x ^ (n - 1) = f := by
      dsimp [x]
      rw [← pow_mul]
      exact fyf_pow_mul_pred hf hG hcyc hk
    rw [← hpow]
    exact A.transitionMonoid.pow_mem hx_mem (n - 1)
  have hMA : A.transitionMonoid = cernyTypeMonoid f G := by
    apply le_antisymm
    · rw [Automaton.transitionMonoid_eq, Submonoid.closure_le]
      rintro w (rfl | hw)
      · exact (cernyTypeMonoid f G).pow_mem
          ((cernyTypeMonoid f G).mul_mem
            ((cernyTypeMonoid f G).mul_mem (mem_cernyTypeMonoid_self f G)
              (permToEndHom_mem_cernyTypeMonoid f (cernyGen_mem hf hG)))
            (mem_cernyTypeMonoid_self f G)) k
      · exact permGroupToSubmonoid_le_cernyTypeMonoid f G (hYG hw)
    · rw [cernyTypeMonoid_eq, Submonoid.closure_le]
      rintro w (rfl | hw)
      · exact hf_mem_A
      · exact hG_le_A hw
  have hsync : A.IsSynchronizing := by
    rw [Automaton.isSynchronizing_iff, hMA]
    exact (isSynchronizing_cernyTypeMonoid_iff hf hG).2 hcyc
  refine ⟨hMA, hsync, ?_⟩
  set r : ℕ := k % (n - 1)
  set m : ℕ := k / (n - 1)
  have hk_decomp : m * (n - 1) + r = k := by
    dsimp [m, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k (n - 1)
  by_cases hr0 : r = 0
  · have hmul_eq : m * (n - 1) = k := by omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, Nat.zero_mul] at hmul_eq
      omega
    have hxf : x = f := by
      dsimp [x]
      rw [← hmul_eq]
      exact fyf_pow_mul_pred hf hG hcyc hm1
    have hA_eq : A = ⟨{f} ∪ Y⟩ := by
      dsimp [A]
      rw [hxf]
    rw [hA_eq]
    exact (cernyType_cyclic_sync_and_rt_le hf hG hcyc hYG hYgen).2
  · have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ n - 2 := by
      have := Nat.mod_lt k (by omega : 0 < n - 1)
      omega
    have hx_eq : x = (f * permToEndHom y * f) ^ r := by
      dsimp [x]
      by_cases hm0 : m = 0
      · rw [hm0, Nat.zero_mul, Nat.zero_add] at hk_decomp
        rw [← hk_decomp]
      · rw [← hk_decomp]
        exact fyf_pow_mul_pred_add hf hG hcyc (Nat.pos_of_ne_zero hm0) hr1
    set g1 : Equiv.Perm S := y ^ (n - r)
    set g2 : Equiv.Perm S := y ^ (n - 1 - r)
    set w : Function.End S :=
      (x * permToEndHom g1) ^ r * (x * permToEndHom g2) ^ (n - 2 - r) * x
    have hg1_G : g1 ∈ G := G.pow_mem (cernyGen_mem hf hG) _
    have hg2_G : g2 ∈ G := G.pow_mem (cernyGen_mem hf hG) _
    have hg1_Y : permToEndHom g1 ∈ Submonoid.closure Y :=
      hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hg1_G
    have hg2_Y : permToEndHom g2 ∈ Submonoid.closure Y :=
      hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hg2_G
    have hx_cl : x ∈ Submonoid.closure A.gens := Automaton.transitionMonoid_eq A ▸ hx_mem
    have hg1_cl : permToEndHom g1 ∈ Submonoid.closure A.gens :=
      Submonoid.closure_mono hY_sub hg1_Y
    have hg2_cl : permToEndHom g2 ∈ Submonoid.closure A.gens :=
      Submonoid.closure_mono hY_sub hg2_Y
    have hxg1_cl : x * permToEndHom g1 ∈ Submonoid.closure A.gens :=
      (Submonoid.closure A.gens).mul_mem hx_cl hg1_cl
    have hxg2_cl : x * permToEndHom g2 ∈ Submonoid.closure A.gens :=
      (Submonoid.closure A.gens).mul_mem hx_cl hg2_cl
    have hw_mem : w ∈ A.transitionMonoid := by
      rw [Automaton.transitionMonoid_eq]
      exact (Submonoid.closure A.gens).mul_mem
        ((Submonoid.closure A.gens).mul_mem
          ((Submonoid.closure A.gens).pow_mem hxg1_cl _)
          ((Submonoid.closure A.gens).pow_mem hxg2_cl _))
        hx_cl
    have hw_rk : mapRank w = 1 := by
      dsimp [w, g1, g2]
      rw [hx_eq]
      exact mapRank_fyfSyncWord_eq_one hf hG hcyc hr1 hr2
    have hw_ideal : w ∈ minimalIdeal A.transitionMonoid := by
      rw [mem_minimalIdeal_iff]
      refine ⟨hw_mem, ?_⟩
      rw [hw_rk, isSynchronizing_iff.1 ((Automaton.isSynchronizing_iff A).1 hsync)]
    have hlen_x : genLength A.gens x ≤ 1 := genLength_le_one_of_mem (Or.inl rfl)
    have hlen_g1 : genLength A.gens (permToEndHom g1) ≤ n - 1 :=
      (genLength_mono hY_sub hg1_Y).trans
        ((genLength_perm_le_card_sub_one hYG hYgen hg1_G).trans (by rw [hG.card_eq]))
    have hlen_g2 : genLength A.gens (permToEndHom g2) ≤ n - 1 :=
      (genLength_mono hY_sub hg2_Y).trans
        ((genLength_perm_le_card_sub_one hYG hYgen hg2_G).trans (by rw [hG.card_eq]))
    have hlen_xg1 : genLength A.gens (x * permToEndHom g1) ≤ n := by
      have := genLength_mul_le hx_cl hg1_cl
      omega
    have hlen_xg2 : genLength A.gens (x * permToEndHom g2) ≤ n := by
      have := genLength_mul_le hx_cl hg2_cl
      omega
    have hlen_w : genLength A.gens w ≤ (n - 2) * n + 1 := by
      dsimp [w]
      have h1 := genLength_mul_le
        ((Submonoid.closure A.gens).mul_mem
          ((Submonoid.closure A.gens).pow_mem hxg1_cl r)
          ((Submonoid.closure A.gens).pow_mem hxg2_cl (n - 2 - r)))
        hx_cl
      have h2 := genLength_mul_le
        ((Submonoid.closure A.gens).pow_mem hxg1_cl r)
        ((Submonoid.closure A.gens).pow_mem hxg2_cl (n - 2 - r))
      have h3 := genLength_pow_le hxg1_cl r
      have h4 := genLength_pow_le hxg2_cl (n - 2 - r)
      have h5 : r * genLength A.gens (x * permToEndHom g1) ≤ r * n :=
        Nat.mul_le_mul_left r hlen_xg1
      have h6 : (n - 2 - r) * genLength A.gens (x * permToEndHom g2) ≤ (n - 2 - r) * n :=
        Nat.mul_le_mul_left (n - 2 - r) hlen_xg2
      have h7 : r * n + (n - 2 - r) * n = (n - 2) * n := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hr2]
      omega
    have halg : (n - 2) * n + 1 = (n - 1) ^ 2 := by
      zify [hn2, show 1 ≤ n by omega]
      ring
    rw [Automaton.resetThreshold_eq]
    exact (rankThresholdOf_le hw_ideal).trans (hlen_w.trans halg.le)

end Theorem47

section Lemma48AndTheorem49

variable {S : Type*}

/-- An element of a Černý type monoid `⟨{f} ∪ G⟩` is non-singular if and only if it belongs to
the regular permutation group `G`. -/
theorem not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType [Finite S]
    {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) {w : Function.End S} (hw : w ∈ cernyTypeMonoid f G) :
    ¬ IsSingular w ↔ w ∈ permGroupToSubmonoid G := by
  constructor
  · intro hns
    rw [cernyTypeMonoid_eq] at hw
    rcases mem_closure_iff_exists_list_prod.1 hw with ⟨l, hl, rfl⟩
    have hno_f : ∀ x ∈ l, x ∈ permGroupToSubmonoid G := by
      intro x hx
      rcases hl x hx with hxf | hmem
      · exfalso
        rw [Set.mem_singleton_iff] at hxf
        subst hxf
        rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
        have hrk : mapRank (l₁ ++ x :: l₂).prod ≤ mapRank x := by
          rw [List.prod_append, List.prod_cons]
          exact (mapRank_mul_le_right _ _).trans (mapRank_mul_le_left _ _)
        have hfrk : mapRank x = Nat.card S - 1 := by
          have h1 := mapRank_add_mapCorank x
          have h2 : mapCorank x = 1 := hf.mapCorank_eq_one
          omega
        have hwrk : mapRank (l₁ ++ x :: l₂).prod = Nat.card S := by
          have h0 : mapCorank (l₁ ++ x :: l₂).prod = 0 := by
            by_contra hne
            exact hns ((isSingular_iff _).2 (Nat.pos_of_ne_zero hne))
          have h1 := mapRank_add_mapCorank (l₁ ++ x :: l₂).prod
          omega
        have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
        omega
      · exact hmem
    exact (permGroupToSubmonoid G).list_prod_mem hno_f
  · intro hmem
    rcases mem_permGroupToSubmonoid_iff.1 hmem with ⟨g, _, rfl⟩
    intro hsing
    have hpos : 0 < mapCorank (permToEndHom g) := (isSingular_iff _).1 hsing
    exact Nat.ne_of_gt hpos (mapCorank_perm g)

/-- For any generating set `X` of a Černý type monoid `M = ⟨{f} ∪ G⟩`, the permutation generators
`X ∩ G` generate `permGroupToSubmonoid G`. -/
theorem closure_perm_gens_eq_of_cernyType [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hX : Submonoid.closure X = cernyTypeMonoid f G) :
    Submonoid.closure (X ∩ (permGroupToSubmonoid G : Set (Function.End S))) =
      permGroupToSubmonoid G := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    exact Set.inter_subset_right
  · intro w hw
    have hwM : w ∈ Submonoid.closure X := hX.symm ▸ permGroupToSubmonoid_le_cernyTypeMonoid f G hw
    rcases mem_closure_iff_exists_list_prod.1 hwM with ⟨l, hl, rfl⟩
    have hns_w : ¬ IsSingular l.prod :=
      (not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType hf
        (permGroupToSubmonoid_le_cernyTypeMonoid f G hw)).2 hw
    have hwrk : mapRank l.prod = Nat.card S := by
      have h0 : mapCorank l.prod = 0 := by
        by_contra hne
        exact hns_w ((isSingular_iff _).2 (Nat.pos_of_ne_zero hne))
      have h1 := mapRank_add_mapCorank l.prod
      omega
    refine (Submonoid.closure _).list_prod_mem fun x hx ↦ Submonoid.subset_closure ⟨hl x hx, ?_⟩
    rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
    have hle : Nat.card S ≤ mapRank x := by
      rw [← hwrk, List.prod_append, List.prod_cons]
      exact (mapRank_mul_le_right _ _).trans (mapRank_mul_le_left _ _)
    have hge : mapRank x ≤ Nat.card S := mapRank_le_card x
    have hcrk0 : mapCorank x = 0 := by
      have h1 := mapRank_add_mapCorank x
      omega
    have hxM : x ∈ cernyTypeMonoid f G := hX ▸ Submonoid.subset_closure (hl x hx)
    exact (not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType hf hxM).1
      (fun hs ↦ Nat.ne_of_gt ((isSingular_iff _).1 hs) hcrk0)

/-- Alternating normal form `f * g₁ * f * ... * g_k * f` for lists of non-identity permutations
in `G`. -/
private def altWord (f : Function.End S) : List (Equiv.Perm S) → Function.End S
  | [] => f
  | g :: gs => f * permToEndHom g * altWord f gs

private theorem altWord_mul_left_idemp {f : Function.End S} (hf : IsIdempotent f)
    (gs : List (Equiv.Perm S)) : f * altWord f gs = altWord f gs := by
  have hf2 : f * f = f := (isIdempotent_iff f).1 hf
  cases gs with
  | nil => exact hf2
  | cons g gs =>
    dsimp [altWord]
    rw [← mul_assoc, ← mul_assoc, hf2]

private theorem altWord_mul_right_idemp {f : Function.End S} (hf : IsIdempotent f)
    (gs : List (Equiv.Perm S)) : altWord f gs * f = altWord f gs := by
  have hf2 : f * f = f := (isIdempotent_iff f).1 hf
  induction gs with
  | nil => exact hf2
  | cons g gs ih =>
    dsimp [altWord]
    rw [mul_assoc, ih]

private theorem altWord_mul_altWord {f : Function.End S} (hf : IsIdempotent f)
    (gs₁ gs₂ : List (Equiv.Perm S)) :
    altWord f gs₁ * altWord f gs₂ = altWord f (gs₁ ++ gs₂) := by
  induction gs₁ with
  | nil => exact altWord_mul_left_idemp hf gs₂
  | cons g gs ih =>
    dsimp [altWord]
    rw [mul_assoc, ih]

private theorem altWord_append_cons {f : Function.End S} (gs₁ : List (Equiv.Perm S))
    (g : Equiv.Perm S) (gs₂ : List (Equiv.Perm S)) :
    altWord f (gs₁ ++ g :: gs₂) = altWord f gs₁ * permToEndHom g * altWord f gs₂ := by
  induction gs₁ with
  | nil => rfl
  | cons h t ih =>
    dsimp [altWord]
    rw [ih]
    simp [mul_assoc]

private theorem altWord_replicate_eq_pow {f : Function.End S} (hf : IsIdempotent f)
    (y : Equiv.Perm S) :
    ∀ k ≥ 1, altWord f (List.replicate k y) = (f * permToEndHom y * f) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp [altWord]
  | k + 2, _ => by
    have ih := altWord_replicate_eq_pow hf y (k + 1) (by omega)
    rw [List.replicate_succ, altWord, ih]
    have hleft : f * (f * permToEndHom y * f) ^ (k + 1) = (f * permToEndHom y * f) ^ (k + 1) := by
      rw [← ih]
      exact altWord_mul_left_idemp hf _
    calc
      f * permToEndHom y * (f * permToEndHom y * f) ^ (k + 1)
          = f * permToEndHom y * (f * (f * permToEndHom y * f) ^ (k + 1)) := by rw [hleft]
      _ = (f * permToEndHom y * f) * (f * permToEndHom y * f) ^ (k + 1) := by simp [mul_assoc]
      _ = (f * permToEndHom y * f) ^ (k + 2) := (pow_succ' _ (k + 1)).symm

/-- Every singular element of `cernyTypeMonoid f G` factors as `g₁ * altWord f gs * g₀` with
`g₀, g₁ ∈ G` and every `g ∈ gs` in `G \ {1}`. -/
private theorem exists_altWord_of_mem_cernyType [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) {z : Function.End S}
    (hz : z ∈ cernyTypeMonoid f G) (hsing : IsSingular z) :
    ∃ g₀ ∈ G, ∃ g₁ ∈ G, ∃ gs : List (Equiv.Perm S),
      (∀ g ∈ gs, g ∈ G ∧ g ≠ 1) ∧ z = permToEndHom g₁ * altWord f gs * permToEndHom g₀ := by
  let SForm : Set (Function.End S) :=
    { w | ∃ g₀ ∈ G, ∃ g₁ ∈ G, ∃ gs : List (Equiv.Perm S),
      (∀ g ∈ gs, g ∈ G ∧ g ≠ 1) ∧ w = permToEndHom g₁ * altWord f gs * permToEndHom g₀ }
  let M' : Submonoid (Function.End S) :=
    { carrier := (permGroupToSubmonoid G : Set (Function.End S)) ∪ SForm
      one_mem' := Or.inl (permGroupToSubmonoid G).one_mem
      mul_mem' := by
        rintro a b (ha | ⟨a₀, ha₀, a₁, ha₁, gsa, hgsa, rfl⟩)
          (hb | ⟨b₀, hb₀, b₁, hb₁, gsb, hgsb, rfl⟩)
        · exact Or.inl ((permGroupToSubmonoid G).mul_mem ha hb)
        · rcases mem_permGroupToSubmonoid_iff.1 ha with ⟨p, hp, rfl⟩
          refine Or.inr ⟨b₀, hb₀, p * b₁, G.mul_mem hp hb₁, gsb, hgsb, ?_⟩
          rw [map_mul]
          simp [mul_assoc]
        · rcases mem_permGroupToSubmonoid_iff.1 hb with ⟨p, hp, rfl⟩
          refine Or.inr ⟨a₀ * p, G.mul_mem ha₀ hp, a₁, ha₁, gsa, hgsa, ?_⟩
          rw [map_mul]
          simp [mul_assoc]
        · by_cases h1 : a₀ * b₁ = 1
          · refine Or.inr ⟨b₀, hb₀, a₁, ha₁, gsa ++ gsb, ?_, ?_⟩
            · intro g hg
              rcases List.mem_append.1 hg with h | h
              · exact hgsa g h
              · exact hgsb g h
            · rw [← altWord_mul_altWord hf.isIdempotent]
              have hmid : permToEndHom a₀ * permToEndHom b₁ = 1 := by
                rw [← map_mul, h1, map_one]
              calc
                permToEndHom a₁ * altWord f gsa * permToEndHom a₀ *
                    (permToEndHom b₁ * altWord f gsb * permToEndHom b₀)
                    = permToEndHom a₁ * altWord f gsa *
                        (permToEndHom a₀ * permToEndHom b₁) *
                        altWord f gsb * permToEndHom b₀ := by simp [mul_assoc]
                _ = permToEndHom a₁ * (altWord f gsa * altWord f gsb) * permToEndHom b₀ := by
                  rw [hmid, mul_one]; simp [mul_assoc]
          · refine Or.inr ⟨b₀, hb₀, a₁, ha₁, gsa ++ (a₀ * b₁) :: gsb, ?_, ?_⟩
            · intro g hg
              rcases List.mem_append.1 hg with h | h
              · exact hgsa g h
              · rcases List.mem_cons.1 h with rfl | h'
                · exact ⟨G.mul_mem ha₀ hb₁, h1⟩
                · exact hgsb g h'
            · rw [altWord_append_cons, map_mul]
              simp [mul_assoc] }
  have hle : cernyTypeMonoid f G ≤ M' := by
    rw [cernyTypeMonoid_eq, Submonoid.closure_le]
    rintro w (rfl | hw)
    · exact Or.inr ⟨1, G.one_mem, 1, G.one_mem, [], by simp, by simp [altWord]⟩
    · exact Or.inl hw
  rcases hle hz with hperm | hform
  · exact absurd hperm ((not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType hf hz).not.1
      (not_not.2 hsing))
  · exact hform

/-- **Lemma 4.8** (`paper.md:310`): For any generating set `X` of a Černý type monoid
`M = ⟨{f} ∪ G⟩`, there exists a simple singular `z ∈ X` of the form `g₁ * f * g₀` or
`g₁ * (f * y * f) ^ k * g₀` with `g₀, g₁ ∈ G`, `k ≥ 1`, and `y = cernyGen hf hG`. -/
theorem exists_simpleSingular_gen_of_cernyType [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hX : Submonoid.closure X = cernyTypeMonoid f G) :
    ∃ z ∈ X, IsSimpleSingular z ∧ ∃ g₀ ∈ G, ∃ g₁ ∈ G,
      z = permToEndHom g₁ * f * permToEndHom g₀ ∨
        ∃ k ≥ 1, z = permToEndHom g₁ *
          (f * permToEndHom (cernyGen hf hG) * f) ^ k * permToEndHom g₀ := by
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  have hf_cl : f ∈ Submonoid.closure X := hX.symm ▸ mem_cernyTypeMonoid_self f G
  rcases mem_closure_iff_exists_list_prod.1 hf_cl with ⟨l, hl, hfl⟩
  have hex_sing : ∃ z ∈ l, IsSingular z := by
    by_contra hall
    push Not at hall
    have hperm : f ∈ permGroupToSubmonoid G := by
      rw [← hfl]
      refine (permGroupToSubmonoid G).list_prod_mem fun x hx ↦ ?_
      exact (not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType hf
        (hX ▸ Submonoid.subset_closure (hl x hx))).1 (hall x hx)
    have hns := (not_isSingular_iff_mem_permGroupToSubmonoid_of_cernyType hf
      (mem_cernyTypeMonoid_self f G)).2 hperm
    exact hns ((isSingular_iff f).2 (by rw [hf.mapCorank_eq_one]; omega))
  rcases hex_sing with ⟨z, hzl, hz_sing⟩
  have hzX : z ∈ X := hl z hzl
  have hzM : z ∈ cernyTypeMonoid f G := hX ▸ Submonoid.subset_closure hzX
  have hz_ss : IsSimpleSingular z := by
    rcases List.append_of_mem hzl with ⟨l₁, l₂, rfl⟩
    have hrk_le : mapRank f ≤ mapRank z := by
      rw [← hfl, List.prod_append, List.prod_cons]
      exact (mapRank_mul_le_right _ _).trans (mapRank_mul_le_left _ _)
    have hfrk : mapRank f = Nat.card S - 1 := by
      have h1 := mapRank_add_mapCorank f
      have h2 : mapCorank f = 1 := hf.mapCorank_eq_one
      omega
    have h1 := mapRank_add_mapCorank z
    have hpos : 0 < mapCorank z := (isSingular_iff z).1 hz_sing
    rw [isSimpleSingular_iff]
    omega
  rcases exists_altWord_of_mem_cernyType hf hzM hz_sing with ⟨g₀, hg₀, g₁, hg₁, gs, hgs, hz_eq⟩
  have hall_y : ∀ g ∈ gs, g = cernyGen hf hG := by
    intro g hgm
    by_contra hne_y
    rcases hgs g hgm with ⟨hgG, hg1⟩
    rcases List.append_of_mem hgm with ⟨gs₁, gs₂, rfl⟩
    have hfactor : altWord f (gs₁ ++ g :: gs₂) =
        altWord f gs₁ * (f * permToEndHom g * f) * altWord f gs₂ := by
      rw [altWord_append_cons]
      calc
        altWord f gs₁ * permToEndHom g * altWord f gs₂
            = (altWord f gs₁ * f) * permToEndHom g * (f * altWord f gs₂) := by
              rw [altWord_mul_right_idemp hf.isIdempotent, altWord_mul_left_idemp hf.isIdempotent]
        _ = altWord f gs₁ * (f * permToEndHom g * f) * altWord f gs₂ := by simp [mul_assoc]
    have hge_ne_d : g (excludedState hf) ≠ duplicateState hf := fun heq ↦
      hne_y (cernyGen_unique hf hG hgG heq)
    have hge_ne_e : g (excludedState hf) ≠ excludedState hf := fun heq ↦
      hg1 (hG.eq_of_apply_eq hgG G.one_mem (by simpa using heq))
    have hco_gf : mapCoimage (permToEndHom g * f) = {g (excludedState hf)} := by
      rw [mapCoimage_perm_mul, mapCoimage_simpleIdempotent hf, Set.image_singleton]
    have hd_im : duplicateState hf ∈ mapImage (permToEndHom g * f) := by
      by_contra hnot
      have hco : duplicateState hf ∈ mapCoimage (permToEndHom g * f) := mem_mapCoimage_iff.2 hnot
      rw [hco_gf, Set.mem_singleton_iff] at hco
      exact hge_ne_d hco.symm
    have hco_fgf : mapCoimage (f * permToEndHom g * f) =
        {g (excludedState hf), excludedState hf} := by
      rw [mul_assoc, mapCoimage_simpleIdempotent_mul hf hd_im, hco_gf, Set.union_singleton]
      ext s
      simp [or_comm]
    have hcrk_fgf : mapCorank (f * permToEndHom g * f) = 2 := by
      rw [mapCorank_eq_ncard_mapCoimage, hco_fgf, Set.ncard_pair hge_ne_e]
    have hrk_z_le : mapRank z ≤ mapRank (f * permToEndHom g * f) := by
      rw [hz_eq, mapRank_mul_perm, mapRank_perm_mul, hfactor]
      exact (mapRank_mul_le_left _ _).trans (mapRank_mul_le_right _ _)
    have h1 := mapRank_add_mapCorank z
    have h2 := mapRank_add_mapCorank (f * permToEndHom g * f)
    have hz_crk : mapCorank z = 1 := (isSimpleSingular_iff z).1 hz_ss
    omega
  refine ⟨z, hzX, hz_ss, g₀, hg₀, g₁, hg₁, ?_⟩
  cases hlen : gs.length with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact Or.inl hz_eq
  | succ k =>
    have hrep : gs = List.replicate (k + 1) (cernyGen hf hG) := by
      apply List.eq_replicate_iff.2
      exact ⟨hlen, hall_y⟩
    rw [hrep, altWord_replicate_eq_pow hf.isIdempotent (cernyGen hf hG) (k + 1) (by omega)] at hz_eq
    exact Or.inr ⟨k + 1, by omega, hz_eq⟩

/-- Conjugation power identity `(g₁ * a * g₁⁻¹) ^ k = g₁ * a ^ k * g₁⁻¹` in `Function.End S`. -/
theorem conj_perm_pow (g₁ : Equiv.Perm S) (a : Function.End S) (k : ℕ) :
    (permToEndHom g₁ * a * permToEndHom g₁⁻¹) ^ k =
      permToEndHom g₁ * a ^ k * permToEndHom g₁⁻¹ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, ← map_mul, mul_inv_cancel, map_one]
  | succ k ih =>
    rw [pow_succ', ih, pow_succ']
    calc
      permToEndHom g₁ * a * permToEndHom g₁⁻¹ * (permToEndHom g₁ * a ^ k * permToEndHom g₁⁻¹)
          = permToEndHom g₁ * a * (permToEndHom g₁⁻¹ * permToEndHom g₁) *
              a ^ k * permToEndHom g₁⁻¹ := by simp [mul_assoc]
      _ = permToEndHom g₁ * (a * a ^ k) * permToEndHom g₁⁻¹ := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]; simp [mul_assoc]

/-- Shared Case-1 helper for Theorem 4.9: if `z ∈ X` has the form `g₁ * f * g₀` with `g₀, g₁ ∈ G`
and `G = ⟨y⟩`, then `rt_X(M) ≤ (n - 1)^2`. -/
private theorem rankThresholdOf_le_of_simpleIdemp_conj [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {X : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG)
    (hX : Submonoid.closure X = cernyTypeMonoid f G)
    (hlen_perm : ∀ g ∈ G, genLength X (permToEndHom g) ≤ Nat.card S - 1)
    {z : Function.End S} (hzX : z ∈ X) {g₀ g₁ : Equiv.Perm S} (hg₀ : g₀ ∈ G) (hg₁ : g₁ ∈ G)
    (hz_f : z = permToEndHom g₁ * f * permToEndHom g₀) :
    rankThresholdOf X (cernyTypeMonoid f G) ≤ (Nat.card S - 1) ^ 2 := by
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  set M := cernyTypeMonoid f G
  set y := cernyGen hf hG
  set n := Nat.card S
  have hMrk : monoidRank M = 1 :=
    isSynchronizing_iff.1 ((isSynchronizing_cernyTypeMonoid_iff hf hG).2 hcyc)
  have hz_cl : z ∈ Submonoid.closure X := Submonoid.subset_closure hzX
  set p : Equiv.Perm S := g₀⁻¹ * y⁻¹ * g₁⁻¹
  have hpG : p ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg₀) (G.inv_mem (cernyGen_mem hf hG)))
    (G.inv_mem hg₁)
  have hp_cl : permToEndHom p ∈ Submonoid.closure X :=
    hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hpG
  have hzp_eq : z * permToEndHom p =
      permToEndHom g₁ * (f * permToEndHom y⁻¹) * permToEndHom g₁⁻¹ := by
    rw [hz_f]
    dsimp [p]
    rw [map_mul, map_mul]
    calc
      permToEndHom g₁ * f * permToEndHom g₀ *
          (permToEndHom g₀⁻¹ * permToEndHom y⁻¹ * permToEndHom g₁⁻¹)
          = permToEndHom g₁ * f * (permToEndHom g₀ * permToEndHom g₀⁻¹) *
              permToEndHom y⁻¹ * permToEndHom g₁⁻¹ := by simp [mul_assoc]
      _ = permToEndHom g₁ * (f * permToEndHom y⁻¹) * permToEndHom g₁⁻¹ := by
        rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
  set w : Function.End S := (z * permToEndHom p) ^ (n - 2) * z
  have hw_eq : w = permToEndHom g₁ * ((f * permToEndHom y⁻¹) ^ (n - 2) * f) *
      permToEndHom g₀ := by
    dsimp [w]
    rw [hzp_eq, conj_perm_pow, hz_f]
    calc
      permToEndHom g₁ * (f * permToEndHom y⁻¹) ^ (n - 2) * permToEndHom g₁⁻¹ *
          (permToEndHom g₁ * f * permToEndHom g₀)
          = permToEndHom g₁ * (f * permToEndHom y⁻¹) ^ (n - 2) *
              (permToEndHom g₁⁻¹ * permToEndHom g₁) * f * permToEndHom g₀ := by simp [mul_assoc]
      _ = permToEndHom g₁ * ((f * permToEndHom y⁻¹) ^ (n - 2) * f) * permToEndHom g₀ := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]; simp [mul_assoc]
  have hw_rk : mapRank w = 1 := by
    rw [hw_eq, mapRank_mul_perm, mapRank_perm_mul]
    exact mapRank_cernyWord_eq_one hf hG hcyc
  have hzp_cl : z * permToEndHom p ∈ Submonoid.closure X :=
    (Submonoid.closure X).mul_mem hz_cl hp_cl
  have hw_cl : w ∈ Submonoid.closure X :=
    (Submonoid.closure X).mul_mem ((Submonoid.closure X).pow_mem hzp_cl _) hz_cl
  have hw_ideal : w ∈ minimalIdeal M :=
    mem_minimalIdeal_iff.2 ⟨hX ▸ hw_cl, hw_rk.trans hMrk.symm⟩
  have hlen_z : genLength X z ≤ 1 := genLength_le_one_of_mem hzX
  have hlen_zp : genLength X (z * permToEndHom p) ≤ n := by
    have h1 := genLength_mul_le hz_cl hp_cl
    have h2 := hlen_perm p hpG
    omega
  have hlen_w : genLength X w ≤ (n - 2) * n + 1 := by
    dsimp [w]
    have h1 := genLength_mul_le ((Submonoid.closure X).pow_mem hzp_cl (n - 2)) hz_cl
    have h2 := genLength_pow_le hzp_cl (n - 2)
    have h3 : (n - 2) * genLength X (z * permToEndHom p) ≤ (n - 2) * n :=
      Nat.mul_le_mul_left _ hlen_zp
    omega
  have halg : (n - 2) * n + 1 = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]
    ring
  exact (rankThresholdOf_le hw_ideal).trans (hlen_w.trans halg.le)

/-- **Theorem 4.9** (`paper.md:333`): The reset threshold of a synchronizing Černý type monoid
`M = ⟨{f} ∪ G⟩` with `n = |S|` states (`G = ⟨y⟩`) satisfies `rt(M) ≤ (n - 1)^2`. -/
theorem cernyType_sync_monoidRankThreshold_le [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) :
    monoidRankThreshold (cernyTypeMonoid f G) ≤ (Nat.card S - 1) ^ 2 := by
  have : Nonempty S := ⟨excludedState hf⟩
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  set M := cernyTypeMonoid f G
  set y := cernyGen hf hG
  set n := Nat.card S
  have hMrk : monoidRank M = 1 :=
    isSynchronizing_iff.1 ((isSynchronizing_cernyTypeMonoid_iff hf hG).2 hcyc)
  apply monoidRankThreshold_le
  intro X _hXsub hX
  let Y : Set (Function.End S) := X ∩ (permGroupToSubmonoid G : Set (Function.End S))
  have hY_sub_X : Y ⊆ X := Set.inter_subset_left
  have hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)) := Set.inter_subset_right
  have hYgen : Submonoid.closure Y = permGroupToSubmonoid G :=
    closure_perm_gens_eq_of_cernyType hf hX
  have hlen_perm : ∀ g ∈ G, genLength X (permToEndHom g) ≤ n - 1 := by
    intro g hg
    have hgY : permToEndHom g ∈ Submonoid.closure Y :=
      hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hg
    exact (genLength_mono hY_sub_X hgY).trans
      ((genLength_perm_le_card_sub_one hYG hYgen hg).trans (by rw [hG.card_eq]))
  have halg : (n - 2) * n + 1 = (n - 1) ^ 2 := by
    zify [hn2, show 1 ≤ n by omega]
    ring
  rcases exists_simpleSingular_gen_of_cernyType hf hG hX with
    ⟨z, hzX, _, g₀, hg₀, g₁, hg₁, hz_f | ⟨k, hk1, hz_fyf⟩⟩
  · exact rankThresholdOf_le_of_simpleIdemp_conj hf hG hcyc hX hlen_perm hzX hg₀ hg₁ hz_f
  · set r : ℕ := k % (n - 1)
    set m : ℕ := k / (n - 1)
    have hk_decomp : m * (n - 1) + r = k := by
      dsimp [m, r]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod k (n - 1)
    by_cases hr0 : r = 0
    · have hmul_eq : m * (n - 1) = k := by omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, Nat.zero_mul] at hmul_eq
        omega
      have hz_f : z = permToEndHom g₁ * f * permToEndHom g₀ := by
        rw [hz_fyf, ← hmul_eq, fyf_pow_mul_pred hf hG hcyc hm1]
      exact rankThresholdOf_le_of_simpleIdemp_conj hf hG hcyc hX hlen_perm hzX hg₀ hg₁ hz_f
    · have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ n - 2 := by
        have := Nat.mod_lt k (by omega : 0 < n - 1)
        omega
      set x : Function.End S := (f * permToEndHom y * f) ^ r
      have hz_x : z = permToEndHom g₁ * x * permToEndHom g₀ := by
        rw [hz_fyf]
        dsimp [x]
        by_cases hm0 : m = 0
        · rw [hm0, Nat.zero_mul, Nat.zero_add] at hk_decomp
          rw [← hk_decomp]
        · rw [← hk_decomp, fyf_pow_mul_pred_add hf hG hcyc (Nat.pos_of_ne_zero hm0) hr1]
      have hz_cl : z ∈ Submonoid.closure X := Submonoid.subset_closure hzX
      set p1 : Equiv.Perm S := g₀⁻¹ * y ^ (n - r) * g₁⁻¹
      set p2 : Equiv.Perm S := g₀⁻¹ * y ^ (n - 1 - r) * g₁⁻¹
      have hp1G : p1 ∈ G := G.mul_mem
        (G.mul_mem (G.inv_mem hg₀) (G.pow_mem (cernyGen_mem hf hG) _)) (G.inv_mem hg₁)
      have hp2G : p2 ∈ G := G.mul_mem
        (G.mul_mem (G.inv_mem hg₀) (G.pow_mem (cernyGen_mem hf hG) _)) (G.inv_mem hg₁)
      have hp1_cl : permToEndHom p1 ∈ Submonoid.closure X :=
        hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hp1G
      have hp2_cl : permToEndHom p2 ∈ Submonoid.closure X :=
        hX.symm ▸ permToEndHom_mem_cernyTypeMonoid f hp2G
      have hzp1_eq : z * permToEndHom p1 =
          permToEndHom g₁ * (x * permToEndHom (y ^ (n - r))) * permToEndHom g₁⁻¹ := by
        rw [hz_x]
        dsimp [p1]
        rw [map_mul, map_mul]
        calc
          permToEndHom g₁ * x * permToEndHom g₀ *
              (permToEndHom g₀⁻¹ * permToEndHom (y ^ (n - r)) * permToEndHom g₁⁻¹)
              = permToEndHom g₁ * x * (permToEndHom g₀ * permToEndHom g₀⁻¹) *
                  permToEndHom (y ^ (n - r)) * permToEndHom g₁⁻¹ := by simp [mul_assoc]
          _ = permToEndHom g₁ * (x * permToEndHom (y ^ (n - r))) * permToEndHom g₁⁻¹ := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
      have hzp2_eq : z * permToEndHom p2 =
          permToEndHom g₁ * (x * permToEndHom (y ^ (n - 1 - r))) * permToEndHom g₁⁻¹ := by
        rw [hz_x]
        dsimp [p2]
        rw [map_mul, map_mul]
        calc
          permToEndHom g₁ * x * permToEndHom g₀ *
              (permToEndHom g₀⁻¹ * permToEndHom (y ^ (n - 1 - r)) * permToEndHom g₁⁻¹)
              = permToEndHom g₁ * x * (permToEndHom g₀ * permToEndHom g₀⁻¹) *
                  permToEndHom (y ^ (n - 1 - r)) * permToEndHom g₁⁻¹ := by simp [mul_assoc]
          _ = permToEndHom g₁ * (x * permToEndHom (y ^ (n - 1 - r))) * permToEndHom g₁⁻¹ := by
            rw [← map_mul, mul_inv_cancel, map_one, mul_one]; simp [mul_assoc]
      set w : Function.End S :=
        (z * permToEndHom p1) ^ r * (z * permToEndHom p2) ^ (n - 2 - r) * z
      have hw_eq : w = permToEndHom g₁ *
          ((x * permToEndHom (y ^ (n - r))) ^ r *
            (x * permToEndHom (y ^ (n - 1 - r))) ^ (n - 2 - r) * x) *
          permToEndHom g₀ := by
        dsimp [w]
        rw [hzp1_eq, hzp2_eq, conj_perm_pow, conj_perm_pow, hz_x]
        have hcancel : permToEndHom g₁⁻¹ * permToEndHom g₁ = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        calc
          permToEndHom g₁ * (x * permToEndHom (y ^ (n - r))) ^ r * permToEndHom g₁⁻¹ *
              (permToEndHom g₁ * (x * permToEndHom (y ^ (n - 1 - r))) ^ (n - 2 - r) *
                permToEndHom g₁⁻¹) * (permToEndHom g₁ * x * permToEndHom g₀)
              = permToEndHom g₁ * (x * permToEndHom (y ^ (n - r))) ^ r *
                  (permToEndHom g₁⁻¹ * permToEndHom g₁) *
                  (x * permToEndHom (y ^ (n - 1 - r))) ^ (n - 2 - r) *
                  (permToEndHom g₁⁻¹ * permToEndHom g₁) * x * permToEndHom g₀ := by
                    simp [mul_assoc]
          _ = permToEndHom g₁ *
                ((x * permToEndHom (y ^ (n - r))) ^ r *
                  (x * permToEndHom (y ^ (n - 1 - r))) ^ (n - 2 - r) * x) *
                permToEndHom g₀ := by
              rw [hcancel, mul_one, mul_one]; simp [mul_assoc]
      have hw_rk : mapRank w = 1 := by
        rw [hw_eq, mapRank_mul_perm, mapRank_perm_mul]
        exact mapRank_fyfSyncWord_eq_one hf hG hcyc hr1 hr2
      have hzp1_cl : z * permToEndHom p1 ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem hz_cl hp1_cl
      have hzp2_cl : z * permToEndHom p2 ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem hz_cl hp2_cl
      have hw_cl : w ∈ Submonoid.closure X :=
        (Submonoid.closure X).mul_mem
          ((Submonoid.closure X).mul_mem
            ((Submonoid.closure X).pow_mem hzp1_cl _)
            ((Submonoid.closure X).pow_mem hzp2_cl _))
          hz_cl
      have hw_ideal : w ∈ minimalIdeal M :=
        mem_minimalIdeal_iff.2 ⟨hX ▸ hw_cl, hw_rk.trans hMrk.symm⟩
      have hlen_z : genLength X z ≤ 1 := genLength_le_one_of_mem hzX
      have hlen_zp1 : genLength X (z * permToEndHom p1) ≤ n := by
        have h1 := genLength_mul_le hz_cl hp1_cl
        have h2 := hlen_perm p1 hp1G
        omega
      have hlen_zp2 : genLength X (z * permToEndHom p2) ≤ n := by
        have h1 := genLength_mul_le hz_cl hp2_cl
        have h2 := hlen_perm p2 hp2G
        omega
      have hlen_w : genLength X w ≤ (n - 2) * n + 1 := by
        dsimp [w]
        have h1 := genLength_mul_le
          ((Submonoid.closure X).mul_mem
            ((Submonoid.closure X).pow_mem hzp1_cl r)
            ((Submonoid.closure X).pow_mem hzp2_cl (n - 2 - r)))
          hz_cl
        have h2 := genLength_mul_le
          ((Submonoid.closure X).pow_mem hzp1_cl r)
          ((Submonoid.closure X).pow_mem hzp2_cl (n - 2 - r))
        have h3 := genLength_pow_le hzp1_cl r
        have h4 := genLength_pow_le hzp2_cl (n - 2 - r)
        have h5 : r * genLength X (z * permToEndHom p1) ≤ r * n :=
          Nat.mul_le_mul_left r hlen_zp1
        have h6 : (n - 2 - r) * genLength X (z * permToEndHom p2) ≤ (n - 2 - r) * n :=
          Nat.mul_le_mul_left (n - 2 - r) hlen_zp2
        have h7 : r * n + (n - 2 - r) * n = (n - 2) * n := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hr2]
        omega
      exact (rankThresholdOf_le hw_ideal).trans (hlen_w.trans halg.le)

end Lemma48AndTheorem49

end Papers.arxiv_2501_19166

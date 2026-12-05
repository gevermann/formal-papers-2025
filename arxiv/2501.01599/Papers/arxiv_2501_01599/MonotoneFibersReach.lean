module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneFibersLift
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Monotone Push-Up Reachability

This helper module for `MonotoneFibers.lean` proves `monotonePushUp_reachable`: every
homomorphism `φ` with `0 < homIncrease φ` reaches `monotonePushUp hn φ hinc` via a path of
up edges (`IsUpEdge`), strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma eq_monotonePushUp_of_lift_eq {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ)
    (j₀ : ℤ) (a_base : ℕ) (ha_base : (a_base : ZMod m) = (j₀ : ZMod m))
    (hbase : ψ (a_base : ZMod m) = monotonePushUp hn φ hinc (a_base : ZMod m))
    (heq_k : ∀ k < m,
      pushUpLiftInt φ j₀ + (∑ t ∈ Finset.range k,
        cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m)) (ψ ((a_base + t + 1 : ℕ) : ZMod m))) =
      pushUpLiftInt φ (j₀ + (k : ℤ))) :
    ψ = monotonePushUp hn φ hinc := by
  ext z
  let k := (z - (a_base : ZMod m)).val
  have hk : k < m := ZMod.val_lt _
  have hz : ((a_base + k : ℕ) : ZMod m) = z := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hev := hom_prefix_eval hn ψ a_base k
  have hk_cast : ((a_base + k : ℕ) : ZMod m) = ((j₀ + (k : ℤ) : ℤ) : ZMod m) := by
    push_cast; rw [ha_base]
  rw [← hz, hev, hbase, ha_base, monotonePushUp_apply_int hn φ hinc j₀, hk_cast,
    monotonePushUp_apply_int hn φ hinc (j₀ + (k : ℤ))]
  have hdiff : ((∑ t ∈ Finset.range k,
      cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m)) (ψ ((a_base + t + 1 : ℕ) : ZMod m))) :
      ZMod n) =
      ((pushUpLiftInt φ (j₀ + (k : ℤ)) - pushUpLiftInt φ j₀ : ℤ) : ZMod n) := by
    have := heq_k k hk
    have h1 : (∑ t ∈ Finset.range k,
        cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m)) (ψ ((a_base + t + 1 : ℕ) : ZMod m))) =
        pushUpLiftInt φ (j₀ + (k : ℤ)) - pushUpLiftInt φ j₀ := by omega
    rw [← Int.cast_sum, h1]
  rw [hdiff]
  push_cast; ring

private lemma monotonePushUp_reachable_aux {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ)
    (j₀ : ℤ) (hU0 : pushUpLiftInt φ j₀ = homLiftInt φ j₀) :
    Relation.ReflTransGen (fun a b ↦ IsUpEdge a b) φ (monotonePushUp hn φ hinc) := by
  let a_base : ℕ := (j₀ : ZMod m).val
  have ha_base : (a_base : ZMod m) = (j₀ : ZMod m) := ZMod.natCast_zmod_val _
  let U : ℕ → ℤ := fun k ↦ pushUpLiftInt φ (j₀ + (k : ℤ))
  let L : ((reflexiveCycle m x).Hom (reflexiveCycle n y)) → ℕ → ℤ := fun ψ k ↦
    U 0 + ∑ t ∈ Finset.range k,
      cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m)) (ψ ((a_base + t + 1 : ℕ) : ZMod m))
  have hU0_eq : U 0 = pushUpLiftInt φ j₀ := by simp [U]
  have hU_m : U m = U 0 + homIncrease φ := by
    dsimp only [U]; rw [Nat.cast_zero, add_zero, pushUpLiftInt_add_m]
  have hL_succ : ∀ ψ k, L ψ (k + 1) = L ψ k +
      cycleStepSign (ψ ((a_base + k : ℕ) : ZMod m)) (ψ ((a_base + k + 1 : ℕ) : ZMod m)) := by
    intro ψ k; simp [L, Finset.sum_range_succ]; ring
  have hL_diff : ∀ ψ k,
      (∑ t ∈ Finset.range k,
        cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m)) (ψ ((a_base + t + 1 : ℕ) : ZMod m))) =
      L ψ k - U 0 := fun ψ k ↦ by simp [L]
  have hL_range : ∀ ψ s k,
      (∑ t ∈ Finset.range k,
        cycleStepSign (ψ ((a_base + s + t : ℕ) : ZMod m))
          (ψ ((a_base + s + t + 1 : ℕ) : ZMod m))) =
      L ψ (s + k) - L ψ s := by
    intro ψ s k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show s + (k + 1) = (s + k) + 1 by omega, hL_succ]
      have h1 : ((a_base + s + k : ℕ) : ZMod m) = ((a_base + (s + k) : ℕ) : ZMod m) := by
        ring_nf
      have h2 : ((a_base + s + k + 1 : ℕ) : ZMod m) = ((a_base + (s + k) + 1 : ℕ) : ZMod m) := by
        ring_nf
      rw [h1, h2]
      ring
  have hL_step_mem : ∀ ψ k, L ψ (k + 1) - L ψ k = 0 ∨
      L ψ (k + 1) - L ψ k = 1 ∨ L ψ (k + 1) - L ψ k = -1 := by
    intro ψ k
    rw [hL_succ]
    have hm' := cycleStepSign_hom_mem hn ψ ((a_base + k : ℕ) : ZMod m)
    have hcast : ((a_base + k : ℕ) : ZMod m) + 1 = ((a_base + k + 1 : ℕ) : ZMod m) := by
      push_cast; ring
    rw [hcast] at hm'
    rcases hm' with h | h | h <;> omega
  have hL_φ : ∀ k : ℕ, L φ k = homLiftInt φ (j₀ + (k : ℤ)) := by
    intro k
    induction k with
    | zero => simpa [L, U] using hU0
    | succ k ih =>
      rw [hL_succ, ih]
      have hsucc := homLiftInt_succ φ (j₀ + (k : ℤ))
      have h1 : ((a_base + k : ℕ) : ZMod m) = ((j₀ + (k : ℤ) : ℤ) : ZMod m) := by
        push_cast; rw [ha_base]
      have h2 : ((a_base + k + 1 : ℕ) : ZMod m) = (((j₀ + (k : ℤ)) + 1 : ℤ) : ZMod m) := by
        push_cast; rw [ha_base]
      rw [h1, h2, ← hsucc, show j₀ + ((k + 1 : ℕ) : ℤ) = j₀ + (k : ℤ) + 1 by push_cast; ring]
      ring
  have hφ_base : φ (a_base : ZMod m) = monotonePushUp hn φ hinc (a_base : ZMod m) := by
    rw [ha_base, monotonePushUp_apply_int hn φ hinc j₀, hU0]
    exact homLiftInt_cast_zmod hn φ j₀
  have hmain : ∀ N : ℕ, ∀ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      (∑ k ∈ Finset.range m, (U k - L ψ k).toNat) ≤ N →
      ψ (a_base : ZMod m) = monotonePushUp hn φ hinc (a_base : ZMod m) →
      (∀ k ≤ m, homLiftInt φ (j₀ + (k : ℤ)) ≤ L ψ k) →
      (∀ k ≤ m, L ψ k ≤ U k) →
      L ψ m = U m →
      Relation.ReflTransGen (fun a b ↦ IsUpEdge a b) ψ (monotonePushUp hn φ hinc) := by
    intro N
    induction N with
    | zero =>
      intro ψ hpot hbase _hle_φ hle_U _hm_eq
      have hEq_k : ∀ k < m, L ψ k = U k := by
        intro k hk
        have hterm : (U k - L ψ k).toNat ≤ ∑ t ∈ Finset.range m, (U t - L ψ t).toNat :=
          Finset.single_le_sum (f := fun t ↦ (U t - L ψ t).toNat)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
        have hle := hle_U k (le_of_lt hk)
        have hto : ((U k - L ψ k).toNat : ℤ) = U k - L ψ k := Int.toNat_of_nonneg (by omega)
        omega
      have heq_hom : ψ = monotonePushUp hn φ hinc :=
        eq_monotonePushUp_of_lift_eq hn φ ψ hinc j₀ a_base ha_base hbase (fun k hk ↦ by
          rw [hL_diff, ← hU0_eq, hEq_k k hk]; ring)
      rw [heq_hom]
    | succ N ih =>
      intro ψ hpot hbase hle_φ hle_U hm_eq
      let S_gap := (Finset.range m).filter fun k ↦ L ψ k < U k
      by_cases hgap : S_gap.Nonempty
      · let k₁ := S_gap.min' hgap
        have hk₁_mem' : k₁ ∈ S_gap := S_gap.min'_mem hgap
        have hk₁_mem : k₁ ∈ Finset.range m ∧ L ψ k₁ < U k₁ := Finset.mem_filter.mp hk₁_mem'
        have hk₁_lt : k₁ < m := Finset.mem_range.mp hk₁_mem.1
        have hk₁_gap : L ψ k₁ < U k₁ := hk₁_mem.2
        have h0_eq : L ψ 0 = U 0 := by simp [L]
        have hk₁_pos : 1 ≤ k₁ := by
          by_contra h0
          have : k₁ = 0 := by omega
          rw [this, h0_eq] at hk₁_gap
          omega
        let a₀ := k₁ - 1
        have ha₀_eq : L ψ a₀ = U a₀ := by
          have ha₀_le := hle_U a₀ (by omega)
          by_contra hne
          have hmem : a₀ ∈ S_gap := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_ne ha₀_le hne⟩
          have := S_gap.min'_le a₀ hmem
          change k₁ ≤ a₀ at this
          omega
        let S_hit := (Finset.Icc k₁ m).filter fun k ↦ L ψ k = U k
        have hhit : S_hit.Nonempty := ⟨m, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hm_eq⟩⟩
        let k₂ := S_hit.min' hhit
        have hk₂_mem' : k₂ ∈ S_hit := S_hit.min'_mem hhit
        have hk₂_mem : k₂ ∈ Finset.Icc k₁ m ∧ L ψ k₂ = U k₂ := Finset.mem_filter.mp hk₂_mem'
        have hk₁_le_k₂ : k₁ ≤ k₂ := (Finset.mem_Icc.mp hk₂_mem.1).1
        have hk₂_le_m : k₂ ≤ m := (Finset.mem_Icc.mp hk₂_mem.1).2
        have hk₂_eq : L ψ k₂ = U k₂ := hk₂_mem.2
        have hk₁_lt_k₂ : k₁ < k₂ := by
          by_contra hnot
          have : k₂ = k₁ := by omega
          rw [this] at hk₂_eq
          omega
        have hgap_mid : ∀ t, a₀ < t → t < k₂ → L ψ t < U t := by
          intro t ht1 ht2
          have hle := hle_U t (by omega)
          by_contra hge
          have heq : L ψ t = U t := by omega
          have hmem : t ∈ S_hit := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq⟩
          have := S_hit.min'_le t hmem
          change k₂ ≤ t at this
          omega
        have hU_step_const : ∀ t, a₀ < t → t < k₂ → U t = U (t - 1) := by
          intro t ht1 ht2
          have hb := pushUpLiftInt_step_bounds hn φ hinc (j₀ + ((t - 1 : ℕ) : ℤ))
          have ht_eq : j₀ + (t : ℤ) = (j₀ + ((t - 1 : ℕ) : ℤ)) + 1 := by
            have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
            rw [hcast]; ring
          change pushUpLiftInt φ (j₀ + (t : ℤ)) = pushUpLiftInt φ (j₀ + ((t - 1 : ℕ) : ℤ))
          rw [ht_eq]
          by_contra hne
          have hs : pushUpLiftInt φ ((j₀ + ((t - 1 : ℕ) : ℤ)) + 1) =
              pushUpLiftInt φ (j₀ + ((t - 1 : ℕ) : ℤ)) + 1 := by omega
          have hL_eq := (pushUpLiftInt_eq_of_succ_eq_add_one hn φ hinc _ hs).2
          rw [← ht_eq] at hL_eq
          have h1 := hle_φ t (by omega)
          have h2 := hgap_mid t ht1 ht2
          change homLiftInt φ (j₀ + (t : ℤ)) = U t at hL_eq
          omega
        have hU_last_const : U k₂ = U (k₂ - 1) := by
          have hb := pushUpLiftInt_step_bounds hn φ hinc (j₀ + ((k₂ - 1 : ℕ) : ℤ))
          have ht_eq : j₀ + (k₂ : ℤ) = (j₀ + ((k₂ - 1 : ℕ) : ℤ)) + 1 := by
            have hcast : ((k₂ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - 1 := by omega
            rw [hcast]; ring
          change pushUpLiftInt φ (j₀ + (k₂ : ℤ)) = pushUpLiftInt φ (j₀ + ((k₂ - 1 : ℕ) : ℤ))
          rw [ht_eq]
          have hstep_ψ := hL_step_mem ψ (k₂ - 1)
          have hkm1 : (k₂ - 1) + 1 = k₂ := by omega
          rw [hkm1] at hstep_ψ
          have hgap' := hgap_mid (k₂ - 1) (by omega) (by omega)
          change L ψ (k₂ - 1) < pushUpLiftInt φ (j₀ + ((k₂ - 1 : ℕ) : ℤ)) at hgap'
          have hUk2_eq : L ψ k₂ = pushUpLiftInt φ (j₀ + ((k₂ - 1 : ℕ) : ℤ) + 1) := by
            simpa [U, ht_eq] using hk₂_eq
          omega
        have hU_const : ∀ t, a₀ ≤ t → t ≤ k₂ → U t = U a₀ := by
          intro t hta htk
          obtain ⟨d, rfl⟩ : ∃ d, t = a₀ + d := ⟨t - a₀, by omega⟩
          induction d with
          | zero => simp
          | succ d ihd =>
            have h1 : a₀ + (d + 1) ≤ k₂ := htk
            rcases lt_or_eq_of_le h1 with hlt | heq
            · have := hU_step_const (a₀ + d + 1) (by omega) hlt
              rw [show a₀ + d + 1 - 1 = a₀ + d by omega] at this
              exact this.trans (ihd (by omega) (by omega))
            · have := hU_last_const
              rw [← heq, show (a₀ + (d + 1)) - 1 = a₀ + d by omega] at this
              exact this.trans (ihd (by omega) (by omega))
        have hlen_lt_m : k₂ - a₀ < m := by
          by_contra hge
          have ha0 : a₀ = 0 := by omega
          have hk2m : k₂ = m := by omega
          have hU_eq := hU_const k₂ (by omega) le_rfl
          rw [hk2m, ha0, hU_m] at hU_eq
          omega
        have hcb : IsCutback ψ (a_base + a₀) (k₂ - a₀) := by
          refine ⟨by omega, hlen_lt_m, ?_, fun s hs1 hs2 ↦ ?_⟩
          · rw [hL_range, show a₀ + (k₂ - a₀) = k₂ by omega, hk₂_eq, ha₀_eq,
              hU_const k₂ (by omega) le_rfl]
            ring
          · rw [hL_range, ha₀_eq, ← hU_const (a₀ + s) (by omega) (by omega)]
            have := hgap_mid (a₀ + s) (by omega) (by omega)
            omega
        obtain ⟨ψ', hpath', hconst', hout'⟩ :=
          lemma_2_2_uptomono hm hn ψ (a_base + a₀) (k₂ - a₀) hcb
        have hψ'_at : ∀ t ≤ m, ψ' ((a_base + t : ℕ) : ZMod m) =
            if a₀ < t ∧ t < k₂ then ψ ((a_base + a₀ : ℕ) : ZMod m)
            else ψ ((a_base + t : ℕ) : ZMod m) := by
          intro t ht
          split_ifs with hmid
          · have hs : t - a₀ ≤ k₂ - a₀ := by omega
            have heq := hconst' (t - a₀) hs
            have hadd : a_base + a₀ + (t - a₀) = a_base + t := by omega
            rwa [hadd] at heq
          · refine hout' ((a_base + t : ℕ) : ZMod m) (fun ⟨s, hs1, hs2, hs3⟩ ↦ ?_)
            rw [Nat.add_assoc a_base a₀ s] at hs3
            rcases lt_or_eq_of_le ht with ht_lt | ht_eq
            · have := zmod_add_nat_inj a_base ht_lt (by omega) hs3
              omega
            · have hm_eq' : ((a_base + m : ℕ) : ZMod m) = ((a_base + 0 : ℕ) : ZMod m) := by
                push_cast; simp
              rw [ht_eq] at hs3
              have := zmod_add_nat_inj a_base (by omega) (by omega) (hm_eq'.symm.trans hs3)
              omega
        have hψ_eq_at : ∀ j ≤ m, L ψ j = U a₀ →
            ψ ((a_base + j : ℕ) : ZMod m) = ψ ((a_base + a₀ : ℕ) : ZMod m) := by
          intro j _ hj
          have hevj := hom_prefix_eval hn ψ a_base j
          have hev0 := hom_prefix_eval hn ψ a_base a₀
          have hsj : ((∑ t ∈ Finset.range j, cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m))
              (ψ ((a_base + t + 1 : ℕ) : ZMod m)) : ℤ) : ZMod n) =
              ((U a₀ - U 0 : ℤ) : ZMod n) := by rw [hL_diff, hj]
          have hs0 : ((∑ t ∈ Finset.range a₀, cycleStepSign (ψ ((a_base + t : ℕ) : ZMod m))
              (ψ ((a_base + t + 1 : ℕ) : ZMod m)) : ℤ) : ZMod n) =
              ((U a₀ - U 0 : ℤ) : ZMod n) := by rw [hL_diff, ha₀_eq]
          rw [hevj, hev0]
          push_cast at hsj hs0 ⊢
          rw [hsj, hs0]
        have hL_ψ' : ∀ k ≤ m, L ψ' k = if a₀ ≤ k ∧ k ≤ k₂ then U k else L ψ k := by
          intro k hk
          induction k with
          | zero =>
            simp only [Nat.zero_le, and_true]
            split_ifs with ha0
            · have _h0' : a₀ = 0 := by omega
              simp [L]
            · simp [L]
          | succ k ihk =>
            rw [hL_succ, ihk (by omega)]
            have hψ'k := hψ'_at k (by omega)
            have hψ'k1 := hψ'_at (k + 1) hk
            have hcast1 : ((a_base + k + 1 : ℕ) : ZMod m) = ((a_base + (k + 1) : ℕ) : ZMod m) :=
              rfl
            by_cases hk_lt : k + 1 ≤ a₀
            · have h1f : ¬ (a₀ ≤ k ∧ k ≤ k₂) := by omega
              have h3f : ¬ (a₀ < k ∧ k < k₂) := by omega
              have h4f : ¬ (a₀ < k + 1 ∧ k + 1 < k₂) := by omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1f]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3f] at hψ'k
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4f] at hψ'k1
              have hL_eq : L ψ (k + 1) = if a₀ ≤ k + 1 ∧ k + 1 ≤ k₂ then U (k + 1)
                  else L ψ (k + 1) := by
                by_cases hka : k + 1 = a₀
                · have ht' : a₀ ≤ k + 1 ∧ k + 1 ≤ k₂ := by omega
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht' h, hka, ha₀_eq]
                · have h2f : ¬ (a₀ ≤ k + 1 ∧ k + 1 ≤ k₂) := by omega
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2f]
              rw [← hL_eq, hψ'k, hcast1, hψ'k1, ← hcast1, hL_succ]
            · by_cases hk_in : k + 1 ≤ k₂
              · have h2t : a₀ ≤ k + 1 ∧ k + 1 ≤ k₂ := by omega
                have hU_k1 : U (k + 1) = U a₀ := hU_const (k + 1) h2t.1 h2t.2
                have h1t : a₀ ≤ k ∧ k ≤ k₂ := by omega
                have hUk : U k = U a₀ := hU_const k h1t.1 h1t.2
                have hval_k : ψ' ((a_base + k : ℕ) : ZMod m) =
                    ψ ((a_base + a₀ : ℕ) : ZMod m) := by
                  rw [hψ'k]
                  split_ifs
                  · rfl
                  · have hka : k = a₀ := by omega
                    rw [hka]
                have hval_k1 : ψ' ((a_base + (k + 1) : ℕ) : ZMod m) =
                    ψ ((a_base + a₀ : ℕ) : ZMod m) := by
                  rw [hψ'k1]
                  split_ifs
                  · rfl
                  · have hk2 : k + 1 = k₂ := by omega
                    exact hψ_eq_at (k + 1) hk (by rw [hk2, hk₂_eq, ← hk2, hU_k1])
                rw [ite_eq_left_iff.mpr fun h ↦ absurd h1t h,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2t h,
                  hval_k, hcast1, hval_k1, cycleStepSign_self hn, add_zero, hUk, hU_k1]
              · have h2f : ¬ (a₀ ≤ k + 1 ∧ k + 1 ≤ k₂) := by omega
                have h3f : ¬ (a₀ < k ∧ k < k₂) := by omega
                have h4f : ¬ (a₀ < k + 1 ∧ k + 1 < k₂) := by omega
                have hkeq : (if a₀ ≤ k ∧ k ≤ k₂ then U k else L ψ k) = L ψ k := by
                  by_cases hkk2 : k = k₂
                  · rw [hkk2, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, le_rfl⟩ h), hk₂_eq]
                  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
                rw [hkeq, ite_eq_right_iff.mpr fun h ↦ absurd h h2f]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3f] at hψ'k
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4f] at hψ'k1
                rw [hψ'k, hcast1, hψ'k1, ← hcast1, hL_succ]
        have hbase' : ψ' (a_base : ZMod m) = monotonePushUp hn φ hinc (a_base : ZMod m) := by
          have h0 := hψ'_at 0 (by omega)
          have h0f : ¬ (a₀ < 0 ∧ 0 < k₂) := by omega
          simp only [Nat.add_zero, h0f, ↓reduceIte] at h0
          exact h0.trans hbase
        have hle_φ' : ∀ k ≤ m, homLiftInt φ (j₀ + (k : ℤ)) ≤ L ψ' k := by
          intro k hk
          rw [hL_ψ' k hk]
          split_ifs with hmem
          · exact le_pushUpLiftInt_of_le φ hinc le_rfl
          · exact hle_φ k hk
        have hle_U' : ∀ k ≤ m, L ψ' k ≤ U k := by
          intro k hk
          rw [hL_ψ' k hk]
          split_ifs
          · exact le_rfl
          · exact hle_U k hk
        have hm_eq' : L ψ' m = U m := by
          rw [hL_ψ' m le_rfl]
          split_ifs <;> simp [hm_eq]
        have hpot_lt : (∑ k ∈ Finset.range m, (U k - L ψ' k).toNat) + 1 ≤
            ∑ k ∈ Finset.range m, (U k - L ψ k).toNat := by
          have hterm : ∀ k ∈ Finset.range m, (U k - L ψ' k).toNat ≤ (U k - L ψ k).toNat := by
            intro k hk
            rw [Finset.mem_range] at hk
            rw [hL_ψ' k (le_of_lt hk)]
            split_ifs <;> omega
          have hk1_drop : (U k₁ - L ψ' k₁).toNat + 1 ≤ (U k₁ - L ψ k₁).toNat := by
            rw [hL_ψ' k₁ (le_of_lt hk₁_lt)]
            have hmem : a₀ ≤ k₁ ∧ k₁ ≤ k₂ := ⟨by omega, by omega⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, sub_self, Int.toNat_zero, zero_add]
            have hto : ((U k₁ - L ψ k₁).toNat : ℤ) = U k₁ - L ψ k₁ :=
              Int.toNat_of_nonneg (by omega)
            omega
          have hk₁_r : k₁ ∈ Finset.range m := Finset.mem_range.mpr hk₁_lt
          have hd1 := Finset.add_sum_erase (Finset.range m) (fun k ↦ (U k - L ψ' k).toNat) hk₁_r
          have hd0 := Finset.add_sum_erase (Finset.range m) (fun k ↦ (U k - L ψ k).toNat) hk₁_r
          have hrest : ∑ k ∈ (Finset.range m).erase k₁, (U k - L ψ' k).toNat ≤
              ∑ k ∈ (Finset.range m).erase k₁, (U k - L ψ k).toNat :=
            Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_of_mem_erase hk)
          rw [← hd1, ← hd0]
          omega
        exact Relation.ReflTransGen.trans hpath' (ih ψ' (by omega) hbase' hle_φ' hle_U' hm_eq')
      · have hEq_k : ∀ k < m, L ψ k = U k := by
          intro k hk
          have hle := hle_U k (le_of_lt hk)
          by_contra hne
          exact hgap ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, lt_of_le_of_ne hle hne⟩⟩
        have heq_hom : ψ = monotonePushUp hn φ hinc :=
          eq_monotonePushUp_of_lift_eq hn φ ψ hinc j₀ a_base ha_base hbase (fun k hk ↦ by
            rw [hL_diff, ← hU0_eq, hEq_k k hk]; ring)
        rw [heq_hom]
  have hle_φ0 : ∀ k ≤ m, homLiftInt φ (j₀ + (k : ℤ)) ≤ L φ k := fun k _ ↦ by rw [hL_φ k]
  have hle_U0 : ∀ k ≤ m, L φ k ≤ U k := fun k _ ↦ by
    rw [hL_φ k]; exact le_pushUpLiftInt_of_le φ hinc le_rfl
  have hm_eq0 : L φ m = U m := by
    rw [hL_φ m]
    simp only [U]
    rw [pushUpLiftInt_add_m, homLiftInt_add_m, hU0]
  exact hmain (∑ k ∈ Finset.range m, (U k - L φ k).toNat) φ le_rfl hφ_base hle_φ0 hle_U0 hm_eq0

/-- Every homomorphism `φ : C → D` with `0 < homIncrease φ` reaches `monotonePushUp hn φ hinc`
by a sequence of up edges in `homGraph`. -/
theorem monotonePushUp_reachable {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ) :
    Relation.ReflTransGen (fun a b ↦ IsUpEdge a b) φ (monotonePushUp hn φ hinc) := by
  obtain ⟨t₀, _, hEq₀⟩ := exists_eq_pushUpLiftInt φ 0
  let j₀ : ℤ := -(t₀ : ℤ)
  have hU0 : pushUpLiftInt φ j₀ = homLiftInt φ j₀ := by
    apply le_antisymm
    · obtain ⟨s, _, hs⟩ := exists_eq_pushUpLiftInt φ j₀
      have h0 : (0 : ℤ) - (t₀ : ℤ) = j₀ := by simp [j₀]
      rw [h0] at hEq₀
      rw [hs, ← hEq₀]
      exact le_pushUpLiftInt_of_le φ hinc (by omega)
    · exact le_pushUpLiftInt_of_le φ hinc le_rfl
  exact monotonePushUp_reachable_aux hm hn φ hinc j₀ hU0

end Papers.arxiv_2501_01599

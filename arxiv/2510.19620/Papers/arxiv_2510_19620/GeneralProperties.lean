module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Properties of Quota-Parameterized Proportionality

This module formalizes Section 4.1 of Becker and Frank (`arXiv:2510.19620`):
- Theorem 4.5 (`theorem:droop_existence`, `arxiv_v2.tex:324-326`): Droop-quota existence of
  `α`-EJR+ committees.
- Proposition 4.6 (`prop:implications`, `arxiv_v2.tex:359-363`): implications along
  `α₁ ≤ α₂ ≤ α₃` (with the sharp boundary condition `0 < α₂ ∨ |W| < |C|` and a compiling
  counterexample at `α₁ = α₂ = 0`, `k = m`).
- Proposition 4.7 (`prop:NoImplications`, `arxiv_v2.tex:371-374`): complete pairwise
  incomparability of `α₁`-EJR+, `α₂`-EJR, and `α₃`-JR for `1 ≥ α₁ > α₂ > α₃ > 0` (plus the
  `α₃ = 0` boundary witness).
- Proposition 4.8 (`prop:additive_jr_ejr_apart`, `arxiv_v2.tex:381-383`): exact additive gap
  `k / (k + 1)` between `α_JR^*` and `α_EJR^*` for every `k ≥ 2` (plus the `k = 1` equality).
- Lemma 4.9 (`lemma:alphasToConsiderJR`, `arxiv_v2.tex:422-426`) and
  Lemma 4.10 (`lemma:alphasToConsider`, `arxiv_v2.tex:443-447`): finite rational candidate sets
  determining `α_JR^*(I)` and `α_EJR^*(I)`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting

private theorem card_filter_fin_lt {n m : ℕ} (h : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  have hEq : Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      Finset.univ.image (Fin.castLE h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective h), Finset.card_univ,
    Fintype.card_fin]

/-! ### Theorem 4.5: Droop-quota existence -/

/-- Theorem 4.5 (`theorem:droop_existence`, `arxiv_v2.tex:324-326`): for every instance `E` and
every `α > k / (k + 1)`, there exists a committee `W` of size `k` satisfying `α`-EJR+. -/
theorem theorem_droop_existence {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) {α : ℝ} (hα : (E.size : ℝ) / ((E.size : ℝ) + 1) < α) :
    ∃ W : Finset C, W.card = E.size ∧ E.SatisfiesAlphaEJRPlus α W :=
  E.exists_committee_satisfiesAlphaEJRPlus_of_droop hα

/-! ### Proposition 4.6: Implication chain -/

/-- Proposition 4.6 (`prop:implications`, `arxiv_v2.tex:359-363`, sharp form):
for `α₁ ≤ α₂ ≤ α₃`, `α₁`-EJR+ implies `α₂`-EJR (when `0 < α₂` or `|W| < |C|`) and
`α₂`-EJR implies `α₃`-JR. -/
theorem prop_implications {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) {α₁ α₂ α₃ : ℝ} {W : Finset C}
    (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃) (hguard : 0 < α₂ ∨ W.card < Fintype.card C) :
    (E.SatisfiesAlphaEJRPlus α₁ W → E.SatisfiesAlphaEJR α₂ W) ∧
    (E.SatisfiesAlphaEJR α₂ W → E.SatisfiesAlphaJR α₃ W) :=
  ⟨fun h ↦ E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus hguard (h.mono h12),
   fun h ↦ E.satisfiesAlphaJR_of_satisfiesAlphaEJR (h.mono h23)⟩

/-- Boundary counterexample to literal Proposition 4.6 when `α₁ = α₂ = 0` and `k = m`:
for `n = m = k = 1`, `W = {c₁}` satisfies `0`-EJR+ vacuously (since `C \ W = ∅`) but fails
`0`-EJR (since `S = ∅` is `(0, 1)`-cohesive). -/
theorem prop_implications_counterexample_zero :
    ∃ (E : ApprovalElection (Fin 1) (Fin 1)) (W : Finset (Fin 1)),
      W.card = E.size ∧ E.SatisfiesAlphaEJRPlus 0 W ∧ ¬ E.SatisfiesAlphaEJR 0 W := by
  let E : ApprovalElection (Fin 1) (Fin 1) :=
    { approvals := fun _ ↦ {0}
      size := 1
      voters_nonempty := ⟨0⟩
      size_pos := Nat.one_pos
      size_le := le_rfl }
  exact ⟨E, Finset.univ, by simp [E], E.satisfiesAlphaEJRPlus_univ 0,
    E.not_satisfiesAlphaEJR_zero Finset.univ⟩

/-! ### Proposition 4.7: Incomparability for `1 ≥ α₁ > α₂ > α₃ > 0` -/

/-- Helper construction for the downward non-implications in Proposition 4.7:
given `0 < β < α` with `β < 1`, constructs an instance and committee satisfying `α`-EJR+
but violating `β`-JR. -/
private theorem exists_ejrPlus_not_jr_of_lt {α β : ℝ} (hβpos : 0 < β) (hβα : β < α)
    (hβ1 : β < 1) :
    ∃ (n : ℕ) (E : ApprovalElection (Fin n) (Fin 2)) (W : Finset (Fin 2)),
      W.card = E.size ∧ E.SatisfiesAlphaEJRPlus α W ∧ ¬ E.SatisfiesAlphaJR β W := by
  obtain ⟨q, hβq, hqα⟩ := exists_rat_btwn (lt_min hβα hβ1)
  have hqpos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_trans hβpos hβq
    exact_mod_cast this
  have hqlt1 : q < 1 := by
    have : (q : ℝ) < (1 : ℝ) := lt_of_lt_of_le hqα (min_le_right _ _)
    exact_mod_cast this
  have hqa : (0 : ℤ) < q.num := Rat.num_pos.mpr hqpos
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := q.den_pos
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hnum : (a : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hqa)
    have hqrat : q = (a : ℚ) / (b : ℚ) := by
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = (a : ℚ) / (b : ℚ) := by rw [← hnum]; rfl
    rw [hqrat]; push_cast; rfl
  have hab : a < b := by
    have hlt : ((a : ℝ) / (b : ℝ)) < 1 := by linarith [hq_eq, lt_of_lt_of_le hqα (min_le_right _ _)]
    have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have : (a : ℝ) < (b : ℝ) := (div_lt_one hbr).mp hlt
    exact_mod_cast this
  let E : ApprovalElection (Fin b) (Fin 2) :=
    { approvals := fun v ↦ if v.val < a then {0} else ∅
      size := 1
      voters_nonempty := ⟨⟨0, hb_pos⟩⟩
      size_pos := Nat.one_pos
      size_le := by simp }
  let W : Finset (Fin 2) := {1}
  refine ⟨b, E, W, by simp [E, W], ?_, ?_⟩
  · -- `W = {1}` satisfies `α`-EJR+ since `|N_0| = a < α * b`.
    rw [E.satisfiesAlphaEJRPlus_iff]
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓ2, hcard, hcS, _⟩
    have hℓeq : ℓ = 1 := by
      have : ℓ ≤ 1 := hℓ2
      omega
    subst hℓeq
    have hc0 : c = 0 := by fin_cases c <;> simp_all [W]
    subst hc0
    have hSsub : S ⊆ Finset.univ.filter (fun v : Fin b ↦ v.val < a) := by
      intro v hv
      have hmem := (E.mem_commonApprovals_iff.mp hcS) v hv
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      by_contra hge
      simp only [hge, ↓reduceIte] at hmem
      exact Finset.notMem_empty 0 hmem
    have hScard_le : S.card ≤ a := by
      have hfilt : (Finset.univ.filter (fun v : Fin b ↦ v.val < a)).card = a :=
        card_filter_fin_lt (le_of_lt hab)
      exact (Finset.card_le_card hSsub).trans_eq hfilt
    have hα_gt : (a : ℝ) < α * (b : ℝ) := by
      have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
      have hlt : (a : ℝ) / (b : ℝ) < α := by
        rw [← hq_eq]
        exact lt_of_lt_of_le hqα (min_le_left _ _)
      exact (div_lt_iff₀ hbr).mp hlt
    have hcard' : α * (b : ℝ) ≤ (S.card : ℝ) := by
      simpa [E] using hcard
    have hSreal : (S.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hScard_le
    linarith
  · -- `S = {v | v < a}` violates `β`-JR for `W = {1}`.
    rw [E.satisfiesAlphaJR_iff]
    intro hsat
    let S : Finset (Fin b) := Finset.univ.filter (fun v : Fin b ↦ v.val < a)
    have hScard : S.card = a := card_filter_fin_lt (le_of_lt hab)
    have hcoh : E.IsAlphaCohesive β 1 S := by
      rw [E.isAlphaCohesive_iff]
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩
      · simp only [E, Nat.cast_one, mul_one, div_one, Fintype.card_fin, hScard]
        have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
        have hle : β ≤ (a : ℝ) / (b : ℝ) := by rw [← hq_eq]; exact le_of_lt hβq
        exact (le_div_iff₀ hbr).mp hle
      · refine Finset.card_pos.mpr ⟨0, ?_⟩
        rw [E.mem_commonApprovals_iff]
        intro v hv
        have hvlt : v.val < a := (Finset.mem_filter.mp hv).2
        simp [E, hvlt]
    obtain ⟨v, hv, hcard⟩ := hsat S hcoh
    have hvlt : v.val < a := (Finset.mem_filter.mp hv).2
    have hemp : E.approvals v ∩ W = ∅ := by
      simp [E, W, hvlt]
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- Helper construction for the upward non-implication `α₂`-EJR `⊬` `α₁`-EJR+ when `0 < α₂ < α₁`:
replicates `arxiv_v2.tex:1473-1484`. -/
private theorem exists_ejr_not_ejrPlus_of_lt {α₁ α₂ : ℝ} (h2pos : 0 < α₂) (h21 : α₂ < α₁) :
    ∃ (n m : ℕ) (E : ApprovalElection (Fin n) (Fin m)) (W : Finset (Fin m)),
      W.card = E.size ∧ E.SatisfiesAlphaEJR α₂ W ∧ ¬ E.SatisfiesAlphaEJRPlus α₁ W := by
  obtain ⟨q₁, hα₁q₁, _⟩ := exists_rat_btwn (lt_add_one α₁)
  obtain ⟨q₂, h0q₂, hq₂α₂⟩ := exists_rat_btwn h2pos
  have hq₁pos : (0 : ℚ) < q₁ := by
    have : (0 : ℝ) < (q₁ : ℝ) := lt_trans (lt_trans h2pos h21) hα₁q₁
    exact_mod_cast this
  have hq₂pos : (0 : ℚ) < q₂ := by exact_mod_cast h0q₂
  let a₁ : ℕ := q₁.num.toNat
  let b₁ : ℕ := q₁.den
  let a₂ : ℕ := q₂.num.toNat
  let b₂ : ℕ := q₂.den
  have ha₁ : 0 < a₁ := by have := Rat.num_pos.mpr hq₁pos; omega
  have hb₁ : 0 < b₁ := q₁.den_pos
  have ha₂ : 0 < a₂ := by have := Rat.num_pos.mpr hq₂pos; omega
  have hb₂ : 0 < b₂ := q₂.den_pos
  have hq₁_eq : (q₁ : ℝ) = (a₁ : ℝ) / (b₁ : ℝ) := by
    have hnum : (a₁ : ℤ) = q₁.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hq₁pos))
    have hqrat : q₁ = (a₁ : ℚ) / (b₁ : ℚ) := by
      calc q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
        _ = (a₁ : ℚ) / (b₁ : ℚ) := by rw [← hnum]; rfl
    rw [hqrat]; push_cast; rfl
  have hq₂_eq : (q₂ : ℝ) = (a₂ : ℝ) / (b₂ : ℝ) := by
    have hnum : (a₂ : ℤ) = q₂.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hq₂pos))
    have hqrat : q₂ = (a₂ : ℚ) / (b₂ : ℚ) := by
      calc q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
        _ = (a₂ : ℚ) / (b₂ : ℚ) := by rw [← hnum]; rfl
    rw [hqrat]; push_cast; rfl
  let k : ℕ := 2 * a₁ * b₂
  let n : ℕ := b₁ * b₂ * k
  have hk_pos : 0 < k := by positivity
  have hk_ge_2 : 2 ≤ k := by
    have : 1 ≤ a₁ * b₂ := Nat.mul_pos ha₁ hb₂
    dsimp only [k]
    rw [Nat.mul_assoc]
    omega
  have hn_pos : 0 < n := by positivity
  have hk_le_n : k ≤ n := by
    have : 1 ≤ b₁ * b₂ := Nat.mul_pos hb₁ hb₂
    dsimp only [n]
    exact Nat.le_mul_of_pos_left k this
  let E : ApprovalElection (Fin n) (Fin (k + 1)) :=
    { approvals := fun v ↦
        if hv : v.val < k then {⟨v.val, Nat.lt_succ_of_lt hv⟩, ⟨k, Nat.lt_succ_self k⟩}
        else ∅
      size := k
      voters_nonempty := ⟨⟨0, hn_pos⟩⟩
      size_pos := hk_pos
      size_le := by simp }
  let W : Finset (Fin (k + 1)) := Finset.univ.filter (fun c ↦ c.val < k)
  have hWcard : W.card = k := card_filter_fin_lt (Nat.le_succ k)
  have hquot : ((Fintype.card (Fin n) : ℝ) / (E.size : ℝ)) = (b₁ : ℝ) * (b₂ : ℝ) := by
    simp only [E, Fintype.card_fin, n]
    have hkr : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk_pos)
    push_cast
    field_simp [hkr]
  refine ⟨n, k + 1, E, W, hWcard, ?_, ?_⟩
  · -- `W` satisfies `α₂`-EJR.
    rw [E.satisfiesAlphaEJR_iff]
    intro ℓ S hS
    have hS_ne : S.Nonempty := hS.nonempty h2pos
    have hS' := E.isAlphaCohesive_iff.mp hS
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      obtain ⟨v, hv⟩ := hS_ne
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hS'.2.2.2)
      have hcAv : c ∈ E.approvals v := E.commonApprovals_subset_approvals hv hc
      have hvlt : v.val < k := by
        by_contra hge
        simp [E, hge] at hcAv
      refine ⟨v, hv, Finset.card_pos.mpr ⟨⟨v.val, Nat.lt_succ_of_lt hvlt⟩, ?_⟩⟩
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩⟩
      simp [E, hvlt]
    · have hℓ2 : 2 ≤ ℓ := by have := hS'.1; omega
      -- Any `(α₂, ℓ)`-cohesive group with `ℓ ≥ 2` must have `|S| > 2 * a₂ * b₁ ≥ 2`.
      have hScard_gt : (2 : ℝ) < (S.card : ℝ) := by
        have hq2_lt : (a₂ : ℝ) / (b₂ : ℝ) < α₂ := by rw [← hq₂_eq]; exact hq₂α₂
        have hb₂r : (0 : ℝ) < b₂ := Nat.cast_pos.mpr hb₂
        have hb₁r : (0 : ℝ) < b₁ := Nat.cast_pos.mpr hb₁
        have ha₂r : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
        have hb₁r1 : (1 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
        have h1 : (a₂ : ℝ) * (b₁ : ℝ) < α₂ * ((b₁ : ℝ) * (b₂ : ℝ)) := by
          have := mul_lt_mul_of_pos_right hq2_lt (mul_pos hb₁r hb₂r)
          have hcancel : (a₂ : ℝ) / (b₂ : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ)) = (a₂ : ℝ) * (b₁ : ℝ) := by
            field_simp [ne_of_gt hb₂r]
          linarith
        have h2 : (2 : ℝ) * ((a₂ : ℝ) * (b₁ : ℝ)) <
            α₂ * (ℓ : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ)) := by
          have hℓr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
          have hpos_rhs : 0 < α₂ * ((b₁ : ℝ) * (b₂ : ℝ)) :=
            mul_pos h2pos (mul_pos hb₁r hb₂r)
          nlinarith
        have h3 : (2 : ℝ) ≤ (2 : ℝ) * ((a₂ : ℝ) * (b₁ : ℝ)) := by nlinarith
        have h4 : α₂ * (ℓ : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ)) ≤ (S.card : ℝ) := by
          rw [← hquot]; exact hS'.2.2.1
        linarith
      have hScard2 : 2 ≤ S.card := by
        have : (2 : ℕ) < S.card := by exact_mod_cast hScard_gt
        omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      -- Two distinct voters share at most 1 candidate, contradicting `|⋂ A_v| ≥ ℓ ≥ 2`.
      have hcard_le1 : (E.commonApprovals S).card ≤ 1 := by
        have hsub : E.commonApprovals S ⊆ E.approvals v₁ ∩ E.approvals v₂ :=
          Finset.subset_inter (E.commonApprovals_subset_approvals hv₁)
            (E.commonApprovals_subset_approvals hv₂)
        have hinter_le : (E.approvals v₁ ∩ E.approvals v₂).card ≤ 1 := by
          by_cases h1 : v₁.val < k <;> by_cases h2 : v₂.val < k
          · have hsub1 : E.approvals v₁ ∩ E.approvals v₂ ⊆ {⟨k, Nat.lt_succ_self k⟩} := by
              intro c hc
              rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
              simp only [E, dite_eq_left h1, dite_eq_left h2, Finset.mem_insert,
                Finset.mem_singleton] at hc1 hc2
              rcases hc1 with rfl | rfl
              · rcases hc2 with hEq | hEq
                · exfalso
                  exact hne (Fin.ext (by simpa using congrArg Fin.val hEq))
                · exact Finset.mem_singleton.mpr hEq
              · exact Finset.mem_singleton.mpr rfl
            exact (Finset.card_le_card hsub1).trans (by simp)
          · simp [E, h1, h2]
          · simp [E, h1, h2]
          · simp [E, h1, h2]
        exact (Finset.card_le_card hsub).trans hinter_le
      have := hS'.2.2.2
      omega
  · -- `W` violates `α₁`-EJR+ via `c = k`, `S = {v | v < k}`, `ℓ = 2`.
    rw [E.satisfiesAlphaEJRPlus_iff]
    intro hsat
    apply hsat
    let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < k)
    have hScard : S.card = k := card_filter_fin_lt hk_le_n
    refine ⟨⟨k, Nat.lt_succ_self k⟩, S, 2, ?_, by omega, hk_ge_2, ?_, ?_, ?_⟩
    · simp [W]
    · rw [hquot, hScard]
      have hα₁_lt : α₁ < (a₁ : ℝ) / (b₁ : ℝ) := by rw [← hq₁_eq]; exact hα₁q₁
      have hb₁r : (0 : ℝ) < b₁ := Nat.cast_pos.mpr hb₁
      have hb₂r : (0 : ℝ) < b₂ := Nat.cast_pos.mpr hb₂
      have h1 : α₁ * ((b₁ : ℝ) * (b₂ : ℝ)) < (a₁ : ℝ) * (b₂ : ℝ) := by
        have := mul_lt_mul_of_pos_right hα₁_lt (mul_pos hb₁r hb₂r)
        have hcancel : (a₁ : ℝ) / (b₁ : ℝ) * ((b₁ : ℝ) * (b₂ : ℝ)) = (a₁ : ℝ) * (b₂ : ℝ) := by
          field_simp [ne_of_gt hb₁r]
        linarith
      have hk_real : (k : ℝ) = 2 * (a₁ : ℝ) * (b₂ : ℝ) := by dsimp only [k]; push_cast; rfl
      rw [hk_real]
      push_cast
      linarith
    · rw [E.mem_commonApprovals_iff]
      intro v hv
      have hvlt : v.val < k := (Finset.mem_filter.mp hv).2
      simp [E, hvlt]
    · intro v hv
      have hvlt : v.val < k := (Finset.mem_filter.mp hv).2
      have hinter : E.approvals v ∩ W = {⟨v.val, Nat.lt_succ_of_lt hvlt⟩} := by
        ext c
        simp only [E, W, dite_eq_left hvlt, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl | rfl, hc⟩
          · rfl
          · dsimp only at hc; omega
        · rintro rfl
          exact ⟨Or.inl rfl, hvlt⟩
      rw [hinter, Finset.card_singleton]
      omega

/-- Proposition 4.7 (`prop:NoImplications`, `arxiv_v2.tex:371-374`, sharp form):
for `1 ≥ α₁ > α₂ > α₃ > 0`, the three axioms `α₁`-EJR+, `α₂`-EJR, and `α₃`-JR are pairwise
incomparable (all six non-implications hold). -/
theorem prop_noImplications {α₁ α₂ α₃ : ℝ} (h3pos : 0 < α₃) (h32 : α₃ < α₂) (h21 : α₂ < α₁)
    (h1le : α₁ ≤ 1) :
    (∃ (n : ℕ) (E : ApprovalElection (Fin n) (Fin 2)) (W : Finset (Fin 2)),
        W.card = E.size ∧ E.SatisfiesAlphaEJRPlus α₁ W ∧ ¬ E.SatisfiesAlphaJR α₃ W) ∧
    (∃ (n : ℕ) (E : ApprovalElection (Fin n) (Fin 2)) (W : Finset (Fin 2)),
        W.card = E.size ∧ E.SatisfiesAlphaEJRPlus α₁ W ∧ ¬ E.SatisfiesAlphaEJR α₂ W) ∧
    (∃ (n : ℕ) (E : ApprovalElection (Fin n) (Fin 2)) (W : Finset (Fin 2)),
        W.card = E.size ∧ E.SatisfiesAlphaEJR α₂ W ∧ ¬ E.SatisfiesAlphaJR α₃ W) ∧
    (∃ (n m : ℕ) (E : ApprovalElection (Fin n) (Fin m)) (W : Finset (Fin m)),
        W.card = E.size ∧ E.SatisfiesAlphaEJR α₂ W ∧ ¬ E.SatisfiesAlphaEJRPlus α₁ W) ∧
    (∃ (n m : ℕ) (E : ApprovalElection (Fin n) (Fin m)) (W : Finset (Fin m)),
        W.card = E.size ∧ E.SatisfiesAlphaJR α₃ W ∧ ¬ E.SatisfiesAlphaEJRPlus α₁ W) ∧
    (∃ (E : ApprovalElection (Fin 4) (Fin 3)) (W : Finset (Fin 3)),
        W.card = E.size ∧ E.SatisfiesAlphaJR α₃ W ∧ ¬ E.SatisfiesAlphaEJR α₂ W) := by
  have h2pos : 0 < α₂ := lt_trans h3pos h32
  have h3lt1 : α₃ < 1 := lt_of_lt_of_le (lt_trans h32 h21) h1le
  have h2lt1 : α₂ < 1 := lt_of_lt_of_le h21 h1le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists_ejrPlus_not_jr_of_lt h3pos (lt_trans h32 h21) h3lt1
  · obtain ⟨n, E, W, hW, h1, h2⟩ := exists_ejrPlus_not_jr_of_lt h2pos h21 h2lt1
    exact ⟨n, E, W, hW, h1, fun h ↦ h2 (E.satisfiesAlphaJR_of_satisfiesAlphaEJR h)⟩
  · obtain ⟨n, E, W, hW, h1, h2⟩ := exists_ejrPlus_not_jr_of_lt h3pos h32 h3lt1
    exact ⟨n, E, W, hW, E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus_of_pos h2pos h1, h2⟩
  · exact exists_ejr_not_ejrPlus_of_lt h2pos h21
  · obtain ⟨n, m, E, W, hW, h1, h2⟩ := exists_ejr_not_ejrPlus_of_lt h3pos (lt_trans h32 h21)
    exact ⟨n, m, E, W, hW, E.satisfiesAlphaJR_of_satisfiesAlphaEJR h1, h2⟩
  · -- `α₃`-JR does not imply `α₂`-EJR: `n = 4, m = 3, k = 2`, all voters approve `{0, 1}`.
    let E : ApprovalElection (Fin 4) (Fin 3) :=
      { approvals := fun _ ↦ {0, 1}
        size := 2
        voters_nonempty := ⟨0⟩
        size_pos := by omega
        size_le := by simp }
    let W : Finset (Fin 3) := {0, 2}
    refine ⟨E, W, by decide, ?_, ?_⟩
    · rw [E.satisfiesAlphaJR_iff]
      intro S hS
      obtain ⟨v, hv⟩ := hS.nonempty h3pos
      refine ⟨v, hv, Finset.card_pos.mpr ⟨0, ?_⟩⟩
      simp [E, W]
    · rw [E.satisfiesAlphaEJR_iff]
      intro hsat
      have hcoh : E.IsAlphaCohesive α₂ 2 Finset.univ := by
        rw [E.isAlphaCohesive_iff]
        refine ⟨by omega, le_rfl, ?_, ?_⟩
        · simp only [E, Fintype.card_fin, Finset.card_univ]
          have hle : α₂ ≤ 1 := le_of_lt h2lt1
          norm_num
          linarith
        · have hsub : ({0, 1} : Finset (Fin 3)) ⊆ E.commonApprovals Finset.univ := by
            intro c hc
            rw [E.mem_commonApprovals_iff]
            intro _ _
            exact hc
          have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
          exact hcard ▸ Finset.card_le_card hsub
      obtain ⟨v, _, hcard⟩ := hsat 2 Finset.univ hcoh
      have hinter : E.approvals v ∩ W = {0} := by simp [E, W]
      rw [hinter, Finset.card_singleton] at hcard
      omega

/-- Boundary witness for Proposition 4.7 at `α₃ = 0`: `0`-JR is unsatisfiable and therefore
vacuously implies `α₂`-EJR and `α₁`-EJR+ for every instance and committee. -/
theorem prop_noImplications_counterexample_zero {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) (α₁ α₂ : ℝ) :
    E.SatisfiesAlphaJR 0 W → E.SatisfiesAlphaEJR α₂ W ∧ E.SatisfiesAlphaEJRPlus α₁ W :=
  fun h ↦ (E.not_satisfiesAlphaJR_zero W h).elim

/-! ### Proposition 4.8: Additive gap `k / (k + 1)` between `α_JR^*` and `α_EJR^*` -/

/-- Proposition 4.8 (`prop:additive_jr_ejr_apart`, `arxiv_v2.tex:381-383`, sharp form):
for every committee size `k ≥ 2`, there exists an election instance `E` of committee size `k`
with `α_JR^*(E) = 0` and `α_EJR^*(E) = k / (k + 1)`, achieving additive gap `k / (k + 1)`. -/
theorem prop_additive_jr_ejr_apart (k : ℕ) (hk : 2 ≤ k) :
    ∃ E : ApprovalElection (Fin (k + 1)) (Fin (k + 1)),
      E.size = k ∧
      E.optAlphaJR = 0 ∧
      E.optAlphaEJR = (k : ℝ) / ((k : ℝ) + 1) ∧
      E.optAlphaEJR - E.optAlphaJR = (k : ℝ) / ((k : ℝ) + 1) := by
  let E : ApprovalElection (Fin (k + 1)) (Fin (k + 1)) :=
    { approvals := fun v ↦
        if v.val < k then Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k)
        else {⟨k, Nat.lt_succ_self k⟩}
      size := k
      voters_nonempty := ⟨⟨0, by omega⟩⟩
      size_pos := by omega
      size_le := by simp }
  have hjr_zero : E.optAlphaJR = 0 := by
    let W₀ : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val ≠ k - 1)
    have hW₀_card : W₀.card = k := by
      have hcomp : W₀ = Finset.univ.erase ⟨k - 1, by omega⟩ := by
        ext c; simp [W₀, Fin.ext_iff]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hmax0 : E.maxUncoveredJR W₀ = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [E.maxUncoveredJR_le_iff]
      intro c _
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      push Not
      intro hemp
      exfalso
      by_cases hv : v.val < k
      · have h0 : ⟨0, by omega⟩ ∈ E.approvals v ∩ W₀ := by
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp [E, hv]; omega
          · simp [W₀]; omega
        rw [hemp] at h0
        exact Finset.notMem_empty _ h0
      · have hlast : ⟨k, Nat.lt_succ_self k⟩ ∈ E.approvals v ∩ W₀ := by
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp [E, hv]
          · simp [W₀]; omega
        rw [hemp] at hlast
        exact Finset.notMem_empty _ hlast
    have hval0 : E.alphaValueJR W₀ = 0 := by
      rw [E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq, hmax0]
      simp
    exact le_antisymm (hval0 ▸ E.optAlphaJR_le hW₀_card) E.optAlphaJR_nonneg
  have hejr_eq : E.optAlphaEJR = (k : ℝ) / ((k : ℝ) + 1) := by
    apply le_antisymm
    · simpa [E] using E.optAlphaEJR_le_droop
    · obtain ⟨W, hWcard, hWeq⟩ := E.exists_committee_alphaValueEJR_eq_optAlphaEJR
      rw [← hWeq]
      -- Every size-`k` committee either misses `k` or misses some `c < k`.
      by_cases hlast : ⟨k, Nat.lt_succ_self k⟩ ∈ W
      · -- Then `W` misses some `c₀ < k`, so voters `< k` form a `(k/(k+1), k)`-violation.
        have hnot_all : ¬ (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k) ⊆ W) := by
          intro hsub
          have hsub' : insert ⟨k, Nat.lt_succ_self k⟩
              (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k)) ⊆ W :=
            Finset.insert_subset hlast hsub
          have hcard_ins : (insert ⟨k, Nat.lt_succ_self k⟩
              (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k))).card = k + 1 := by
            rw [Finset.card_insert_of_notMem (by simp)]
            rw [card_filter_fin_lt (Nat.le_succ k)]
          have := Finset.card_le_card hsub'
          dsimp only [E] at hWcard
          omega
        let G₁ : Finset (Fin (k + 1)) := Finset.univ.filter (fun v : Fin (k + 1) ↦ v.val < k)
        have hG₁card : G₁.card = k := card_filter_fin_lt (Nat.le_succ k)
        have hfail : ¬ E.SatisfiesAlphaEJR ((k : ℝ) / ((k : ℝ) + 1)) W := by
          rw [E.satisfiesAlphaEJR_iff]
          intro hsat
          have hcoh : E.IsAlphaCohesive ((k : ℝ) / ((k : ℝ) + 1)) k G₁ := by
            rw [E.isAlphaCohesive_iff]
            refine ⟨by omega, le_rfl, ?_, ?_⟩
            · simp only [E, Fintype.card_fin, hG₁card]
              have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hkr : (0 : ℝ) < (k : ℝ) := by positivity
              push_cast
              have hEq : (k : ℝ) / ((k : ℝ) + 1) * (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ)) =
                  (k : ℝ) := by
                field_simp [ne_of_gt hk1, ne_of_gt hkr]
              linarith
            · have hsub : Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k) ⊆
                  E.commonApprovals G₁ := by
                intro c hc
                rw [E.mem_commonApprovals_iff]
                intro v hv
                have hvlt : v.val < k := (Finset.mem_filter.mp hv).2
                simp [E, hvlt, (Finset.mem_filter.mp hc).2]
              have hcard_f : (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k)).card = k :=
                card_filter_fin_lt (Nat.le_succ k)
              exact le_trans (le_of_eq hcard_f.symm) (Finset.card_le_card hsub)
          obtain ⟨v, hv, hcard⟩ := hsat k G₁ hcoh
          have hvlt : v.val < k := (Finset.mem_filter.mp hv).2
          have hAv : E.approvals v = Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k) := by
            simp [E, hvlt]
          rw [hAv] at hcard
          have hsubW : Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k) ⊆ W := by
            have hle_inter :
                (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k) ∩ W).card =
                (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k)).card := by
              have h1 := Finset.card_le_card
                (Finset.inter_subset_left (s₁ :=
                  Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k))
                  (s₂ := W))
              have h2 : (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.val < k)).card = k :=
                card_filter_fin_lt (Nat.le_succ k)
              omega
            have heq_inter := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (le_of_eq hle_inter.symm)
            rw [← heq_inter]
            exact Finset.inter_subset_right
          exact hnot_all hsubW
        by_contra hlt
        push Not at hlt
        have hpos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
        have hsat : E.SatisfiesAlphaEJR ((k : ℝ) / ((k : ℝ) + 1)) W := by
          rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hpos,
            ← E.alphaValueEJR_eq_alphaValueEJRRat]
          exact hlt
        exact hfail hsat
      · -- `⟨k, _⟩ ∉ W`: voter `k` forms a `(k/(k+1), 1)`-violation.
        have hfail : ¬ E.SatisfiesAlphaEJR ((k : ℝ) / ((k : ℝ) + 1)) W := by
          rw [E.satisfiesAlphaEJR_iff]
          intro hsat
          have hcoh : E.IsAlphaCohesive ((k : ℝ) / ((k : ℝ) + 1)) 1 {⟨k, Nat.lt_succ_self k⟩} := by
            rw [E.isAlphaCohesive_iff]
            refine ⟨le_rfl, by simp [E]; omega, ?_, ?_⟩
            · simp only [E, Fintype.card_fin, Finset.card_singleton, Nat.cast_one, mul_one]
              have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hkr : (0 : ℝ) < (k : ℝ) := by positivity
              push_cast
              have hEq : (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) = 1 := by
                field_simp [ne_of_gt hk1, ne_of_gt hkr]
              linarith
            · refine Finset.card_pos.mpr ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
              rw [E.mem_commonApprovals_iff]
              intro v hv
              rcases Finset.mem_singleton.mp hv with rfl
              simp [E]
          obtain ⟨v, hv, hcard⟩ := hsat 1 {⟨k, Nat.lt_succ_self k⟩} hcoh
          rcases Finset.mem_singleton.mp hv with rfl
          have hemp : E.approvals ⟨k, Nat.lt_succ_self k⟩ ∩ W = ∅ := by
            ext c
            simp only [E, lt_irrefl, ↓reduceIte, Finset.mem_inter, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro rfl
            exact hlast
          rw [hemp, Finset.card_empty] at hcard
          omega
        by_contra hlt
        push Not at hlt
        have hpos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
        have hsat : E.SatisfiesAlphaEJR ((k : ℝ) / ((k : ℝ) + 1)) W := by
          rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hpos,
            ← E.alphaValueEJR_eq_alphaValueEJRRat]
          exact hlt
        exact hfail hsat
  exact ⟨E, rfl, hjr_zero, hejr_eq, by linarith⟩

/-- Counterexample to Proposition 4.8 at `k = 1`: when `E.size = 1`, `α`-JR and `α`-EJR are
identical, so `α_EJR^*(E) = α_JR^*(E)` for every instance `E`. -/
theorem prop_additive_jr_ejr_apart_counterexample_k_one {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] (E : ApprovalElection V C) (hk : E.size = 1) :
    E.optAlphaEJR = E.optAlphaJR := by
  have heq : ∀ W : Finset C, E.alphaValueEJR W = E.alphaValueJR W := by
    intro W
    have hiff : ∀ α : ℝ, E.SatisfiesAlphaEJR α W ↔ E.SatisfiesAlphaJR α W := by
      intro α
      constructor
      · exact E.satisfiesAlphaJR_of_satisfiesAlphaEJR
      · rw [E.satisfiesAlphaJR_iff, E.satisfiesAlphaEJR_iff]
        intro h ℓ S hS
        have hS' := E.isAlphaCohesive_iff.mp hS
        have hℓ1 : ℓ = 1 := by have := hS'.1; have := hS'.2.1; omega
        subst hℓ1
        exact h S hS
    apply le_antisymm
    · apply le_of_forall_pos_lt_add
      intro ε hε
      have hpos : 0 < E.alphaValueJR W + ε / 2 := by linarith [E.alphaValueJR_nonneg W]
      have hsat : E.SatisfiesAlphaJR (E.alphaValueJR W + ε / 2) W := by
        rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos, ← E.alphaValueJR_eq_alphaValueJRRat]
        linarith
      have hejr := (hiff _).mpr hsat
      rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hpos,
        ← E.alphaValueEJR_eq_alphaValueEJRRat] at hejr
      linarith
    · exact E.alphaValueJR_le_alphaValueEJR W
  apply le_antisymm
  · obtain ⟨W, hW, hWeq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
    rw [← hWeq, ← heq W]
    exact E.optAlphaEJR_le hW
  · exact E.optAlphaJR_le_optAlphaEJR

/-! ### Lemmas 4.9 and 4.10: Finite rational candidate sets for `α_JR^*` and `α_EJR^*` -/

/-- The finite candidate set `X` of `⌈n/k⌉` rational `α`-values for JR from Lemma 4.9
(`arxiv_v2.tex:432`). -/
def jrCandidateAlphas {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C) :
    Finset ℚ :=
  (Finset.range ((Fintype.card V + E.size - 1) / E.size)).image
    (fun s : ℕ ↦ (s : ℚ) * ((E.size : ℚ) / (Fintype.card V : ℚ)))

/-- Lemma 4.9 (`lemma:alphasToConsiderJR`, `arxiv_v2.tex:422-426`):
`α_JR^*(E)` belongs to `jrCandidateAlphas E` (hence is rational), and at most
`⌈n/k⌉ - 1 ≤ n` positive `α`-values need to be checked to determine `α_JR^*(E)`. -/
theorem lemma_alphasToConsiderJR {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) :
    E.optAlphaJRRat ∈ jrCandidateAlphas E ∧
    (jrCandidateAlphas E \ {0}).card ≤ (Fintype.card V + E.size - 1) / E.size - 1 ∧
    (Fintype.card V + E.size - 1) / E.size - 1 ≤ Fintype.card V ∧
    (∃ q : ℚ, E.optAlphaJR = (q : ℝ)) := by
  have hk_pos : 0 < E.size := E.size_pos
  have hn_pos : 0 < Fintype.card V := E.numVoters_pos
  have hmem : E.optAlphaJRRat ∈ jrCandidateAlphas E := by
    obtain ⟨W, hWcard, hWeq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
    have hqeq : E.optAlphaJRRat = E.alphaValueJRRat W := by
      have : (E.alphaValueJRRat W : ℝ) = (E.optAlphaJRRat : ℝ) := by
        rw [← E.alphaValueJR_eq_alphaValueJRRat, hWeq, E.optAlphaJR_eq_ratCast]
      exact_mod_cast this.symm
    rw [hqeq, E.alphaValueJRRat_eq]
    have hdroop : (E.alphaValueJRRat W : ℝ) ≤ (E.size : ℝ) / ((E.size : ℝ) + 1) := by
      rw [← E.alphaValueJR_eq_alphaValueJRRat, hWeq]
      exact E.optAlphaJR_le_droop
    have hmax_lt : E.maxUncoveredJR W < (Fintype.card V + E.size - 1) / E.size := by
      have hcast : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) ≤
          (E.size : ℝ) / ((E.size : ℝ) + 1) := by
        rw [E.alphaValueJRRat_eq] at hdroop
        simpa using hdroop
      have hkr : (0 : ℝ) < E.size := E.size_pos_real
      have hnr : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
      have hk1 : (0 : ℝ) < (E.size : ℝ) + 1 := by linarith
      have hmul : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by
        have h1 : (E.maxUncoveredJR W : ℝ) * (E.size : ℝ) / (Fintype.card V : ℝ) ≤
            (E.size : ℝ) / ((E.size : ℝ) + 1) := by
          have : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) =
              (E.maxUncoveredJR W : ℝ) * (E.size : ℝ) / (Fintype.card V : ℝ) := by ring
          linarith
        have h2 : (E.maxUncoveredJR W : ℝ) * (E.size : ℝ) * ((E.size : ℝ) + 1) ≤
            (E.size : ℝ) * (Fintype.card V : ℝ) := by
          have h3 := (div_le_iff₀ hnr).mp h1
          have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hk1)
          have h5 : (E.size : ℝ) / ((E.size : ℝ) + 1) * (Fintype.card V : ℝ) * ((E.size : ℝ) + 1) =
              (E.size : ℝ) * (Fintype.card V : ℝ) := by
            field_simp [ne_of_gt hk1]
          linarith
        nlinarith
      have hnat : E.maxUncoveredJR W * (E.size + 1) ≤ Fintype.card V := by exact_mod_cast hmul
      by_cases h0 : E.maxUncoveredJR W = 0
      · rw [h0]
        have hge1 : 1 ≤ (Fintype.card V + E.size - 1) / E.size :=
          (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
        omega
      · have hle_num : (E.maxUncoveredJR W + 1) * E.size ≤ Fintype.card V + E.size - 1 := by
          have hpos_m : 1 ≤ E.maxUncoveredJR W := Nat.pos_of_ne_zero h0
          have hstep : E.maxUncoveredJR W * E.size + E.maxUncoveredJR W ≤ Fintype.card V := by
            linarith [hnat]
          have hmul_eq : (E.maxUncoveredJR W + 1) * E.size =
              E.maxUncoveredJR W * E.size + E.size := by ring
          omega
        have hdiv_le : E.maxUncoveredJR W + 1 ≤ (Fintype.card V + E.size - 1) / E.size :=
          (Nat.le_div_iff_mul_le hk_pos).mpr hle_num
        omega
    exact Finset.mem_image.mpr ⟨E.maxUncoveredJR W, Finset.mem_range.mpr hmax_lt, rfl⟩
  have hcard_pos :
      (jrCandidateAlphas E \ {0}).card ≤ (Fintype.card V + E.size - 1) / E.size - 1 := by
    have h0mem : (0 : ℚ) ∈ jrCandidateAlphas E := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ?_, by simp⟩
      have hge1 : 1 ≤ (Fintype.card V + E.size - 1) / E.size :=
        (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
      omega
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0mem), Finset.card_singleton]
    have hcard_le : (jrCandidateAlphas E).card ≤ (Fintype.card V + E.size - 1) / E.size := by
      unfold jrCandidateAlphas
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    omega
  have hceil_le : (Fintype.card V + E.size - 1) / E.size - 1 ≤ Fintype.card V := by
    have hle_num : Fintype.card V + E.size - 1 ≤ (Fintype.card V + 1) * E.size := by
      have h1 : Fintype.card V ≤ Fintype.card V * E.size := Nat.le_mul_of_pos_right _ hk_pos
      have h2 : (Fintype.card V + 1) * E.size = Fintype.card V * E.size + E.size := by ring
      omega
    have hdiv : (Fintype.card V + E.size - 1) / E.size ≤ Fintype.card V + 1 :=
      Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
    omega
  exact ⟨hmem, hcard_pos, hceil_le, ⟨E.optAlphaJRRat, E.optAlphaJR_eq_ratCast⟩⟩

/-- The finite candidate set `X` of at most `n · k` rational `α`-values for EJR/EJR+ from
Lemma 4.10 (`arxiv_v2.tex:1518-1519`). -/
def ejrCandidateAlphas {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C) :
    Finset ℚ :=
  insert 0 ((Finset.Icc 1 E.size).biUnion fun ℓ ↦
    (Finset.Icc 1 ((Fintype.card V * ℓ + E.size - 1) / E.size - 1)).image
      (fun s : ℕ ↦ (s : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))))

/-- Lemma 4.10 (`lemma:alphasToConsider`, `arxiv_v2.tex:443-447`):
`α_EJR^*(E)` (and `α_EJR+^*(E)`) belongs to `ejrCandidateAlphas E` (hence is rational), and
`ejrCandidateAlphas E` contains at most `n · k` values. -/
theorem lemma_alphasToConsider {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) :
    E.optAlphaEJRRat ∈ ejrCandidateAlphas E ∧
    E.optAlphaEJRPlusRat ∈ ejrCandidateAlphas E ∧
    (ejrCandidateAlphas E).card ≤ Fintype.card V * E.size ∧
    (∃ q : ℚ, E.optAlphaEJR = (q : ℝ)) := by
  have hk_pos : 0 < E.size := E.size_pos
  have hn_pos : 0 < Fintype.card V := E.numVoters_pos
  have hmem_of_lt1 : ∀ (q : ℚ), (q : ℝ) ≤ (E.size : ℝ) / ((E.size : ℝ) + 1) →
      (∃ ℓ ∈ Finset.Icc 1 E.size, ∃ s : ℕ, s ≤ Fintype.card V ∧
        q = (s : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))) →
      q ∈ ejrCandidateAlphas E := by
    intro q hdroop ⟨ℓ, hℓ, s, _, hqeq⟩
    by_cases hs0 : s = 0
    · subst hs0; simp [hqeq, ejrCandidateAlphas]
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_image.mpr ⟨s, ?_, hqeq.symm⟩⟩
      rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have hqlt1 : (q : ℝ) < 1 := by
        have hk1 : (0 : ℝ) < (E.size : ℝ) + 1 := by positivity
        have : (E.size : ℝ) / ((E.size : ℝ) + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
        linarith
      have hcast : (q : ℝ) = (s : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) := by
        rw [hqeq]; push_cast; rfl
      rw [hcast] at hqlt1
      have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have hnr : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
      have hkr : (0 : ℝ) < E.size := E.size_pos_real
      have hmul : (s : ℝ) * (E.size : ℝ) < (ℓ : ℝ) * (Fintype.card V : ℝ) := by
        have hpos : (0 : ℝ) < (ℓ : ℝ) * (Fintype.card V : ℝ) := mul_pos hℓr hnr
        have hstep : (s : ℝ) * (E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ)) < 1 := by
          have : (s : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) =
              (s : ℝ) * (E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ)) := by ring
          linarith
        exact (div_lt_one hpos).mp hstep
      have hnat : s * E.size < Fintype.card V * ℓ := by
        have hnat' : s * E.size < ℓ * Fintype.card V := by exact_mod_cast hmul
        linarith
      have hle_num : (s + 1) * E.size ≤ Fintype.card V * ℓ + E.size - 1 := by
        have : (s + 1) * E.size = s * E.size + E.size := by ring
        omega
      have hdiv_le : s + 1 ≤ (Fintype.card V * ℓ + E.size - 1) / E.size :=
        (Nat.le_div_iff_mul_le hk_pos).mpr hle_num
      omega
  have hmem_ejr : E.optAlphaEJRRat ∈ ejrCandidateAlphas E := by
    obtain ⟨W, _, hWeq⟩ := E.exists_committee_alphaValueEJR_eq_optAlphaEJR
    have hqeq : E.optAlphaEJRRat = E.alphaValueEJRRat W := by
      have : (E.alphaValueEJRRat W : ℝ) = (E.optAlphaEJRRat : ℝ) := by
        rw [← E.alphaValueEJR_eq_alphaValueEJRRat, hWeq, E.optAlphaEJR_eq_ratCast]
      exact_mod_cast this.symm
    rw [hqeq]
    apply hmem_of_lt1
    · rw [← E.alphaValueEJR_eq_alphaValueEJRRat, hWeq]; exact E.optAlphaEJR_le_droop
    · rcases E.exists_pair_alphaValueEJRRat_eq W with h0 | ⟨ℓ, T, hℓ1, hℓ2, _, hEq⟩
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk_pos⟩, 0, Nat.zero_le _, ?_⟩
        simp [h0]
      · exact ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hℓ2⟩, _, Finset.card_le_univ _, hEq⟩
  have hmem_ejrPlus : E.optAlphaEJRPlusRat ∈ ejrCandidateAlphas E := by
    obtain ⟨W, _, hWeq⟩ := E.exists_committee_alphaValueEJRPlus_eq_optAlphaEJRPlus
    have hqeq : E.optAlphaEJRPlusRat = E.alphaValueEJRPlusRat W := by
      have : (E.alphaValueEJRPlusRat W : ℝ) = (E.optAlphaEJRPlusRat : ℝ) := by
        rw [← E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, hWeq, E.optAlphaEJRPlus_eq_ratCast]
      exact_mod_cast this.symm
    rw [hqeq]
    apply hmem_of_lt1
    · rw [← E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, hWeq]; exact E.optAlphaEJRPlus_le_droop
    · rcases E.exists_pair_alphaValueEJRPlusRat_eq W with h0 | ⟨c, ℓ, _, hℓ1, hℓ2, hEq⟩
      · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk_pos⟩, 0, Nat.zero_le _, ?_⟩
        simp [h0]
      · exact ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hℓ2⟩, _, Finset.card_le_univ _, hEq⟩
  have hcard : (ejrCandidateAlphas E).card ≤ Fintype.card V * E.size := by
    unfold ejrCandidateAlphas
    have h1 := Finset.card_insert_le (0 : ℚ) ((Finset.Icc 1 E.size).biUnion fun ℓ ↦
      (Finset.Icc 1 ((Fintype.card V * ℓ + E.size - 1) / E.size - 1)).image
        (fun s : ℕ ↦ (s : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))))
    have h2 : ((Finset.Icc 1 E.size).biUnion fun ℓ ↦
        (Finset.Icc 1 ((Fintype.card V * ℓ + E.size - 1) / E.size - 1)).image
          (fun s : ℕ ↦ (s : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))))).card ≤
        ∑ _ℓ ∈ Finset.Icc 1 E.size, (Fintype.card V - 1) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
      refine Finset.card_image_le.trans ?_
      rw [Nat.card_Icc]
      have hℓle : ℓ ≤ E.size := (Finset.mem_Icc.mp hℓ).2
      have hdiv : (Fintype.card V * ℓ + E.size - 1) / E.size ≤ Fintype.card V := by
        have hle_num : Fintype.card V * ℓ + E.size - 1 ≤ Fintype.card V * E.size + E.size - 1 := by
          have := Nat.mul_le_mul_left (Fintype.card V) hℓle
          omega
        refine le_trans (Nat.div_le_div_right hle_num) ?_
        have hsub : Fintype.card V * E.size + E.size - 1 < (Fintype.card V + 1) * E.size := by
          have hmul : (Fintype.card V + 1) * E.size = Fintype.card V * E.size + E.size := by ring
          omega
        have hlt := (Nat.div_lt_iff_lt_mul hk_pos).mpr hsub
        omega
      omega
    have hsum : ∑ _ℓ ∈ Finset.Icc 1 E.size, (Fintype.card V - 1) =
        E.size * (Fintype.card V - 1) := by
      simp [Nat.card_Icc]
    have hbound : E.size * (Fintype.card V - 1) + 1 ≤ Fintype.card V * E.size := by
      have : E.size * (Fintype.card V - 1) + E.size = E.size * Fintype.card V := by
        have h1 : Fintype.card V - 1 + 1 = Fintype.card V := by omega
        calc E.size * (Fintype.card V - 1) + E.size
            = E.size * (Fintype.card V - 1 + 1) := by ring
          _ = E.size * Fintype.card V := by rw [h1]
      nlinarith
    linarith
  exact ⟨hmem_ejr, hmem_ejrPlus, hcard, ⟨E.optAlphaEJRRat, E.optAlphaEJR_eq_ratCast⟩⟩

end Papers.arxiv_2510_19620

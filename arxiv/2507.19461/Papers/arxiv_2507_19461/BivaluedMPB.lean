module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19461.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of `{1, k}`-Priced Integral MPB + pEF1 Allocations for Bivalued Chores

This module provides an unconditional proof under standard Lean axioms of the existence of a
complete integral MPB + pEF1 allocation `(X, p)` with chore prices `p_j ∈ {1, k}` for every
`{1, k}`-bivalued chore instance (`ChoreInstance.exists_bivalued_mpb_pef1`, cited in
`main.tex:558` as Ebadian–Peters–Shah 2022 / Garg–Murhekar–Qin 2022).

The proof uses a two-phase potential maximization and price adjustment argument:
* **Phase 1**: Starting at `p_0(j) = 1` if some agent has disutility `1` for `j` (else `k`),
  maximize lexicographically `(ρ(X), -|L(X)|, ∑_{X_i ∩ M_k ≠ ∅} |X_i ∩ M_1|)`; if not yet pEF1,
  no agent reachable from `L(X)` via MPB edges is a pEF1-violator, so raising prices of all chores
  outside the reachable set `R_0` from `1` to `k` enters Phase 2.
* **Phase 2**: By strong induction on `|A_{1/k}(p)|`, keep price-`1` chores fixed, maximize
  `(ρ(X), -|L(X)|)` over price-`k` MPB reassignments; if not yet pEF1, the price-`k` reachable
  set `R ⊆ A_{1/k}(p)` contains no violator, Pigeonhole counting yields `c' = ρ/k ≥ c`, and
  lowering `B_R` from `k` to `1` strictly shrinks `|A_{1/k}(p)|` while preserving all invariants.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible BundleAllocation ChoreInstance

/-! ### Part 1: Shortest MPB alternating paths and path shifting -/

private theorem notMem_biUnion_bundle {n m : ℕ} {a : Fin m → Fin n} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) {j : Fin m} (hj : j ∈ (ofAssignment a).bundle i) :
    j ∉ S.biUnion (ofAssignment a).bundle := fun hIn ↦ by
  obtain ⟨u, huS, hju⟩ := Finset.mem_biUnion.1 hIn
  exact hi (((ofAssignment a).eq_of_mem_bundle hj hju) ▸ huS)

private theorem priceSum_const_on {m : ℕ} {p : Fin m → ℝ} {S : Finset (Fin m)} {c : ℝ}
    (h : ∀ j ∈ S, p j = c) : priceSum p S = (S.card : ℝ) * c := by
  rw [priceSum_eq_sum, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

private theorem priceExclMax_const_on {m : ℕ} {p : Fin m → ℝ} {S : Finset (Fin m)} {c : ℝ}
    (hNe : S.Nonempty) (h : ∀ j ∈ S, p j = c) :
    priceExclMax p S = ((S.card - 1 : ℕ) : ℝ) * c := by
  obtain ⟨jM, hjM, hjMEq⟩ := exists_eq_priceExclMax p hNe
  rw [← hjMEq, priceSum_const_on (fun x hx ↦ h x (Finset.mem_sdiff.1 hx).1),
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hjM), Finset.card_singleton]

private theorem priceExclMax_congr {m : ℕ} {p q : Fin m → ℝ} {S : Finset (Fin m)}
    (h : ∀ j ∈ S, p j = q j) : priceExclMax p S = priceExclMax q S := by
  rcases S.eq_empty_or_nonempty with rfl | hNe
  · simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMax q hNe
      rw [← hjEq]
      refine (priceExclMax_le_sdiff_singleton p hj).trans ?_
      rw [priceSum_eq_sum, priceSum_eq_sum]
      exact (Finset.sum_congr rfl fun x hx ↦ h x (Finset.mem_sdiff.1 hx).1).le
    · obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMax p hNe
      rw [← hjEq]
      refine (priceExclMax_le_sdiff_singleton q hj).trans ?_
      rw [priceSum_eq_sum, priceSum_eq_sum]
      exact (Finset.sum_congr rfl fun x hx ↦ (h x (Finset.mem_sdiff.1 hx).1).symm).le

private def IsMPBStep {n m : ℕ} (a : Fin m → Fin n) (mpb : Fin n → Fin m → Prop)
    (allowed : Fin m → Prop) (u w : Fin n) (c : Fin m) : Prop :=
  a c = w ∧ allowed c ∧ mpb u c

private theorem exists_shortest_path {n m : ℕ} {a : Fin m → Fin n}
    {mpb : Fin n → Fin m → Prop} {allowed : Fin m → Prop}
    {L V : Finset (Fin n)} (hdisj : Disjoint L V) {u0 v0 : Fin n}
    (hu0 : u0 ∈ L) (hv0 : v0 ∈ V)
    (hreach : Relation.ReflTransGen (fun u w ↦ ∃ c, IsMPBStep a mpb allowed u w c) u0 v0) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (u : Fin (t + 1) → Fin n) (c : Fin t → Fin m),
      u ⟨0, Nat.zero_lt_succ t⟩ ∈ L ∧
      u ⟨t, Nat.lt_succ_self t⟩ ∈ V ∧
      (∀ r : Fin t, IsMPBStep a mpb allowed (u r.castSucc) (u r.succ) (c r)) ∧
      (∀ r : Fin (t + 1), r.val ≠ 0 → u r ∉ L) ∧
      Function.Injective u ∧
      (∀ r₁ r₂ : Fin (t + 1), r₁.val + 2 ≤ r₂.val →
        ¬ ∃ c', IsMPBStep a mpb allowed (u r₁) (u r₂) c') := by
  classical
  let Step := fun u w : Fin n ↦ ∃ c, IsMPBStep a mpb allowed u w c
  have hv0L : v0 ∉ L := Finset.disjoint_right.1 hdisj hv0
  have hex_len : ∃ t : ℕ, 1 ≤ t ∧ ∃ (u : Fin (t + 1) → Fin n) (c : Fin t → Fin m),
      u ⟨0, Nat.zero_lt_succ t⟩ ∈ L ∧ u ⟨t, Nat.lt_succ_self t⟩ ∈ V ∧
      ∀ r : Fin t, IsMPBStep a mpb allowed (u r.castSucc) (u r.succ) (c r) := by
    have hconv : ∀ w, Relation.ReflTransGen Step u0 w →
        ∃ (t : ℕ) (u : Fin (t + 1) → Fin n) (c : Fin t → Fin m),
          u ⟨0, Nat.zero_lt_succ t⟩ = u0 ∧ u ⟨t, Nat.lt_succ_self t⟩ = w ∧
          ∀ r : Fin t, IsMPBStep a mpb allowed (u r.castSucc) (u r.succ) (c r) := by
      intro w hw
      induction hw with
      | refl => exact ⟨0, fun _ ↦ u0, Fin.elim0, rfl, rfl, fun r ↦ Fin.elim0 r⟩
      | @tail b d _ hbd ih =>
        obtain ⟨t, u, c, hu0', hub, hstep⟩ := ih
        obtain ⟨cLast, hcLast⟩ := hbd
        let u' : Fin (t + 2) → Fin n := fun r ↦
          if hr : r.val ≤ t then u ⟨r.val, Nat.lt_succ_of_le hr⟩ else d
        let c' : Fin (t + 1) → Fin m := fun r ↦
          if hr : r.val < t then c ⟨r.val, hr⟩ else cLast
        refine ⟨t + 1, u', c', ?_, ?_, ?_⟩
        · dsimp only [u']; rw [dite_eq_left (Nat.zero_le t)]; exact hu0'
        · dsimp only [u']; rw [dite_eq_right (by omega : ¬ (t + 1 ≤ t))]
        · intro r
          dsimp only [u', c']
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases hr : r.val < t
          · rw [dite_eq_left (by omega : r.val ≤ t), dite_eq_left (by omega : r.val + 1 ≤ t),
              dite_eq_left hr]
            exact hstep ⟨r.val, hr⟩
          · have hreq : r.val = t := by omega
            rw [dite_eq_left (by omega : r.val ≤ t), dite_eq_right (by omega : ¬ (r.val + 1 ≤ t)),
              dite_eq_right hr]
            have h1 : u ⟨r.val, Nat.lt_succ_of_le (by omega)⟩ = b := by
              convert hub using 2; exact Fin.ext hreq
            rw [h1]; exact hcLast
    obtain ⟨t, u, c, hu0', hv0', hstep⟩ := hconv v0 hreach
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      exact hv0L (hv0' ▸ hu0' ▸ hu0)
    exact ⟨t, ht_pos, u, c, hu0' ▸ hu0, hv0' ▸ hv0, hstep⟩
  let t : ℕ := Nat.find hex_len
  have ht_spec := Nat.find_spec hex_len
  have ht_min : ∀ t' < t, ¬ (1 ≤ t' ∧ ∃ (u : Fin (t' + 1) → Fin n) (c : Fin t' → Fin m),
      u ⟨0, Nat.zero_lt_succ t'⟩ ∈ L ∧ u ⟨t', Nat.lt_succ_self t'⟩ ∈ V ∧
      ∀ r : Fin t', IsMPBStep a mpb allowed (u r.castSucc) (u r.succ) (c r)) :=
    fun t' ht' ↦ Nat.find_min hex_len ht'
  obtain ⟨ht1, u, c, huL, huV, hstep⟩ := ht_spec
  refine ⟨t, ht1, u, c, huL, huV, hstep, ?_, ?_, ?_⟩
  · intro r hr0 hrL
    have hrlt := r.isLt
    by_cases hrt : r.val = t
    · exact Finset.disjoint_left.1 hdisj ((Fin.ext hrt : r = ⟨t, Nat.lt_succ_self t⟩) ▸ hrL) huV
    · refine ht_min (t - r.val) (by omega) ⟨by omega, fun s ↦ u ⟨r.val + s.val, by omega⟩,
        fun s ↦ c ⟨r.val + s.val, by omega⟩, ?_, ?_, ?_⟩
      · convert hrL using 2
      · convert huV using 2; exact Fin.ext (by dsimp only; omega)
      · intro s
        have hslt := s.isLt
        convert hstep ⟨r.val + s.val, by omega⟩ using 2
        · exact Fin.ext (by simp)
        · exact Fin.ext (by simp; omega)
  · intro r₁ r₂ hEq
    by_contra hne
    have hshort : ∀ (a₁ a₂ : Fin (t + 1)), a₁.val < a₂.val → u a₁ = u a₂ → False := by
      intro a₁ a₂ hlt huEq
      have ha2lt := a₂.isLt
      let d := a₂.val - a₁.val
      by_cases htd : t = d
      · have ha1 : a₁ = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext (by dsimp only [d] at htd ⊢; omega)
        have ha2 : a₂ = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp only [d] at htd ⊢; omega)
        rw [ha1, ha2] at huEq
        exact Finset.disjoint_left.1 hdisj (huEq ▸ huL) huV
      · refine ht_min (t - d) (by dsimp only [d]; omega) ⟨by dsimp only [d]; omega,
          fun s ↦ if s.val ≤ a₁.val then u ⟨s.val, by omega⟩
            else u ⟨s.val + d, by have := s.isLt; dsimp only [d] at *; omega⟩,
          fun s ↦ if s.val < a₁.val then c ⟨s.val, by omega⟩
            else c ⟨s.val + d, by have := s.isLt; dsimp only [d] at *; omega⟩, ?_, ?_, ?_⟩
        · dsimp only; rw [ite_eq_left (Nat.zero_le _)]; exact huL
        · dsimp only
          by_cases h1 : t - d ≤ a₁.val
          · rw [ite_eq_left h1]
            have heq1 : (⟨t - d, by omega⟩ : Fin (t + 1)) = a₁ :=
              Fin.ext (by dsimp only [d] at h1 ⊢; omega)
            have heq2 : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = a₂ :=
              Fin.ext (by dsimp only [d] at h1 ⊢; omega)
            rw [heq1, huEq, ← heq2]; exact huV
          · rw [ite_eq_right h1]
            convert huV using 2; exact Fin.ext (by dsimp only [d] at *; omega)
        · intro s
          have hslt := s.isLt
          dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases hs1 : s.val < a₁.val
          · rw [ite_eq_left (by omega : s.val ≤ a₁.val),
              ite_eq_left (by omega : s.val + 1 ≤ a₁.val), ite_eq_left hs1]
            exact hstep ⟨s.val, by omega⟩
          · by_cases hsEq : s.val = a₁.val
            · rw [ite_eq_left (by omega : s.val ≤ a₁.val),
                ite_eq_right (by omega : ¬ (s.val + 1 ≤ a₁.val)), ite_eq_right hs1]
              have h1 : u ⟨s.val, by omega⟩ = u a₂ := by rw [show (⟨s.val, _⟩ : Fin (t + 1)) = a₁
                from Fin.ext hsEq, huEq]
              rw [h1]
              convert hstep ⟨s.val + d, by dsimp only [d] at *; omega⟩ using 2
              · exact Fin.ext (by dsimp only [d]; simp; omega)
              · exact Fin.ext (by dsimp only [d]; simp; omega)
            · rw [ite_eq_right (by omega : ¬ (s.val ≤ a₁.val)),
                ite_eq_right (by omega : ¬ (s.val + 1 ≤ a₁.val)), ite_eq_right hs1]
              convert hstep ⟨s.val + d, by dsimp only [d] at *; omega⟩ using 2
              · exact Fin.ext rfl
              · exact Fin.ext (by simp; omega)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hshort r₁ r₂ hlt hEq
    · exact hshort r₂ r₁ hgt hEq.symm
  · rintro r₁ r₂ hgap ⟨c', hc'⟩
    have hr2lt := r₂.isLt
    let gap := r₂.val - r₁.val
    refine ht_min (t - gap + 1) (by dsimp only [gap]; omega) ⟨by omega,
      fun s ↦ if s.val ≤ r₁.val then u ⟨s.val, by omega⟩
        else u ⟨s.val + gap - 1, by have := s.isLt; dsimp only [gap] at *; omega⟩,
      fun s ↦ if s.val < r₁.val then c ⟨s.val, by omega⟩
        else if s.val = r₁.val then c'
        else c ⟨s.val + gap - 1, by have := s.isLt; dsimp only [gap] at *; omega⟩, ?_, ?_, ?_⟩
    · dsimp only; rw [ite_eq_left (Nat.zero_le _)]; exact huL
    · dsimp only; rw [ite_eq_right (by dsimp only [gap]; omega : ¬ (t - gap + 1 ≤ r₁.val))]
      convert huV using 2; exact Fin.ext (by dsimp only [gap]; omega)
    · intro s
      have hslt := s.isLt
      dsimp only; simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hs1 : s.val < r₁.val
      · rw [ite_eq_left (by omega : s.val ≤ r₁.val),
          ite_eq_left (by omega : s.val + 1 ≤ r₁.val), ite_eq_left hs1]
        exact hstep ⟨s.val, by omega⟩
      · by_cases hsEq : s.val = r₁.val
        · rw [ite_eq_left (by omega : s.val ≤ r₁.val),
            ite_eq_right (by omega : ¬ (s.val + 1 ≤ r₁.val)), ite_eq_right hs1, ite_eq_left hsEq]
          convert hc' using 2
          · exact Fin.ext hsEq
          · exact Fin.ext (by dsimp only [gap]; omega)
        · rw [ite_eq_right (by omega : ¬ (s.val ≤ r₁.val)),
            ite_eq_right (by omega : ¬ (s.val + 1 ≤ r₁.val)), ite_eq_right hs1, ite_eq_right hsEq]
          convert hstep ⟨s.val + gap - 1, by dsimp only [gap] at *; omega⟩ using 2
          · exact Fin.ext rfl
          · exact Fin.ext (by simp; omega)

private noncomputable def shiftAssign {n m t : ℕ} (a : Fin m → Fin n)
    (u : Fin (t + 1) → Fin n) (c : Fin t → Fin m) (start : ℕ) : Fin m → Fin n := by
  classical
  exact fun j ↦ if h : ∃ r : Fin t, start ≤ r.val ∧ c r = j then u h.choose.castSucc else a j

private theorem shiftAssign_bundles {n m t : ℕ} (a : Fin m → Fin n)
    (u : Fin (t + 1) → Fin n) (c : Fin t → Fin m) (start : ℕ)
    (hstart : start < t) (hu_inj : Function.Injective u)
    (hown : ∀ r : Fin t, a (c r) = u r.succ) :
    let a' := shiftAssign a u c start
    (∀ r : Fin t, start ≤ r.val → a' (c r) = u r.castSucc) ∧
    (∀ j : Fin m, (∀ r : Fin t, start ≤ r.val → c r ≠ j) → a' j = a j) ∧
    ((ofAssignment a').bundle (u ⟨start, by omega⟩) =
      insert (c ⟨start, hstart⟩) ((ofAssignment a).bundle (u ⟨start, by omega⟩)) ∧
      c ⟨start, hstart⟩ ∉ (ofAssignment a).bundle (u ⟨start, by omega⟩)) ∧
    ((ofAssignment a').bundle (u ⟨t, Nat.lt_succ_self t⟩) =
      ((ofAssignment a).bundle (u ⟨t, Nat.lt_succ_self t⟩)).erase (c ⟨t - 1, by omega⟩) ∧
      c ⟨t - 1, by omega⟩ ∈ (ofAssignment a).bundle (u ⟨t, Nat.lt_succ_self t⟩)) ∧
    (∀ r : Fin t, start < r.val →
      (ofAssignment a').bundle (u r.castSucc) =
        insert (c r) (((ofAssignment a).bundle (u r.castSucc)).erase (c ⟨r.val - 1, by omega⟩)) ∧
      c ⟨r.val - 1, by omega⟩ ∈ (ofAssignment a).bundle (u r.castSucc) ∧
      c r ∉ ((ofAssignment a).bundle (u r.castSucc)).erase (c ⟨r.val - 1, by omega⟩)) ∧
    (∀ h : Fin n, (∀ s : Fin (t + 1), start ≤ s.val → h ≠ u s) →
      (ofAssignment a').bundle h = (ofAssignment a).bundle h) := by
  classical
  intro a'
  have hc_inj : Function.Injective c := by
    intro r₁ r₂ hEq
    have h1 : u r₁.succ = u r₂.succ := (hown r₁).symm.trans ((congrArg a hEq).trans (hown r₂))
    exact Fin.ext (by have := congrArg Fin.val (hu_inj h1); simp at this; omega)
  have hshift_c : ∀ r : Fin t, start ≤ r.val → a' (c r) = u r.castSucc := by
    intro r hr
    have hex : ∃ r' : Fin t, start ≤ r'.val ∧ c r' = c r := ⟨r, hr, rfl⟩
    dsimp only [a', shiftAssign]
    rw [dite_eq_left hex]
    have hEq : hex.choose = r := hc_inj hex.choose_spec.2
    rw [hEq]
  have hshift_other : ∀ j : Fin m, (∀ r : Fin t, start ≤ r.val → c r ≠ j) → a' j = a j := by
    intro j hj
    have hno : ¬ ∃ r : Fin t, start ≤ r.val ∧ c r = j := fun ⟨r, hr, hEq⟩ ↦ hj r hr hEq
    dsimp only [a', shiftAssign]
    rw [dite_eq_right hno]
  refine ⟨hshift_c, hshift_other, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext j
      rw [mem_ofAssignment, Finset.mem_insert, mem_ofAssignment]
      by_cases hex : ∃ r : Fin t, start ≤ r.val ∧ c r = j
      · obtain ⟨r, hr, rfl⟩ := hex
        rw [hshift_c r hr, hown r]
        constructor
        · intro hEq
          have hrEq : r.castSucc = ⟨start, by omega⟩ := hu_inj hEq
          left; exact congrArg c (Fin.ext (by
            have := congrArg Fin.val hrEq; simp only [Fin.val_castSucc] at this; exact this))
        · rintro (hEq | hEq)
          · have hrEq : r = ⟨start, hstart⟩ := hc_inj hEq
            rw [hrEq]; rfl
          · have : r.succ = ⟨start, by omega⟩ := hu_inj hEq
            have := congrArg Fin.val this; simp at this; omega
      · push Not at hex
        rw [hshift_other j hex]
        constructor
        · exact Or.inr
        · exact fun h ↦ h.elim (fun hE ↦ absurd hE.symm (hex ⟨start, hstart⟩ (le_refl _))) id
    · rw [mem_ofAssignment, hown ⟨start, hstart⟩]
      intro hEq
      have := congrArg Fin.val (hu_inj hEq); simp at this
  · constructor
    · ext j
      rw [mem_ofAssignment, Finset.mem_erase, mem_ofAssignment]
      by_cases hex : ∃ r : Fin t, start ≤ r.val ∧ c r = j
      · obtain ⟨r, hr, rfl⟩ := hex
        rw [hshift_c r hr, hown r]
        constructor
        · intro hEq
          have := congrArg Fin.val (hu_inj hEq); simp at this; omega
        · rintro ⟨hne, hEq⟩
          have hv := congrArg Fin.val (hu_inj hEq); simp at hv
          exact absurd (congrArg c (Fin.ext (by have := r.isLt; dsimp only; omega) :
            r = ⟨t - 1, by omega⟩)) hne
      · push Not at hex
        rw [hshift_other j hex]
        exact ⟨fun h ↦ ⟨(hex ⟨t - 1, by omega⟩ (by dsimp only; omega)).symm, h⟩, fun h ↦ h.2⟩
    · rw [mem_ofAssignment, hown ⟨t - 1, by omega⟩]
      congr 1; exact Fin.ext (by simp; omega)
  · intro r hr
    have hrlt := r.isLt
    refine ⟨?_, ?_, ?_⟩
    · ext j
      rw [mem_ofAssignment, Finset.mem_insert, Finset.mem_erase, mem_ofAssignment]
      by_cases hex : ∃ s : Fin t, start ≤ s.val ∧ c s = j
      · obtain ⟨s, hs, rfl⟩ := hex
        rw [hshift_c s hs, hown s]
        constructor
        · intro hEq
          have hv := congrArg Fin.val (hu_inj hEq)
          simp only [Fin.val_castSucc] at hv
          left; exact congrArg c (Fin.ext hv)
        · rintro (hEq | ⟨hne, hEq⟩)
          · rw [hc_inj hEq]
          · have hv := congrArg Fin.val (hu_inj hEq); simp at hv
            exact absurd (congrArg c (Fin.ext (by have := s.isLt; dsimp only; omega) :
              s = ⟨r.val - 1, by omega⟩)) hne
      · push Not at hex
        rw [hshift_other j hex]
        have h1 : j ≠ c r := (hex r (by omega)).symm
        have h2 : j ≠ c ⟨r.val - 1, by omega⟩ :=
          (hex ⟨r.val - 1, by omega⟩ (by dsimp only; omega)).symm
        simp [h1, h2]
    · rw [mem_ofAssignment, hown ⟨r.val - 1, by omega⟩]
      congr 1; exact Fin.ext (by simp; omega)
    · intro hm
      have h1 := (Finset.mem_erase.1 hm).2
      rw [mem_ofAssignment, hown r] at h1
      have := congrArg Fin.val (hu_inj h1); simp at this
  · intro h hh
    ext j
    rw [mem_ofAssignment, mem_ofAssignment]
    by_cases hex : ∃ r : Fin t, start ≤ r.val ∧ c r = j
    · obtain ⟨r, hr, rfl⟩ := hex
      rw [hshift_c r hr, hown r]
      constructor
      · intro hEq; exact absurd hEq.symm (hh r.castSucc (by simp only [Fin.val_castSucc]; exact hr))
      · intro hEq; exact absurd hEq.symm (hh r.succ (by simp; omega))
    · push Not at hex
      rw [hshift_other j hex]

/-- Shared contradiction lemma for `(ρ, -|L|)`-maximality when shifting along a path `u 0 .. u t`
from `start = 0` keeps all agents on the path strictly above `ρ`. -/
private theorem shift0_contradiction {n m t : ℕ} (hn : 0 < n) {p : Fin m → ℝ}
    {Feas : Finset (Fin m → Fin n)} {aStar : Fin m → Fin n}
    {u : Fin (t + 1) → Fin n} {cs : Fin t → Fin m} (ht1 : 1 ≤ t)
    (hu_inj : Function.Injective u) (hown : ∀ r : Fin t, aStar (cs r) = u r.succ)
    (let_rho : (Fin m → Fin n) → ℝ)
    (hrho_def : ∀ a : Fin m → Fin n,
      let_rho a = (Finset.univ.image fun i : Fin n ↦
        priceSum p ((ofAssignment a).bundle i)).min' (by
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact Finset.univ_nonempty.image _))
    (haStar_max : ∀ a ∈ Feas, let_rho a ≤ let_rho aStar)
    (haStar_minL : ∀ a ∈ Feas, let_rho a = let_rho aStar →
      (Finset.univ.filter fun i : Fin n ↦
        priceSum p ((ofAssignment aStar).bundle i) = let_rho aStar).card ≤
      (Finset.univ.filter fun i : Fin n ↦
        priceSum p ((ofAssignment a).bundle i) = let_rho a).card)
    (hu0L : priceSum p ((ofAssignment aStar).bundle (u ⟨0, Nat.zero_lt_succ t⟩)) = let_rho aStar)
    (ha'_feas : shiftAssign aStar u cs 0 ∈ Feas)
    (hearn_u0 : let_rho aStar <
      priceSum p ((ofAssignment (shiftAssign aStar u cs 0)).bundle (u ⟨0, Nat.zero_lt_succ t⟩)))
    (hearn_ut : let_rho aStar <
      priceSum p ((ofAssignment (shiftAssign aStar u cs 0)).bundle (u ⟨t, Nat.lt_succ_self t⟩)))
    (hearn_mid : ∀ r : Fin t, 0 < r.val →
      let_rho aStar < priceSum p ((ofAssignment (shiftAssign aStar u cs 0)).bundle (u r.castSucc)) ∨
        priceSum p ((ofAssignment (shiftAssign aStar u cs 0)).bundle (u r.castSucc)) =
          priceSum p ((ofAssignment aStar).bundle (u r.castSucc))) :
    False := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a' := shiftAssign aStar u cs 0
  have hb := shiftAssign_bundles aStar u cs 0 (by omega) hu_inj hown
  have hrho_le : ∀ (a : Fin m → Fin n) (i : Fin n),
      let_rho a ≤ priceSum p ((ofAssignment a).bundle i) := fun a i ↦ by
    rw [hrho_def a]
    exact Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun x : Fin n ↦ priceSum p ((ofAssignment a).bundle x))
        (Finset.mem_univ i))
  have hrho_ge : let_rho aStar ≤ let_rho a' := by
    rw [hrho_def a']
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hy
    by_cases hex : ∃ s : Fin (t + 1), h = u s
    · obtain ⟨s, rfl⟩ := hex
      by_cases hs0 : s.val = 0
      · have : s = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext hs0; rw [this]; exact hearn_u0.le
      · by_cases hst : s.val = t
        · have : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hst; rw [this]; exact hearn_ut.le
        · have hslt := s.isLt
          have hcast : s = (⟨s.val, by omega⟩ : Fin t).castSucc := Fin.ext rfl
          rw [hcast]
          rcases hearn_mid ⟨s.val, by omega⟩ (by dsimp only; omega) with hgt | hEq
          · exact hgt.le
          · rw [hEq]; exact hrho_le aStar _
    · push Not at hex
      rw [hb.2.2.2.2.2 h (fun s _ ↦ hex s)]; exact hrho_le aStar h
  have hrho_eq : let_rho a' = let_rho aStar := le_antisymm (haStar_max a' ha'_feas) hrho_ge
  let La := Finset.univ.filter fun i : Fin n ↦
    priceSum p ((ofAssignment aStar).bundle i) = let_rho aStar
  let La' := Finset.univ.filter fun i : Fin n ↦
    priceSum p ((ofAssignment a').bundle i) = let_rho a'
  have hLsub : La' ⊂ La := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun h hh ↦ ?_, fun hEq ↦ ?_⟩
    · have hce : priceSum p ((ofAssignment a').bundle h) = let_rho aStar :=
        hrho_eq ▸ (Finset.mem_filter.1 hh).2
      by_cases hex : ∃ s : Fin (t + 1), h = u s
      · obtain ⟨s, rfl⟩ := hex
        by_cases hs0 : s.val = 0
        · have : s = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext hs0; rw [this] at hce; linarith
        · by_cases hst : s.val = t
          · have : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hst; rw [this] at hce; linarith
          · have hslt := s.isLt
            have hcast : s = (⟨s.val, by omega⟩ : Fin t).castSucc := Fin.ext rfl
            rw [hcast] at hce ⊢
            rcases hearn_mid ⟨s.val, by omega⟩ (by dsimp only; omega) with hgt | hEq
            · linarith
            · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq.symm.trans hce⟩
      · push Not at hex
        rw [hb.2.2.2.2.2 h (fun s _ ↦ hex s)] at hce
        exact Finset.mem_filter.2 ⟨Finset.mem_univ h, hce⟩
    · have hu0La : u ⟨0, Nat.zero_lt_succ t⟩ ∈ La :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hu0L⟩
      have : u ⟨0, Nat.zero_lt_succ t⟩ ∈ La' := hEq ▸ hu0La
      have hce : priceSum p ((ofAssignment a').bundle (u ⟨0, Nat.zero_lt_succ t⟩)) =
          let_rho aStar := hrho_eq ▸ (Finset.mem_filter.1 this).2
      linarith
  have h1 := haStar_minL a' ha'_feas hrho_eq
  have h2 := Finset.card_lt_card hLsub
  dsimp only [La, La'] at h2
  omega

/-! ### Part 2: Balanced constant-price helper & `{1, k}` MPB characterization -/

private theorem exists_balanced_isPEF1_const {n m : ℕ} (hn : 0 < n) {c0 : ℝ} (hc0 : 0 ≤ c0) :
    ∃ a : Fin m → Fin n, IsPEF1 (fun _ ↦ c0) (ofAssignment a) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let minCard : (Fin m → Fin n) → ℕ := fun a ↦
    (Finset.univ.image fun i : Fin n ↦ ((ofAssignment a).bundle i).card).min'
      (Finset.univ_nonempty.image _)
  let Lset : (Fin m → Fin n) → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun i : Fin n ↦ ((ofAssignment a).bundle i).card = minCard a
  let score : (Fin m → Fin n) → ℕ := fun a ↦ minCard a * (n + 1) + (n - (Lset a).card)
  obtain ⟨a, _, ha_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin n)) score Finset.univ_nonempty
  have hLcard_le : ∀ b : Fin m → Fin n, (Lset b).card ≤ n := fun b ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hmin_le : ∀ (b : Fin m → Fin n) (i : Fin n), minCard b ≤ ((ofAssignment b).bundle i).card :=
    fun b i ↦ Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun x : Fin n ↦ ((ofAssignment b).bundle x).card)
        (Finset.mem_univ i))
  have hLne : (Lset a).Nonempty := by
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.1
      ((Finset.univ.image fun i : Fin n ↦ ((ofAssignment a).bundle i).card).min'_mem
        (Finset.univ_nonempty.image _))
    exact ⟨u0, Finset.mem_filter.2 ⟨Finset.mem_univ u0, hu0⟩⟩
  have hcard_le : ∀ i : Fin n, ((ofAssignment a).bundle i).card ≤ minCard a + 1 := by
    intro i
    by_contra hgt
    obtain ⟨u0, hu0L⟩ := hLne
    have hu0_eq : ((ofAssignment a).bundle u0).card = minCard a := (Finset.mem_filter.1 hu0L).2
    have hiu0 : i ≠ u0 := fun hEq ↦ by rw [hEq] at hgt; omega
    obtain ⟨j, hj⟩ : ((ofAssignment a).bundle i).Nonempty := Finset.card_pos.1 (by omega)
    let a' : Fin m → Fin n := Function.update a j u0
    have hb_u0 : ((ofAssignment a').bundle u0).card = minCard a + 1 := by
      have hEq : (ofAssignment a').bundle u0 = insert j ((ofAssignment a).bundle u0) := by
        ext c; simp only [mem_ofAssignment, Finset.mem_insert, a', Function.update_apply]
        by_cases hcj : c = j <;> simp [hcj]
      have hnot : j ∉ (ofAssignment a).bundle u0 := fun hIn ↦
        hiu0 ((mem_ofAssignment.1 hj).symm.trans (mem_ofAssignment.1 hIn))
      rw [hEq, Finset.card_insert_of_notMem hnot, hu0_eq]
    have hb_i : ((ofAssignment a').bundle i).card = ((ofAssignment a).bundle i).card - 1 := by
      have hEq : (ofAssignment a').bundle i = ((ofAssignment a).bundle i).erase j := by
        ext c; simp only [mem_ofAssignment, Finset.mem_erase, a', Function.update_apply]
        by_cases hcj : c = j <;> simp [hcj, hiu0.symm]
      rw [hEq, Finset.card_erase_of_mem hj]
    have hb_other : ∀ h : Fin n, h ≠ i → h ≠ u0 →
        (ofAssignment a').bundle h = (ofAssignment a).bundle h := by
      intro h hhi hhu0
      ext c; simp only [mem_ofAssignment, a', Function.update_apply]
      by_cases hcj : c = j
      · subst hcj; simp [hhu0.symm, mem_ofAssignment.1 hj, hhi.symm]
      · simp [hcj]
    have hmin_ge : minCard a ≤ minCard a' := by
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hy
      by_cases hhu0 : h = u0
      · rw [hhu0, hb_u0]; omega
      · by_cases hhi : h = i
        · rw [hhi, hb_i]; omega
        · rw [hb_other h hhi hhu0]; exact hmin_le a h
    have hscore_gt : score a < score a' := by
      dsimp only [score]
      by_cases hgtM : minCard a < minCard a'
      · have h1 := hLcard_le a'; have h2 := hLcard_le a
        have : minCard a * (n + 1) + (n + 1) ≤ minCard a' * (n + 1) := by
          rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right (n + 1) (by omega)
        omega
      · have heqM : minCard a' = minCard a := by omega
        have hsub : Lset a' ⊂ Lset a := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun h hh ↦ ?_, fun hEq ↦ ?_⟩
          · have hce : ((ofAssignment a').bundle h).card = minCard a :=
              heqM ▸ (Finset.mem_filter.1 hh).2
            have hhu0 : h ≠ u0 := fun hE ↦ by rw [hE, hb_u0] at hce; omega
            have hhi : h ≠ i := fun hE ↦ by rw [hE, hb_i] at hce; omega
            rw [hb_other h hhi hhu0] at hce
            exact Finset.mem_filter.2 ⟨Finset.mem_univ h, hce⟩
          · have hu0' : u0 ∈ Lset a' := hEq ▸ hu0L
            have hce : ((ofAssignment a').bundle u0).card = minCard a :=
              heqM ▸ (Finset.mem_filter.1 hu0').2
            rw [hb_u0] at hce; omega
        have hltL : (Lset a').card < (Lset a).card := Finset.card_lt_card hsub
        have := hLcard_le a; have := hLcard_le a'
        rw [heqM]; omega
    have := ha_max a' (Finset.mem_univ a')
    omega
  refine ⟨a, ?_⟩
  rw [isPEF1_iff_priceExclMax (fun _ ↦ hc0)]
  intro i h
  have hsum_const : ∀ S : Finset (Fin m), priceSum (fun _ ↦ c0) S = (S.card : ℝ) * c0 := fun S ↦ by
    rw [priceSum_eq_sum, Finset.sum_const, nsmul_eq_mul]
  rcases ((ofAssignment a).bundle i).eq_empty_or_nonempty with hEmp | hNe
  · rw [hEmp, priceExclMax_empty, hsum_const]
    exact mul_nonneg (Nat.cast_nonneg _) hc0
  · obtain ⟨j, hj⟩ := hNe
    calc
      priceExclMax (fun _ ↦ c0) ((ofAssignment a).bundle i)
          ≤ priceSum (fun _ ↦ c0) ((ofAssignment a).bundle i \ {j}) :=
            priceExclMax_le_sdiff_singleton _ hj
      _ = (((ofAssignment a).bundle i \ {j}).card : ℝ) * c0 := hsum_const _
      _ ≤ (((ofAssignment a).bundle h).card : ℝ) * c0 := by
          refine mul_le_mul_of_nonneg_right ?_ hc0
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hj), Finset.card_singleton]
          have h1 := hcard_le i; have h2 := hmin_le a h
          exact_mod_cast
            (by omega : ((ofAssignment a).bundle i).card - 1 ≤ ((ofAssignment a).bundle h).card)
      _ = priceSum (fun _ ↦ c0) ((ofAssignment a).bundle h) := (hsum_const _).symm

private theorem biv_mpb_char {n m : ℕ} {I : ChoreInstance n m} {k : ℝ} (hk : 1 < k)
    (hbiv : I.IsOneKBivalued k) {p : Fin m → ℝ} (hp1k : ∀ j, p j = 1 ∨ p j = k)
    {jK : Fin m} (hjK : p jK = k) (i : Fin n) :
    let inA1k : Prop := ∃ c : Fin m, p c = k ∧ I.disutility i c = 1
    (inA1k → ∀ j : Fin m, (∀ c : Fin m, I.disutility i j / p j ≤ I.disutility i c / p c) ↔
      p j = k ∧ I.disutility i j = 1) ∧
    (¬ inA1k → ∀ j : Fin m, (∀ c : Fin m, I.disutility i j / p j ≤ I.disutility i c / p c) ↔
      p j = k ∨ I.disutility i j = 1) := by
  intro inA1k
  have hbiv' := ((I.isOneKBivalued_iff).1 hbiv).2
  have hk0 : 0 < k := by linarith
  have h1_lt_k : (1 : ℝ) / k < 1 := (div_lt_one hk0).2 hk
  constructor
  · rintro ⟨c0, hc0p, hc0d⟩ j
    constructor
    · intro hmin
      have hle : I.disutility i j / p j ≤ 1 / k := by simpa [hc0p, hc0d] using hmin c0
      rcases hp1k j with hp1 | hpk <;> rcases hbiv' i j with hd1 | hdk
      · rw [hp1, hd1, div_one] at hle; linarith
      · rw [hp1, hdk, div_one] at hle; linarith
      · exact ⟨hpk, hd1⟩
      · rw [hpk, hdk, div_self hk0.ne'] at hle; linarith
    · rintro ⟨hpk, hd1⟩ c
      rw [hpk, hd1]
      rcases hp1k c with hcp1 | hcpk <;> rcases hbiv' i c with hcd1 | hcdk
      · rw [hcp1, hcd1, div_one]; exact h1_lt_k.le
      · rw [hcp1, hcdk, div_one]; linarith
      · rw [hcpk, hcd1]
      · rw [hcpk, hcdk, div_self hk0.ne']; exact h1_lt_k.le
  · intro hnot j
    have hallK : ∀ c : Fin m, p c = k → I.disutility i c = k := fun c hcp ↦ by
      rcases hbiv' i c with h1 | hk'
      · exact absurd ⟨c, hcp, h1⟩ hnot
      · exact hk'
    constructor
    · intro hmin
      have hle : I.disutility i j / p j ≤ 1 := by
        have h1 := hmin jK
        rw [hjK, hallK jK hjK, div_self hk0.ne'] at h1
        exact h1
      rcases hp1k j with hp1 | hpk
      · right
        rcases hbiv' i j with hd1 | hdk
        · exact hd1
        · rw [hp1, hdk, div_one] at hle; linarith
      · exact Or.inl hpk
    · intro hor c
      have hLHS : I.disutility i j / p j = 1 := by
        rcases hor with hpk | hd1
        · rw [hpk, hallK j hpk, div_self hk0.ne']
        · rcases hp1k j with hp1 | hpk
          · rw [hp1, hd1, div_one]
          · exact absurd ⟨j, hpk, hd1⟩ hnot
      rw [hLHS]
      rcases hp1k c with hcp1 | hcpk <;> rcases hbiv' i c with hcd1 | hcdk
      · rw [hcp1, hcd1, div_one]
      · rw [hcp1, hcdk, div_one]; exact hk.le
      · exact absurd ⟨c, hcpk, hcd1⟩ hnot
      · rw [hcpk, hcdk, div_self hk0.ne']

/-! ### Part 3: Phase 2 (strong induction on `|A_{1/k}(p)|`) & Phase 1 -/

private theorem exists_bivalued_mpb_pef1_phase2 {n m : ℕ} (I : ChoreInstance n m)
    (hn : 0 < n) {k : ℝ} (hk : 1 < k) (hbiv : I.IsOneKBivalued k) :
    ∀ N : ℕ, ∀ (p : Fin m → ℝ) (aPrev : Fin m → Fin n) (c : ℕ),
      (∀ j, p j = 1 ∨ p j = k) →
      (∃ jK : Fin m, p jK = k) →
      I.IsMPB (ofAssignment aPrev) p →
      1 ≤ c →
      let Pk : Finset (Fin m) := Finset.univ.filter fun j ↦ p j = k
      let A1k : Finset (Fin n) := Finset.univ.filter fun i ↦
        ∃ j : Fin m, p j = k ∧ I.disutility i j = 1
      A1k.card = N →
      (∀ v ∈ A1k, c ≤ ((ofAssignment aPrev).bundle v).card) →
      (∀ w ∉ A1k, priceExclMax p ((ofAssignment aPrev).bundle w \ Pk) ≤ ((c - 1 : ℕ) : ℝ)) →
      (∀ i : Fin n, ((c - 1 : ℕ) : ℝ) ≤ priceSum p ((ofAssignment aPrev).bundle i)) →
      ∃ (X : BundleAllocation n m) (p' : Fin m → ℝ),
        X.IsComplete ∧ I.IsMPB X p' ∧ IsPEF1 p' X ∧ ∀ j : Fin m, p' j = 1 ∨ p' j = k := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hk0 : 0 < k := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p aPrev c hp1k ⟨jK, hjK⟩ hmpbPrev hc1 Pk A1k hNcard hA1k_card hA1_excl hrhoPrev
    have hp_pos : ∀ j : Fin m, 0 < p j := fun j ↦ by rcases hp1k j with h | h <;> linarith
    have hp_nn : ∀ j : Fin m, 0 ≤ p j := fun j ↦ (hp_pos j).le
    let mpb : Fin n → Fin m → Prop := fun i j ↦
      ∀ c' : Fin m, I.disutility i j / p j ≤ I.disutility i c' / p c'
    let Feas : Finset (Fin m → Fin n) := Finset.univ.filter fun a : Fin m → Fin n ↦
      (∀ j : Fin m, mpb (a j) j) ∧ (∀ j : Fin m, p j = 1 → a j = aPrev j)
    have haPrev_feas : aPrev ∈ Feas := Finset.mem_filter.2 ⟨Finset.mem_univ aPrev,
      fun j ↦ ((I.isMPB_iff).1 hmpbPrev).2 (aPrev j) j (mem_ofAssignment.2 rfl), fun _ _ ↦ rfl⟩
    let rho : (Fin m → Fin n) → ℝ := fun a ↦
      (Finset.univ.image fun i : Fin n ↦ priceSum p ((ofAssignment a).bundle i)).min'
        (Finset.univ_nonempty.image _)
    let Lset : (Fin m → Fin n) → Finset (Fin n) := fun a ↦
      Finset.univ.filter fun i : Fin n ↦ priceSum p ((ofAssignment a).bundle i) = rho a
    obtain ⟨aMaxR, haMaxR_mem, haMaxR_max⟩ :=
      Finset.exists_max_image Feas rho ⟨aPrev, haPrev_feas⟩
    let FeasMax : Finset (Fin m → Fin n) := Feas.filter fun a ↦ rho a = rho aMaxR
    obtain ⟨aStar, haStar_mem, haStar_minL⟩ :=
      Finset.exists_min_image FeasMax (fun a ↦ (Lset a).card)
        ⟨aMaxR, Finset.mem_filter.2 ⟨haMaxR_mem, rfl⟩⟩
    have haStar_feas : aStar ∈ Feas := (Finset.mem_filter.1 haStar_mem).1
    have haStar_mpb : ∀ j : Fin m, mpb (aStar j) j := (Finset.mem_filter.1 haStar_feas).2.1
    have haStar_fix1 : ∀ j : Fin m, p j = 1 → aStar j = aPrev j :=
      (Finset.mem_filter.1 haStar_feas).2.2
    have haStar_rho_max : ∀ a ∈ Feas, rho a ≤ rho aStar := fun a ha ↦
      (Finset.mem_filter.1 haStar_mem).2 ▸ haMaxR_max a ha
    have haStar_L_min : ∀ a ∈ Feas, rho a = rho aStar →
        (Lset aStar).card ≤ (Lset a).card := fun a ha hEq ↦
      haStar_minL a (Finset.mem_filter.2 ⟨ha, hEq.trans (Finset.mem_filter.1 haStar_mem).2⟩)
    have hrho_le : ∀ (a : Fin m → Fin n) (i : Fin n),
        rho a ≤ priceSum p ((ofAssignment a).bundle i) := fun a i ↦
      Finset.min'_le _ _
        (Finset.mem_image_of_mem (fun x : Fin n ↦ priceSum p ((ofAssignment a).bundle x))
          (Finset.mem_univ i))
    have hLne : (Lset aStar).Nonempty := by
      obtain ⟨u0, _, hu0⟩ := Finset.mem_image.1
        ((Finset.univ.image fun i : Fin n ↦ priceSum p ((ofAssignment aStar).bundle i)).min'_mem
          (Finset.univ_nonempty.image _))
      exact ⟨u0, Finset.mem_filter.2 ⟨Finset.mem_univ u0, hu0⟩⟩
    have haStar_isMPB : I.IsMPB (ofAssignment aStar) p :=
      (I.isMPB_iff).2 ⟨hp_pos, fun i j hj c' ↦ (mem_ofAssignment.1 hj) ▸ haStar_mpb j c'⟩
    by_cases hpef1 : IsPEF1 p (ofAssignment aStar)
    · exact ⟨ofAssignment aStar, p, isComplete_ofAssignment aStar, haStar_isMPB, hpef1, hp1k⟩
    · let V : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
        rho aStar < priceExclMax p ((ofAssignment aStar).bundle v)
      have hV_ne : V.Nonempty := by
        rw [isPEF1_iff_priceExclMax hp_nn] at hpef1
        push Not at hpef1
        obtain ⟨v, h, hlt⟩ := hpef1
        exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, (hrho_le aStar h).trans_lt hlt⟩⟩
      have hdisj_LV : Disjoint (Lset aStar) V := by
        rw [Finset.disjoint_left]
        intro i hiL hiV
        have h1 := (Finset.mem_filter.1 hiL).2
        have h2 := (Finset.mem_filter.1 hiV).2
        linarith [priceExclMax_le_priceSum hp_nn ((ofAssignment aStar).bundle i)]
      have hdiff_Pk_eq : ∀ w : Fin n,
          (ofAssignment aStar).bundle w \ Pk = (ofAssignment aPrev).bundle w \ Pk := by
        intro w; ext j
        simp only [Finset.mem_sdiff, mem_ofAssignment, Pk, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨ha, hne⟩
          exact ⟨(haStar_fix1 j ((hp1k j).resolve_right hne)).symm.trans ha, hne⟩
        · rintro ⟨ha, hne⟩
          exact ⟨(haStar_fix1 j ((hp1k j).resolve_right hne)).trans ha, hne⟩
      have hA1k_sub_Pk : ∀ (a : Fin m → Fin n), (∀ j, mpb (a j) j) →
          ∀ v ∈ A1k, (ofAssignment a).bundle v ⊆ Pk := by
        intro a hampb v hv j hj
        have hchar := (biv_mpb_char hk hbiv hp1k hjK v).1 (Finset.mem_filter.1 hv).2 j
        exact Finset.mem_filter.2 ⟨Finset.mem_univ j,
          (hchar.1 ((mem_ofAssignment.1 hj) ▸ hampb j)).1⟩
      have hrho_ge_cm1 : ((c - 1 : ℕ) : ℝ) ≤ rho aStar := by
        have h1 : ((c - 1 : ℕ) : ℝ) ≤ rho aPrev := by
          refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact hrhoPrev i
        exact h1.trans (haStar_rho_max aPrev haPrev_feas)
      have hV_owns_Pk : ∀ v ∈ V, ∃ j ∈ (ofAssignment aStar).bundle v, p j = k := by
        intro v hv
        by_contra hno
        push Not at hno
        have hsub : (ofAssignment aStar).bundle v = (ofAssignment aStar).bundle v \ Pk := by
          ext j
          simp only [Finset.mem_sdiff, Pk, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_self_and]
          exact fun hj ↦ hno j hj
        have hv_lt := (Finset.mem_filter.1 hv).2
        by_cases hvA : v ∈ A1k
        · have hemp : (ofAssignment aStar).bundle v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            exact hno j hj (Finset.mem_filter.1 (hA1k_sub_Pk aStar haStar_mpb v hvA hj)).2
          rw [hemp, priceExclMax_empty] at hv_lt
          linarith [hrho_ge_cm1, Nat.cast_nonneg (α := ℝ) (c - 1)]
        · have h1 := hA1_excl v hvA
          rw [← hdiff_Pk_eq v, ← hsub] at h1
          linarith
      let Step := fun u w : Fin n ↦ ∃ j, IsMPBStep aStar mpb (fun j ↦ p j = k) u w j
      let R : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
        ∃ u0 ∈ Lset aStar, Relation.ReflTransGen Step u0 w
      have hR_disj_V : Disjoint R V := by
        rw [Finset.disjoint_left]
        intro v hvR hvV
        obtain ⟨u0, hu0L, hreach⟩ := (Finset.mem_filter.1 hvR).2
        obtain ⟨t, ht1, u, cs, hu0, hut, hstep, _, hu_inj, _⟩ :=
          exists_shortest_path hdisj_LV hu0L hvV hreach
        have hb := shiftAssign_bundles aStar u cs 0 (by omega) hu_inj (fun r ↦ (hstep r).1)
        refine shift0_contradiction hn ht1 hu_inj (fun r ↦ (hstep r).1) rho (fun _ ↦ rfl)
          haStar_rho_max haStar_L_min (Finset.mem_filter.1 hu0).2 ?_ ?_ ?_ ?_
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_, fun j hp1 ↦ ?_⟩
          · by_cases hex : ∃ r : Fin t, 0 ≤ r.val ∧ cs r = j
            · obtain ⟨r, hr, rfl⟩ := hex; rw [hb.1 r hr]; exact (hstep r).2.2
            · push Not at hex; rw [hb.2.1 j hex]; exact haStar_mpb j
          · have hno : ∀ r : Fin t, 0 ≤ r.val → cs r ≠ j := fun r _ hEq ↦ by
              have hpk : p j = k := hEq ▸ (hstep r).2.1; linarith
            rw [hb.2.1 j hno]; exact haStar_fix1 j hp1
        · rw [hb.2.2.1.1, priceSum_eq_sum, Finset.sum_insert hb.2.2.1.2, ← priceSum_eq_sum,
            (hstep ⟨0, by omega⟩).2.1, (Finset.mem_filter.1 hu0).2]
          linarith
        · rw [hb.2.2.2.1.1, Finset.erase_eq]
          exact lt_of_lt_of_le (Finset.mem_filter.1 hut).2
            (priceExclMax_le_sdiff_singleton p hb.2.2.2.1.2)
        · intro r hr
          right
          obtain ⟨hEq, hIn, hNot⟩ := hb.2.2.2.2.1 r hr
          rw [hEq, priceSum_eq_sum, Finset.sum_insert hNot, Finset.erase_eq, ← priceSum_eq_sum,
            priceSum_sdiff_singleton_eq p hIn, (hstep r).2.1, (hstep ⟨r.val - 1, by omega⟩).2.1]
          ring
      have hR_sub_A1k : R ⊆ A1k := by
        intro u huR
        by_contra huNot
        obtain ⟨u0, hu0L, hreach⟩ := (Finset.mem_filter.1 huR).2
        obtain ⟨v, hvV⟩ := hV_ne
        obtain ⟨j, hjv, hjpk⟩ := hV_owns_Pk v hvV
        have hmpb_uj : mpb u j :=
          ((biv_mpb_char hk hbiv hp1k hjK u).2
            (fun h ↦ huNot (Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩)) j).2 (Or.inl hjpk)
        have hvR : v ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ v, u0, hu0L,
          Relation.ReflTransGen.tail hreach ⟨j, mem_ofAssignment.1 hjv, hjpk, hmpb_uj⟩⟩
        exact Finset.disjoint_left.1 hR_disj_V hvR hvV
      obtain ⟨u0, hu0L⟩ := hLne
      have hu0R : u0 ∈ R :=
        Finset.mem_filter.2 ⟨Finset.mem_univ u0, u0, hu0L, Relation.ReflTransGen.refl⟩
      have hsum_R_k : ∀ v ∈ R, priceSum p ((ofAssignment aStar).bundle v) =
          (((ofAssignment aStar).bundle v).card : ℝ) * k := fun v hvR ↦
        priceSum_const_on fun j hj ↦
          (Finset.mem_filter.1 (hA1k_sub_Pk aStar haStar_mpb v (hR_sub_A1k hvR) hj)).2
      let c' : ℕ := ((ofAssignment aStar).bundle u0).card
      have hrho_eq_c'k : rho aStar = (c' : ℝ) * k := by
        rw [← (Finset.mem_filter.1 hu0L).2, hsum_R_k u0 hu0R]
      have hR_card_le : ∀ v ∈ R, ((ofAssignment aStar).bundle v).card ≤ c' + 1 := by
        intro v hvR
        have hvNotV : v ∉ V := Finset.disjoint_left.1 hR_disj_V hvR
        have hle : priceExclMax p ((ofAssignment aStar).bundle v) ≤ rho aStar :=
          not_lt.1 fun hlt ↦ hvNotV (Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩)
        rcases ((ofAssignment aStar).bundle v).eq_empty_or_nonempty with hEmp | hNe
        · simp [hEmp]
        · have hsub_eq := priceExclMax_const_on hNe fun c1 hc1 ↦
            (Finset.mem_filter.1 (hA1k_sub_Pk aStar haStar_mpb v (hR_sub_A1k hvR) hc1)).2
          rw [hsub_eq, hrho_eq_c'k] at hle
          have hleNat : ((ofAssignment aStar).bundle v).card - 1 ≤ c' :=
            Nat.cast_le.1 (le_of_mul_le_mul_right hle hk0)
          omega
      have hPrev_sub_Star : R.biUnion (ofAssignment aPrev).bundle ⊆
          R.biUnion (ofAssignment aStar).bundle := by
        intro j hj
        obtain ⟨v, hvR, hjv⟩ := Finset.mem_biUnion.1 hj
        have hmpbPrev_fn : ∀ c1, mpb (aPrev c1) c1 := (Finset.mem_filter.1 haPrev_feas).2.1
        have hpk : p j = k :=
          (Finset.mem_filter.1 (hA1k_sub_Pk aPrev hmpbPrev_fn v (hR_sub_A1k hvR) hjv)).2
        have hmpb_vj : mpb v j := (mem_ofAssignment.1 hjv) ▸ hmpbPrev_fn j
        obtain ⟨u1, hu1L, hreach⟩ := (Finset.mem_filter.1 hvR).2
        have hwR : aStar j ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, u1, hu1L,
          Relation.ReflTransGen.tail hreach ⟨j, rfl, hpk, hmpb_vj⟩⟩
        exact Finset.mem_biUnion.2 ⟨aStar j, hwR, mem_ofAssignment.2 rfl⟩
      have hc_le_c' : c ≤ c' := by
        have hdisj_prev : (R : Set (Fin n)).PairwiseDisjoint (ofAssignment aPrev).bundle :=
          fun a _ b _ hab ↦ (ofAssignment aPrev).pairwiseDisjoint hab
        have hdisj_star : (R : Set (Fin n)).PairwiseDisjoint (ofAssignment aStar).bundle :=
          fun a _ b _ hab ↦ (ofAssignment aStar).pairwiseDisjoint hab
        have h1 : R.card * c ≤ ∑ v ∈ R, ((ofAssignment aPrev).bundle v).card := by
          calc R.card * c = ∑ _v ∈ R, c := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ R, ((ofAssignment aPrev).bundle v).card :=
                Finset.sum_le_sum fun v hv ↦ hA1k_card v (hR_sub_A1k hv)
        have h2 : ∑ v ∈ R, ((ofAssignment aPrev).bundle v).card ≤
            ∑ v ∈ R, ((ofAssignment aStar).bundle v).card := by
          rw [← Finset.card_biUnion hdisj_prev, ← Finset.card_biUnion hdisj_star]
          exact Finset.card_le_card hPrev_sub_Star
        have h3 : ∑ v ∈ R, ((ofAssignment aStar).bundle v).card + 1 ≤ R.card * (c' + 1) := by
          have hsum_erase : ∑ v ∈ R.erase u0, ((ofAssignment aStar).bundle v).card ≤
              (R.erase u0).card * (c' + 1) := by
            calc ∑ v ∈ R.erase u0, ((ofAssignment aStar).bundle v).card
                ≤ ∑ _v ∈ R.erase u0, (c' + 1) :=
                  Finset.sum_le_sum fun v hv ↦ hR_card_le v (Finset.mem_of_mem_erase hv)
              _ = (R.erase u0).card * (c' + 1) := by rw [Finset.sum_const, smul_eq_mul]
          rw [Finset.card_erase_of_mem hu0R] at hsum_erase
          rw [← Finset.add_sum_erase _ _ hu0R]
          have hRpos : 1 ≤ R.card := Finset.card_pos.2 ⟨u0, hu0R⟩
          have hmul : (R.card - 1) * (c' + 1) + (c' + 1) = R.card * (c' + 1) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hRpos]
          dsimp only [c'] at hmul hsum_erase ⊢
          omega
        have hRpos : 0 < R.card := Finset.card_pos.2 ⟨u0, hu0R⟩
        have hlt : R.card * c < R.card * (c' + 1) := by omega
        have hlt' : c < c' + 1 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      let BR : Finset (Fin m) := R.biUnion (ofAssignment aStar).bundle
      let pNew : Fin m → ℝ := fun j ↦ if j ∈ BR then 1 else p j
      have hpNew_1k : ∀ j : Fin m, pNew j = 1 ∨ pNew j = k := fun j ↦ by
        dsimp only [pNew]; by_cases h : j ∈ BR <;> simp [h, hp1k j]
      have hpNew_exK : ∃ j : Fin m, pNew j = k := by
        obtain ⟨v, hvV⟩ := hV_ne
        obtain ⟨j, hjv, hjpk⟩ := hV_owns_Pk v hvV
        refine ⟨j, ?_⟩
        have hjNot : j ∉ BR :=
          notMem_biUnion_bundle (Finset.disjoint_right.1 hR_disj_V hvV) hjv
        dsimp only [pNew]; rw [ite_eq_right hjNot]; exact hjpk
      obtain ⟨jKNew, hjKNew⟩ := hpNew_exK
      let PkNew : Finset (Fin m) := Finset.univ.filter fun j ↦ pNew j = k
      let A1kNew : Finset (Fin n) := Finset.univ.filter fun i ↦
        ∃ j : Fin m, pNew j = k ∧ I.disutility i j = 1
      have hA1kNew_eq : A1kNew = A1k \ R := by
        ext i
        simp only [A1kNew, A1k, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hjpNew, hd1⟩
          have hjNotBR : j ∉ BR := fun hIn ↦ by
            dsimp only [pNew] at hjpNew; rw [ite_eq_left hIn] at hjpNew; linarith
          have hjp : p j = k := by
            dsimp only [pNew] at hjpNew; rw [ite_eq_right hjNotBR] at hjpNew; exact hjpNew
          refine ⟨⟨j, hjp, hd1⟩, fun hiR ↦ ?_⟩
          have hmpb_ij : mpb i j :=
            ((biv_mpb_char hk hbiv hp1k hjK i).1 ⟨j, hjp, hd1⟩ j).2 ⟨hjp, hd1⟩
          obtain ⟨u1, hu1L, hreach⟩ := (Finset.mem_filter.1 hiR).2
          have hwR : aStar j ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, u1, hu1L,
            Relation.ReflTransGen.tail hreach ⟨j, rfl, hjp, hmpb_ij⟩⟩
          exact hjNotBR (Finset.mem_biUnion.2 ⟨aStar j, hwR, mem_ofAssignment.2 rfl⟩)
        · rintro ⟨hiA, hiNotR⟩
          have hiNotL : i ∉ Lset aStar := fun hIn ↦
            hiNotR (Finset.mem_filter.2 ⟨Finset.mem_univ i, i, hIn, Relation.ReflTransGen.refl⟩)
          have hBi_pos : 0 < priceSum p ((ofAssignment aStar).bundle i) := by
            have hgt : rho aStar < priceSum p ((ofAssignment aStar).bundle i) :=
              lt_of_le_of_ne (hrho_le aStar i) fun hEq ↦
                hiNotL (Finset.mem_filter.2 ⟨Finset.mem_univ i, hEq.symm⟩)
            have hc'pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast (by omega : 0 < c')
            rw [hrho_eq_c'k] at hgt; nlinarith
          have hBi_ne : ((ofAssignment aStar).bundle i).Nonempty := by
            rcases ((ofAssignment aStar).bundle i).eq_empty_or_nonempty with hEmp | hNe
            · rw [hEmp, priceSum_empty] at hBi_pos; linarith
            · exact hNe
          obtain ⟨j, hji⟩ := hBi_ne
          have hchar := ((biv_mpb_char hk hbiv hp1k hjK i).1 hiA j).1
            ((mem_ofAssignment.1 hji) ▸ haStar_mpb j)
          refine ⟨j, ?_, hchar.2⟩
          dsimp only [pNew]; rw [ite_eq_right (notMem_biUnion_bundle hiNotR hji)]; exact hchar.1
      have hcard_lt : A1kNew.card < N := by
        rw [hA1kNew_eq, ← hNcard, Finset.card_sdiff_of_subset hR_sub_A1k]
        have hRpos : 0 < R.card := Finset.card_pos.2 ⟨u0, hu0R⟩
        have hRle : R.card ≤ A1k.card := Finset.card_le_card hR_sub_A1k
        omega
      have hmpbNew : I.IsMPB (ofAssignment aStar) pNew := by
        rw [I.isMPB_iff]
        refine ⟨fun j ↦ by rcases hpNew_1k j with h | h <;> linarith, fun i j hj ↦ ?_⟩
        by_cases hiNew : i ∈ A1kNew
        · have hiA : i ∈ A1k := (Finset.mem_sdiff.1 (hA1kNew_eq ▸ hiNew)).1
          have hiNotR : i ∉ R := (Finset.mem_sdiff.1 (hA1kNew_eq ▸ hiNew)).2
          have hchar := ((biv_mpb_char hk hbiv hp1k hjK i).1 (Finset.mem_filter.1 hiA).2 j).1
            ((mem_ofAssignment.1 hj) ▸ haStar_mpb j)
          have hjpNew : pNew j = k := by
            dsimp only [pNew]; rw [ite_eq_right (notMem_biUnion_bundle hiNotR hj)]; exact hchar.1
          exact ((biv_mpb_char hk hbiv hpNew_1k hjKNew i).1
            (Finset.mem_filter.1 hiNew).2 j).2 ⟨hjpNew, hchar.2⟩
        · refine ((biv_mpb_char hk hbiv hpNew_1k hjKNew i).2
            (fun h ↦ hiNew (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) j).2 ?_
          by_cases hiR : i ∈ R
          · exact Or.inr (((biv_mpb_char hk hbiv hp1k hjK i).1
              (Finset.mem_filter.1 (hR_sub_A1k hiR)).2 j).1
              ((mem_ofAssignment.1 hj) ▸ haStar_mpb j)).2
          · have hiNotA : i ∉ A1k := fun hA ↦ hiNew (hA1kNew_eq ▸ Finset.mem_sdiff.2 ⟨hA, hiR⟩)
            rcases ((biv_mpb_char hk hbiv hp1k hjK i).2
              (fun h ↦ hiNotA (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) j).1
              ((mem_ofAssignment.1 hj) ▸ haStar_mpb j) with hpk | hd1
            · left; dsimp only [pNew]; rw [ite_eq_right (notMem_biUnion_bundle hiR hj)]; exact hpk
            · exact Or.inr hd1
      refine ih A1kNew.card hcard_lt pNew aStar (c' + 1) hpNew_1k ⟨jKNew, hjKNew⟩ hmpbNew
        (by omega) rfl ?_ ?_ ?_
      · intro v hv
        change v ∈ A1kNew at hv
        have hvA : v ∈ A1k := (Finset.mem_sdiff.1 (hA1kNew_eq ▸ hv)).1
        have hvNotR : v ∉ R := (Finset.mem_sdiff.1 (hA1kNew_eq ▸ hv)).2
        have hvNotL : v ∉ Lset aStar := fun hIn ↦
          hvNotR (Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hIn, Relation.ReflTransGen.refl⟩)
        have hgt : rho aStar < priceSum p ((ofAssignment aStar).bundle v) :=
          lt_of_le_of_ne (hrho_le aStar v) fun hEq ↦
            hvNotL (Finset.mem_filter.2 ⟨Finset.mem_univ v, hEq.symm⟩)
        have hsum_v : priceSum p ((ofAssignment aStar).bundle v) =
            (((ofAssignment aStar).bundle v).card : ℝ) * k :=
          priceSum_const_on fun j hj ↦
            (Finset.mem_filter.1 (hA1k_sub_Pk aStar haStar_mpb v hvA hj)).2
        rw [hrho_eq_c'k, hsum_v] at hgt
        have hltNat : c' < ((ofAssignment aStar).bundle v).card :=
          Nat.cast_lt.1 (lt_of_mul_lt_mul_right hgt hk0.le)
        omega
      · intro w hwNot
        change w ∉ A1kNew at hwNot
        simp only [Nat.add_sub_cancel]
        by_cases hwR : w ∈ R
        · rcases ((ofAssignment aStar).bundle w \ PkNew).eq_empty_or_nonempty with hEmp | hNe
          · rw [hEmp, priceExclMax_empty]; exact Nat.cast_nonneg c'
          · rw [priceExclMax_const_on hNe fun j hj ↦ by
              dsimp only [pNew]
              exact ite_eq_left (Finset.mem_biUnion.2 ⟨w, hwR, (Finset.mem_sdiff.1 hj).1⟩), mul_one]
            have hle1 : ((ofAssignment aStar).bundle w \ PkNew).card ≤
                ((ofAssignment aStar).bundle w).card := Finset.card_le_card Finset.sdiff_subset
            have hle2 := hR_card_le w hwR
            exact_mod_cast (by omega : ((ofAssignment aStar).bundle w \ PkNew).card - 1 ≤ c')
        · have hwNotA : w ∉ A1k := fun hA ↦ hwNot (hA1kNew_eq ▸ Finset.mem_sdiff.2 ⟨hA, hwR⟩)
          have hp_eq : ∀ j ∈ (ofAssignment aStar).bundle w, pNew j = p j := fun j hj ↦ by
            dsimp only [pNew]; exact ite_eq_right (notMem_biUnion_bundle hwR hj)
          have hset_eq : (ofAssignment aStar).bundle w \ PkNew =
              (ofAssignment aStar).bundle w \ Pk := by
            ext j
            simp only [Finset.mem_sdiff, PkNew, Pk, Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_congr_right fun hjw ↦ by rw [hp_eq j hjw]
          rw [hset_eq, priceExclMax_congr (fun j hj ↦ hp_eq j (Finset.mem_sdiff.1 hj).1),
            hdiff_Pk_eq w]
          exact (hA1_excl w hwNotA).trans (by exact_mod_cast (by omega : c - 1 ≤ c'))
      · intro i
        simp only [Nat.add_sub_cancel]
        by_cases hiR : i ∈ R
        · have hge : c' ≤ ((ofAssignment aStar).bundle i).card := by
            have h1 := hrho_le aStar i
            rw [hrho_eq_c'k, hsum_R_k i hiR] at h1
            exact Nat.cast_le.1 (le_of_mul_le_mul_right h1 hk0)
          rw [priceSum_const_on fun j hj ↦ by
            dsimp only [pNew]; exact ite_eq_left (Finset.mem_biUnion.2 ⟨i, hiR, hj⟩), mul_one]
          exact_mod_cast hge
        · have hsum_eq : priceSum pNew ((ofAssignment aStar).bundle i) =
              priceSum p ((ofAssignment aStar).bundle i) := by
            rw [priceSum_eq_sum, priceSum_eq_sum]
            exact Finset.sum_congr rfl fun j hj ↦ by
              dsimp only [pNew]; exact ite_eq_right (notMem_biUnion_bundle hiR hj)
          rw [hsum_eq]
          have h1 := hrho_le aStar i
          rw [hrho_eq_c'k] at h1
          exact (le_mul_of_one_le_right (Nat.cast_nonneg c') hk.le).trans h1

/-- **Existence of `{1, k}`-priced integral MPB + pEF1 allocation for bivalued chores**
(Ebadian–Peters–Shah 2022; Garg–Murhekar–Qin 2022, cited in `main.tex:558`): for every
`{1, k}`-bivalued chore instance (`1 ≤ k`, `0 < n`), there exist a complete integral allocation
`X` and prices `p : Fin m → {1, k}` satisfying `I.IsMPB X p` and `IsPEF1 p X`. -/
theorem ChoreInstance.exists_bivalued_mpb_pef1 {n m : ℕ} (I : ChoreInstance n m)
    (hn : 0 < n) {k : ℝ} (hk : 1 ≤ k) (hbiv : I.IsOneKBivalued k) :
    ∃ (X : BundleAllocation n m) (p : Fin m → ℝ),
      X.IsComplete ∧ I.IsMPB X p ∧ IsPEF1 p X ∧ ∀ j : Fin m, p j = 1 ∨ p j = k := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbiv' := ((I.isOneKBivalued_iff).1 hbiv).2
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · obtain ⟨a, ha_pef1⟩ := exists_balanced_isPEF1_const (m := m) hn zero_le_one
    refine ⟨ofAssignment a, fun _ ↦ 1, isComplete_ofAssignment a, ?_, ha_pef1, fun _ ↦ Or.inl rfl⟩
    rw [I.isMPB_iff]
    refine ⟨fun _ ↦ zero_lt_one, fun i j _ c ↦ ?_⟩
    have h1 : I.disutility i j = 1 := (hbiv' i j).elim id id
    have h2 : I.disutility i c = 1 := (hbiv' i c).elim id id
    rw [h1, h2]
  have hk0 : 0 < k := by linarith
  let p0 : Fin m → ℝ := fun j ↦ if ∃ i : Fin n, I.disutility i j = 1 then 1 else k
  have hp0_1k : ∀ j : Fin m, p0 j = 1 ∨ p0 j = k := fun j ↦ by
    dsimp only [p0]; split_ifs <;> simp
  have hp0_pos : ∀ j : Fin m, 0 < p0 j := fun j ↦ by rcases hp0_1k j with h | h <;> linarith
  have hp0_nn : ∀ j : Fin m, 0 ≤ p0 j := fun j ↦ (hp0_pos j).le
  have hp0_k_all : ∀ j : Fin m, p0 j = k → ∀ i : Fin n, I.disutility i j = k := by
    intro j hjk i
    dsimp only [p0] at hjk
    split_ifs at hjk with hex
    · linarith
    · rcases hbiv' i j with h1 | hk'
      · exact absurd ⟨i, h1⟩ hex
      · exact hk'
  by_cases hno1 : ∀ j : Fin m, p0 j = k
  · obtain ⟨a, ha_pef1⟩ := exists_balanced_isPEF1_const (m := m) hn hk0.le
    refine ⟨ofAssignment a, fun _ ↦ k, isComplete_ofAssignment a, ?_, ha_pef1, fun _ ↦ Or.inr rfl⟩
    rw [I.isMPB_iff]
    refine ⟨fun _ ↦ hk0, fun i j _ c ↦ ?_⟩
    rw [hp0_k_all j (hno1 j) i, hp0_k_all c (hno1 c) i]
  let mpb0 : Fin n → Fin m → Prop := fun i j ↦
    ∀ c' : Fin m, I.disutility i j / p0 j ≤ I.disutility i c' / p0 c'
  have hex_mpb0 : ∀ j : Fin m, ∃ i : Fin n, mpb0 i j := by
    intro j
    by_cases hex1 : ∃ i : Fin n, I.disutility i j = 1
    · obtain ⟨i, hi1⟩ := hex1
      have hjp : p0 j = 1 := by dsimp only [p0]; exact ite_eq_left ⟨i, hi1⟩
      refine ⟨i, fun c ↦ ?_⟩
      rw [hi1, hjp, div_one]
      rcases hp0_1k c with hcp1 | hcpk
      · rw [hcp1, div_one]; rcases hbiv' i c with h | h <;> linarith
      · rw [hcpk, hp0_k_all c hcpk i, div_self hk0.ne']
    · have hjp : p0 j = k := by dsimp only [p0]; exact ite_eq_right hex1
      refine ⟨⟨0, hn⟩, fun c ↦ ?_⟩
      rw [hjp, hp0_k_all j hjp ⟨0, hn⟩, div_self hk0.ne']
      rcases hp0_1k c with hcp1 | hcpk
      · rw [hcp1, div_one]; rcases hbiv' ⟨0, hn⟩ c with h | h <;> linarith
      · rw [hcpk, hp0_k_all c hcpk ⟨0, hn⟩, div_self hk0.ne']
  have hmpb0_all_k : ∀ (i : Fin n) (j : Fin m), p0 j = k → mpb0 i j := by
    intro i j hjp c
    rw [hjp, hp0_k_all j hjp i, div_self hk0.ne']
    rcases hp0_1k c with hcp1 | hcpk
    · rw [hcp1, div_one]; rcases hbiv' i c with h | h <;> linarith
    · rw [hcpk, hp0_k_all c hcpk i, div_self hk0.ne']
  let Feas0 : Finset (Fin m → Fin n) := Finset.univ.filter fun a : Fin m → Fin n ↦
    ∀ j : Fin m, mpb0 (a j) j
  have hFeas0_ne : Feas0.Nonempty := ⟨fun j ↦ (hex_mpb0 j).choose,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ (hex_mpb0 j).choose_spec⟩⟩
  let rho0 : (Fin m → Fin n) → ℝ := fun a ↦
    (Finset.univ.image fun i : Fin n ↦ priceSum p0 ((ofAssignment a).bundle i)).min'
      (Finset.univ_nonempty.image _)
  let Lset0 : (Fin m → Fin n) → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun i : Fin n ↦ priceSum p0 ((ofAssignment a).bundle i) = rho0 a
  let Mk0 : Finset (Fin m) := Finset.univ.filter fun j ↦ p0 j = k
  let M10 : Finset (Fin m) := Finset.univ.filter fun j ↦ p0 j = 1
  let score3 : (Fin m → Fin n) → ℕ := fun a ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ((ofAssignment a).bundle i ∩ Mk0).Nonempty),
      ((ofAssignment a).bundle i ∩ M10).card
  obtain ⟨a1, ha1_mem, ha1_max⟩ := Finset.exists_max_image Feas0 rho0 hFeas0_ne
  let F1 : Finset (Fin m → Fin n) := Feas0.filter fun a ↦ rho0 a = rho0 a1
  obtain ⟨a2, ha2_mem, ha2_min⟩ :=
    Finset.exists_min_image F1 (fun a ↦ (Lset0 a).card) ⟨a1, Finset.mem_filter.2 ⟨ha1_mem, rfl⟩⟩
  let F2 : Finset (Fin m → Fin n) := F1.filter fun a ↦ (Lset0 a).card = (Lset0 a2).card
  obtain ⟨aStar, haStar_mem, haStar_max3⟩ :=
    Finset.exists_max_image F2 score3 ⟨a2, Finset.mem_filter.2 ⟨ha2_mem, rfl⟩⟩
  have haStar_F1 : aStar ∈ F1 := (Finset.mem_filter.1 haStar_mem).1
  have haStar_F0 : aStar ∈ Feas0 := (Finset.mem_filter.1 haStar_F1).1
  have haStar_mpb0 : ∀ j : Fin m, mpb0 (aStar j) j := (Finset.mem_filter.1 haStar_F0).2
  have haStar_rho_max : ∀ a ∈ Feas0, rho0 a ≤ rho0 aStar := fun a ha ↦
    (Finset.mem_filter.1 haStar_F1).2 ▸ ha1_max a ha
  have haStar_L_min : ∀ a ∈ Feas0, rho0 a = rho0 aStar → (Lset0 aStar).card ≤ (Lset0 a).card := by
    intro a ha hEq
    rw [(Finset.mem_filter.1 haStar_mem).2]
    exact ha2_min a (Finset.mem_filter.2 ⟨ha, hEq.trans (Finset.mem_filter.1 haStar_F1).2⟩)
  have hrho0_le : ∀ (a : Fin m → Fin n) (i : Fin n),
      rho0 a ≤ priceSum p0 ((ofAssignment a).bundle i) := fun a i ↦
    Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun x : Fin n ↦ priceSum p0 ((ofAssignment a).bundle x))
        (Finset.mem_univ i))
  have hL0_ne : (Lset0 aStar).Nonempty := by
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.1
      ((Finset.univ.image fun i : Fin n ↦ priceSum p0 ((ofAssignment aStar).bundle i)).min'_mem
        (Finset.univ_nonempty.image _))
    exact ⟨u0, Finset.mem_filter.2 ⟨Finset.mem_univ u0, hu0⟩⟩
  have haStar_isMPB0 : I.IsMPB (ofAssignment aStar) p0 :=
    (I.isMPB_iff).2 ⟨hp0_pos, fun i j hj c' ↦ (mem_ofAssignment.1 hj) ▸ haStar_mpb0 j c'⟩
  by_cases hpef1 : IsPEF1 p0 (ofAssignment aStar)
  · exact ⟨ofAssignment aStar, p0, isComplete_ofAssignment aStar, haStar_isMPB0, hpef1, hp0_1k⟩
  · let V0 : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
      rho0 aStar < priceExclMax p0 ((ofAssignment aStar).bundle v)
    have hV0_ne : V0.Nonempty := by
      rw [isPEF1_iff_priceExclMax hp0_nn] at hpef1
      push Not at hpef1
      obtain ⟨v, h, hlt⟩ := hpef1
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, (hrho0_le aStar h).trans_lt hlt⟩⟩
    have hdisj_L0V0 : Disjoint (Lset0 aStar) V0 := by
      rw [Finset.disjoint_left]
      intro i hiL hiV
      have h1 := (Finset.mem_filter.1 hiL).2
      have h2 := (Finset.mem_filter.1 hiV).2
      linarith [priceExclMax_le_priceSum hp0_nn ((ofAssignment aStar).bundle i)]
    let Step0 := fun u w : Fin n ↦ ∃ j, IsMPBStep aStar mpb0 (fun _ ↦ True) u w j
    let R0 : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
      ∃ u0 ∈ Lset0 aStar, Relation.ReflTransGen Step0 u0 w
    have hR0_disj_V0 : Disjoint R0 V0 := by
      rw [Finset.disjoint_left]
      intro v hvR hvV
      obtain ⟨u0, hu0L, hreach⟩ := (Finset.mem_filter.1 hvR).2
      obtain ⟨t, ht1, u, cs, hu0, hut, hstep, hnotL, hu_inj, hno_short⟩ :=
        exists_shortest_path hdisj_L0V0 hu0L hvV hreach
      have htail_no_k : ∀ r : Fin (t + 1), 2 ≤ r.val →
          ∀ j ∈ (ofAssignment aStar).bundle (u r), p0 j = 1 := by
        intro r hr j hj
        rcases hp0_1k j with hp1 | hpk
        · exact hp1
        · exfalso
          exact hno_short ⟨0, Nat.zero_lt_succ t⟩ r (by omega)
            ⟨j, mem_ofAssignment.1 hj, trivial, hmpb0_all_k _ j hpk⟩
      have hcs_tail_1 : ∀ r : Fin t, 1 ≤ r.val → p0 (cs r) = 1 := fun r hr ↦
        htail_no_k r.succ (by simp; omega) (cs r) (mem_ofAssignment.2 (hstep r).1)
      have hshift0_contra :
          (1 < t → rho0 aStar <
            priceSum p0 ((ofAssignment aStar).bundle (u ⟨1, by omega⟩)) -
              p0 (cs ⟨0, by omega⟩) + 1) →
          False := by
        intro hu1_ok
        have hb := shiftAssign_bundles aStar u cs 0 (by omega) hu_inj (fun r ↦ (hstep r).1)
        refine shift0_contradiction hn ht1 hu_inj (fun r ↦ (hstep r).1) rho0 (fun _ ↦ rfl)
          haStar_rho_max haStar_L_min (Finset.mem_filter.1 hu0).2 ?_ ?_ ?_ ?_
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_⟩
          by_cases hex : ∃ r : Fin t, 0 ≤ r.val ∧ cs r = j
          · obtain ⟨r, hr, rfl⟩ := hex; rw [hb.1 r hr]; exact (hstep r).2.2
          · push Not at hex; rw [hb.2.1 j hex]; exact haStar_mpb0 j
        · rw [hb.2.2.1.1, priceSum_eq_sum, Finset.sum_insert hb.2.2.1.2, ← priceSum_eq_sum,
            (Finset.mem_filter.1 hu0).2]
          linarith [hp0_pos (cs ⟨0, by omega⟩)]
        · rw [hb.2.2.2.1.1, Finset.erase_eq]
          exact lt_of_lt_of_le (Finset.mem_filter.1 hut).2
            (priceExclMax_le_sdiff_singleton p0 hb.2.2.2.1.2)
        · intro r hr
          have hrlt := r.isLt
          left
          obtain ⟨hEq, hIn, hNot⟩ := hb.2.2.2.2.1 r hr
          rw [hEq, priceSum_eq_sum, Finset.sum_insert hNot, Finset.erase_eq, ← priceSum_eq_sum,
            priceSum_sdiff_singleton_eq p0 hIn, hcs_tail_1 r hr]
          by_cases hr1 : r.val = 1
          · have h1 : r.castSucc = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
            have h0 : (⟨r.val - 1, by omega⟩ : Fin t) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [h1, h0]; linarith [hu1_ok (by omega)]
          · rw [hcs_tail_1 ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
            have hnot : u r.castSucc ∉ Lset0 aStar := hnotL r.castSucc (by simp; omega)
            have hgt : rho0 aStar < priceSum p0 ((ofAssignment aStar).bundle (u r.castSucc)) :=
              lt_of_le_of_ne (hrho0_le aStar _) fun hE ↦
                hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE.symm⟩)
            linarith
      by_cases ht2 : 1 < t
      · rcases hp0_1k (cs ⟨0, by omega⟩) with hp01 | hp0k
        · refine hshift0_contra fun _ ↦ ?_
          rw [hp01]
          have hnot : u ⟨1, by omega⟩ ∉ Lset0 aStar := hnotL ⟨1, by omega⟩ (by simp)
          have hgt : rho0 aStar < priceSum p0 ((ofAssignment aStar).bundle (u ⟨1, by omega⟩)) :=
            lt_of_le_of_ne (hrho0_le aStar _) fun hE ↦
              hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE.symm⟩)
          linarith
        · by_cases hcaseA : rho0 aStar <
              priceSum p0 ((ofAssignment aStar).bundle (u ⟨1, by omega⟩)) -
                p0 (cs ⟨0, by omega⟩) + 1
          · exact hshift0_contra fun _ ↦ hcaseA
          · let a' := shiftAssign aStar u cs 1
            have hb := shiftAssign_bundles aStar u cs 1 ht2 hu_inj (fun r ↦ (hstep r).1)
            have ha'_F0 : a' ∈ Feas0 := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ a', fun j ↦ ?_⟩
              dsimp only [a']
              by_cases hex : ∃ r : Fin t, 1 ≤ r.val ∧ cs r = j
              · obtain ⟨r, hr, rfl⟩ := hex; rw [hb.1 r hr]; exact (hstep r).2.2
              · push Not at hex; rw [hb.2.1 j hex]; exact haStar_mpb0 j
            have hearn_u1 : rho0 aStar <
                priceSum p0 ((ofAssignment a').bundle (u ⟨1, by omega⟩)) := by
              rw [hb.2.2.1.1, priceSum_eq_sum, Finset.sum_insert hb.2.2.1.2, ← priceSum_eq_sum]
              have hnot : u ⟨1, by omega⟩ ∉ Lset0 aStar := hnotL ⟨1, by omega⟩ (by simp)
              have hgt : rho0 aStar < priceSum p0 ((ofAssignment aStar).bundle (u ⟨1, by omega⟩)) :=
                lt_of_le_of_ne (hrho0_le aStar _) fun hE ↦
                  hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE.symm⟩)
              linarith [hp0_pos (cs ⟨1, ht2⟩)]
            have hearn_ut : rho0 aStar <
                priceSum p0 ((ofAssignment a').bundle (u ⟨t, Nat.lt_succ_self t⟩)) := by
              rw [hb.2.2.2.1.1, Finset.erase_eq]
              exact lt_of_lt_of_le (Finset.mem_filter.1 hut).2
                (priceExclMax_le_sdiff_singleton p0 hb.2.2.2.1.2)
            have hearn_mid : ∀ r : Fin t, 1 < r.val →
                priceSum p0 ((ofAssignment a').bundle (u r.castSucc)) =
                  priceSum p0 ((ofAssignment aStar).bundle (u r.castSucc)) := by
              intro r hr
              have hrlt := r.isLt
              obtain ⟨hEq, hIn, hNot⟩ := hb.2.2.2.2.1 r hr
              rw [hEq, priceSum_eq_sum, Finset.sum_insert hNot, Finset.erase_eq, ← priceSum_eq_sum,
                priceSum_sdiff_singleton_eq p0 hIn, hcs_tail_1 r (by omega),
                hcs_tail_1 ⟨r.val - 1, by omega⟩ (by dsimp only; omega)]
              ring
            have hrho_eq : rho0 a' = rho0 aStar := by
              apply le_antisymm (haStar_rho_max a' ha'_F0)
              refine Finset.le_min' _ _ _ fun y hy ↦ ?_
              obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hy
              by_cases hex : ∃ s : Fin (t + 1), 1 ≤ s.val ∧ h = u s
              · obtain ⟨s, hs1, rfl⟩ := hex
                have hslt := s.isLt
                by_cases hseq1 : s.val = 1
                · have : s = ⟨1, by omega⟩ := Fin.ext hseq1; rw [this]; exact hearn_u1.le
                · by_cases hst : s.val = t
                  · have : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hst; rw [this]; exact hearn_ut.le
                  · have : s = (⟨s.val, by omega⟩ : Fin t).castSucc := Fin.ext rfl
                    rw [this, hearn_mid ⟨s.val, by omega⟩ (by dsimp only; omega)]
                    exact hrho0_le aStar _
              · push Not at hex
                rw [hb.2.2.2.2.2 h hex]; exact hrho0_le aStar h
            have hL_eq : Lset0 a' = Lset0 aStar := by
              ext h
              simp only [Lset0, Finset.mem_filter, Finset.mem_univ, true_and, hrho_eq]
              by_cases hex : ∃ s : Fin (t + 1), 1 ≤ s.val ∧ h = u s
              · obtain ⟨s, hs1, rfl⟩ := hex
                have hslt := s.isLt
                have hnot : u s ∉ Lset0 aStar := hnotL s (by omega)
                have hneR : priceSum p0 ((ofAssignment aStar).bundle (u s)) ≠ rho0 aStar :=
                  fun hE ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩)
                have hneL : priceSum p0 ((ofAssignment a').bundle (u s)) ≠ rho0 aStar := by
                  by_cases hseq1 : s.val = 1
                  · have : s = ⟨1, by omega⟩ := Fin.ext hseq1; rw [this]; linarith
                  · by_cases hst : s.val = t
                    · have : s = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hst; rw [this]; linarith
                    · have : s = (⟨s.val, by omega⟩ : Fin t).castSucc := Fin.ext rfl
                      rw [this, hearn_mid ⟨s.val, by omega⟩ (by dsimp only; omega)]; exact hneR
                simp [hneL, hneR]
              · push Not at hex
                rw [hb.2.2.2.2.2 h hex]
            have hMk_eq : ∀ h : Fin n,
                (ofAssignment a').bundle h ∩ Mk0 = (ofAssignment aStar).bundle h ∩ Mk0 := by
              intro h; ext j
              simp only [Finset.mem_inter, mem_ofAssignment, Mk0, Finset.mem_filter,
                Finset.mem_univ, true_and]
              refine and_congr_left fun hpk ↦ ?_
              have hno : ∀ r : Fin t, 1 ≤ r.val → cs r ≠ j := fun r hr hEq ↦ by
                have := hcs_tail_1 r hr; rw [hEq, hpk] at this; linarith
              dsimp only [a']; rw [hb.2.1 j hno]
            let S_k : Finset (Fin n) :=
              Finset.univ.filter fun i : Fin n ↦ ((ofAssignment aStar).bundle i ∩ Mk0).Nonempty
            have hu1_in_Sk : u ⟨1, by omega⟩ ∈ S_k := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, cs ⟨0, by omega⟩,
                Finset.mem_inter.2 ⟨mem_ofAssignment.2 ?_,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hp0k⟩⟩⟩
              convert (hstep ⟨0, by omega⟩).1 using 2; exact Fin.ext rfl
            have htail_not_Sk : ∀ s : Fin (t + 1), 2 ≤ s.val → u s ∉ S_k := by
              intro s hs hIn
              obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hIn).2
              obtain ⟨hjB, hjMk⟩ := Finset.mem_inter.1 hj
              linarith [htail_no_k s hs j hjB, (Finset.mem_filter.1 hjMk).2]
            have hscore3_gt : score3 aStar < score3 a' := by
              have hfilt_eq : (Finset.univ.filter fun i : Fin n ↦
                  ((ofAssignment a').bundle i ∩ Mk0).Nonempty) = S_k := by
                ext i; simp only [S_k, Finset.mem_filter, Finset.mem_univ, true_and, hMk_eq i]
              dsimp only [score3]
              rw [hfilt_eq]
              refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨u ⟨1, by omega⟩, hu1_in_Sk, ?_⟩
              · by_cases hi1 : i = u ⟨1, by omega⟩
                · rw [hi1, hb.2.2.1.1]
                  exact Finset.card_le_card
                    (Finset.inter_subset_inter (Finset.subset_insert _ _) Finset.Subset.rfl)
                · have hno : ∀ s : Fin (t + 1), 1 ≤ s.val → i ≠ u s := fun s hs hEq ↦ by
                    by_cases hs1 : s.val = 1
                    · exact hi1 (hEq.trans (congrArg u (Fin.ext hs1)))
                    · exact htail_not_Sk s (by omega) (hEq ▸ hi)
                  rw [hb.2.2.2.2.2 i hno]
              · have hc1_M1 : cs ⟨1, ht2⟩ ∈ M10 :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hcs_tail_1 ⟨1, ht2⟩ (le_refl 1)⟩
                have hins : (ofAssignment a').bundle (u ⟨1, by omega⟩) ∩ M10 =
                    insert (cs ⟨1, ht2⟩) ((ofAssignment aStar).bundle (u ⟨1, by omega⟩) ∩ M10) := by
                  rw [hb.2.2.1.1, Finset.insert_inter_of_mem hc1_M1]
                have hnot : cs ⟨1, ht2⟩ ∉ (ofAssignment aStar).bundle (u ⟨1, by omega⟩) ∩ M10 :=
                  fun hIn ↦ hb.2.2.1.2 (Finset.mem_inter.1 hIn).1
                rw [hins, Finset.card_insert_of_notMem hnot]
                omega
            have ha'_F2 : a' ∈ F2 :=
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ha'_F0,
                hrho_eq.trans (Finset.mem_filter.1 haStar_F1).2⟩,
                by rw [hL_eq, (Finset.mem_filter.1 haStar_mem).2]⟩
            have := haStar_max3 a' ha'_F2
            omega
      · exact hshift0_contra fun h ↦ absurd h ht2
    have hR0c_only1 : ∀ w ∉ R0, ∀ j ∈ (ofAssignment aStar).bundle w, p0 j = 1 := by
      intro w hwNot j hj
      rcases hp0_1k j with hp1 | hpk
      · exact hp1
      · exfalso
        obtain ⟨u0, hu0L⟩ := hL0_ne
        exact hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, u0, hu0L,
          Relation.ReflTransGen.single ⟨j, mem_ofAssignment.1 hj, trivial, hmpb0_all_k u0 j hpk⟩⟩)
    let BR0c : Finset (Fin m) := (Finset.univ.filter fun w : Fin n ↦ w ∉ R0).biUnion
      (ofAssignment aStar).bundle
    let p1 : Fin m → ℝ := fun j ↦ if j ∈ BR0c then k else p0 j
    have hp1_1k : ∀ j : Fin m, p1 j = 1 ∨ p1 j = k := fun j ↦ by
      dsimp only [p1]; by_cases h : j ∈ BR0c <;> simp [h, hp0_1k j]
    have hV0_ne_bundle : ∀ v ∈ V0, ((ofAssignment aStar).bundle v).Nonempty := by
      intro v hvV
      rcases ((ofAssignment aStar).bundle v).eq_empty_or_nonempty with hEmp | hNe
      · have hlt := (Finset.mem_filter.1 hvV).2
        rw [hEmp, priceExclMax_empty] at hlt
        have hnn : 0 ≤ rho0 aStar := by
          refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact priceSum_nonneg hp0_nn _
        linarith
      · exact hNe
    have hp1_exK : ∃ j : Fin m, p1 j = k := by
      obtain ⟨v, hvV⟩ := hV0_ne
      have hvNotR0 : v ∉ R0 := Finset.disjoint_right.1 hR0_disj_V0 hvV
      obtain ⟨j, hjv⟩ := hV0_ne_bundle v hvV
      refine ⟨j, ?_⟩
      dsimp only [p1]
      exact ite_eq_left
        (Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hvNotR0⟩, hjv⟩)
    obtain ⟨jK1, hjK1⟩ := hp1_exK
    have hR0_all_k : ∀ u ∈ R0, ∀ j : Fin m, p1 j = k → I.disutility u j = k := by
      intro u huR j hjp1
      by_cases hjB : j ∈ BR0c
      · obtain ⟨w, hw, hjw⟩ := Finset.mem_biUnion.1 hjB
        have hwNotR0 : w ∉ R0 := (Finset.mem_filter.1 hw).2
        have hjp0 : p0 j = 1 := hR0c_only1 w hwNotR0 j hjw
        rcases hbiv' u j with hd1 | hdk
        · exfalso
          have hmpb_uj : mpb0 u j := by
            intro c
            rw [hd1, hjp0, div_one]
            rcases hp0_1k c with hcp1 | hcpk
            · rw [hcp1, div_one]; rcases hbiv' u c with h | h <;> linarith
            · rw [hcpk, hp0_k_all c hcpk u, div_self hk0.ne']
          obtain ⟨u0, hu0L, hreach⟩ := (Finset.mem_filter.1 huR).2
          exact hwNotR0 (Finset.mem_filter.2 ⟨Finset.mem_univ w, u0, hu0L,
            Relation.ReflTransGen.tail hreach ⟨j, mem_ofAssignment.1 hjw, trivial, hmpb_uj⟩⟩)
        · exact hdk
      · dsimp only [p1] at hjp1; rw [ite_eq_right hjB] at hjp1
        exact hp0_k_all j hjp1 u
    have hR0_ratio1 : ∀ u ∈ R0, ∀ j ∈ (ofAssignment aStar).bundle u,
        p0 j = k ∨ I.disutility u j = 1 := by
      intro u huR j hju
      rcases hp0_1k j with hp1 | hpk
      · right
        rcases hbiv' u j with hd1 | hdk
        · exact hd1
        · exfalso
          obtain ⟨v, hvV⟩ := hV0_ne
          have hvNotR0 : v ∉ R0 := Finset.disjoint_right.1 hR0_disj_V0 hvV
          obtain ⟨j', hj'v⟩ := hV0_ne_bundle v hvV
          have hmpb_uj : mpb0 u j := (mem_ofAssignment.1 hju) ▸ haStar_mpb0 j
          have hmpb_uj' : mpb0 u j' := by
            intro c
            have h1 : I.disutility u j' / p0 j' ≤ k := by
              rw [hR0c_only1 v hvNotR0 j' hj'v, div_one]
              rcases hbiv' u j' with h | h <;> linarith
            have h2 := hmpb_uj c
            rw [hdk, hp1, div_one] at h2
            exact h1.trans h2
          obtain ⟨u0, hu0L, hreach⟩ := (Finset.mem_filter.1 huR).2
          exact hvNotR0 (Finset.mem_filter.2 ⟨Finset.mem_univ v, u0, hu0L,
            Relation.ReflTransGen.tail hreach ⟨j', mem_ofAssignment.1 hj'v, trivial, hmpb_uj'⟩⟩)
      · exact Or.inl hpk
    let Pk1 : Finset (Fin m) := Finset.univ.filter fun j ↦ p1 j = k
    let A1k1 : Finset (Fin n) := Finset.univ.filter fun i ↦
      ∃ j : Fin m, p1 j = k ∧ I.disutility i j = 1
    have hA1k1_sub : A1k1 ⊆ Finset.univ.filter fun w : Fin n ↦ w ∉ R0 := by
      intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun hiR ↦ ?_⟩
      obtain ⟨j, hjp1, hd1⟩ := (Finset.mem_filter.1 hi).2
      linarith [hR0_all_k i hiR j hjp1]
    have hmpb1 : I.IsMPB (ofAssignment aStar) p1 := by
      rw [I.isMPB_iff]
      refine ⟨fun j ↦ by rcases hp1_1k j with h | h <;> linarith, fun i j hj ↦ ?_⟩
      by_cases hiR : i ∈ R0
      · have hiNotA : i ∉ A1k1 := fun hIn ↦ (Finset.mem_filter.1 (hA1k1_sub hIn)).2 hiR
        refine ((biv_mpb_char hk_gt hbiv hp1_1k hjK1 i).2
          (fun h ↦ hiNotA (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) j).2 ?_
        have hjNotB : j ∉ BR0c := fun hIn ↦ by
          obtain ⟨w, hw, hjw⟩ := Finset.mem_biUnion.1 hIn
          exact (Finset.mem_filter.1 hw).2 (((ofAssignment aStar).eq_of_mem_bundle hj hjw) ▸ hiR)
        rcases hR0_ratio1 i hiR j hj with hpk | hd1
        · left; dsimp only [p1]; rw [ite_eq_right hjNotB]; exact hpk
        · exact Or.inr hd1
      · have hjB : j ∈ BR0c :=
          Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hiR⟩, hj⟩
        have hjp1 : p1 j = k := by dsimp only [p1]; exact ite_eq_left hjB
        by_cases hiA : i ∈ A1k1
        · refine ((biv_mpb_char hk_gt hbiv hp1_1k hjK1 i).1
            (Finset.mem_filter.1 hiA).2 j).2 ⟨hjp1, ?_⟩
          obtain ⟨c, _, hcd1⟩ := (Finset.mem_filter.1 hiA).2
          have hcp0 : p0 c = 1 := by
            rcases hp0_1k c with h1 | hk'
            · exact h1
            · linarith [hp0_k_all c hk' i]
          have hle := ((mem_ofAssignment.1 hj) ▸ haStar_mpb0 j) c
          rw [hR0c_only1 i hiR j hj, hcd1, hcp0, div_one, div_one] at hle
          rcases hbiv' i j with h1 | hk'
          · exact h1
          · linarith
        · exact ((biv_mpb_char hk_gt hbiv hp1_1k hjK1 i).2
            (fun h ↦ hiA (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)) j).2 (Or.inl hjp1)
    let c0 : ℕ := Nat.floor (rho0 aStar) + 1
    have hrho0_nn : 0 ≤ rho0 aStar := by
      refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact priceSum_nonneg hp0_nn _
    have hc0_le_rho : ((c0 - 1 : ℕ) : ℝ) ≤ rho0 aStar := by
      simp only [c0, Nat.add_sub_cancel]; exact Nat.floor_le hrho0_nn
    refine exists_bivalued_mpb_pef1_phase2 I hn hk_gt hbiv A1k1.card p1 aStar c0 hp1_1k
      ⟨jK1, hjK1⟩ hmpb1 (by omega) rfl ?_ ?_ ?_
    · intro v hv
      change v ∈ A1k1 at hv
      have hvNotR0 : v ∉ R0 := (Finset.mem_filter.1 (hA1k1_sub hv)).2
      have hvNotL0 : v ∉ Lset0 aStar := fun hIn ↦
        hvNotR0 (Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hIn, Relation.ReflTransGen.refl⟩)
      have hgt : rho0 aStar < priceSum p0 ((ofAssignment aStar).bundle v) :=
        lt_of_le_of_ne (hrho0_le aStar v) fun hE ↦
          hvNotL0 (Finset.mem_filter.2 ⟨Finset.mem_univ v, hE.symm⟩)
      have hsum1 : priceSum p0 ((ofAssignment aStar).bundle v) =
          (((ofAssignment aStar).bundle v).card : ℝ) := by
        rw [priceSum_eq_sum, Finset.sum_congr rfl fun j hj ↦ hR0c_only1 v hvNotR0 j hj,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum1] at hgt
      have hlt_floor : Nat.floor (rho0 aStar) < ((ofAssignment aStar).bundle v).card := by
        exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hrho0_nn) hgt)
      omega
    · intro w _
      by_cases hwR : w ∈ R0
      · have hwNotV : w ∉ V0 := Finset.disjoint_left.1 hR0_disj_V0 hwR
        have hle_rho : priceExclMax p0 ((ofAssignment aStar).bundle w) ≤ rho0 aStar :=
          not_lt.1 fun hlt ↦ hwNotV (Finset.mem_filter.2 ⟨Finset.mem_univ w, hlt⟩)
        have hsub1 : ∀ j ∈ (ofAssignment aStar).bundle w \ Pk1, p1 j = 1 ∧ p0 j = 1 := by
          intro j hj
          have hjw := (Finset.mem_sdiff.1 hj).1
          have hne : p1 j ≠ k := fun hEq ↦
            (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hEq⟩)
          have hp1_1 : p1 j = 1 := (hp1_1k j).resolve_right hne
          have hjNotB : j ∉ BR0c := fun hIn ↦ by
            obtain ⟨u, hu, hju⟩ := Finset.mem_biUnion.1 hIn
            exact (Finset.mem_filter.1 hu).2
              (((ofAssignment aStar).eq_of_mem_bundle hjw hju) ▸ hwR)
          have hp0_1 : p0 j = 1 := by
            dsimp only [p1] at hp1_1; rw [ite_eq_right hjNotB] at hp1_1; exact hp1_1
          exact ⟨hp1_1, hp0_1⟩
        rcases ((ofAssignment aStar).bundle w \ Pk1).eq_empty_or_nonempty with hEmp | hNe
        · rw [hEmp, priceExclMax_empty]; exact Nat.cast_nonneg _
        · have hexcl_eq := priceExclMax_const_on hNe (fun x hx ↦ (hsub1 x hx).1)
          have hexcl0_eq := priceExclMax_const_on hNe (fun x hx ↦ (hsub1 x hx).2)
          rw [mul_one] at hexcl_eq hexcl0_eq
          have hle1 : ((((ofAssignment aStar).bundle w \ Pk1).card - 1 : ℕ) : ℝ) ≤ rho0 aStar :=
            hexcl0_eq ▸ (priceExclMax_mono hp0_nn Finset.sdiff_subset).trans hle_rho
          rw [hexcl_eq]
          simp only [c0, Nat.add_sub_cancel]
          exact_mod_cast (Nat.le_floor hle1)
      · have hemp : (ofAssignment aStar).bundle w \ Pk1 = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro j hjw
          refine Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩
          dsimp only [p1]
          exact ite_eq_left
            (Finset.mem_biUnion.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwR⟩, hjw⟩)
        rw [hemp, priceExclMax_empty]; exact Nat.cast_nonneg _
    · intro i
      refine hc0_le_rho.trans ((hrho0_le aStar i).trans ?_)
      rw [priceSum_eq_sum, priceSum_eq_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [p1]; split_ifs
      · rcases hp0_1k j with h | h <;> linarith
      · exact le_rfl

end Papers.arxiv_2507_19461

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

public import Papers.arxiv_2501_01599.ToolsRefineLem
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Auxiliary Cycle-Connectivity Helpers for `neqSet`

This helper module provides `subpath_both_adj_of_ne_univ`, `cut_arc_out_of_cycle`,
`exists_two_inc_edges`, `exists_inc_at_val`, `exists_inc_then_stat`, and
`neqSet_ne_univ_of_stationary` for `ToolsRefinePart2.lean`, strictly inside
`namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

theorem zmod_add_one_pred_eq {m : ℕ} (a : ZMod m) {t : ℕ}
    (ht1 : 1 ≤ t) (_ht2 : t < m) :
    ((a + ((t - 1 : ℕ) : ZMod m)) + 1) = a + (t : ZMod m) := by
  have h : t = (t - 1) + 1 := by omega
  conv_rhs => rw [h, Nat.cast_add]
  push_cast; ring

theorem subpath_both_adj_of_ne_univ {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hsc : (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').IsStronglyConnected)
    (hnu : neqSet φ φ' ≠ Set.univ) (i : ZMod m)
    (hi : i ∈ neqSet φ φ') (hi1 : i + 1 ∈ neqSet φ φ') :
    (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj ⟨i, hi⟩ ⟨i + 1, hi1⟩ ∧
    (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj ⟨i + 1, hi1⟩ ⟨i, hi⟩ := by
  have hex_out : ∃ v₀ : ZMod m, v₀ ∉ neqSet φ φ' := by
    by_contra hall
    push Not at hall
    apply hnu
    ext z; simp [hall z]
  obtain ⟨v₀, hv₀⟩ := hex_out
  let A := auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ'
  have hstep : ∀ u v : neqSet φ φ', A.Adj u v →
      v.1 = u.1 ∨ v.1 = u.1 + 1 ∨ u.1 = v.1 + 1 :=
    fun _ _ huv ↦ reflexiveCycle_step_cases x (.inl huv.1)
  let t1 := (i - v₀).val
  have ht1_lt : t1 < m := ZMod.val_lt _
  have ht1_pos : 1 ≤ t1 := by
    by_contra h0
    have ht0 : t1 = 0 := by omega
    have hv : i - v₀ = 0 := by
      have : ((t1 : ℕ) : ZMod m) = i - v₀ := ZMod.natCast_zmod_val (i - v₀)
      rw [← this, ht0, Nat.cast_zero]
    have : i = v₀ := sub_eq_zero.mp hv
    subst this; exact hv₀ hi
  have hi_eq : v₀ + (t1 : ZMod m) = i := by simp [t1]
  have hi1_eq : v₀ + ((t1 + 1 : ℕ) : ZMod m) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hi_eq]
  have ht1_lt_m1 : t1 + 1 < m := by
    by_contra hge
    have hm1 : t1 + 1 = m := by omega
    have : v₀ + ((t1 + 1 : ℕ) : ZMod m) = v₀ := by rw [hm1]; simp
    rw [hi1_eq] at this
    exact hv₀ (this ▸ hi1)
  have h_inj : ∀ s1 s2 : ℕ, s1 < m → s2 < m →
      v₀ + (s1 : ZMod m) = v₀ + (s2 : ZMod m) → s1 = s2 := by
    intro s1 s2 hs1 hs2 heq
    have h1 : (s1 : ZMod m) = (s2 : ZMod m) := add_left_cancel heq
    have hv := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hv
  let S1 : Set (neqSet φ φ') :=
    {u | ∃ t : ℕ, t ≤ t1 ∧ u.1 = v₀ + (t : ZMod m)}
  have hS1_ne : S1.Nonempty := ⟨⟨i, hi⟩, t1, le_rfl, hi_eq.symm⟩
  have hS1_nu : S1 ≠ Set.univ := by
    intro heq
    have hmem : (⟨i + 1, hi1⟩ : neqSet φ φ') ∈ S1 := by rw [heq]; exact Set.mem_univ _
    rcases hmem with ⟨t, hle, hteq⟩
    have heq' : v₀ + ((t1 + 1 : ℕ) : ZMod m) = v₀ + (t : ZMod m) := by rw [hi1_eq]; exact hteq
    have := h_inj (t1 + 1) t ht1_lt_m1 (by omega) heq'
    omega
  obtain ⟨u, huS, v, hvS, huv⟩ := hsc.exists_adj_mem_notMem hS1_ne hS1_nu
  have huv1 : u.1 = i ∧ v.1 = i + 1 := by
    rcases huS with ⟨tu, htu, hueq⟩
    have htu_pos : 1 ≤ tu := by
      by_contra h0
      have htu0 : tu = 0 := by omega
      rw [htu0, Nat.cast_zero, add_zero] at hueq
      exact hv₀ (hueq ▸ u.2)
    rcases hstep u v huv with h0 | h1 | h2
    · exact absurd ⟨tu, htu, h0.trans hueq⟩ hvS
    · have hv_eq : v.1 = v₀ + ((tu + 1 : ℕ) : ZMod m) := by
        rw [h1, hueq]; push_cast; ring
      have htu_eq : tu = t1 := by
        by_contra hne
        exact hvS ⟨tu + 1, by omega, hv_eq⟩
      subst htu_eq
      exact ⟨hueq.trans hi_eq, hv_eq.trans hi1_eq⟩
    · have htu_ge2 : 2 ≤ tu := by
        by_contra hlt1
        have htu1 : tu = 1 := by omega
        have hv_eq : v.1 = v₀ := by
          have hvu : v.1 + 1 = v₀ + 1 := by
            calc v.1 + 1 = u.1 := h2.symm
              _ = v₀ + (1 : ZMod m) := by rw [hueq, htu1]; simp
              _ = v₀ + 1 := rfl
          exact add_right_cancel hvu
        exact hv₀ (hv_eq ▸ v.2)
      have hv_eq : v.1 = v₀ + ((tu - 1 : ℕ) : ZMod m) := by
        have hsub : v.1 + 1 = (v₀ + ((tu - 1 : ℕ) : ZMod m)) + 1 := by
          rw [zmod_add_one_pred_eq v₀ (by omega) (by omega), ← hueq, h2]
        exact add_right_cancel hsub
      exact absurd ⟨tu - 1, by omega, hv_eq⟩ hvS
  let S2 : Set (neqSet φ φ') :=
    {u | ∃ t : ℕ, t1 + 1 ≤ t ∧ t < m ∧ u.1 = v₀ + (t : ZMod m)}
  have hS2_ne : S2.Nonempty := ⟨⟨i + 1, hi1⟩, t1 + 1, le_rfl, ht1_lt_m1, hi1_eq.symm⟩
  have hS2_nu : S2 ≠ Set.univ := by
    intro heq
    have hmem : (⟨i, hi⟩ : neqSet φ φ') ∈ S2 := by rw [heq]; exact Set.mem_univ _
    rcases hmem with ⟨t, hle, htm, hteq⟩
    have heq' : v₀ + (t1 : ZMod m) = v₀ + (t : ZMod m) := by rw [hi_eq]; exact hteq
    have := h_inj t1 t ht1_lt htm heq'
    omega
  obtain ⟨u', hu'S, v', hv'S, hu'v'⟩ := hsc.exists_adj_mem_notMem hS2_ne hS2_nu
  have huv2 : u'.1 = i + 1 ∧ v'.1 = i := by
    rcases hu'S with ⟨tu, htu1, htum, hueq⟩
    rcases hstep u' v' hu'v' with h0 | h1 | h2
    · exact absurd ⟨tu, htu1, htum, h0.trans hueq⟩ hv'S
    · have htu_lt : tu + 1 < m := by
        by_contra hge
        have htum1 : tu + 1 = m := by omega
        have hv_eq : v'.1 = v₀ := by
          calc v'.1 = u'.1 + 1 := h1
            _ = v₀ + ((tu + 1 : ℕ) : ZMod m) := by rw [hueq]; push_cast; ring
            _ = v₀ := by rw [htum1]; simp
        exact hv₀ (hv_eq ▸ v'.2)
      have hv_eq : v'.1 = v₀ + ((tu + 1 : ℕ) : ZMod m) := by
        rw [h1, hueq]; push_cast; ring
      exact absurd ⟨tu + 1, by omega, htu_lt, hv_eq⟩ hv'S
    · have hv_eq : v'.1 = v₀ + ((tu - 1 : ℕ) : ZMod m) := by
        have hsub : v'.1 + 1 = (v₀ + ((tu - 1 : ℕ) : ZMod m)) + 1 := by
          rw [zmod_add_one_pred_eq v₀ (by omega) htum, ← hueq, h2]
        exact add_right_cancel hsub
      have htu_eq : tu = t1 + 1 := by
        by_contra hne
        exact hv'S ⟨tu - 1, by omega, by omega, hv_eq⟩
      subst htu_eq
      exact ⟨hueq.trans hi1_eq, hv_eq.trans hi_eq⟩
  have hu_eq : u = ⟨i, hi⟩ := Subtype.ext huv1.1
  have hv_eq : v = ⟨i + 1, hi1⟩ := Subtype.ext huv1.2
  have hu'_eq : u' = ⟨i + 1, hi1⟩ := Subtype.ext huv2.1
  have hv'_eq : v' = ⟨i, hi⟩ := Subtype.ext huv2.2
  exact ⟨hu_eq ▸ hv_eq ▸ huv, hu'_eq ▸ hv'_eq ▸ hu'v'⟩

private lemma cut_arc_out_of_cycle {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hsc : (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').IsStronglyConnected)
    (huniv : neqSet φ φ' = Set.univ)
    (a b : ZMod m) (hba : b + 1 ≠ a) :
    let hmem : ∀ z : ZMod m, z ∈ neqSet φ φ' := fun z ↦ huniv ▸ Set.mem_univ z
    (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj
        ⟨b, hmem b⟩ ⟨b + 1, hmem (b + 1)⟩ ∨
      (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj
        ⟨a, hmem a⟩ ⟨a - 1, hmem (a - 1)⟩ := by
  intro hmem
  let A := auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ'
  have hstep : ∀ u v : neqSet φ φ', A.Adj u v →
      v.1 = u.1 ∨ v.1 = u.1 + 1 ∨ u.1 = v.1 + 1 :=
    fun _ _ huv ↦ reflexiveCycle_step_cases x (.inl huv.1)
  let d := (b - a).val
  have hd_lt : d < m := ZMod.val_lt _
  have hab_eq : a + (d : ZMod m) = b := by simp [d]
  have hd_lt_m1 : d + 1 < m := by
    by_contra hge
    have hm1 : d + 1 = m := by omega
    have : b + 1 = a := by
      calc b + 1 = a + ((d + 1 : ℕ) : ZMod m) := by rw [← hab_eq]; push_cast; ring
        _ = a := by rw [hm1]; simp
    exact hba this
  have h_inj : ∀ s1 s2 : ℕ, s1 < m → s2 < m →
      a + (s1 : ZMod m) = a + (s2 : ZMod m) → s1 = s2 := by
    intro s1 s2 hs1 hs2 heq
    have h1 : (s1 : ZMod m) = (s2 : ZMod m) := add_left_cancel heq
    have hv := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hv
  let S : Set (neqSet φ φ') := {u | ∃ t : ℕ, t ≤ d ∧ u.1 = a + (t : ZMod m)}
  have hSne : S.Nonempty := ⟨⟨a, hmem a⟩, 0, Nat.zero_le _, by simp⟩
  have hSnu : S ≠ Set.univ := by
    intro heq
    have hb1 : (⟨b + 1, hmem (b + 1)⟩ : neqSet φ φ') ∈ S := by
      rw [heq]; exact Set.mem_univ _
    rcases hb1 with ⟨t, hle, hteq⟩
    have heq' : a + ((d + 1 : ℕ) : ZMod m) = a + (t : ZMod m) := by
      calc a + ((d + 1 : ℕ) : ZMod m) = b + 1 := by rw [← hab_eq]; push_cast; ring
        _ = a + (t : ZMod m) := hteq
    have := h_inj (d + 1) t hd_lt_m1 (by omega) heq'
    omega
  obtain ⟨u, huS, v, hvS, huv⟩ := hsc.exists_adj_mem_notMem hSne hSnu
  rcases huS with ⟨tu, htu, hueq⟩
  rcases hstep u v huv with h0 | h1 | h2
  · exact absurd ⟨tu, htu, h0.trans hueq⟩ hvS
  · have htu_eq : tu = d := by
      by_contra hne
      exact hvS ⟨tu + 1, by omega, by rw [h1, hueq]; push_cast; ring⟩
    subst htu_eq
    have hu_eq : u = ⟨b, hmem b⟩ := Subtype.ext (hueq.trans hab_eq)
    have hv_eq : v = ⟨b + 1, hmem (b + 1)⟩ := Subtype.ext (by rw [h1, hueq, hab_eq])
    left; rwa [← hu_eq, ← hv_eq]
  · have htu0 : tu = 0 := by
      by_contra hne
      have hv_eq : v.1 = a + ((tu - 1 : ℕ) : ZMod m) := by
        have hsub : v.1 + 1 = (a + ((tu - 1 : ℕ) : ZMod m)) + 1 := by
          rw [zmod_add_one_pred_eq a (by omega) (by omega), ← hueq, h2]
        exact add_right_cancel hsub
      exact hvS ⟨tu - 1, by omega, hv_eq⟩
    subst htu0
    have hu_eq : u = ⟨a, hmem a⟩ := Subtype.ext (by simpa using hueq)
    have hv_eq : v = ⟨a - 1, hmem (a - 1)⟩ := Subtype.ext (by
      have hva : v.1 + 1 = a := by simpa [hueq] using h2.symm
      exact eq_sub_of_add_eq hva)
    right; rwa [← hu_eq, ← hv_eq]

private lemma exists_two_inc_edges {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) :
    ∃ j₁ j₂ : ZMod m, j₁ ≠ j₂ ∧ φ (j₁ + 1) = φ j₁ + 1 ∧ φ (j₂ + 1) = φ j₂ + 1 := by
  have hdvd : (n : ℤ) ∣ homIncrease φ := by
    have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
      have hcast_sum : (homIncrease φ : ZMod n) =
          ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
        rw [homIncrease_def, Int.cast_sum]
      have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
          ∑ i : ZMod m, (φ (i + 1) - φ i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ k).symm
      have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
      rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod
  have hnonneg : ∀ i : ZMod m, 0 ≤ cycleStepSign (φ i) (φ (i + 1)) := by
    intro i; rcases hinc.1 i with h | h <;> omega
  obtain ⟨j₁, hj₁⟩ := hinc.2
  have hpos : 0 < homIncrease φ := by
    have h1 := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j₁)
    change cycleStepSign (φ j₁) (φ (j₁ + 1)) ≤ homIncrease φ at h1
    omega
  have hge3 : 3 ≤ homIncrease φ := by
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    nlinarith
  have hrest : 2 ≤ ∑ k ∈ Finset.univ.erase j₁, cycleStepSign (φ k) (φ (k + 1)) := by
    have herase := Finset.add_sum_erase Finset.univ
      (fun k ↦ cycleStepSign (φ k) (φ (k + 1))) (Finset.mem_univ j₁)
    change cycleStepSign (φ j₁) (φ (j₁ + 1)) +
        ∑ k ∈ Finset.univ.erase j₁, cycleStepSign (φ k) (φ (k + 1)) = homIncrease φ at herase
    omega
  have hex2 : ∃ j₂ ∈ Finset.univ.erase j₁,
      cycleStepSign (φ j₂) (φ (j₂ + 1)) = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ k ∈ Finset.univ.erase j₁, cycleStepSign (φ k) (φ (k + 1)) = 0 := by
      intro k hk
      rcases hinc.1 k with h | h
      · exact absurd h (hnone k hk)
      · exact h
    have hzero : ∑ k ∈ Finset.univ.erase j₁, cycleStepSign (φ k) (φ (k + 1)) = 0 :=
      Finset.sum_eq_zero hall0
    omega
  obtain ⟨j₂, hj₂_mem, hj₂⟩ := hex2
  rw [Finset.mem_erase] at hj₂_mem
  exact ⟨j₁, j₂, hj₂_mem.1.symm, succ_of_cycleStepSign_eq_one hn φ j₁ hj₁,
    succ_of_cycleStepSign_eq_one hn φ j₂ hj₂⟩

private lemma exists_inc_at_val {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (d : ZMod n) :
    ∃ k : ZMod m, φ k = d ∧ φ (k + 1) = d + 1 := by
  have hdvd : (n : ℤ) ∣ homIncrease φ := by
    have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
      have hcast_sum : (homIncrease φ : ZMod n) =
          ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
        rw [homIncrease_def, Int.cast_sum]
      have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
          ∑ i : ZMod m, (φ (i + 1) - φ i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ k).symm
      have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
      rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod
  have hnonneg : ∀ i : ZMod m, 0 ≤ cycleStepSign (φ i) (φ (i + 1)) := by
    intro i; rcases hinc.1 i with h | h <;> omega
  obtain ⟨i₀, hi₀⟩ := hinc.2
  have hpos : 0 < homIncrease φ := by
    have h1 := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i₀)
    change cycleStepSign (φ i₀) (φ (i₀ + 1)) ≤ homIncrease φ at h1
    omega
  have hge_n : (n : ℤ) ≤ homIncrease φ := by
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    nlinarith
  let P : ℕ → ℤ := fun t ↦ ∑ j ∈ Finset.range t,
    cycleStepSign (φ (j : ZMod m)) (φ ((j : ZMod m) + 1))
  have hPm : P m = homIncrease φ := by
    change ∑ j ∈ Finset.range m, cycleStepSign (φ (j : ZMod m)) (φ ((j : ZMod m) + 1)) =
      ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1))
    let e : Fin m ≃ ZMod m :=
      { toFun := fun t ↦ (t.val : ZMod m)
        invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun t ↦ by ext; simp [Nat.mod_eq_of_lt t.isLt]
        right_inv := fun z ↦ ZMod.natCast_zmod_val z }
    have hsum1 : ∑ j ∈ Finset.range m,
        cycleStepSign (φ (j : ZMod m)) (φ ((j : ZMod m) + 1)) =
        ∑ t : Fin m, cycleStepSign (φ (e t)) (φ (e t + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (f := fun j ↦
        cycleStepSign (φ (j : ZMod m)) (φ ((j : ZMod m) + 1)))]
      rfl
    rw [hsum1]
    exact e.sum_comp (fun i : ZMod m ↦ cycleStepSign (φ i) (φ (i + 1)))
  let val := (d - φ 0).val
  have hval_lt : val < n := ZMod.val_lt _
  have hval_le_Pm : (val : ℤ) < P m := by rw [hPm]; omega
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun t ↦ (val : ℤ) < P t
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hval_le_Pm⟩⟩
  let t := S.min' hSne
  have ht_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  have ht_le : t ≤ m := by have := Finset.mem_range.mp ht_mem.1; omega
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    change S.min' hSne ∈ Finset.range (m + 1) ∧ (val : ℤ) < P t at ht_mem
    rw [ht0] at ht_mem
    simp [P] at ht_mem
    omega
  have hprev_le : P (t - 1) ≤ (val : ℤ) := by
    by_contra hgt
    have hmem' : t - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have := Finset.min'_le S (t - 1) hmem'
    omega
  have hstep_diff : P t - P (t - 1) =
      cycleStepSign (φ ((t - 1 : ℕ) : ZMod m)) (φ (((t - 1 : ℕ) : ZMod m) + 1)) := by
    have ht1 : (t - 1) + 1 = t := by omega
    calc P t - P (t - 1) = P ((t - 1) + 1) - P (t - 1) := by rw [ht1]
      _ = _ := by simp [P, Finset.sum_range_succ]
  have ht_step : cycleStepSign (φ ((t - 1 : ℕ) : ZMod m)) (φ (((t - 1 : ℕ) : ZMod m) + 1)) = 1 := by
    change S.min' hSne ∈ Finset.range (m + 1) ∧ (val : ℤ) < P t at ht_mem
    rcases hinc.1 ((t - 1 : ℕ) : ZMod m) with h | h
    · exact h
    · have := ht_mem.2; omega
  have hP_prev_eq : P (t - 1) = (val : ℤ) := by
    change S.min' hSne ∈ Finset.range (m + 1) ∧ (val : ℤ) < P t at ht_mem
    omega
  have hev : φ ((t - 1 : ℕ) : ZMod m) = φ 0 + (P (t - 1) : ZMod n) := by
    have h0 := hom_prefix_eval hn φ 0 (t - 1)
    simp only [Nat.zero_add, Nat.cast_zero] at h0
    rw [h0]
    congr 1
    dsimp only [P]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
  have hd_eq : φ ((t - 1 : ℕ) : ZMod m) = d := by
    rw [hev, hP_prev_eq]
    have : ((val : ℤ) : ZMod n) = d - φ 0 := by simp [val]
    rw [this]; ring
  refine ⟨((t - 1 : ℕ) : ZMod m), hd_eq, ?_⟩
  have h1 := succ_of_cycleStepSign_eq_one hn φ ((t - 1 : ℕ) : ZMod m) ht_step
  rwa [hd_eq] at h1

private lemma exists_inc_then_stat {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hstat : ∃ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) = 0) :
    (∃ k : ZMod m, φ k = φ (k - 1) + 1 ∧ φ (k + 1) = φ k) ∧
    (∃ k : ZMod m, φ k = φ (k - 1) ∧ φ (k + 1) = φ k + 1) := by
  obtain ⟨j₀, hj₀⟩ := hstat
  have hj₀_eq : φ (j₀ + 1) = φ j₀ := eq_of_cycleStepSign_eq_zero hn φ j₀ hj₀
  obtain ⟨i₁, hi₁⟩ := hinc.2
  have hi₁_inc : φ (i₁ + 1) = φ i₁ + 1 := succ_of_cycleStepSign_eq_one hn φ i₁ hi₁
  have h1 : ∃ k : ZMod m, φ k = φ (k - 1) + 1 ∧ φ (k + 1) = φ k := by
    let reach := fun t : ℕ ↦ cycleStepSign (φ (i₁ + (t : ZMod m)))
      (φ (i₁ + (t : ZMod m) + 1)) = 0
    have hex : ∃ t : ℕ, reach t := ⟨(j₀ - i₁).val, by
      change cycleStepSign (φ (i₁ + ((j₀ - i₁).val : ZMod m)))
        (φ (i₁ + ((j₀ - i₁).val : ZMod m) + 1)) = 0
      simpa using hj₀⟩
    let t := Nat.find hex
    have ht_spec : reach t := Nat.find_spec hex
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      change cycleStepSign (φ (i₁ + (t : ZMod m))) (φ (i₁ + (t : ZMod m) + 1)) = 0 at ht_spec
      rw [ht0] at ht_spec
      simp only [Nat.cast_zero, add_zero] at ht_spec
      omega
    have ht_prev : ¬ reach (t - 1) := Nat.find_min hex (by omega)
    have hprev_1 : cycleStepSign (φ (i₁ + ((t - 1 : ℕ) : ZMod m)))
        (φ (i₁ + ((t - 1 : ℕ) : ZMod m) + 1)) = 1 := by
      rcases hinc.1 (i₁ + ((t - 1 : ℕ) : ZMod m)) with h | h
      · exact h
      · exact absurd h ht_prev
    refine ⟨i₁ + (t : ZMod m), ?_, eq_of_cycleStepSign_eq_zero hn φ _ ht_spec⟩
    have hpred : (i₁ + (t : ZMod m)) - 1 = i₁ + ((t - 1 : ℕ) : ZMod m) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1]
      push_cast; ring
    have hsucc : (i₁ + ((t - 1 : ℕ) : ZMod m)) + 1 = i₁ + (t : ZMod m) := by
      rw [← hpred]; ring
    have hs := succ_of_cycleStepSign_eq_one hn φ (i₁ + ((t - 1 : ℕ) : ZMod m)) hprev_1
    rwa [hsucc, ← hpred] at hs
  have h2 : ∃ k : ZMod m, φ k = φ (k - 1) ∧ φ (k + 1) = φ k + 1 := by
    let reach := fun t : ℕ ↦ cycleStepSign (φ (j₀ + (t : ZMod m)))
      (φ (j₀ + (t : ZMod m) + 1)) = 1
    have hex : ∃ t : ℕ, reach t := ⟨(i₁ - j₀).val, by
      change cycleStepSign (φ (j₀ + ((i₁ - j₀).val : ZMod m)))
        (φ (j₀ + ((i₁ - j₀).val : ZMod m) + 1)) = 1
      simpa using hi₁⟩
    let t := Nat.find hex
    have ht_spec : reach t := Nat.find_spec hex
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      change cycleStepSign (φ (j₀ + (t : ZMod m))) (φ (j₀ + (t : ZMod m) + 1)) = 1 at ht_spec
      rw [ht0] at ht_spec
      simp only [Nat.cast_zero, add_zero] at ht_spec
      omega
    have ht_prev : ¬ reach (t - 1) := Nat.find_min hex (by omega)
    have hprev_0 : cycleStepSign (φ (j₀ + ((t - 1 : ℕ) : ZMod m)))
        (φ (j₀ + ((t - 1 : ℕ) : ZMod m) + 1)) = 0 := by
      rcases hinc.1 (j₀ + ((t - 1 : ℕ) : ZMod m)) with h | h
      · exact absurd h ht_prev
      · exact h
    refine ⟨j₀ + (t : ZMod m), ?_, succ_of_cycleStepSign_eq_one hn φ _ ht_spec⟩
    have hpred : (j₀ + (t : ZMod m)) - 1 = j₀ + ((t - 1 : ℕ) : ZMod m) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1]
      push_cast; ring
    have hsucc : (j₀ + ((t - 1 : ℕ) : ZMod m)) + 1 = j₀ + (t : ZMod m) := by
      rw [← hpred]; ring
    have hs := eq_of_cycleStepSign_eq_zero hn φ (j₀ + ((t - 1 : ℕ) : ZMod m)) hprev_0
    rwa [hsucc, ← hpred] at hs
  exact ⟨h1, h2⟩

theorem neqSet_ne_univ_of_stationary {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hstat : ∃ j : ZMod m, cycleStepSign (φ j) (φ (j + 1)) = 0)
    (hup : IsUpEdge φ φ')
    (hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    neqSet φ φ' ≠ Set.univ := by
  intro huniv
  have hmem : ∀ z : ZMod m, z ∈ neqSet φ φ' := fun z ↦ huniv ▸ Set.mem_univ z
  have hall_up : ∀ z : ZMod m, φ' z = φ z + 1 :=
    fun z ↦ neqSet_up_step hup ⟨z, hmem z⟩
  obtain ⟨j₁, j₂, hj12, hj1_inc, hj2_inc⟩ := exists_two_inc_edges hn hinc
  rcases hnonref with hnr_fwd | hnr_bwd
  · have hadj := hnr_fwd.1
    have hsc := (lemma_2_4_mz_repaired hadj).mp hnr_fwd
    have hno_j : ∀ j : ZMod m, φ (j + 1) = φ j + 1 →
        ¬ (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj
            ⟨j, hmem j⟩ ⟨j + 1, hmem (j + 1)⟩ := by
      intro j hj_inc hA
      apply hA.2
      rw [hall_up j, hj_inc]
      exact reflexiveCycle_isReflexive n y _
    have hall_bwd : ∀ k : ZMod m,
        (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj
          ⟨k + 1, hmem (k + 1)⟩ ⟨k, hmem k⟩ := by
      intro k
      obtain ⟨j, hj_ne, hj_inc⟩ : ∃ j : ZMod m, j ≠ k ∧ φ (j + 1) = φ j + 1 := by
        by_cases h1 : j₁ = k
        · exact ⟨j₂, by rw [← h1]; exact hj12.symm, hj2_inc⟩
        · exact ⟨j₁, h1, hj1_inc⟩
      have hcut := cut_arc_out_of_cycle hsc huniv (k + 1) j (by
        intro heq; apply hj_ne; exact add_right_cancel heq)
      rcases hcut with h_adj | h_bwd
      · exact absurd h_adj (hno_j j hj_inc)
      · have hsub : (⟨(k + 1) - 1, hmem ((k + 1) - 1)⟩ : neqSet φ φ') = ⟨k, hmem k⟩ :=
          Subtype.ext (by ring)
        rwa [hsub] at h_bwd
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · obtain ⟨s₀, hs₀⟩ := hstat
      have hs₀_eq : φ (s₀ + 1) = φ s₀ := eq_of_cycleStepSign_eq_zero hn φ s₀ hs₀
      have hD_fwd : (reflexiveCycle 3 y).Adj (φ s₀) (φ s₀ + 1) := by
        rcases reflexiveCycle_adj_succ_or_pred m x s₀ with hc | hc
        · have h1 := hadj hc; rwa [hall_up (s₀ + 1), hs₀_eq] at h1
        · have h1 := hadj hc; rwa [hall_up s₀, hs₀_eq] at h1
      obtain ⟨k, hk_val, hk_inc⟩ := exists_inc_at_val hn hinc (φ s₀ + 1)
      have hA_bwd := hall_bwd k
      apply hA_bwd.2
      rw [hall_up (k + 1), hk_inc, hk_val]
      have h3 : φ s₀ + 1 + 1 + 1 = φ s₀ := by
        have h30 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        calc φ s₀ + 1 + 1 + 1 = φ s₀ + ((3 : ℕ) : ZMod 3) := by push_cast; ring
          _ = φ s₀ := by rw [h30, add_zero]
      rw [h3]
      exact hD_fwd
    · obtain ⟨⟨k, hk_inc, hk_stat⟩, _⟩ := exists_inc_then_stat hn hinc hstat
      have hk1_inc : φ ((k - 1) + 1) = φ (k - 1) + 1 := by
        have : (k - 1) + 1 = k := sub_add_cancel k 1
        rwa [this]
      have hp := inc_edge_fwd_step_props hm hn4 hadj (k - 1) hk1_inc (hmem (k - 1))
        (hmem ((k - 1) + 1)) (hall_up (k - 1)) (hall_up ((k - 1) + 1))
      have hy_sym : y (φ k) = .sym := by
        have := hp.2.1
        rwa [show (k - 1) + 1 = k by ring] at this
      have hD_bwd : (reflexiveCycle n y).Adj (φ k + 1) (φ k) :=
        (reflexiveCycle_adj_pred_iff hn y (φ k)).mpr (by rw [hy_sym]; decide)
      have hA_bwd := hall_bwd k
      apply hA_bwd.2
      rw [hall_up (k + 1), hk_stat]
      exact hD_bwd
  · have hadj := hnr_bwd.1
    have hsc := (lemma_2_4_mz_repaired hadj).mp hnr_bwd
    have hmem' : ∀ z : ZMod m, z ∈ neqSet φ' φ := fun z ↦ (hmem z).symm
    have hno_j : ∀ j : ZMod m, φ (j + 1) = φ j + 1 →
        ¬ (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ' φ).Adj
            ⟨j + 1, hmem' (j + 1)⟩ ⟨j, hmem' j⟩ := by
      intro j hj_inc hA
      apply hA.2
      rw [hall_up j, hj_inc]
      exact reflexiveCycle_isReflexive n y _
    have huniv' : neqSet φ' φ = Set.univ := by
      ext z; constructor <;> intro _
      · exact Set.mem_univ _
      · exact hmem' z
    have hall_fwd : ∀ k : ZMod m,
        (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ' φ).Adj
          ⟨k, hmem' k⟩ ⟨k + 1, hmem' (k + 1)⟩ := by
      intro k
      obtain ⟨j, hj_ne, hj_inc⟩ : ∃ j : ZMod m, j ≠ k ∧ φ (j + 1) = φ j + 1 := by
        by_cases h1 : j₁ = k
        · exact ⟨j₂, by rw [← h1]; exact hj12.symm, hj2_inc⟩
        · exact ⟨j₁, h1, hj1_inc⟩
      have hcut := cut_arc_out_of_cycle hsc huniv' (j + 1) k (by
        intro heq; apply hj_ne; exact (add_right_cancel heq).symm)
      rcases hcut with h_adj | h_bwd
      · exact h_adj
      · exfalso
        have hsub : (⟨(j + 1) - 1, hmem' ((j + 1) - 1)⟩ : neqSet φ' φ) = ⟨j, hmem' j⟩ :=
          Subtype.ext (by ring)
        rw [hsub] at h_bwd
        exact hno_j j hj_inc h_bwd
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · obtain ⟨s₀, hs₀⟩ := hstat
      have hs₀_eq : φ (s₀ + 1) = φ s₀ := eq_of_cycleStepSign_eq_zero hn φ s₀ hs₀
      have hD_bwd : (reflexiveCycle 3 y).Adj (φ s₀ + 1) (φ s₀) := by
        rcases reflexiveCycle_adj_succ_or_pred m x s₀ with hc | hc
        · have h1 := hadj hc; rwa [hall_up s₀, hs₀_eq] at h1
        · have h1 := hadj hc; rwa [hall_up (s₀ + 1), hs₀_eq] at h1
      obtain ⟨k, hk_val, hk_inc⟩ := exists_inc_at_val hn hinc (φ s₀ + 1)
      have hA_fwd := hall_fwd k
      apply hA_fwd.2
      rw [hk_val, hall_up (k + 1), hk_inc]
      have h3 : φ s₀ + 1 + 1 + 1 = φ s₀ := by
        have h30 : ((3 : ℕ) : ZMod 3) = 0 := by decide
        calc φ s₀ + 1 + 1 + 1 = φ s₀ + ((3 : ℕ) : ZMod 3) := by push_cast; ring
          _ = φ s₀ := by rw [h30, add_zero]
      rw [h3]
      exact hD_bwd
    · obtain ⟨_, ⟨k, hk_stat, hk_inc⟩⟩ := exists_inc_then_stat hn hinc hstat
      have hp := inc_edge_bwd_step_props hm hn4 hadj k hk_inc (hmem' k) (hmem' (k + 1))
        (hall_up k) (hall_up (k + 1))
      have hy_sym : y (φ k) = .sym := hp.2.1
      have hD_fwd : (reflexiveCycle n y).Adj (φ k) (φ k + 1) :=
        (reflexiveCycle_adj_succ_iff hn y (φ k)).mpr (by rw [hy_sym]; decide)
      have hA_fwd := hall_fwd (k - 1)
      apply hA_fwd.2
      have h1 : (k - 1) + 1 = k := sub_add_cancel k 1
      rw [← hk_stat, hall_up ((k - 1) + 1), h1]
      exact hD_fwd

end Papers.arxiv_2501_01599

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.CountingBase

import Mathlib.Tactic.Ring

/-!
# Non-Divisible Wreath Stabilizer (`S_g ≀ D_{2n/g}`) and Cardinality Formulas

This module formalizes the stabilizer isomorphism and cardinality formulas for `(n, k)`-wreaths
in the non-divisible range `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n` from Section 2 of Jan Petr and
Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`), re-exporting `CountingBase`.

## Main declarations

* `stabilizerMulEquivOfNotDvd`, `stabilizerMulEquivDihedralOfNotDvd`:
  isomorphisms `Stab_{S_n}(\mathcal{F}_{\mathrm{id}}) \cong S_g \wr D_{2n/g}` via
  `TauCeti.PermSubgroupWreathProduct` and `TauCeti.PermutationWreathProduct`.
* `card_stabilizer_wreathId_of_not_dvd`, `card_stabilizer_wreathId_of_not_dvd_eq_div`:
  stabilizer sizes `2 * (n / g) * (g!)^{n/g}` and `2 * n * (g!)^{n/g} / g`.
* `card_wreath_mul_of_not_dvd`, `card_wreath_of_not_dvd`:
  orbit-stabilizer product and quotient formulas `#(Wreath n k) = g (n-1)! / (2 (g!)^{n/g})`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 2
(lines 221–222).

## Formalization Notes

The literal `k ∤ n` stabilizer and cardinality formulas in `main.tex:221-222` require
`1 ≤ k ≤ n / 2` (they fail e.g. at `(4, 3)`, which is dual to `(4, 1)` via
`card_wreath_compl_eq`; the explicit `(4, 3)` counterexample is in `CountingLambda`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

private lemma not_dvd_arith {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    2 * k < n ∧ 2 ≤ k / Nat.gcd n k ∧ 2 * (k / Nat.gcd n k) < n / Nat.gcd n k ∧
      5 ≤ n / Nat.gcd n k := by
  set g := Nat.gcd n k
  have h2lt : 2 * k < n := by
    rcases eq_or_lt_of_le h2k with h | h
    · exfalso; exact hndvd ⟨2, by linarith⟩
    · exact h
  have hgk : g ∣ k := Nat.gcd_dvd_right n k
  have hg_pos : 0 < g := dvd_pos_of_neZero (Nat.gcd_dvd_left n k)
  have hr1 : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd hk1 hgk) hg_pos
  have hr2 : 2 ≤ k / g := by
    by_contra! hlt
    have hreq : k / g = 1 := by omega
    have hkg : k = g := by simpa [hreq] using (Nat.div_mul_cancel hgk).symm
    exact hndvd (hkg ▸ Nat.gcd_dvd_left n k)
  have h2r : 2 * (k / g) < n / g := by
    refine Nat.lt_of_mul_lt_mul_right (a := g) ?_
    calc
      2 * (k / g) * g = 2 * ((k / g) * g) := by ring
      _ = 2 * k := by rw [Nat.div_mul_cancel hgk]
      _ < n := h2lt
      _ = (n / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n k)).symm
  exact ⟨h2lt, hr2, h2r, by omega⟩

private lemma same_gBlock_iff_forall_mem_wreathId {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) (x y : ZMod n) :
    (blockEquiv n (Nat.gcd n k) (Nat.gcd_dvd_left n k) x).1 =
        (blockEquiv n (Nat.gcd n k) (Nat.gcd_dvd_left n k) y).1 ↔
      ∀ B ∈ (wreathId n k).val, x ∈ B ↔ y ∈ B := by
  set g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  set m := n / g
  obtain ⟨_, hr2, h2r, hm5⟩ := not_dvd_arith hk1 h2k hndvd
  have hm5' : 5 ≤ m := hm5
  have h2r' : 2 * (k / g) < m := h2r
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  constructor
  · intro hxy B hB
    obtain ⟨j, rfl⟩ := (mem_wreathId_iff B).mp hB
    rw [cyclicShiftBlock_k_eq_biUnion_gBlock j]
    simp only [Finset.mem_biUnion, Finset.mem_range]
    exact exists_congr fun q ↦ and_congr_right fun _ ↦ by
      rw [← blockEquiv_fst_eq_iff hg, ← blockEquiv_fst_eq_iff hg, hxy]
  · intro hforall
    by_contra hne
    set v := (blockEquiv n g hg y).1
    have hmem_v : Finset.cyclicShiftBlock n k ((v.val : ZMod n) * (g : ZMod n)) ∈
        (wreathId n k).val :=
      (mem_wreathId_iff _).mpr ⟨v, rfl⟩
    have hy_v : y ∈ Finset.cyclicShiftBlock n k ((v.val : ZMod n) * (g : ZMod n)) := by
      rw [cyclicShiftBlock_k_eq_biUnion_gBlock v, Finset.mem_biUnion]
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_zero, add_zero, ← blockEquiv_fst_eq_iff hg]
    have hx_v : x ∈ Finset.cyclicShiftBlock n k ((v.val : ZMod n) * (g : ZMod n)) :=
      (hforall _ hmem_v).mpr hy_v
    rw [cyclicShiftBlock_k_eq_biUnion_gBlock v, Finset.mem_biUnion] at hx_v
    obtain ⟨q, hq, hxq⟩ := hx_v
    rw [Finset.mem_range] at hq
    rw [← blockEquiv_fst_eq_iff hg] at hxq
    have hq1 : 1 ≤ q := by
      by_contra! hq0
      have hqz : q = 0 := by omega
      subst hqz
      simp only [Nat.cast_zero, add_zero] at hxq
      exact hne hxq
    let B1 := Finset.cyclicShiftBlock n k (((v + 1).val : ZMod n) * (g : ZMod n))
    have hmem_B1 : B1 ∈ (wreathId n k).val := (mem_wreathId_iff _).mpr ⟨v + 1, rfl⟩
    have hx_B1 : x ∈ B1 := by
      dsimp only [B1]
      rw [cyclicShiftBlock_k_eq_biUnion_gBlock (v + 1), Finset.mem_biUnion]
      refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← blockEquiv_fst_eq_iff hg, hxq, Nat.cast_sub hq1, Nat.cast_one]
      ring
    have hy_B1 : y ∈ B1 := (hforall B1 hmem_B1).mp hx_B1
    dsimp only [B1] at hy_B1
    rw [cyclicShiftBlock_k_eq_biUnion_gBlock (v + 1), Finset.mem_biUnion] at hy_B1
    obtain ⟨q', hq', hyq'⟩ := hy_B1
    rw [Finset.mem_range] at hq'
    rw [← blockEquiv_fst_eq_iff hg] at hyq'
    have hq0 : ((q' + 1 : ℕ) : ZMod m) = 0 := by
      have hv1 : v = (v + 1) + (q' : ZMod m) := hyq'
      have hsum : v = v + ((q' + 1 : ℕ) : ZMod m) := by
        calc
          v = (v + 1) + (q' : ZMod m) := hv1
          _ = v + ((q' + 1 : ℕ) : ZMod m) := by push_cast; ring
      exact add_eq_left.mp hsum.symm
    have hv0 := congrArg ZMod.val hq0
    have hlt : q' + 1 < m := by
      change q' + 1 < n / Nat.gcd n k
      omega
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv0
    omega

private lemma card_range_shift_filter_eq_sub_one_iff (m r : ℕ) (hr2 : 2 ≤ r) (h2r : 2 * r < m)
    (d : ZMod m) :
    #((Finset.range r).filter fun q₁ : ℕ ↦ ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) = r - 1 ↔
      d = 1 ∨ d = -1 := by
  let _ : NeZero m := ⟨by omega⟩
  have hm1_cast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hm1_val : (-1 : ZMod m).val = m - 1 := by
    rw [← hm1_cast, ZMod.val_natCast_of_lt (by omega)]
  have h1_val : (1 : ZMod m).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hd_cases : d = 1 ∨ d = -1 ↔ d.val = 1 ∨ d.val = m - 1 := by
    have hd1 : d = 1 ↔ d.val = 1 :=
      ⟨fun h ↦ h ▸ h1_val, fun h ↦ by rw [← ZMod.natCast_zmod_val d, h, Nat.cast_one]⟩
    have hdm1 : d = -1 ↔ d.val = m - 1 :=
      ⟨fun h ↦ h ▸ hm1_val, fun h ↦ by rw [← ZMod.natCast_zmod_val d, h, hm1_cast]⟩
    rw [hd1, hdm1]
  rw [hd_cases]
  have hd_lt : d.val < m := ZMod.val_lt d
  have hcast_d : (d.val : ZMod m) = d := ZMod.natCast_zmod_val d
  by_cases hd0 : d.val = 0
  · have hd_zero : d = 0 := by rw [← hcast_d, hd0, Nat.cast_zero]
    have hfull : ((Finset.range r).filter fun q₁ : ℕ ↦
        ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) = Finset.range r := by
      ext q₁
      simp only [Finset.mem_filter, Finset.mem_range, hd_zero, add_zero, and_iff_left_iff_imp]
      intro hq₁; exact ⟨q₁, hq₁, rfl⟩
    rw [hfull, Finset.card_range]
    constructor <;> intro h <;> omega
  · by_cases hd1 : d.val = 1
    · have hd_one : d = 1 := by rw [← hcast_d, hd1, Nat.cast_one]
      have hsub : ((Finset.range r).filter fun q₁ : ℕ ↦
          ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) = Finset.range (r - 1) := by
        ext q₁
        simp only [Finset.mem_filter, Finset.mem_range, hd_one]
        constructor
        · rintro ⟨hq₁, q₂, hq₂, hEq⟩
          have hEq' : ((q₁ + 1 : ℕ) : ZMod m) = (q₂ : ZMod m) := by push_cast; exact hEq
          have hv := congrArg ZMod.val hEq'
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
        · intro hq₁
          exact ⟨by omega, q₁ + 1, by omega, by push_cast; rfl⟩
      rw [hsub, Finset.card_range]
      simp [hd1]
    · by_cases hdm1 : d.val = m - 1
      · have hd_mone : d = -1 := by rw [← hcast_d, hdm1, hm1_cast]
        have hsub : ((Finset.range r).filter fun q₁ : ℕ ↦
            ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) = (Finset.range r).erase 0 := by
          ext q₁
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hd_mone]
          constructor
          · rintro ⟨hq₁, q₂, hq₂, hEq⟩
            refine ⟨?_, hq₁⟩
            intro hq0; subst hq0
            rw [Nat.cast_zero, zero_add] at hEq
            have hv := congrArg ZMod.val hEq
            rw [hm1_val, ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          · rintro ⟨hq0, hq₁⟩
            refine ⟨hq₁, q₁ - 1, by omega, ?_⟩
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq0), Nat.cast_one, sub_eq_add_neg]
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
        simp [hdm1]
      · have hnot : ¬ (d.val = 1 ∨ d.val = m - 1) := by omega
        suffices hlt : #((Finset.range r).filter fun q₁ : ℕ ↦
            ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) < r - 1 by
          exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnot⟩
        by_cases hd_small : d.val < m - r
        · have hsub : ((Finset.range r).filter fun q₁ : ℕ ↦
              ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) ⊆
              ((Finset.range r).erase (r - 1)).erase (r - 2) := by
            intro q₁ hq₁
            rw [Finset.mem_filter, Finset.mem_range] at hq₁
            rcases hq₁ with ⟨hq₁, q₂, hq₂, hEq⟩
            have hnot_mem : ∀ a, a ≤ r - 1 → r - 2 ≤ a → a ≠ q₁ := by
              intro a ha1 ha2 haq; subst haq
              have hEq' : ((a + d.val : ℕ) : ZMod m) = (q₂ : ZMod m) := by
                push_cast; rw [hcast_d]; exact hEq
              have hv := congrArg ZMod.val hEq'
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
              omega
            refine Finset.mem_erase.mpr ⟨(hnot_mem (r - 2) (by omega) le_rfl).symm,
              Finset.mem_erase.mpr ⟨(hnot_mem (r - 1) le_rfl (by omega)).symm,
              Finset.mem_range.mpr hq₁⟩⟩
          have hcle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range] at hcle
          · omega
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        · have hsub : ((Finset.range r).filter fun q₁ : ℕ ↦
              ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) ⊆
              ((Finset.range r).erase 0).erase 1 := by
            intro q₁ hq₁
            rw [Finset.mem_filter, Finset.mem_range] at hq₁
            rcases hq₁ with ⟨hq₁, q₂, hq₂, hEq⟩
            have hne0 : q₁ ≠ 0 := by
              intro hq0; subst hq0
              have hEq' : (d.val : ZMod m) = (q₂ : ZMod m) := by
                rw [hcast_d]; simpa using hEq
              have hv := congrArg ZMod.val hEq'
              rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_natCast_of_lt (by omega)] at hv
              omega
            have hne1 : q₁ ≠ 1 := by
              intro hq1; subst hq1
              have hEq' : ((1 + d.val : ℕ) : ZMod m) = (q₂ : ZMod m) := by
                push_cast; rw [hcast_d]; simpa using hEq
              have hv := congrArg ZMod.val hEq'
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
              omega
            exact Finset.mem_erase.mpr
              ⟨hne1, Finset.mem_erase.mpr ⟨hne0, Finset.mem_range.mpr hq₁⟩⟩
          have hcle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range] at hcle
          · omega
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩

private lemma card_wreathId_filter_gBlock_subset {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    ∀ j j' : ZMod (n / Nat.gcd n k),
      #((wreathId n k).val.filter fun B ↦
          gBlock n (Nat.gcd n k) j ⊆ B ∧ gBlock n (Nat.gcd n k) j' ⊆ B) = k / Nat.gcd n k - 1 ↔
        j' = j + 1 ∨ j' = j - 1 := by
  set g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  set m := n / g
  set r := k / g
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  obtain ⟨h2lt, hr2, h2r, _⟩ := not_dvd_arith hk1 h2k hndvd
  have hr2' : 2 ≤ r := hr2
  have h2r' : 2 * r < m := h2r
  have hrm : r < m := by omega
  intro j j'
  have hblk_inj : Function.Injective
      (fun i : ZMod m ↦ Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))) := by
    intro i₁ i₂ hEq
    have hc := Finset.cyclicShiftBlock_injective hk1 (by omega : k < n) hEq
    have hc' : ((i₁.val * g : ℕ) : ZMod n) = ((i₂.val * g : ℕ) : ZMod n) := by
      calc
        ((i₁.val * g : ℕ) : ZMod n) = (i₁.val : ZMod n) * (g : ZMod n) := by push_cast; rfl
        _ = (i₂.val : ZMod n) * (g : ZMod n) := hc
        _ = ((i₂.val * g : ℕ) : ZMod n) := by push_cast; rfl
    have hg_pos : 0 < g := dvd_pos_of_neZero hg
    have hm_eq : m * g = n := Nat.div_mul_cancel hg
    have hlt1 : i₁.val * g < n := by
      calc
        i₁.val * g < m * g := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt i₁) hg_pos
        _ = n := hm_eq
    have hlt2 : i₂.val * g < n := by
      calc
        i₂.val * g < m * g := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt i₂) hg_pos
        _ = n := hm_eq
    have hmod := congrArg ZMod.val hc'
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hmod
    have hv : i₁.val = i₂.val := Nat.eq_of_mul_eq_mul_right hg_pos hmod
    rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, hv]
  let d : ZMod m := j' - j
  have hcard : #((wreathId n k).val.filter fun B ↦ gBlock n g j ⊆ B ∧ gBlock n g j' ⊆ B) =
      #((Finset.range r).filter fun q₁ : ℕ ↦ ∃ q₂ < r, (q₁ : ZMod m) + d = (q₂ : ZMod m)) := by
    refine Finset.card_bij
      (fun B hB ↦
        (j - Classical.choose ((mem_wreathId_iff B).mp (Finset.mem_filter.mp hB).1)).val)
      ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBm, hjB, hj'B⟩ := Finset.mem_filter.mp hB
      let i := Classical.choose ((mem_wreathId_iff B).mp hBm)
      have hi : B = Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n)) :=
        Classical.choose_spec ((mem_wreathId_iff B).mp hBm)
      rw [hi] at hjB hj'B
      obtain ⟨q₁, hq₁, hq₁_eq⟩ := (gBlock_subset_cyclicShiftBlock_iff i j).mp hjB
      obtain ⟨q₂, hq₂, hq₂_eq⟩ := (gBlock_subset_cyclicShiftBlock_iff i j').mp hj'B
      have hji : j - i = (q₁ : ZMod m) := sub_eq_of_eq_add' hq₁_eq
      have hq₁_val : (j - i).val = q₁ := by
        rw [hji, ZMod.val_natCast_of_lt (hq₁.trans hrm)]
      rw [Finset.mem_filter, Finset.mem_range, hq₁_val]
      refine ⟨hq₁, q₂, hq₂, ?_⟩
      have hd_eq : (q₁ : ZMod m) + d = j' - i := by dsimp [d]; rw [← hji]; ring
      rw [hd_eq]
      exact sub_eq_of_eq_add' hq₂_eq
    · intro B₁ hB₁ B₂ hB₂ hEq
      have hBm₁ := (Finset.mem_filter.mp hB₁).1
      have hBm₂ := (Finset.mem_filter.mp hB₂).1
      have hi₁ := Classical.choose_spec ((mem_wreathId_iff B₁).mp hBm₁)
      have hi₂ := Classical.choose_spec ((mem_wreathId_iff B₂).mp hBm₂)
      have hsub : j - Classical.choose ((mem_wreathId_iff B₁).mp hBm₁) =
          j - Classical.choose ((mem_wreathId_iff B₂).mp hBm₂) := by
        rw [← ZMod.natCast_zmod_val (j - Classical.choose ((mem_wreathId_iff B₁).mp hBm₁)),
          ← ZMod.natCast_zmod_val (j - Classical.choose ((mem_wreathId_iff B₂).mp hBm₂)), hEq]
      have hieq : Classical.choose ((mem_wreathId_iff B₁).mp hBm₁) =
          Classical.choose ((mem_wreathId_iff B₂).mp hBm₂) := by
        apply neg_injective
        exact add_left_cancel (a := j) (by simpa [sub_eq_add_neg] using hsub)
      rw [hi₁, hi₂, hieq]
    · intro q₁ hq₁
      rw [Finset.mem_filter, Finset.mem_range] at hq₁
      rcases hq₁ with ⟨hq₁, q₂, hq₂, hqeq⟩
      let i : ZMod m := j - (q₁ : ZMod m)
      let B := Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))
      have hBm : B ∈ (wreathId n k).val := (mem_wreathId_iff B).mpr ⟨i, rfl⟩
      have hjB : gBlock n g j ⊆ B :=
        (gBlock_subset_cyclicShiftBlock_iff i j).mpr ⟨q₁, hq₁, by dsimp [i]; ring⟩
      have hj'B : gBlock n g j' ⊆ B :=
        (gBlock_subset_cyclicShiftBlock_iff i j').mpr
          ⟨q₂, hq₂, by dsimp [i]; rw [← hqeq]; dsimp [d]; ring⟩
      refine ⟨B, Finset.mem_filter.mpr ⟨hBm, hjB, hj'B⟩, ?_⟩
      have hi' : B = Finset.cyclicShiftBlock n k
          (((Classical.choose ((mem_wreathId_iff B).mp hBm)).val : ZMod n) * (g : ZMod n)) :=
        Classical.choose_spec ((mem_wreathId_iff B).mp hBm)
      have hii' : i = Classical.choose ((mem_wreathId_iff B).mp hBm) := hblk_inj hi'
      rw [← hii']
      have hji : j - i = (q₁ : ZMod m) := by dsimp [i]; ring
      rw [hji, ZMod.val_natCast_of_lt (hq₁.trans hrm)]
  rw [hcard, card_range_shift_filter_eq_sub_one_iff m r hr2 h2r d]
  have h1 : j' = j + 1 ↔ d = 1 :=
    ⟨fun h ↦ by dsimp [d]; rw [h]; ring, fun h ↦ by dsimp [d] at h; linear_combination h⟩
  have h2 : j' = j - 1 ↔ d = -1 :=
    ⟨fun h ↦ by dsimp [d]; rw [h]; ring, fun h ↦ by dsimp [d] at h; linear_combination h⟩
  rw [h1, h2]

private lemma perm_zmod_mem_dihedral_of_adj {m : ℕ} (hm : 3 ≤ m) (τ : Equiv.Perm (ZMod m))
    (hadj : ∀ j j' : ZMod m, (j' = j + 1 ∨ j' = j - 1) → (τ j' = τ j + 1 ∨ τ j' = τ j - 1)) :
    τ ∈ (dihedralToPermZMod m).range := by
  let _ : NeZero m := ⟨by omega⟩
  have h1 : τ 1 = τ 0 + 1 ∨ τ 1 = τ 0 - 1 := hadj 0 1 (Or.inl (by ring))
  have h2ne : ((2 : ℕ) : ZMod m) ≠ 0 := by
    intro h2
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  rw [mem_range_dihedralToPermZMod_iff]
  rcases h1 with hplus | hminus
  · left
    refine ⟨τ 0, fun x ↦ ?_⟩
    have hnat : ∀ a : ℕ, τ (a : ZMod m) = (a : ZMod m) + τ 0 := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        rcases a with _ | _ | a
        · simp
        · simpa [add_comm] using hplus
        · have ha1 : τ ((a + 1 : ℕ) : ZMod m) = ((a + 1 : ℕ) : ZMod m) + τ 0 :=
            ih (a + 1) (by omega)
          have ha0 : τ (a : ZMod m) = (a : ZMod m) + τ 0 := ih a (by omega)
          have hstep := hadj ((a + 1 : ℕ) : ZMod m) ((a + 2 : ℕ) : ZMod m)
            (Or.inl (by push_cast; ring))
          rcases hstep with hp | hm'
          · rw [hp, ha1]; push_cast; ring
          · exfalso
            have heq : τ ((a + 2 : ℕ) : ZMod m) = τ (a : ZMod m) := by
              rw [hm', ha1, ha0]; push_cast; ring
            have hinj := τ.injective heq
            apply h2ne
            have hdiff : ((a + 2 : ℕ) : ZMod m) - (a : ZMod m) = 0 := sub_eq_zero.mpr hinj
            push_cast at hdiff ⊢
            linear_combination hdiff
    rw [← ZMod.natCast_zmod_val x, hnat]
  · right
    refine ⟨τ 0, fun x ↦ ?_⟩
    have hnat : ∀ a : ℕ, τ (a : ZMod m) = τ 0 - (a : ZMod m) := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        rcases a with _ | _ | a
        · simp
        · simpa using hminus
        · have ha1 : τ ((a + 1 : ℕ) : ZMod m) = τ 0 - ((a + 1 : ℕ) : ZMod m) :=
            ih (a + 1) (by omega)
          have ha0 : τ (a : ZMod m) = τ 0 - (a : ZMod m) := ih a (by omega)
          have hstep := hadj ((a + 1 : ℕ) : ZMod m) ((a + 2 : ℕ) : ZMod m)
            (Or.inl (by push_cast; ring))
          rcases hstep with hp | hm'
          · exfalso
            have heq : τ ((a + 2 : ℕ) : ZMod m) = τ (a : ZMod m) := by
              rw [hp, ha1, ha0]; push_cast; ring
            have hinj := τ.injective heq
            apply h2ne
            have hdiff : ((a + 2 : ℕ) : ZMod m) - (a : ZMod m) = 0 := sub_eq_zero.mpr hinj
            push_cast at hdiff ⊢
            linear_combination hdiff
          · rw [hm', ha1]; push_cast; ring
    rw [← ZMod.natCast_zmod_val x, hnat]

private lemma map_gBlock_of_imprimitive {n g : ℕ} [NeZero n] (hg : g ∣ n)
    (σ : Equiv.Perm (ZMod n)) (w : TauCeti.WreathProduct (Equiv.Perm (Fin g)) (ZMod (n / g)))
    (hw : TauCeti.WreathProduct.imprimitiveToPerm
        (Equiv.Perm (Fin g)) (ZMod (n / g)) (Fin g) w =
      (blockEquiv n g hg).permCongrHom σ)
    (u : ZMod (n / g)) :
    (gBlock n g u).map σ.toEmbedding = gBlock n g (w.right u) := by
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [Equiv.toEmbedding_apply, ← blockEquiv_fst_eq_iff hg]
    have h1 : (blockEquiv n g hg (σ x)).1 =
        ((blockEquiv n g hg).permCongrHom σ (blockEquiv n g hg x)).1 := by
      simp [Equiv.permCongrHom, Equiv.permCongr_apply]
    rw [h1, ← hw, TauCeti.WreathProduct.imprimitiveToPerm_apply,
      (blockEquiv_fst_eq_iff hg x u).mpr hx]
  · have hg_le : g ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hg
    rw [Finset.card_map, card_gBlock hg_le, card_gBlock hg_le]

/-- Stabilizer isomorphism in the non-divisible case (`1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`,
`main.tex:221`): `Stab_{S_n}(\mathcal{F}_{\mathrm{id}}) \cong S_g \wr D_{2n/g}` via the
subgroup `PermSubgroupWreathProduct`. -/
noncomputable def stabilizerMulEquivOfNotDvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) ≃*
      TauCeti.PermSubgroupWreathProduct (Equiv.Perm (Fin (Nat.gcd n k)))
        (ZMod (n / Nat.gcd n k)) (dihedralToPermZMod (n / Nat.gcd n k)).range := by
  set g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  have hg_pos : 0 < g := dvd_pos_of_neZero hg
  set m := n / g
  set r := k / g
  let _ : NeZero m := ⟨(div_pos_of_dvd hg).ne'⟩
  let _ : Nonempty (Fin g) := Fin.pos_iff_nonempty.mp hg_pos
  obtain ⟨_, hr2, _, hm5⟩ := not_dvd_arith hk1 h2k hndvd
  have hm5' : 5 ≤ m := hm5
  have hr2' : 2 ≤ r := hr2
  let e : ZMod n ≃ ZMod m × Fin g := blockEquiv n g hg
  let Q : Subgroup (Equiv.Perm (ZMod m)) := (dihedralToPermZMod m).range
  let liftQ : TauCeti.PermSubgroupWreathProduct (Equiv.Perm (Fin g)) (ZMod m) Q →*
      TauCeti.WreathProduct (Equiv.Perm (Fin g)) (ZMod m) :=
    { toFun := fun w ↦ ⟨w.left, (w.right : Equiv.Perm (ZMod m))⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ SemidirectProduct.ext rfl rfl }
  have hliftQ_inj : Function.Injective liftQ := by
    intro w₁ w₂ h
    exact SemidirectProduct.ext
      (congrArg (fun x : TauCeti.WreathProduct (Equiv.Perm (Fin g)) (ZMod m) ↦ x.left) h)
      (Subtype.ext
        (congrArg (fun x : TauCeti.WreathProduct (Equiv.Perm (Fin g)) (ZMod m) ↦ x.right) h))
  let ψ : TauCeti.PermSubgroupWreathProduct (Equiv.Perm (Fin g)) (ZMod m) Q →*
      Equiv.Perm (ZMod n) :=
    e.permCongrHom.symm.toMonoidHom.comp
      ((TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin g)) (ZMod m) (Fin g)).comp liftQ)
  have hψ_inj : Function.Injective ψ :=
    e.permCongrHom.symm.injective.comp
      ((TauCeti.WreathProduct.imprimitiveToPerm_injective
        (Equiv.Perm (Fin g)) (ZMod m) (Fin g)).comp hliftQ_inj)
  have hrange : ψ.range = MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) := by
    ext σ
    rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hw_mem : (w.right : Equiv.Perm (ZMod m)) ∈ Q := w.right.2
      have hmap_g : ∀ u : ZMod m,
          (gBlock n g u).map (ψ w).toEmbedding = gBlock n g ((w.right : Equiv.Perm (ZMod m)) u) :=
        fun u ↦ map_gBlock_of_imprimitive hg (ψ w) (liftQ w)
          (e.permCongrHom.apply_symm_apply _).symm u
      have hmap_blk : ∀ i : ZMod m, ∃ i' : ZMod m,
          (Finset.cyclicShiftBlock n k ((i.val : ZMod n) * (g : ZMod n))).map (ψ w).toEmbedding =
            Finset.cyclicShiftBlock n k ((i'.val : ZMod n) * (g : ZMod n)) := by
        intro i
        rcases mem_range_dihedralToPermZMod_iff.mp hw_mem with ⟨c, hc⟩ | ⟨c, hc⟩
        · refine ⟨i + c, ?_⟩
          rw [cyclicShiftBlock_k_eq_biUnion_gBlock i,
            cyclicShiftBlock_k_eq_biUnion_gBlock (i + c)]
          ext y
          simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨x, ⟨q, hq, hxq⟩, rfl⟩
            refine ⟨q, hq, ?_⟩
            rw [show i + c + (q : ZMod m) = (w.right : Equiv.Perm (ZMod m)) (i + (q : ZMod m)) by
                rw [hc]; ring, ← hmap_g]
            exact Finset.mem_map.mpr ⟨x, hxq, rfl⟩
          · rintro ⟨q, hq, hy⟩
            have hy' : y ∈ (gBlock n g (i + (q : ZMod m))).map (ψ w).toEmbedding := by
              rw [hmap_g, hc]
              rwa [show i + (q : ZMod m) + c = i + c + (q : ZMod m) by ring]
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy'
            exact ⟨x, ⟨q, hq, hx⟩, rfl⟩
        · refine ⟨c - i - ((r - 1 : ℕ) : ZMod m), ?_⟩
          rw [cyclicShiftBlock_k_eq_biUnion_gBlock i,
            cyclicShiftBlock_k_eq_biUnion_gBlock (c - i - ((r - 1 : ℕ) : ZMod m))]
          ext y
          simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨x, ⟨q, hq, hxq⟩, rfl⟩
            have hq_r : q < r := hq
            refine ⟨r - 1 - q, show r - 1 - q < k / Nat.gcd n k by change r - 1 - q < r; omega,
              ?_⟩
            have hidx : c - i - ((r - 1 : ℕ) : ZMod m) + ((r - 1 - q : ℕ) : ZMod m) =
                (w.right : Equiv.Perm (ZMod m)) (i + (q : ZMod m)) := by
              rw [hc, Nat.cast_sub (by omega : q ≤ r - 1)]; ring
            rw [hidx, ← hmap_g]
            exact Finset.mem_map.mpr ⟨x, hxq, rfl⟩
          · rintro ⟨q', hq', hy⟩
            have hq'_r : q' < r := hq'
            have hy' : y ∈ (gBlock n g (i + ((r - 1 - q' : ℕ) : ZMod m))).map
                (ψ w).toEmbedding := by
              rw [hmap_g, hc, Nat.cast_sub (by omega : q' ≤ r - 1)]
              rwa [show c - (i + (((r - 1 : ℕ) : ZMod m) - (q' : ZMod m))) =
                c - i - ((r - 1 : ℕ) : ZMod m) + (q' : ZMod m) by ring]
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy'
            exact ⟨x, ⟨r - 1 - q',
              show r - 1 - q' < k / Nat.gcd n k by change r - 1 - q' < r; omega, hx⟩, rfl⟩
      apply Wreath.ext
      rw [smul_wreath_val]
      apply Finset.eq_of_subset_of_card_le
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨i, rfl⟩ := (mem_wreathId_iff A).mp hA
        obtain ⟨i', hi'⟩ := hmap_blk i
        rw [hi']
        exact (mem_wreathId_iff _).mpr ⟨i', rfl⟩
      · rw [Finset.card_image_of_injective _ (Finset.map_injective (ψ w).toEmbedding)]
    · intro hstab
      have hpres : ∀ B : Finset (ZMod n), B ∈ (wreathId n k).val ↔
          B.map σ.toEmbedding ∈ (wreathId n k).val := fun B ↦
        (map_mem_smul_wreath_iff σ (wreathId n k) B).symm.trans (by rw [hstab])
      have hxx : ∀ z : ZMod n, σ⁻¹.symm (σ.symm z) = z := fun z ↦ by
        rw [Equiv.symm_apply_eq]; rfl
      have hinv_symm : ∀ z : ZMod n, σ⁻¹.symm z = σ z := fun _ ↦ rfl
      have hrel : ∀ x y : ZMod n, (e (σ x)).1 = (e (σ y)).1 ↔ (e x).1 = (e y).1 := by
        intro x y
        rw [same_gBlock_iff_forall_mem_wreathId hk1 h2k hndvd (σ x) (σ y),
          same_gBlock_iff_forall_mem_wreathId hk1 h2k hndvd x y]
        constructor
        · intro h B hB
          have hBm := (hpres B).mp hB
          simpa [Finset.mem_map_equiv] using h (B.map σ.toEmbedding) hBm
        · intro h B hB
          have hinv : (B.map σ⁻¹.toEmbedding).map σ.toEmbedding = B := by
            ext z; simp only [Finset.mem_map_equiv, hxx]
          have hBm : B.map σ⁻¹.toEmbedding ∈ (wreathId n k).val :=
            (hpres (B.map σ⁻¹.toEmbedding)).mpr (by rw [hinv]; exact hB)
          simpa [Finset.mem_map_equiv, hinv_symm] using h (B.map σ⁻¹.toEmbedding) hBm
      have hmem_imp : e.permCongrHom σ ∈ (TauCeti.WreathProduct.imprimitiveToPerm
          (Equiv.Perm (Fin g)) (ZMod m) (Fin g)).range := by
        rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
        let f : ZMod m → ZMod m := fun u ↦ (e (σ (e.symm (u, ⟨0, hg_pos⟩)))).1
        have hf_eq : ∀ p : ZMod m × Fin g, (e.permCongrHom σ p).1 = f p.1 := by
          intro p
          change (e (σ (e.symm p))).1 = (e (σ (e.symm (p.1, ⟨0, hg_pos⟩)))).1
          rw [hrel]
          simp
        have hfinj : Function.Injective f := by
          intro u₁ u₂ hu
          have h1 : (e (σ (e.symm (u₁, ⟨0, hg_pos⟩)))).1 =
              (e (σ (e.symm (u₂, ⟨0, hg_pos⟩)))).1 := hu
          rw [hrel] at h1
          simpa using h1
        let τ : Equiv.Perm (ZMod m) :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
        exact ⟨τ, fun p ↦ hf_eq p⟩
      obtain ⟨w0, hw0⟩ := hmem_imp
      have hmap_g : ∀ u : ZMod m, (gBlock n g u).map σ.toEmbedding = gBlock n g (w0.right u) :=
        fun u ↦ map_gBlock_of_imprimitive hg σ w0 hw0 u
      have hadj : ∀ j j' : ZMod m, (j' = j + 1 ∨ j' = j - 1) →
          (w0.right j' = w0.right j + 1 ∨ w0.right j' = w0.right j - 1) := by
        intro j j' hjj'
        have hcnt := (card_wreathId_filter_gBlock_subset hk1 h2k hndvd j j').mpr hjj'
        have hbij : #((wreathId n k).val.filter fun B ↦ gBlock n g j ⊆ B ∧ gBlock n g j' ⊆ B) =
            #((wreathId n k).val.filter fun B ↦
              gBlock n g (w0.right j) ⊆ B ∧ gBlock n g (w0.right j') ⊆ B) := by
          refine Finset.card_bij (fun B _ ↦ B.map σ.toEmbedding) ?_
            (fun _ _ _ _ h ↦ Finset.map_injective σ.toEmbedding h) ?_
          · intro B hB
            obtain ⟨hBm, hjB, hj'B⟩ := Finset.mem_filter.mp hB
            rw [Finset.mem_filter]
            refine ⟨(hpres B).mp hBm, ?_, ?_⟩
            · rw [← hmap_g j]; exact Finset.map_subset_map.mpr hjB
            · rw [← hmap_g j']; exact Finset.map_subset_map.mpr hj'B
          · intro B' hB'
            obtain ⟨hB'm, hjB', hj'B'⟩ := Finset.mem_filter.mp hB'
            let B := B'.map σ⁻¹.toEmbedding
            have hinv : B.map σ.toEmbedding = B' := by
              ext z; simp only [B, Finset.mem_map_equiv, hxx]
            have hBm : B ∈ (wreathId n k).val := (hpres B).mpr (by rw [hinv]; exact hB'm)
            refine ⟨B, Finset.mem_filter.mpr ⟨hBm, ?_, ?_⟩, hinv⟩
            · intro x hx
              have hgx : σ x ∈ gBlock n g (w0.right j) := by
                rw [← hmap_g j]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
              exact Finset.mem_map.mpr ⟨σ x, hjB' hgx, by simp⟩
            · intro x hx
              have hgx : σ x ∈ gBlock n g (w0.right j') := by
                rw [← hmap_g j']; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
              exact Finset.mem_map.mpr ⟨σ x, hj'B' hgx, by simp⟩
        rw [← card_wreathId_filter_gBlock_subset hk1 h2k hndvd (w0.right j) (w0.right j'),
          ← hbij, hcnt]
      have hw0_mem : w0.right ∈ Q := perm_zmod_mem_dihedral_of_adj (by omega) w0.right hadj
      refine ⟨⟨w0.left, ⟨w0.right, hw0_mem⟩⟩, ?_⟩
      apply e.permCongrHom.injective
      change e.permCongrHom (e.permCongrHom.symm
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin g)) (ZMod m) (Fin g) w0)) =
        e.permCongrHom σ
      exact (e.permCongrHom.apply_symm_apply _).trans hw0
  exact (MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hψ_inj).symm

/-- Stabilizer isomorphism in the non-divisible case (`1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`,
`main.tex:221`) written directly with `DihedralGroup (n / gcd n k)`. -/
noncomputable def stabilizerMulEquivDihedralOfNotDvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k) ≃*
      TauCeti.PermutationWreathProduct (Equiv.Perm (Fin (Nat.gcd n k)))
        (DihedralGroup (n / Nat.gcd n k)) (ZMod (n / Nat.gcd n k)) := by
  set g := Nat.gcd n k
  set m := n / g
  obtain ⟨_, _, _, hm5⟩ := not_dvd_arith hk1 h2k hndvd
  have hm5' : 5 ≤ m := hm5
  let eD : DihedralGroup m ≃* (dihedralToPermZMod m).range :=
    MonoidHom.ofInjective (dihedralToPermZMod_injective (by omega : 3 ≤ m))
  let eW : TauCeti.PermSubgroupWreathProduct (Equiv.Perm (Fin g)) (ZMod m)
      (dihedralToPermZMod m).range ≃*
      TauCeti.PermutationWreathProduct (Equiv.Perm (Fin g)) (DihedralGroup m) (ZMod m) :=
    { toFun := fun w ↦ ⟨w.left, eD.symm w.right⟩
      invFun := fun w ↦ ⟨w.left, eD w.right⟩
      left_inv := fun w ↦ SemidirectProduct.ext rfl (eD.apply_symm_apply _)
      right_inv := fun w ↦ SemidirectProduct.ext rfl (eD.symm_apply_apply _)
      map_mul' := fun w₁ w₂ ↦ by
        apply SemidirectProduct.ext
        · funext x
          rw [TauCeti.PermutationWreathProduct.mul_left,
            TauCeti.PermutationWreathProduct.mul_left]
          congr 1
          change w₂.left ((w₁.right⁻¹ : Equiv.Perm (ZMod m)) x) =
            w₂.left ((eD.symm w₁.right)⁻¹ • x)
          apply congrArg w₂.left
          have hsm : (eD.symm w₁.right)⁻¹ • x =
              ((eD ((eD.symm w₁.right)⁻¹) : Equiv.Perm (ZMod m)) x) := rfl
          rw [hsm, map_inv, eD.apply_symm_apply]
          rfl
        · exact map_mul eD.symm _ _ }
  exact (stabilizerMulEquivOfNotDvd hk1 h2k hndvd).trans eW

/-- Size of the stabilizer of `wreathId n k` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`
(`main.tex:221`): `2 * (n / g) * (g!)^{n/g}`. -/
theorem card_stabilizer_wreathId_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) =
      2 * (n / Nat.gcd n k) * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k) := by
  let g := Nat.gcd n k
  have hg : g ∣ n := Nat.gcd_dvd_left n k
  let _ : NeZero (n / g) := ⟨(div_pos_of_dvd hg).ne'⟩
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (stabilizerMulEquivDihedralOfNotDvd hk1 h2k hndvd).toEquiv,
    TauCeti.PermutationWreathProduct.card, Nat.card_perm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card, DihedralGroup.card]
  ring

/-- Alternative division form of `card_stabilizer_wreathId_of_not_dvd` (`main.tex:221`):
`2 * n * (g!)^{n/g} / g`. -/
theorem card_stabilizer_wreathId_of_not_dvd_eq_div {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k)
    (h2k : 2 * k ≤ n) (hndvd : ¬ k ∣ n) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (ZMod n)) (wreathId n k)) =
      2 * n * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k) / Nat.gcd n k := by
  rw [card_stabilizer_wreathId_of_not_dvd hk1 h2k hndvd]
  have hg : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have hg_pos : 0 < Nat.gcd n k := dvd_pos_of_neZero hg
  symm
  refine Nat.div_eq_of_eq_mul_left hg_pos ?_
  nth_rw 1 [← Nat.div_mul_cancel hg]
  ring

/-- Orbit-stabilizer product formula for `#(Wreath n k)` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n`
(`main.tex:222`). -/
theorem card_wreath_mul_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    Fintype.card (Wreath n k) * (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) =
      Nat.gcd n k * (n - 1).factorial := by
  classical
  let _ := wreath_mulAction_isPretransitive n k
  have horb : Fintype.card (MulAction.orbit (Equiv.Perm (ZMod n)) (wreathId n k)) =
      Fintype.card (Wreath n k) := by
    rw [MulAction.orbit_eq_univ (Equiv.Perm (ZMod n)) (wreathId n k)]; simp
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (ZMod n)) (wreathId n k)
  rw [horb, card_stabilizer_wreathId_of_not_dvd hk1 h2k hndvd, Fintype.card_perm,
    ZMod.card] at hos
  have hg : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  apply Nat.eq_of_mul_eq_mul_right (div_pos_of_dvd hg)
  calc
    Fintype.card (Wreath n k) * (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) *
        (n / Nat.gcd n k)
        = Fintype.card (Wreath n k) *
            (2 * (n / Nat.gcd n k) * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) := by ring
    _ = n * (n - 1).factorial := hos.trans (Nat.mul_factorial_pred (NeZero.ne n)).symm
    _ = Nat.gcd n k * (n - 1).factorial * (n / Nat.gcd n k) := by
          nth_rw 1 [← Nat.mul_div_cancel' hg]; ring

/-- Cardinality of `Wreath n k` when `1 ≤ k`, `2 * k ≤ n`, `¬ k ∣ n` (`main.tex:222`):
`g (n-1)! / (2 (g!)^{n/g})`. -/
theorem card_wreath_of_not_dvd {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hndvd : ¬ k ∣ n) :
    Fintype.card (Wreath n k) =
      Nat.gcd n k * (n - 1).factorial / (2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k)) := by
  have hpos : 0 < 2 * (Nat.gcd n k).factorial ^ (n / Nat.gcd n k) :=
    mul_pos (by decide) (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.div_eq_of_eq_mul_left hpos (card_wreath_mul_of_not_dvd hk1 h2k hndvd).symm).symm

end Papers.arxiv_2501_07269

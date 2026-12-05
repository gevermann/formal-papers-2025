module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.SymCircuits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Reconstruction of `X_sym` Circuits into Range Circuits (Lemma 4.17, Section 4.6)

This module proves Step 2 and the full statement of **Lemma 4.17** from Section 4.6 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing,
Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- **Case 1** (`reconstruct_step`): when some consumer `H_l` of the minimal-score non-range gate
  `G = A ∪ B` has `left(F_l) ≤ left(G)`, we prove `A ⊆ F_l` and rewire `G → H_l` to `B → H_l`,
  leaving all gate values unchanged and strictly decreasing `outDeg G`.
- **Case 2** (`reconstruct_step`): when every consumer has `left(F_p) > left(G)`, we pick `H_k`
  minimizing `right(F_k)`, rewire `G` to `(F_k, B)`, `H_k` to `(G, A)`, and all other consumers
  from `G` to `H_k`, and topologically sort gates using our 4-bucket key, preserving all range
  outputs while strictly increasing the minimum non-range gate score.
- **Lemma 4.17** (`lemma_4_17_sym_to_range`, `lemma_4_17`): any binary circuit of size `s`
  computing ranges over `X_sym` yields a range circuit of size `≤ s` over any idempotent `c`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits SymCircuit

namespace SymCircuit

/-- Core reconstruction step for Lemma 4.17: if `C` computes ranges at all outputs and has at least
one non-range gate, then either some circuit of strictly smaller size computes the same output sets,
or some circuit `C'` of the same size computes the same output sets and has strictly larger minimum
non-range gate score. -/
private theorem reconstruct_step {n m : ℕ} (C : SymCircuit n m)
    (houts : ∀ i : Fin m, isRangeSet (C.evalWire (C.outs i)))
    (gMin : Fin C.size) (hgMin_nr : ¬ isRangeSet (C.evalGate gMin.val gMin.isLt))
    (hgMin_min : ∀ g : Fin C.size, ¬ isRangeSet (C.evalGate g.val g.isLt) →
      C.gateScore gMin ≤ C.gateScore g) :
    (∃ C' : SymCircuit n m, C'.size < C.size ∧
        ∀ i : Fin m, C'.evalWire (C'.outs i) = C.evalWire (C.outs i)) ∨
    (∃ C' : SymCircuit n m, C'.size = C.size ∧
        (∀ i : Fin m, C'.evalWire (C'.outs i) = C.evalWire (C.outs i)) ∧
        ∀ g' : Fin C'.size, ¬ isRangeSet (C'.evalGate g'.val g'.isLt) →
          C.gateScore gMin < C'.gateScore g') := by
  classical
  -- Pre-check 1: any unused gate can be removed immediately.
  by_cases hunused : ∃ h₀ : Fin C.size, C.outDeg h₀ = 0 ∧ ∀ i, C.outs i ≠ .inr h₀
  · obtain ⟨h₀, hdeg0, hnoOut⟩ := hunused
    by_cases h0 : n = 0
    · subst h0
      have hne := C.evalGate_nonempty h₀.val h₀.isLt
      rw [Finset.eq_empty_of_isEmpty (C.evalGate h₀.val h₀.isLt)] at hne
      exact absurd hne (by simp)
    · left
      refine ⟨C.removeGate h₀ (.inl ⟨0, Nat.pos_of_ne_zero h0⟩),
        Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) h₀.isLt) Nat.one_pos,
        C.removeGate_eval h₀ _ (Or.inr ⟨hdeg0, hnoOut⟩)⟩
  push Not at hunused
  -- Pre-check 2: any redundant gate (`leftIn = gate` or `rightIn = gate`) can be removed.
  by_cases hred : ∃ h₀ : Fin C.size,
      C.evalWire (liftSum (le_of_lt h₀.isLt) (C.leftIn h₀)) = C.evalGate h₀.val h₀.isLt ∨
      C.evalWire (liftSum (le_of_lt h₀.isLt) (C.rightIn h₀)) = C.evalGate h₀.val h₀.isLt
  · obtain ⟨h₀, hred_l | hred_r⟩ := hred
    · left
      exact ⟨C.removeGate h₀ (C.leftIn h₀),
        Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) h₀.isLt) Nat.one_pos,
        C.removeGate_eval h₀ (C.leftIn h₀) (Or.inl hred_l)⟩
    · left
      exact ⟨C.removeGate h₀ (C.rightIn h₀),
        Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) h₀.isLt) Nat.one_pos,
        C.removeGate_eval h₀ (C.rightIn h₀) (Or.inl hred_r)⟩
  push Not at hred
  let g₀ := gMin
  let S₀ := C.evalGate g₀.val g₀.isLt
  have hS₀ : S₀.Nonempty := C.evalGate_nonempty g₀.val g₀.isLt
  have hS₀_wire : C.evalWire (.inr g₀) = S₀ := rfl
  let iVal := sLeft S₀ hS₀
  let jVal := sGap S₀ hS₀
  obtain ⟨hj_lt, hi_lt_j, hj_lt_r, hj_not, _⟩ := sGap_spec hS₀ hgMin_nr
  -- `g₀` is not an output, hence has positive out-degree.
  have hg₀_not_out : ∀ r : Fin m, C.outs r ≠ .inr g₀ := by
    intro r hr
    have := houts r
    rw [hr] at this
    exact hgMin_nr this
  have hdeg_pos : 0 < C.outDeg g₀ := by
    by_contra h0
    have hz : C.outDeg g₀ = 0 := by omega
    obtain ⟨r, hr⟩ := hunused g₀ hz
    exact hg₀_not_out r hr
  let L₀ := liftSum (le_of_lt g₀.isLt) (C.leftIn g₀)
  let R₀ := liftSum (le_of_lt g₀.isLt) (C.rightIn g₀)
  have hS₀_eq : S₀ = C.evalWire L₀ ∪ C.evalWire R₀ := C.evalGate_eq g₀
  -- Any input wire `W` of `g₀` containing `S₀.min' hS₀` is a range `[iVal, r]` with `r < jVal`.
  have hinput_range : ∀ (w0 : Fin n ⊕ Fin g₀.val),
      let w := liftSum (le_of_lt g₀.isLt) w0
      C.evalWire w ⊆ S₀ → S₀.min' hS₀ ∈ C.evalWire w →
      isRangeSet (C.evalWire w) ∧
        sLeft (C.evalWire w) (C.evalWire_nonempty w) = iVal ∧
        sRight (C.evalWire w) (C.evalWire_nonempty w) < jVal := by
    intro w0 w hsub hmin
    have hw_ne := C.evalWire_nonempty w
    have hlw : sLeft (C.evalWire w) hw_ne = iVal := by
      apply le_antisymm
      · exact Finset.min'_le _ _ hmin
      · exact sLeft_le_of_subset hw_ne hS₀ hsub
    have hnr_w : isRangeSet (C.evalWire w) := by
      by_contra hnr
      cases w0 with
      | inl j => exact hnr (isRangeSet_singleton j)
      | inr p =>
        let p' : Fin C.size := ⟨p.val, lt_trans p.isLt g₀.isLt⟩
        have hp'_nr : ¬ isRangeSet (C.evalGate p'.val p'.isLt) := hnr
        have hsc := hgMin_min p' hp'_nr
        have hlex := lex_le_of_gateScore_le C g₀ p' hsc
        have hgp_le : jVal ≤ sGap (C.evalGate p'.val p'.isLt)
            (C.evalGate_nonempty p'.val p'.isLt) := hlex.2.1 hlw.symm
        have hlt_gp : jVal < sGap (C.evalGate p'.val p'.isLt)
            (C.evalGate_nonempty p'.val p'.isLt) := by
          rcases eq_or_lt_of_le hgp_le with heq | hlt
          · have hp_ge := hlex.2.2 hlw.symm heq
            have : p'.val < g₀.val := p.isLt
            omega
          · exact hlt
        have hj_not_p : (⟨jVal, hj_lt⟩ : Fin n) ∉ C.evalGate p'.val p'.isLt :=
          fun hm ↦ hj_not (hsub hm)
        have hmin_eq : (C.evalGate p'.val p'.isLt).min' (C.evalGate_nonempty p'.val p'.isLt) =
            S₀.min' hS₀ := Fin.ext hlw
        have hj_gt_min : (C.evalGate p'.val p'.isLt).min' (C.evalGate_nonempty p'.val p'.isLt) ≤
            ⟨jVal, hj_lt⟩ := by
          rw [hmin_eq]; exact le_of_lt hi_lt_j
        by_cases hj_le_max : (⟨jVal, hj_lt⟩ : Fin n) ≤
            (C.evalGate p'.val p'.isLt).max' (C.evalGate_nonempty p'.val p'.isLt)
        · have hle := (sGap_le_of_gap (C.evalGate_nonempty p'.val p'.isLt) hj_gt_min hj_le_max
            hj_not_p).2
          change sGap (C.evalGate p'.val p'.isLt) (C.evalGate_nonempty p'.val p'.isLt) ≤ jVal at hle
          omega
        · obtain ⟨_, _, hgp_lt_r, _, _⟩ := sGap_spec (C.evalGate_nonempty p'.val p'.isLt) hp'_nr
          have : (C.evalGate p'.val p'.isLt).max' (C.evalGate_nonempty p'.val p'.isLt) <
              ⟨jVal, hj_lt⟩ := not_le.mp hj_le_max
          change sRight (C.evalGate p'.val p'.isLt) (C.evalGate_nonempty p'.val p'.isLt) <
            jVal at this
          omega
    refine ⟨hnr_w, hlw, ?_⟩
    by_contra hge
    have hj_in : (⟨jVal, hj_lt⟩ : Fin n) ∈ C.evalWire w := by
      refine (isRangeSet_iff hw_ne).mp hnr_w ⟨jVal, hj_lt⟩ ?_ ?_
      · change sLeft (C.evalWire w) hw_ne ≤ jVal; rw [hlw]; omega
      · change jVal ≤ sRight (C.evalWire w) hw_ne; omega
    exact hj_not (hsub hj_in)
  have hmin_in_lr : S₀.min' hS₀ ∈ C.evalWire L₀ ∨ S₀.min' hS₀ ∈ C.evalWire R₀ := by
    have hm : S₀.min' hS₀ ∈ C.evalWire L₀ ∪ C.evalWire R₀ := hS₀_eq ▸ Finset.min'_mem S₀ hS₀
    exact Finset.mem_union.mp hm
  have hnot_both : ¬ (S₀.min' hS₀ ∈ C.evalWire L₀ ∧ S₀.min' hS₀ ∈ C.evalWire R₀) := by
    rintro ⟨h1, h2⟩
    obtain ⟨_, _, hrr1⟩ := hinput_range (C.leftIn g₀) (hS₀_eq ▸ Finset.subset_union_left) h1
    obtain ⟨_, _, hrr2⟩ := hinput_range (C.rightIn g₀) (hS₀_eq ▸ Finset.subset_union_right) h2
    have hrmax : sRight S₀ hS₀ < jVal := by
      have : sRight S₀ hS₀ = max (sRight (C.evalWire L₀) (C.evalWire_nonempty L₀))
          (sRight (C.evalWire R₀) (C.evalWire_nonempty R₀)) := by
        simpa only [hS₀_eq] using sRight_union (C.evalWire_nonempty L₀) (C.evalWire_nonempty R₀)
      rw [this]; exact max_lt hrr1 hrr2
    omega
  let a0 : Fin n ⊕ Fin g₀.val :=
    if S₀.min' hS₀ ∈ C.evalWire L₀ then C.leftIn g₀ else C.rightIn g₀
  let b0 : Fin n ⊕ Fin g₀.val :=
    if S₀.min' hS₀ ∈ C.evalWire L₀ then C.rightIn g₀ else C.leftIn g₀
  let Aw := liftSum (le_of_lt g₀.isLt) a0
  let Bw := liftSum (le_of_lt g₀.isLt) b0
  have hAB_union : C.evalWire Aw ∪ C.evalWire Bw = S₀ := by
    dsimp only [Aw, Bw, a0, b0]
    split_ifs
    · exact hS₀_eq.symm
    · rw [Finset.union_comm]; exact hS₀_eq.symm
  have hA_spec : isRangeSet (C.evalWire Aw) ∧
      sLeft (C.evalWire Aw) (C.evalWire_nonempty Aw) = iVal ∧
      sRight (C.evalWire Aw) (C.evalWire_nonempty Aw) < jVal := by
    dsimp only [Aw, a0]
    split_ifs with hL
    · exact hinput_range (C.leftIn g₀) (hS₀_eq ▸ Finset.subset_union_left) hL
    · exact hinput_range (C.rightIn g₀) (hS₀_eq ▸ Finset.subset_union_right)
        (hmin_in_lr.resolve_left hL)
  have hB_left_gt : iVal < sLeft (C.evalWire Bw) (C.evalWire_nonempty Bw) := by
    have hB_not : S₀.min' hS₀ ∉ C.evalWire Bw := by
      dsimp only [Bw, b0]
      split_ifs with hL
      · exact fun hR ↦ hnot_both ⟨hL, hR⟩
      · exact hL
    have hB_sub : C.evalWire Bw ⊆ S₀ := hAB_union ▸ Finset.subset_union_right
    have hle : iVal ≤ sLeft (C.evalWire Bw) (C.evalWire_nonempty Bw) :=
      sLeft_le_of_subset (C.evalWire_nonempty Bw) hS₀ hB_sub
    exact lt_of_le_of_ne hle (fun heq ↦ hB_not (Fin.ext heq ▸ Finset.min'_mem _ _))
  let isConsumer (h : Fin C.size) : Prop :=
    liftSum (le_of_lt h.isLt) (C.leftIn h) = .inr g₀ ∨
    liftSum (le_of_lt h.isLt) (C.rightIn h) = .inr g₀
  let otherIn (h : Fin C.size) : Fin n ⊕ Fin C.size :=
    if liftSum (le_of_lt h.isLt) (C.leftIn h) = .inr g₀ then
      liftSum (le_of_lt h.isLt) (C.rightIn h)
    else
      liftSum (le_of_lt h.isLt) (C.leftIn h)
  have hcons_not_both : ∀ h : Fin C.size,
      ¬ (liftSum (le_of_lt h.isLt) (C.leftIn h) = .inr g₀ ∧
        liftSum (le_of_lt h.isLt) (C.rightIn h) = .inr g₀) := by
    rintro h ⟨hL, hR⟩
    apply (hred h).1
    rw [C.evalGate_eq h, hL, hR, Finset.union_idempotent]
  have hcons_eval : ∀ h : Fin C.size, isConsumer h →
      C.evalGate h.val h.isLt = S₀ ∪ C.evalWire (otherIn h) := by
    intro h hc
    rw [C.evalGate_eq h]
    dsimp only [otherIn]
    rcases hc with hL | hR
    · simp only [hL, ↓reduceIte]; rfl
    · have hnotL : liftSum (le_of_lt h.isLt) (C.leftIn h) ≠ .inr g₀ :=
        fun hL ↦ hcons_not_both h ⟨hL, hR⟩
      simp only [hnotL, ↓reduceIte, hR, Finset.union_comm]; rfl
  have hcons_gt : ∀ h : Fin C.size, isConsumer h → g₀.val < h.val := by
    intro h hc
    rcases hc with hL | hR
    · cases h1 : C.leftIn h with
      | inl _ => rw [h1] at hL; cases hL
      | inr p =>
        rw [h1, liftSum_inr] at hL
        have : p.val = g₀.val := congrArg Fin.val (Sum.inr.inj hL); have := p.isLt; omega
    · cases h1 : C.rightIn h with
      | inl _ => rw [h1] at hR; cases hR
      | inr p =>
        rw [h1, liftSum_inr] at hR
        have : p.val = g₀.val := congrArg Fin.val (Sum.inr.inj hR); have := p.isLt; omega
  have hcons_nonempty : (Finset.univ.filter fun h : Fin C.size ↦ isConsumer h).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have h0 : C.outDeg g₀ = 0 := by
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      have hnc : ¬ isConsumer h := by
        intro hc
        have : h ∈ Finset.univ.filter fun h : Fin C.size ↦ isConsumer h :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rw [he] at this; exact Finset.notMem_empty h this
      dsimp only [isConsumer] at hnc; push Not at hnc
      rw [usesGate_eq]
      simp [hnc.1, hnc.2]
    omega
  -- Split into **Case 1** vs **Case 2**!
  by_cases hcase1 : ∃ h : Fin C.size, isConsumer h ∧
      sLeft (C.evalWire (otherIn h)) (C.evalWire_nonempty (otherIn h)) ≤ iVal
  · -- **CASE 1**: Some consumer `h₁` has `sLeft (otherIn h₁) ≤ iVal`.
    obtain ⟨h₁, hh₁_cons, hh₁_le⟩ := hcase1
    let Fw := otherIn h₁
    have hFw_ne := C.evalWire_nonempty Fw
    have hFw_le : sLeft (C.evalWire Fw) hFw_ne ≤ iVal := hh₁_le
    have hH_eq : C.evalGate h₁.val h₁.isLt = S₀ ∪ C.evalWire Fw := hcons_eval h₁ hh₁_cons
    have hAw_sub_Fw : C.evalWire Aw ⊆ C.evalWire Fw := by
      rcases lt_or_eq_of_le hFw_le with hlt | heq
      · intro x hx
        by_contra hxnot
        have hx_ge : iVal ≤ x.val := by
          have := Finset.min'_le _ x hx
          change sLeft (C.evalWire Aw) (C.evalWire_nonempty Aw) ≤ x.val at this
          omega
        have hx_lt_j : x.val < jVal := by
          have := Finset.le_max' _ x hx
          change x.val ≤ sRight (C.evalWire Aw) (C.evalWire_nonempty Aw) at this
          omega
        by_cases hjF : (⟨jVal, hj_lt⟩ : Fin n) ∈ C.evalWire Fw
        · have hnrF := (sGap_le_of_gap hFw_ne
            (by change sLeft _ hFw_ne ≤ x.val; omega)
            (by have := Finset.le_max' _ _ hjF; change jVal ≤ sRight _ hFw_ne at this
                change x.val ≤ sRight _ hFw_ne; omega) hxnot).1
          cases hFw_eq : Fw with
          | inl a => rw [hFw_eq] at hnrF; exact hnrF (isRangeSet_singleton a)
          | inr f =>
            have hnr_f : ¬ isRangeSet (C.evalGate f.val f.isLt) := by
              rwa [hFw_eq] at hnrF
            have hlt_f : sLeft (C.evalGate f.val f.isLt) (C.evalGate_nonempty f.val f.isLt) <
                iVal := by
              have hEq : C.evalGate f.val f.isLt = C.evalWire Fw := by rw [hFw_eq]; rfl
              have hEqL : sLeft (C.evalGate f.val f.isLt) (C.evalGate_nonempty f.val f.isLt) =
                  sLeft (C.evalWire Fw) hFw_ne := by simp only [hEq]
              omega
            have hsc := hgMin_min f hnr_f
            have hle_f : iVal ≤ sLeft (C.evalGate f.val f.isLt)
                (C.evalGate_nonempty f.val f.isLt) := (lex_le_of_gateScore_le C g₀ f hsc).1
            omega
        · have hjH : (⟨jVal, hj_lt⟩ : Fin n) ∉ C.evalGate h₁.val h₁.isLt := by
            rw [hH_eq, Finset.mem_union]; exact not_or.mpr ⟨hj_not, hjF⟩
          have hHne := C.evalGate_nonempty h₁.val h₁.isLt
          have hHl : sLeft (C.evalGate h₁.val h₁.isLt) hHne ≤ sLeft (C.evalWire Fw) hFw_ne :=
            sLeft_le_of_subset hFw_ne hHne (hH_eq ▸ Finset.subset_union_right)
          have hHr : sRight S₀ hS₀ ≤ sRight (C.evalGate h₁.val h₁.isLt) hHne :=
            sRight_le_of_subset hS₀ hHne (hH_eq ▸ Finset.subset_union_left)
          have hnrH := (sGap_le_of_gap hHne
            (by change sLeft _ hHne ≤ jVal; omega)
            (by change jVal ≤ sRight _ hHne; omega) hjH).1
          have hsc := hgMin_min h₁ hnrH
          have hle_H : iVal ≤ sLeft (C.evalGate h₁.val h₁.isLt) hHne :=
            (lex_le_of_gateScore_le C g₀ h₁ hsc).1
          omega
      · by_cases hFr : isRangeSet (C.evalWire Fw)
        · have hr_ge : sRight (C.evalWire Aw) (C.evalWire_nonempty Aw) ≤
              sRight (C.evalWire Fw) hFw_ne := by
            by_contra hlt_r
            have hFw_sub_Aw : C.evalWire Fw ⊆ C.evalWire Aw := by
              intro x hx
              refine (isRangeSet_iff (C.evalWire_nonempty Aw)).mp hA_spec.1 x ?_ ?_
              · change sLeft _ (C.evalWire_nonempty Aw) ≤ x.val
                have := Finset.min'_le _ x hx
                change sLeft _ hFw_ne ≤ x.val at this; omega
              · change x.val ≤ sRight _ (C.evalWire_nonempty Aw)
                have := Finset.le_max' _ x hx
                change x.val ≤ sRight _ hFw_ne at this; omega
            have hFw_sub_S0 : C.evalWire Fw ⊆ S₀ :=
              hFw_sub_Aw.trans (hAB_union ▸ Finset.subset_union_left)
            have hH_eq_S0 : C.evalGate h₁.val h₁.isLt = S₀ := by
              rw [hH_eq, Finset.union_eq_left.mpr hFw_sub_S0]
            rcases hh₁_cons with hL | hR
            · exact (hred h₁).1 (by rw [hL, hH_eq_S0]; rfl)
            · exact (hred h₁).2 (by rw [hR, hH_eq_S0]; rfl)
          intro x hx
          refine (isRangeSet_iff hFw_ne).mp hFr x ?_ ?_
          · change sLeft _ hFw_ne ≤ x.val
            have := Finset.min'_le _ x hx
            change sLeft _ (C.evalWire_nonempty Aw) ≤ x.val at this; omega
          · change x.val ≤ sRight _ hFw_ne
            have := Finset.le_max' _ x hx
            change x.val ≤ sRight _ (C.evalWire_nonempty Aw) at this; omega
        · cases hFw_eq : Fw with
          | inl a => rw [hFw_eq] at hFr; exact absurd (isRangeSet_singleton a) hFr
          | inr f =>
            have hnr_f : ¬ isRangeSet (C.evalGate f.val f.isLt) := by rwa [hFw_eq] at hFr
            have heq_f : sLeft (C.evalGate f.val f.isLt) (C.evalGate_nonempty f.val f.isLt) =
                iVal := by
              have hEq : C.evalGate f.val f.isLt = C.evalWire Fw := by rw [hFw_eq]; rfl
              have hEqL : sLeft (C.evalGate f.val f.isLt) (C.evalGate_nonempty f.val f.isLt) =
                  sLeft (C.evalWire Fw) hFw_ne := by simp only [hEq]
              omega
            have hsc := hgMin_min f hnr_f
            have hgp_ge : jVal ≤ sGap (C.evalGate f.val f.isLt)
                (C.evalGate_nonempty f.val f.isLt) :=
              (lex_le_of_gateScore_le C g₀ f hsc).2.1 heq_f.symm
            obtain ⟨_, _, _, _, hpreF⟩ := sGap_spec (C.evalGate_nonempty f.val f.isLt) hnr_f
            intro x hx
            refine hpreF x ?_ ?_
            · change sLeft _ _ ≤ x.val
              have := Finset.min'_le _ x hx
              change sLeft _ (C.evalWire_nonempty Aw) ≤ x.val at this; omega
            · have := Finset.le_max' _ x hx
              change x.val ≤ sRight _ (C.evalWire_nonempty Aw) at this; omega
    have hh₁_gt : g₀.val < h₁.val := hcons_gt h₁ hh₁_cons
    let b1 : Fin n ⊕ Fin h₁.val := liftSum (le_of_lt hh₁_gt) b0
    have hb1_lift : liftSum (le_of_lt h₁.isLt) b1 = Bw :=
      liftSum_liftSum (le_of_lt hh₁_gt) (le_of_lt h₁.isLt) b0
    let C' : SymCircuit n m := {
      size := C.size
      leftIn := fun g ↦
        if hg : g = h₁ then
          if liftSum (le_of_lt h₁.isLt) (C.leftIn h₁) = .inr g₀ then hg ▸ b1 else C.leftIn g
        else C.leftIn g
      rightIn := fun g ↦
        if hg : g = h₁ then
          if liftSum (le_of_lt h₁.isLt) (C.rightIn h₁) = .inr g₀ then hg ▸ b1 else C.rightIn g
        else C.rightIn g
      outs := C.outs
    }
    have hC'_eval : ∀ (k : ℕ) (hk : k < C.size), C'.evalGate k hk = C.evalGate k hk := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        let g : Fin C.size := ⟨k, hk⟩
        have hlift_eq : ∀ (u : Fin n ⊕ Fin k),
            C'.evalWire (liftSum (le_of_lt hk) u) = C.evalWire (liftSum (le_of_lt hk) u) := by
          intro u
          cases u with
          | inl _ => rfl
          | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk)
        rw [C'.evalGate_eq g, C.evalGate_eq g]
        by_cases hg : g = h₁
        · subst hg
          have hb1_eval : C'.evalWire (liftSum (le_of_lt g.isLt) b1) = C.evalWire Bw := by
            rw [hb1_lift]
            change C'.evalWire (liftSum (le_of_lt g₀.isLt) b0) =
              C.evalWire (liftSum (le_of_lt g₀.isLt) b0)
            cases b0 with
            | inl _ => rfl
            | inr p => exact ih p.val (lt_trans p.isLt hh₁_gt) (lt_trans p.isLt g₀.isLt)
          dsimp only [C']
          simp only [↓reduceDIte]
          rcases hh₁_cons with hL | hR
          · have hnotR : liftSum (le_of_lt g.isLt) (C.rightIn g) ≠ .inr g₀ :=
              fun hR ↦ hcons_not_both g ⟨hL, hR⟩
            simp only [hL, hnotR, ↓reduceIte]
            rw [hb1_eval, hlift_eq (C.rightIn g)]
            have hFw_r : C.evalWire (liftSum (le_of_lt g.isLt) (C.rightIn g)) = C.evalWire Fw := by
              dsimp only [Fw, otherIn]; simp only [hL, ↓reduceIte]
            rw [hFw_r, hS₀_wire, ← hAB_union]
            ext x; simp only [Finset.mem_union]
            exact ⟨fun h ↦ h.imp Or.inr id, fun h ↦ h.elim (fun h1 ↦ h1.elim
              (fun hA ↦ Or.inr (hAw_sub_Fw hA)) Or.inl) Or.inr⟩
          · have hnotL : liftSum (le_of_lt g.isLt) (C.leftIn g) ≠ .inr g₀ :=
              fun hL ↦ hcons_not_both g ⟨hL, hR⟩
            simp only [hnotL, hR, ↓reduceIte]
            rw [hlift_eq (C.leftIn g), hb1_eval]
            have hFw_l : C.evalWire (liftSum (le_of_lt g.isLt) (C.leftIn g)) = C.evalWire Fw := by
              dsimp only [Fw, otherIn]; simp only [hnotL, ↓reduceIte]
            rw [hFw_l, hS₀_wire, ← hAB_union]
            ext x; simp only [Finset.mem_union]
            exact ⟨fun h ↦ h.imp id Or.inr, fun h ↦ h.elim Or.inl
              (fun h1 ↦ h1.elim (fun hA ↦ Or.inl (hAw_sub_Fw hA)) Or.inr)⟩
        · dsimp only [C']
          simp only [hg, ↓reduceDIte]
          rw [hlift_eq (C.leftIn g), hlift_eq (C.rightIn g)]
    have hdeg_lt : C'.outDeg g₀ < C.outDeg g₀ := by
      have hne_b1 : liftSum (le_of_lt h₁.isLt) b1 ≠ .inr g₀ := by
        rw [hb1_lift]
        change liftSum (le_of_lt g₀.isLt) b0 ≠ .inr g₀
        cases b0 with
        | inl _ => simp [liftSum_inl]
        | inr p =>
          intro heq
          have : p.val = g₀.val := congrArg Fin.val (Sum.inr.inj heq)
          have := p.isLt; omega
      have hterm_le : ∀ h : Fin C.size, C'.usesGate h g₀ ≤ C.usesGate h g₀ := by
        intro h
        by_cases hh : h = h₁
        · subst hh
          rw [usesGate_eq, usesGate_eq]
          dsimp only [C']
          simp only [↓reduceDIte]
          have hle_ite : ∀ (w : Fin n ⊕ Fin h.val),
              (if liftSum (le_of_lt h.isLt)
                (if liftSum (le_of_lt h.isLt) w = .inr g₀ then b1 else w) = .inr g₀
                then 1 else 0) ≤
              (if liftSum (le_of_lt h.isLt) w = .inr g₀ then 1 else 0) := by
            intro w
            by_cases hw : liftSum (le_of_lt h.isLt) w = .inr g₀
            · simp only [hw, hne_b1, ↓reduceIte]; omega
            · simp only [hw, ↓reduceIte]; exact le_refl _
          exact Nat.add_le_add (hle_ite (C.leftIn h)) (hle_ite (C.rightIn h))
        · rw [usesGate_eq, usesGate_eq]
          dsimp only [C']; simp only [hh, ↓reduceDIte]; exact le_refl _
      have hterm_lt : C'.usesGate h₁ g₀ < C.usesGate h₁ g₀ := by
        rw [usesGate_eq, usesGate_eq]
        dsimp only [C']
        simp only [↓reduceDIte]
        rcases hh₁_cons with hL | hR
        · have hnotR : liftSum (le_of_lt h₁.isLt) (C.rightIn h₁) ≠ .inr g₀ :=
            fun hR ↦ hcons_not_both h₁ ⟨hL, hR⟩
          simp only [hL, hnotR, hne_b1, ↓reduceIte]; omega
        · have hnotL : liftSum (le_of_lt h₁.isLt) (C.leftIn h₁) ≠ .inr g₀ :=
            fun hL ↦ hcons_not_both h₁ ⟨hL, hR⟩
          simp only [hnotL, hR, hne_b1, ↓reduceIte]; omega
      exact Finset.sum_lt_sum (fun h _ ↦ hterm_le h) ⟨h₁, Finset.mem_univ _, hterm_lt⟩
    right
    refine ⟨C', rfl, fun r ↦ ?_, fun g' hg' ↦ ?_⟩
    · cases C.outs r with
      | inl _ => rfl
      | inr g => exact hC'_eval g.val g.isLt
    · have hg'_nr_C : ¬ isRangeSet (C.evalGate g'.val g'.isLt) := by
        rwa [← hC'_eval g'.val g'.isLt]
      have hsc := hgMin_min g' hg'_nr_C
      have hlex := lex_le_of_gateScore_le C g₀ g' hsc
      have hE : C'.evalGate g'.val g'.isLt = C.evalGate g'.val g'.isLt := hC'_eval g'.val g'.isLt
      have hL_eq : sLeft (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) =
          sLeft (C.evalGate g'.val g'.isLt) (C.evalGate_nonempty g'.val g'.isLt) := by
        simp only [hE]
      have hG_eq : sGap (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) =
          sGap (C.evalGate g'.val g'.isLt) (C.evalGate_nonempty g'.val g'.isLt) := by
        simp only [hE]
      refine gateScore_lt_of_lex (C₁ := C) (C₂ := C') rfl g₀ g' ?_
      dsimp only
      rw [hL_eq, hG_eq]
      rcases lt_or_eq_of_le hlex.1 with hltL | heqL
      · exact Or.inl hltL
      · refine Or.inr ⟨heqL, ?_⟩
        rcases lt_or_eq_of_le (hlex.2.1 heqL) with hltG | heqG
        · exact Or.inl hltG
        · refine Or.inr ⟨heqG, ?_⟩
          rcases lt_or_eq_of_le (hlex.2.2 heqL heqG) with hltN | heqN
          · exact Or.inl hltN
          · have hgEq : g' = g₀ := Fin.ext heqN.symm
            have hle_out := C.outDeg_le g₀
            have hd1 : C'.outDeg g' = C'.outDeg g₀ := congrArg C'.outDeg hgEq
            have hsz_eq : C'.size = C.size := rfl
            exact Or.inr ⟨heqN, by omega⟩
  · -- **CASE 2**: Every consumer `h` of `g₀` satisfies `iVal < sLeft (otherIn h)`.
    push Not at hcase1
    let Cons := Finset.univ.filter fun h : Fin C.size ↦ isConsumer h
    obtain ⟨h_k, hhk_mem, hhk_min⟩ := Finset.exists_min_image Cons
      (fun h ↦ sRight (C.evalWire (otherIn h)) (C.evalWire_nonempty (otherIn h))) hcons_nonempty
    have hhk_cons : isConsumer h_k := (Finset.mem_filter.mp hhk_mem).2
    let Fk := otherIn h_k
    have hFk_ne := C.evalWire_nonempty Fk
    have hFk_left_gt : iVal < sLeft (C.evalWire Fk) hFk_ne := hcase1 h_k hhk_cons
    have hhk_gt : g₀.val < h_k.val := hcons_gt h_k hhk_cons
    have hno_reach_g0 : ¬ C.reachWire g₀ Fk := by
      intro hr
      have hsub := C.reachWire_subset hr
      have hle := sLeft_le_of_subset hS₀ hFk_ne hsub
      omega
    have hno_reach_cons : ∀ h : Fin C.size, isConsumer h → ¬ C.reachWire h Fk := by
      intro h hc hr
      apply hno_reach_g0
      cases hFk : Fk with
      | inl _ => rw [hFk] at hr; cases hr
      | inr f =>
        rw [hFk] at hr
        rcases hc with hL | hR
        · exact .step_left hL hr
        · exact .step_right hR hr
    let key (v : Fin C.size) : ℕ :=
      if v.val < g₀.val then 0
      else if v = g₀ then 2
      else if C.reachWire v Fk then 1
      else if v = h_k then 3
      else 4
    obtain ⟨π, hπ⟩ := exists_bucketPerm key
    let rawL (v : Fin C.size) : Fin n ⊕ Fin C.size :=
      if v = g₀ then Fk
      else if v = h_k then .inr g₀
      else if liftSum (le_of_lt v.isLt) (C.leftIn v) = .inr g₀ then .inr h_k
      else liftSum (le_of_lt v.isLt) (C.leftIn v)
    let rawR (v : Fin C.size) : Fin n ⊕ Fin C.size :=
      if v = g₀ then Bw
      else if v = h_k then Aw
      else if liftSum (le_of_lt v.isLt) (C.rightIn v) = .inr g₀ then .inr h_k
      else liftSum (le_of_lt v.isLt) (C.rightIn v)
    have hhk_ne_g0 : h_k ≠ g₀ := fun h ↦ by have := congrArg Fin.val h; omega
    have hrawL_g0 : rawL g₀ = Fk := by simp only [rawL, ↓reduceIte]
    have hrawR_g0 : rawR g₀ = Bw := by simp only [rawR, ↓reduceIte]
    have hrawL_hk : rawL h_k = .inr g₀ := by simp only [rawL, hhk_ne_g0, ↓reduceIte]
    have hrawR_hk : rawR h_k = Aw := by simp only [rawR, hhk_ne_g0, ↓reduceIte]
    have hkey_lt : ∀ u : Fin C.size, u.val < g₀.val → key u = 0 := fun u hu ↦ by
      simp only [key, hu, ↓reduceIte]
    have hkey_g0 : key g₀ = 2 := by
      simp only [key, lt_self_iff_false, ↓reduceIte]
    have hkey_hk : key h_k = 3 := by
      have hnr : ¬ C.reachWire h_k Fk := hno_reach_cons h_k hhk_cons
      have hnotlt : ¬ h_k.val < g₀.val := by omega
      simp only [key, hnotlt, hhk_ne_g0, hnr, ↓reduceIte]
    have hkey_reach : ∀ u : Fin C.size, C.reachWire u Fk → key u ≤ 1 := by
      intro u hu
      have hne : u ≠ g₀ := fun h ↦ hno_reach_g0 (h ▸ hu)
      dsimp only [key]
      split_ifs <;> omega
    have htopo : ∀ (side : Bool) (v u : Fin C.size),
        (if side then rawL v else rawR v) = .inr u → (π u).val < (π v).val := by
      intro side v u heq
      by_cases hvg : v = g₀
      · rw [hvg] at heq ⊢
        have hku : key u < key g₀ := by
          rw [hkey_g0]
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte, hrawR_g0] at heq
            cases hb : b0 with
            | inl _ => simp [Bw, liftSum_inl, hb] at heq
            | inr p =>
              simp [Bw, liftSum_inr, hb] at heq
              have : u.val = p.val := congrArg Fin.val heq.symm
              have hp := p.isLt
              rw [hkey_lt u (by omega)]; omega
          · simp only [↓reduceIte, hrawL_g0] at heq
            have hr : C.reachWire u Fk := by rw [heq]; exact .refl u
            have := hkey_reach u hr; omega
        exact hπ u g₀ (Or.inl hku)
      · by_cases hvh : v = h_k
        · rw [hvh] at heq ⊢
          have hku : key u < key h_k := by
            rw [hkey_hk]
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte, hrawR_hk] at heq
              cases ha : a0 with
              | inl _ => simp [Aw, liftSum_inl, ha] at heq
              | inr p =>
                simp [Aw, liftSum_inr, ha] at heq
                have : u.val = p.val := congrArg Fin.val heq.symm
                have hp := p.isLt
                rw [hkey_lt u (by omega)]; omega
            · simp only [↓reduceIte, hrawL_hk] at heq
              have : u = g₀ := Sum.inr.inj heq.symm
              rw [this, hkey_g0]; omega
          exact hπ u h_k (Or.inl hku)
        · have hraw_eq : (if side then rawL v else rawR v) =
              if liftSum (le_of_lt v.isLt) (if side then C.leftIn v else C.rightIn v) = .inr g₀
              then .inr h_k
              else liftSum (le_of_lt v.isLt) (if side then C.leftIn v else C.rightIn v) := by
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte, rawR, hvg, hvh]
            · simp only [↓reduceIte, rawL, hvg, hvh]
          rw [hraw_eq] at heq
          by_cases huse : liftSum (le_of_lt v.isLt)
              (if side then C.leftIn v else C.rightIn v) = .inr g₀
          · simp only [huse, ↓reduceIte] at heq
            have hu_eq : u = h_k := Sum.inr.inj heq.symm
            have hv_cons : isConsumer v := by
              cases side
              · simp only [Bool.false_eq_true, ↓reduceIte] at huse; exact Or.inr huse
              · simp only [↓reduceIte] at huse; exact Or.inl huse
            have hv_gt : g₀.val < v.val := hcons_gt v hv_cons
            have hv_nr : ¬ C.reachWire v Fk := hno_reach_cons v hv_cons
            have hkv : key v = 4 := by
              have hnotlt : ¬ v.val < g₀.val := by omega
              simp only [key, hnotlt, hvg, hv_nr, hvh, ↓reduceIte]
            rw [hu_eq]
            exact hπ h_k v (Or.inl (by rw [hkey_hk, hkv]; omega))
          · simp only [huse, ↓reduceIte] at heq
            have hu_lt_v : u.val < v.val := by
              cases side
              · simp only [Bool.false_eq_true, ↓reduceIte] at heq
                cases hR : C.rightIn v with
                | inl _ => rw [hR] at heq; cases heq
                | inr p =>
                  rw [hR, liftSum_inr] at heq
                  have : p.val = u.val := congrArg Fin.val (Sum.inr.inj heq)
                  have := p.isLt; omega
              · simp only [↓reduceIte] at heq
                cases hL : C.leftIn v with
                | inl _ => rw [hL] at heq; cases heq
                | inr p =>
                  rw [hL, liftSum_inr] at heq
                  have : p.val = u.val := congrArg Fin.val (Sum.inr.inj heq)
                  have := p.isLt; omega
            by_cases hvlt : v.val < g₀.val
            · exact hπ u v (Or.inr ⟨by rw [hkey_lt u (by omega), hkey_lt v hvlt], hu_lt_v⟩)
            · by_cases hvr : C.reachWire v Fk
              · have hur : C.reachWire u Fk := by
                  cases hFk : Fk with
                  | inl _ => rw [hFk] at hvr; cases hvr
                  | inr f =>
                    rw [hFk] at hvr
                    cases side
                    · simp only [Bool.false_eq_true, ↓reduceIte] at heq; exact .step_right heq hvr
                    · simp only [↓reduceIte] at heq; exact .step_left heq hvr
                have hku : key u ≤ 1 := hkey_reach u hur
                have hkv : key v = 1 := by simp only [key, hvlt, hvg, hvr, ↓reduceIte]
                rcases lt_or_eq_of_le hku with h0 | h1
                · exact hπ u v (Or.inl (by omega))
                · exact hπ u v (Or.inr ⟨by omega, hu_lt_v⟩)
              · have hkv : key v = 4 := by simp only [key, hvlt, hvg, hvr, hvh, ↓reduceIte]
                have hku_le : key u ≤ 4 := by dsimp only [key]; split_ifs <;> omega
                rcases lt_or_eq_of_le hku_le with hlt4 | heq4
                · exact hπ u v (Or.inl (by omega))
                · exact hπ u v (Or.inr ⟨by omega, hu_lt_v⟩)
    let C' := ofPerm π rawL rawR C.outs (htopo true) (htopo false)
    let evalRaw' : Fin n ⊕ Fin C.size → Finset (Fin n)
      | .inl j => {j}
      | .inr u => C'.evalGate (π u).val (π u).isLt
    have hval_inv : ∀ (pos : ℕ) (hpos : pos < C.size),
        let v := π.symm ⟨pos, hpos⟩
        (key v ≤ 1 → C'.evalGate pos hpos = C.evalGate v.val v.isLt) ∧
        (v = g₀ → C'.evalGate pos hpos = C.evalWire Fk ∪ C.evalWire Bw) ∧
        (v = h_k → C'.evalGate pos hpos = C.evalGate h_k.val h_k.isLt) ∧
        (key v = 4 →
          C.evalGate v.val v.isLt ⊆ C'.evalGate pos hpos ∧
          C'.evalGate pos hpos ⊆ C.evalGate v.val v.isLt ∪ C.evalWire Fk ∧
          (C'.evalGate pos hpos ≠ C.evalGate v.val v.isLt →
            sLeft (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt) ≤ iVal ∧
            sRight (C.evalWire Fk) hFk_ne ≤
              sRight (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt))) := by
      intro pos
      induction pos using Nat.strongRecOn with
      | ind pos ih =>
        intro hpos
        let v := π.symm ⟨pos, hpos⟩
        have hπv : π v = ⟨pos, hpos⟩ := Equiv.apply_symm_apply π ⟨pos, hpos⟩
        have hstep : C'.evalGate pos hpos = evalRaw' (rawL v) ∪ evalRaw' (rawR v) := by
          have h := ofPerm_evalGate_eq π rawL rawR C.outs (htopo true) (htopo false) v
          dsimp only at h
          have h1 : C'.evalGate pos hpos = C'.evalGate (π v).val (π v).isLt := by
            congr 1; exact (congrArg Fin.val hπv).symm
          have h2 : C'.evalGate (π v).val (π v).isLt = evalRaw' (rawL v) ∪ evalRaw' (rawR v) := by
            refine h.trans (congrArg₂ (fun s t : Finset (Fin n) ↦ s ∪ t) ?_ ?_)
            · cases rawL v <;> rfl
            · cases rawR v <;> rfl
          exact h1.trans h2
        have heval_le1 : ∀ (w : Fin n ⊕ Fin C.size),
            (∀ u, w = .inr u → key u ≤ 1 ∧ (π u).val < pos) →
            evalRaw' w = C.evalWire w := by
          intro w hw
          cases w with
          | inl _ => rfl
          | inr u =>
            obtain ⟨hku, hlt⟩ := hw u rfl
            have hih := (ih (π u).val hlt (π u).isLt).1
            have hsym : π.symm ⟨(π u).val, (π u).isLt⟩ = u := by
              have : (⟨(π u).val, (π u).isLt⟩ : Fin C.size) = π u := Fin.ext rfl
              rw [this, Equiv.symm_apply_apply]
            have h1 := hih (by rwa [hsym])
            change C'.evalGate (π u).val (π u).isLt = C.evalGate u.val u.isLt
            rw [h1]
            congr 1
            exact congrArg Fin.val hsym
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hkv
          change key v ≤ 1 at hkv
          have hvg : v ≠ g₀ := fun h ↦ by rw [h, hkey_g0] at hkv; omega
          have hvh : v ≠ h_k := fun h ↦ by rw [h, hkey_hk] at hkv; omega
          have hno_g0_L : liftSum (le_of_lt v.isLt) (C.leftIn v) ≠ .inr g₀ := by
            intro h
            have hgt : g₀.val < v.val := hcons_gt v (Or.inl h)
            have hnr : ¬ C.reachWire v Fk := hno_reach_cons v (Or.inl h)
            have : key v = 4 := by
              have hnotlt : ¬ v.val < g₀.val := by omega
              simp only [key, hnotlt, hvg, hnr, hvh, ↓reduceIte]
            omega
          have hno_g0_R : liftSum (le_of_lt v.isLt) (C.rightIn v) ≠ .inr g₀ := by
            intro h
            have hgt : g₀.val < v.val := hcons_gt v (Or.inr h)
            have hnr : ¬ C.reachWire v Fk := hno_reach_cons v (Or.inr h)
            have : key v = 4 := by
              have hnotlt : ¬ v.val < g₀.val := by omega
              simp only [key, hnotlt, hvg, hnr, hvh, ↓reduceIte]
            omega
          have hL_eq : rawL v = liftSum (le_of_lt v.isLt) (C.leftIn v) := by
            simp only [rawL, hvg, hvh, hno_g0_L, ↓reduceIte]
          have hR_eq : rawR v = liftSum (le_of_lt v.isLt) (C.rightIn v) := by
            simp only [rawR, hvg, hvh, hno_g0_R, ↓reduceIte]
          have hpred_le1 : ∀ (side : Bool) (u : Fin C.size),
              (if side then rawL v else rawR v) = .inr u → key u ≤ 1 ∧ (π u).val < pos := by
            intro side u hu
            have hlt_pos : (π u).val < pos := by
              have := htopo side v u hu; rwa [hπv] at this
            refine ⟨?_, hlt_pos⟩
            have hw : liftSum (le_of_lt v.isLt)
                (if side then C.leftIn v else C.rightIn v) = .inr u := by
              cases side
              · simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢; rwa [hR_eq] at hu
              · simp only [↓reduceIte] at hu ⊢; rwa [hL_eq] at hu
            by_cases hvlt : v.val < g₀.val
            · have hu_lt : u.val < v.val := by
                cases side
                · simp only [Bool.false_eq_true, ↓reduceIte] at hw
                  cases hR : C.rightIn v with
                  | inl _ => rw [hR] at hw; cases hw
                  | inr p =>
                    rw [hR, liftSum_inr] at hw
                    have : p.val = u.val := congrArg Fin.val (Sum.inr.inj hw)
                    have := p.isLt; omega
                · simp only [↓reduceIte] at hw
                  cases hL : C.leftIn v with
                  | inl _ => rw [hL] at hw; cases hw
                  | inr p =>
                    rw [hL, liftSum_inr] at hw
                    have : p.val = u.val := congrArg Fin.val (Sum.inr.inj hw)
                    have := p.isLt; omega
              rw [hkey_lt u (by omega)]; omega
            · have hvr : C.reachWire v Fk := by
                by_contra hnr
                have : key v = 4 := by simp only [key, hvlt, hvg, hnr, hvh, ↓reduceIte]
                omega
              have hur : C.reachWire u Fk := by
                cases hFk : Fk with
                | inl _ => rw [hFk] at hvr; cases hvr
                | inr f =>
                  rw [hFk] at hvr
                  cases side
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hw; exact .step_right hw hvr
                  · simp only [↓reduceIte] at hw; exact .step_left hw hvr
              exact hkey_reach u hur
          rw [hstep, heval_le1 (rawL v) (hpred_le1 true), heval_le1 (rawR v) (hpred_le1 false),
            hL_eq, hR_eq, C.evalGate_eq v]
        · intro hvg
          change v = g₀ at hvg
          have hL_eq : rawL v = Fk := by rw [hvg]; exact hrawL_g0
          have hR_eq : rawR v = Bw := by rw [hvg]; exact hrawR_g0
          rw [hstep, hL_eq, hR_eq]
          rw [heval_le1 Fk (fun u hu ↦ ⟨hkey_reach u (by rw [hu]; exact .refl u),
              by have := htopo true v u (hL_eq.trans hu); rwa [hπv] at this⟩),
            heval_le1 Bw (fun u hu ↦ ⟨by
              cases hb : b0 with
              | inl _ => simp [Bw, liftSum_inl, hb] at hu
              | inr p =>
                simp [Bw, liftSum_inr, hb] at hu
                have : u.val = p.val := congrArg Fin.val hu.symm
                have hp := p.isLt
                rw [hkey_lt u (by omega)]; omega,
              by have := htopo false v u (hR_eq.trans hu); rwa [hπv] at this⟩)]
        · intro hvh
          change v = h_k at hvh
          have hL_eq : rawL v = .inr g₀ := by rw [hvh]; exact hrawL_hk
          have hR_eq : rawR v = Aw := by rw [hvh]; exact hrawR_hk
          rw [hstep, hL_eq, hR_eq]
          have hg0_lt : (π g₀).val < pos := by
            have := htopo true v g₀ hL_eq; rwa [hπv] at this
          have hg0_val : evalRaw' (.inr g₀) = C.evalWire Fk ∪ C.evalWire Bw := by
            have hih := (ih (π g₀).val hg0_lt (π g₀).isLt).2.1
            have hsym : π.symm ⟨(π g₀).val, (π g₀).isLt⟩ = g₀ := by
              have : (⟨(π g₀).val, (π g₀).isLt⟩ : Fin C.size) = π g₀ := Fin.ext rfl
              rw [this, Equiv.symm_apply_apply]
            exact hih hsym
          have hAw_val : evalRaw' Aw = C.evalWire Aw :=
            heval_le1 Aw (fun u hu ↦ ⟨by
              cases ha : a0 with
              | inl _ => simp [Aw, liftSum_inl, ha] at hu
              | inr p =>
                simp [Aw, liftSum_inr, ha] at hu
                have : u.val = p.val := congrArg Fin.val hu.symm
                have hp := p.isLt
                rw [hkey_lt u (by omega)]; omega,
              by have := htopo false v u (hR_eq.trans hu); rwa [hπv] at this⟩)
          rw [hg0_val, hAw_val, hcons_eval h_k hhk_cons, ← hAB_union]
          ext x; simp only [Finset.mem_union]; tauto
        · intro hkv
          change key v = 4 at hkv
          have hvg : v ≠ g₀ := fun h ↦ by rw [h, hkey_g0] at hkv; omega
          have hvh : v ≠ h_k := fun h ↦ by rw [h, hkey_hk] at hkv; omega
          have hside : ∀ (side : Bool),
              let wOrig := liftSum (le_of_lt v.isLt) (if side then C.leftIn v else C.rightIn v)
              let wNew := if side then rawL v else rawR v
              C.evalWire wOrig ⊆ evalRaw' wNew ∧
              evalRaw' wNew ⊆ C.evalWire wOrig ∪ C.evalWire Fk ∧
              (evalRaw' wNew ≠ C.evalWire wOrig →
                sLeft (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt) ≤ iVal ∧
                sRight (C.evalWire Fk) hFk_ne ≤
                  sRight (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt)) := by
            intro side
            dsimp only
            set wOrig := liftSum (le_of_lt v.isLt) (if side then C.leftIn v else C.rightIn v)
            set wNew := if side then rawL v else rawR v
            have hwNew_eq : wNew = if wOrig = .inr g₀ then .inr h_k else wOrig := by
              cases side
              · simp only [wNew, wOrig, Bool.false_eq_true, ↓reduceIte, rawR, hvg, hvh]
              · simp only [wNew, wOrig, ↓reduceIte, rawL, hvg, hvh]
            have hwOrig_sub_v : C.evalWire wOrig ⊆ C.evalGate v.val v.isLt := by
              rw [C.evalGate_eq v]
              cases side
              · simp only [wOrig, Bool.false_eq_true, ↓reduceIte]; exact Finset.subset_union_right
              · simp only [wOrig, ↓reduceIte]; exact Finset.subset_union_left
            by_cases huse : wOrig = .inr g₀
            · have hwNew_hk : wNew = .inr h_k := by simp only [hwNew_eq, huse, ↓reduceIte]
              have hhk_lt : (π h_k).val < pos := by
                have := htopo side v h_k hwNew_hk; rwa [hπv] at this
              have hhk_val : evalRaw' wNew = S₀ ∪ C.evalWire Fk := by
                rw [hwNew_hk]
                have hih := (ih (π h_k).val hhk_lt (π h_k).isLt).2.2.1
                have hsym : π.symm ⟨(π h_k).val, (π h_k).isLt⟩ = h_k := by
                  have : (⟨(π h_k).val, (π h_k).isLt⟩ : Fin C.size) = π h_k := Fin.ext rfl
                  rw [this, Equiv.symm_apply_apply]
                have h1 := hih hsym
                change C'.evalGate (π h_k).val (π h_k).isLt = S₀ ∪ C.evalWire Fk
                rw [h1, hcons_eval h_k hhk_cons]
              have hv_cons : isConsumer v := by
                cases side
                · simp only [wOrig, Bool.false_eq_true, ↓reduceIte] at huse; exact Or.inr huse
                · simp only [wOrig, ↓reduceIte] at huse; exact Or.inl huse
              have hv_eq : C.evalGate v.val v.isLt = S₀ ∪ C.evalWire (otherIn v) :=
                hcons_eval v hv_cons
              have hmin_r := hhk_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_cons⟩)
              rw [hhk_val, huse, hS₀_wire]
              refine ⟨Finset.subset_union_left, Finset.Subset.refl _, fun _ ↦ ⟨?_, ?_⟩⟩
              · exact sLeft_le_of_subset hS₀ (C.evalGate_nonempty v.val v.isLt)
                  (hv_eq ▸ Finset.subset_union_left)
              · exact le_trans hmin_r (sRight_le_of_subset (C.evalWire_nonempty (otherIn v))
                  (C.evalGate_nonempty v.val v.isLt) (hv_eq ▸ Finset.subset_union_right))
            · have hwNew_orig : wNew = wOrig := by simp only [hwNew_eq, huse, ↓reduceIte]
              rw [hwNew_orig]
              cases hwO : wOrig with
              | inl j => exact ⟨Finset.Subset.refl _, Finset.subset_union_left,
                  fun h ↦ absurd rfl h⟩
              | inr u =>
                have hu_lt : (π u).val < pos := by
                  have := htopo side v u (hwNew_orig.trans hwO); rwa [hπv] at this
                have hih := ih (π u).val hu_lt (π u).isLt
                have hsym : π.symm ⟨(π u).val, (π u).isLt⟩ = u := by
                  have : (⟨(π u).val, (π u).isLt⟩ : Fin C.size) = π u := Fin.ext rfl
                  rw [this, Equiv.symm_apply_apply]
                by_cases hku1 : key u ≤ 1
                · have heq : evalRaw' (.inr u) = C.evalGate u.val u.isLt := by
                    have h1 := hih.1 (by rwa [hsym])
                    change C'.evalGate (π u).val (π u).isLt = C.evalGate u.val u.isLt
                    rw [h1]; congr 1; exact congrArg Fin.val hsym
                  rw [heq]
                  exact ⟨Finset.Subset.refl _, Finset.subset_union_left, fun h ↦ absurd rfl h⟩
                · by_cases hug : u = g₀
                  · exact absurd (hwO.trans (congrArg Sum.inr hug)) huse
                  · by_cases huh : u = h_k
                    · have heq : evalRaw' (.inr u) = C.evalGate u.val u.isLt := by
                        have h1 := hih.2.2.1 (hsym.trans huh)
                        change C'.evalGate (π u).val (π u).isLt = C.evalGate u.val u.isLt
                        rw [h1]; congr 1; exact (congrArg Fin.val huh).symm
                      rw [heq]
                      exact ⟨Finset.Subset.refl _, Finset.subset_union_left, fun h ↦ absurd rfl h⟩
                    · have hku4 : key u = 4 := by
                        dsimp only [key] at hku1 ⊢; split_ifs at hku1 ⊢ <;> omega
                      obtain ⟨hsub1, hsub2, hchg⟩ := hih.2.2.2 (by rwa [hsym])
                      simp only [hsym] at hsub1 hsub2 hchg
                      refine ⟨hsub1, hsub2, fun hne ↦ ?_⟩
                      obtain ⟨hl_u, hr_u⟩ := hchg hne
                      have hu_sub_v : C.evalGate u.val u.isLt ⊆ C.evalGate v.val v.isLt := by
                        rw [hwO] at hwOrig_sub_v; exact hwOrig_sub_v
                      exact ⟨le_trans (sLeft_le_of_subset (C.evalGate_nonempty u.val u.isLt)
                          (C.evalGate_nonempty v.val v.isLt) hu_sub_v) hl_u,
                        le_trans hr_u (sRight_le_of_subset (C.evalGate_nonempty u.val u.isLt)
                          (C.evalGate_nonempty v.val v.isLt) hu_sub_v)⟩
          obtain ⟨hL1, hL2, hL3⟩ := hside true
          obtain ⟨hR1, hR2, hR3⟩ := hside false
          simp only [Bool.false_eq_true, ↓reduceIte] at hL1 hL2 hL3 hR1 hR2 hR3
          rw [hstep]
          refine ⟨?_, ?_, fun hne ↦ ?_⟩
          · rw [C.evalGate_eq v]; exact Finset.union_subset_union hL1 hR1
          · rw [C.evalGate_eq v]
            exact Finset.union_subset
              (hL2.trans (Finset.union_subset_union_left Finset.subset_union_left))
              (hR2.trans (Finset.union_subset_union_left Finset.subset_union_right))
          · by_cases heL : evalRaw' (rawL v) = C.evalWire (liftSum (le_of_lt v.isLt) (C.leftIn v))
            · have hneR : evalRaw' (rawR v) ≠
                  C.evalWire (liftSum (le_of_lt v.isLt) (C.rightIn v)) := by
                intro heR; apply hne; rw [heL, heR, ← C.evalGate_eq v]
              exact hR3 hneR
            · exact hL3 heL
    have hval_at : ∀ v : Fin C.size,
        (key v ≤ 1 → C'.evalGate (π v).val (π v).isLt = C.evalGate v.val v.isLt) ∧
        (v = g₀ → C'.evalGate (π v).val (π v).isLt = C.evalWire Fk ∪ C.evalWire Bw) ∧
        (v = h_k → C'.evalGate (π v).val (π v).isLt = C.evalGate h_k.val h_k.isLt) ∧
        (key v = 4 →
          C.evalGate v.val v.isLt ⊆ C'.evalGate (π v).val (π v).isLt ∧
          C'.evalGate (π v).val (π v).isLt ⊆ C.evalGate v.val v.isLt ∪ C.evalWire Fk ∧
          (C'.evalGate (π v).val (π v).isLt ≠ C.evalGate v.val v.isLt →
            sLeft (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt) ≤ iVal ∧
            sRight (C.evalWire Fk) hFk_ne ≤
              sRight (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt))) := by
      intro v
      have h := hval_inv (π v).val (π v).isLt
      have hsym : π.symm ⟨(π v).val, (π v).isLt⟩ = v := by
        have : (⟨(π v).val, (π v).isLt⟩ : Fin C.size) = π v := Fin.ext rfl
        rw [this, Equiv.symm_apply_apply]
      simpa only [hsym] using h
    have hπ_gt_g0 : ∀ v : Fin C.size, 3 ≤ key v → g₀.val < (π v).val := by
      intro v hkv
      let S_le : Finset (Fin C.size) := Finset.univ.filter fun u : Fin C.size ↦ u.val ≤ g₀.val
      have hcard : S_le.card = g₀.val + 1 := by
        have hbij : S_le.card = (Finset.range (g₀.val + 1)).card := by
          refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_filter] at hu; rw [Finset.mem_range]; omega
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_range] at hk
            have hg0 := g₀.isLt
            exact ⟨⟨k, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ g₀.val by omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have himg_sub : (S_le.image fun u ↦ (π u).val) ⊆ Finset.range (π v).val := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_range]
        have hku : key u < key v := by
          rcases lt_or_eq_of_le hu.2 with hlt | heq
          · rw [hkey_lt u hlt]; omega
          · have : u = g₀ := Fin.ext heq; rw [this, hkey_g0]; omega
        exact hπ u v (Or.inl hku)
      have hcard_img : (S_le.image fun u ↦ (π u).val).card = g₀.val + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ π.injective (Fin.ext h)), hcard]
      have hle := Finset.card_le_card himg_sub
      rw [hcard_img, Finset.card_range] at hle
      omega
    right
    refine ⟨C', rfl, fun r ↦ ?_, fun g' hg' ↦ ?_⟩
    · rw [ofPerm_evalOut_eq]
      cases ho : C.outs r with
      | inl _ => rfl
      | inr v =>
        rw [evalWire_inr]
        have hv_ne_g0 : v ≠ g₀ := fun h ↦ hg₀_not_out r (ho.trans (congrArg Sum.inr h))
        by_cases hkv1 : key v ≤ 1
        · exact (hval_at v).1 hkv1
        · by_cases hvh : v = h_k
          · rw [hvh]; exact (hval_at h_k).2.2.1 rfl
          · have hkv4 : key v = 4 := by dsimp only [key] at hkv1 ⊢; split_ifs at hkv1 ⊢ <;> omega
            obtain ⟨hsub1, hsub2, hchg⟩ := (hval_at v).2.2.2 hkv4
            by_contra hne
            obtain ⟨hl_v, hr_v⟩ := hchg hne
            have hv_range : isRangeSet (C.evalGate v.val v.isLt) := by
              have := houts r; rwa [ho] at this
            have hFk_sub_v : C.evalWire Fk ⊆ C.evalGate v.val v.isLt := by
              intro x hx
              refine (isRangeSet_iff (C.evalGate_nonempty v.val v.isLt)).mp hv_range x ?_ ?_
              · change sLeft _ _ ≤ x.val
                have := Finset.min'_le _ x hx
                change sLeft _ hFk_ne ≤ x.val at this; omega
              · change x.val ≤ sRight _ _
                have := Finset.le_max' _ x hx
                change x.val ≤ sRight _ hFk_ne at this; omega
            exact hne (Finset.Subset.antisymm (hsub2.trans (Finset.union_subset
              (Finset.Subset.refl _) hFk_sub_v)) hsub1)
    · let v := π.symm g'
      have hg'_eq : π v = g' := Equiv.apply_symm_apply π g'
      have hge' : C'.evalGate g'.val g'.isLt = C'.evalGate (π v).val (π v).isLt := by
        congr 1; rw [hg'_eq]
      refine gateScore_lt_of_lex (C₁ := C) (C₂ := C') rfl g₀ g' ?_
      dsimp only
      by_cases hvlt : v.val < g₀.val
      · have heq : C'.evalGate g'.val g'.isLt = C.evalGate v.val v.isLt :=
          hge'.trans ((hval_at v).1 (by rw [hkey_lt v hvlt]; omega))
        have hv_nr : ¬ isRangeSet (C.evalGate v.val v.isLt) := by rwa [← heq]
        have hsc := hgMin_min v hv_nr
        have hlex := lex_le_of_gateScore_le C g₀ v hsc
        simp only [heq]
        rcases lt_or_eq_of_le hlex.1 with hltL | heqL
        · exact Or.inl hltL
        · refine Or.inr ⟨heqL, ?_⟩
          rcases lt_or_eq_of_le (hlex.2.1 heqL) with hltG | heqG
          · exact Or.inl hltG
          · have := hlex.2.2 heqL heqG; omega
      · by_cases hvg : v = g₀
        · have heq : C'.evalGate g'.val g'.isLt = C.evalWire Fk ∪ C.evalWire Bw :=
            hge'.trans ((hval_at v).2.1 hvg)
          left
          have hl : sLeft (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) =
              min (sLeft (C.evalWire Fk) hFk_ne)
                (sLeft (C.evalWire Bw) (C.evalWire_nonempty Bw)) := by
            simpa only [heq] using sLeft_union hFk_ne (C.evalWire_nonempty Bw)
          rw [hl]; exact lt_min hFk_left_gt hB_left_gt
        · by_cases hvr : C.reachWire v Fk
          · have heq : C'.evalGate g'.val g'.isLt = C.evalGate v.val v.isLt :=
              hge'.trans ((hval_at v).1 (hkey_reach v hvr))
            left
            have hle := sLeft_le_of_subset (C.evalGate_nonempty v.val v.isLt) hFk_ne
              (C.reachWire_subset hvr)
            have hL0 : sLeft (C.evalGate g₀.val g₀.isLt) (C.evalGate_nonempty g₀.val g₀.isLt) =
                iVal := rfl
            simp only [heq]; omega
          · by_cases hvh : v = h_k
            · have heq : C'.evalGate g'.val g'.isLt = C.evalGate h_k.val h_k.isLt :=
                hge'.trans ((hval_at v).2.2.1 hvh)
              have hhk_nr : ¬ isRangeSet (C.evalGate h_k.val h_k.isLt) := by rwa [← heq]
              have hsc := hgMin_min h_k hhk_nr
              have hlex := lex_le_of_gateScore_le C g₀ h_k hsc
              have hg'_gt : g₀.val < g'.val := by
                rw [← hg'_eq, hvh]; exact hπ_gt_g0 h_k (by rw [hkey_hk])
              simp only [heq]
              rcases lt_or_eq_of_le hlex.1 with hltL | heqL
              · exact Or.inl hltL
              · refine Or.inr ⟨heqL, ?_⟩
                rcases lt_or_eq_of_le (hlex.2.1 heqL) with hltG | heqG
                · exact Or.inl hltG
                · exact Or.inr ⟨heqG, Or.inl hg'_gt⟩
            · have hkv4 : key v = 4 := by simp only [key, hvlt, hvg, hvr, hvh, ↓reduceIte]
              have hg'_gt : g₀.val < g'.val := by
                rw [← hg'_eq]; exact hπ_gt_g0 v (by rw [hkv4]; omega)
              obtain ⟨hsub1, hsub2, hchg⟩ := (hval_at v).2.2.2 hkv4
              rw [← hge'] at hsub1 hsub2 hchg
              by_cases heq : C'.evalGate g'.val g'.isLt = C.evalGate v.val v.isLt
              · have hv_nr : ¬ isRangeSet (C.evalGate v.val v.isLt) := by rwa [← heq]
                have hsc := hgMin_min v hv_nr
                have hlex := lex_le_of_gateScore_le C g₀ v hsc
                simp only [heq]
                rcases lt_or_eq_of_le hlex.1 with hltL | heqL
                · exact Or.inl hltL
                · refine Or.inr ⟨heqL, ?_⟩
                  rcases lt_or_eq_of_le (hlex.2.1 heqL) with hltG | heqG
                  · exact Or.inl hltG
                  · exact Or.inr ⟨heqG, Or.inl hg'_gt⟩
              · obtain ⟨hl_v, hr_v⟩ := hchg heq
                have hv_nr : ¬ isRangeSet (C.evalGate v.val v.isLt) := by
                  intro hrv
                  have hFk_sub_v : C.evalWire Fk ⊆ C.evalGate v.val v.isLt := by
                    intro x hx
                    refine (isRangeSet_iff (C.evalGate_nonempty v.val v.isLt)).mp hrv x ?_ ?_
                    · change sLeft _ _ ≤ x.val
                      have := Finset.min'_le _ x hx
                      change sLeft _ hFk_ne ≤ x.val at this; omega
                    · change x.val ≤ sRight _ _
                      have := Finset.le_max' _ x hx
                      change x.val ≤ sRight _ hFk_ne at this; omega
                  exact heq (Finset.Subset.antisymm (hsub2.trans (Finset.union_subset
                    (Finset.Subset.refl _) hFk_sub_v)) hsub1)
                have hsc := hgMin_min v hv_nr
                have hlex := lex_le_of_gateScore_le C g₀ v hsc
                have hL_eq :
                    sLeft (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) =
                    sLeft (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt) := by
                  apply le_antisymm
                  · exact sLeft_le_of_subset (C.evalGate_nonempty v.val v.isLt) _ hsub1
                  · have h1 := sLeft_le_of_subset (C'.evalGate_nonempty g'.val g'.isLt)
                      ((C.evalGate_nonempty v.val v.isLt).mono Finset.subset_union_left) hsub2
                    rw [sLeft_union (C.evalGate_nonempty v.val v.isLt) hFk_ne] at h1
                    omega
                have hG_ge : sGap (C.evalGate v.val v.isLt) (C.evalGate_nonempty v.val v.isLt) ≤
                    sGap (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) := by
                  obtain ⟨hgp'_lt, hgp'_gtL, _, hgp'_not, _⟩ :=
                    sGap_spec (C'.evalGate_nonempty g'.val g'.isLt) hg'
                  obtain ⟨_, _, _, _, hpre_v⟩ :=
                    sGap_spec (C.evalGate_nonempty v.val v.isLt) hv_nr
                  by_contra hlt_gp
                  have hlt' : sGap (C'.evalGate g'.val g'.isLt) _ <
                      sGap (C.evalGate v.val v.isLt) _ := not_le.mp hlt_gp
                  have hin_v : (⟨sGap (C'.evalGate g'.val g'.isLt) _, hgp'_lt⟩ : Fin n) ∈
                      C.evalGate v.val v.isLt :=
                    hpre_v _ (show sLeft (C.evalGate v.val v.isLt)
                      (C.evalGate_nonempty v.val v.isLt) ≤
                        sGap (C'.evalGate g'.val g'.isLt) (C'.evalGate_nonempty g'.val g'.isLt) by
                      omega) hlt'
                  exact hgp'_not (hsub1 hin_v)
                rw [hL_eq]
                rcases lt_or_eq_of_le hlex.1 with hltL | heqL
                · exact Or.inl hltL
                · refine Or.inr ⟨heqL, ?_⟩
                  have hgeJ : jVal ≤ sGap (C'.evalGate g'.val g'.isLt) _ :=
                    le_trans (hlex.2.1 heqL) hG_ge
                  rcases lt_or_eq_of_le hgeJ with hltG | heqG
                  · exact Or.inl hltG
                  · exact Or.inr ⟨heqG, Or.inl hg'_gt⟩

/-- Full induction on `(size, scoreBound - minScore)` producing a range `SymCircuit` of size
`≤ C.size` with the exact same output sets. -/
theorem toRangeSymCircuit {n m : ℕ} :
    ∀ (s : ℕ) (C : SymCircuit n m), C.size = s →
      (∀ i : Fin m, isRangeSet (C.evalWire (C.outs i))) →
      ∃ C' : SymCircuit n m,
        C'.size ≤ C.size ∧
        (∀ g : Fin C'.size, isRangeSet (C'.evalGate g.val g.isLt)) ∧
        (∀ i : Fin m, C'.evalWire (C'.outs i) = C.evalWire (C.outs i)) := by
  classical
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihSize =>
    have hinner : ∀ (d : ℕ) (C : SymCircuit n m), C.size = s →
        (∀ i : Fin m, isRangeSet (C.evalWire (C.outs i))) →
        (∀ gMin : Fin C.size, ¬ isRangeSet (C.evalGate gMin.val gMin.isLt) →
          (∀ g : Fin C.size, ¬ isRangeSet (C.evalGate g.val g.isLt) →
            C.gateScore gMin ≤ C.gateScore g) →
          scoreBound n s - C.gateScore gMin ≤ d) →
        ∃ C' : SymCircuit n m,
          C'.size ≤ C.size ∧
          (∀ g : Fin C'.size, isRangeSet (C'.evalGate g.val g.isLt)) ∧
          (∀ i : Fin m, C'.evalWire (C'.outs i) = C.evalWire (C.outs i)) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ihScore =>
        intro C hsz houts hd
        by_cases hnr : (Finset.univ.filter fun g : Fin C.size ↦
            ¬ isRangeSet (C.evalGate g.val g.isLt)).Nonempty
        · obtain ⟨gMin, hgMin_mem, hgMin_min0⟩ :=
            Finset.exists_min_image _ C.gateScore hnr
          have hgMin_nr : ¬ isRangeSet (C.evalGate gMin.val gMin.isLt) :=
            (Finset.mem_filter.mp hgMin_mem).2
          have hgMin_min : ∀ g : Fin C.size, ¬ isRangeSet (C.evalGate g.val g.isLt) →
              C.gateScore gMin ≤ C.gateScore g :=
            fun g hg ↦ hgMin_min0 g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
          rcases reconstruct_step C houts gMin hgMin_nr hgMin_min with
            ⟨C₁, hlt_sz, hev₁⟩ | ⟨C₁, heq_sz, hev₁, hsc₁⟩
          · obtain ⟨C₂, hsz₂, hr₂, hev₂⟩ :=
              ihSize C₁.size (hsz ▸ hlt_sz) C₁ rfl (fun i ↦ hev₁ i ▸ houts i)
            exact ⟨C₂, le_trans hsz₂ (le_of_lt hlt_sz), hr₂, fun i ↦ (hev₂ i).trans (hev₁ i)⟩
          · by_cases hnr₁ : (Finset.univ.filter fun g : Fin C₁.size ↦
                ¬ isRangeSet (C₁.evalGate g.val g.isLt)).Nonempty
            · obtain ⟨g₁, hg₁_mem, hg₁_min0⟩ :=
                Finset.exists_min_image _ C₁.gateScore hnr₁
              have hsc_lt : C.gateScore gMin < C₁.gateScore g₁ :=
                hsc₁ g₁ (Finset.mem_filter.mp hg₁_mem).2
              have hsc1_lt_B : C₁.gateScore g₁ < scoreBound n s := by
                have := C₁.gateScore_lt g₁; rwa [heq_sz, hsz] at this
              have hd₀ : scoreBound n s - C.gateScore gMin ≤ d := hd gMin hgMin_nr hgMin_min
              have hd₁_lt : scoreBound n s - C₁.gateScore g₁ < d := by omega
              obtain ⟨C₂, hsz₂, hr₂, hev₂⟩ := ihScore (scoreBound n s - C₁.gateScore g₁) hd₁_lt C₁
                (heq_sz.trans hsz) (fun i ↦ hev₁ i ▸ houts i) fun g₁' hg₁'_nr hg₁'_min ↦ by
                  have hle1 : C₁.gateScore g₁ ≤ C₁.gateScore g₁' :=
                    hg₁_min0 g₁' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₁'_nr⟩)
                  have hle2 : C₁.gateScore g₁' ≤ C₁.gateScore g₁ :=
                    hg₁'_min g₁ (Finset.mem_filter.mp hg₁_mem).2
                  have : C₁.gateScore g₁' = C₁.gateScore g₁ := le_antisymm hle2 hle1
                  omega
              exact ⟨C₂, heq_sz ▸ hsz₂, hr₂, fun i ↦ (hev₂ i).trans (hev₁ i)⟩
            · refine ⟨C₁, le_of_eq heq_sz, fun g ↦ ?_, hev₁⟩
              by_contra hnot
              exact hnr₁ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        · refine ⟨C, le_refl _, fun g ↦ ?_, fun _ ↦ rfl⟩
          by_contra hnot
          exact hnr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
    intro C hsz houts
    exact hinner (scoreBound n s) C hsz houts (fun _ _ _ ↦ Nat.sub_le _ _)

end SymCircuit

/-- **Lemma 4.17 (Step 2)**: Any binary circuit `circ` computing ranges `qs` modulo `symCon n`
(`X_sym`) can be reconstructed into a **range circuit** `rc` of size `≤ circ.size` computing `qs`
modulo `symCon n`. -/
theorem lemma_4_17_sym_to_range {m n : ℕ} (qs : Fin m → Range n)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesRangesMod circ (symCon n) qs) :
    ∃ rc : BinSemigroupCircuit n m,
      rc.size ≤ circ.size ∧
      IsRangeCircuit (symCon n) rc ∧
      ComputesRangesMod rc (symCon n) qs := by
  let C := SymCircuit.ofBinCircuit circ
  have houts : ∀ i : Fin m, SymCircuit.isRangeSet (C.evalWire (C.outs i)) := by
    intro i
    refine ⟨qs i, ?_⟩
    have h1 := SymCircuit.ofBinCircuit_evalWire circ (circ.outputs i)
    have h2 : wordVars (progWireWord circ.program (circ.outputs i)) = wordVars (qs i).word := by
      have h := hcirc i
      rwa [eval_eq_progWireWord, symCon_iff] at h
    change (SymCircuit.ofBinCircuit circ).evalWire (wireToSum (circ.outputs i)) = rangeSet (qs i)
    rw [h1, h2, wordVars_range_word]
  obtain ⟨C', hsz', hr', hev'⟩ := SymCircuit.toRangeSymCircuit C.size C rfl houts
  refine ⟨C'.toBinCircuit, hsz', fun w ↦ ?_, fun i ↦ ?_⟩
  · cases w with
    | input j =>
      exact ⟨Range.singleton j,
        by rw [symCon_iff, progWireWord_input, range_word_singleton]⟩
    | gate g =>
      obtain ⟨q, hq⟩ := hr' g
      refine ⟨q, ?_⟩
      rw [symCon_iff, wordVars_range_word, ← hq]
      exact C'.toBinCircuit_wordVars (.inr g)
  · rw [eval_eq_progWireWord, symCon_iff, wordVars_range_word]
    have h1 : wordVars (progWireWord C'.toBinCircuit.program (C'.toBinCircuit.outputs i)) =
        C'.evalWire (C'.outs i) := C'.toBinCircuit_wordVars (C'.outs i)
    have h2 := hev' i
    have h3 := SymCircuit.ofBinCircuit_evalWire circ (circ.outputs i)
    have h4 : wordVars (progWireWord circ.program (circ.outputs i)) = wordVars (qs i).word := by
      have h := hcirc i
      rwa [eval_eq_progWireWord, symCon_iff] at h
    rw [h1, h2]
    change (SymCircuit.ofBinCircuit circ).evalWire (wireToSum (circ.outputs i)) = rangeSet (qs i)
    rw [h3, h4, wordVars_range_word]

/-- **Lemma 4.17**: If a family of range queries `qs` has a binary circuit of size `s` over
`X_sym` (`symCon n`), then it has a range circuit of size `≤ s` over any idempotent congruence `c`
on `FreeSemigroup (Fin n)`. -/
theorem lemma_4_17 {m n : ℕ} {c : Con (FreeSemigroup (Fin n))} (hidem : IsIdempotentCon c)
    (qs : Fin m → Range n) (circ : BinSemigroupCircuit n m)
    (hcirc : ComputesRangesMod circ (symCon n) qs) :
    ∃ rc : BinSemigroupCircuit n m,
      rc.size ≤ circ.size ∧
      IsRangeCircuit c rc ∧
      ComputesRangesMod rc c qs := by
  obtain ⟨rc₁, hsz₁, hr₁, hcomp₁⟩ := lemma_4_17_sym_to_range qs circ hcirc
  obtain ⟨rc₂, hsz₂, hr₂, hcomp₂⟩ := lemma_4_17_range_to_idem hidem rc₁ hr₁
  refine ⟨rc₂, hsz₂.trans hsz₁, hr₂, fun i ↦ hcomp₂ i (qs i) (hcomp₁ i)⟩

end Papers.toc_v021a009

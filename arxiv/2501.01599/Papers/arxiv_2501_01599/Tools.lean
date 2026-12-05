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

public import Papers.arxiv_2501_01599.CycleStepHelpers
public import Papers.arxiv_2501_01599.ToolsCutbacks
public import Papers.arxiv_2501_01599.ToolsRefinement
public import Papers.arxiv_2501_01599.ToolsRefineLem
public import Papers.arxiv_2501_01599.ToolsRefineCycleAux
public import Papers.arxiv_2501_01599.ToolsRefinePart2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Tools: Push-up, Cutbacks, Maróti–Zádori, and Up/Down Reductions

This module exports the Section 2 toolkit of `arXiv:2501.01599` from its helper submodules and
proves `corollary_2_3_uptomono2` (`\label{uptomono2}`, `main.tex:401-403`) strictly inside
`namespace Papers.arxiv_2501_01599`:
- `lemma_2_1_pushup`,
- `lemma_2_2_uptomono` and `corollary_2_3_uptomono2`,
- `lemma_2_4_mz_literal_refuted`, `lemma_2_4_mz_repaired`, `lemma_2_4_mz_terminal_scc` (`MZ`),
- `lemma_2_5_bls21_up_or_down` (`BLS21`),
- `lemma_2_6_refine_of_all_inc`, `lemma_2_6_refine_part1`,
  `lemma_2_6_refine_literal_part2_refuted`, `lemma_2_6_refine_literal_part2_refuted_oriented`,
  `lemma_2_6_refine_part2_of_stationary`, `lemma_2_6_refine_part2_of_ne_mul`,
  `lemma_2_6_refine_part2_wind_one`, and `lemma_2_6_refine_part2_repaired` (`lem:refine`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private theorem homIncrease_eq_shifted_sum {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (a : ℕ) (f : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homIncrease f = ∑ t ∈ Finset.range m,
      cycleStepSign (f ((a + t : ℕ) : ZMod m)) (f ((a + t + 1 : ℕ) : ZMod m)) := by
  let e : Fin m ≃ ZMod m :=
    { toFun := fun t ↦ ((a + t.val : ℕ) : ZMod m)
      invFun := fun z ↦ ⟨(z - (a : ZMod m)).val, ZMod.val_lt _⟩
      left_inv := fun t ↦ by ext; simp [Nat.mod_eq_of_lt t.isLt]
      right_inv := fun z ↦ by
        have : (((z - (a : ZMod m)).val : ℕ) : ZMod m) = z - (a : ZMod m) :=
          ZMod.natCast_zmod_val _
        simp [Nat.cast_add, this] }
  calc homIncrease f = ∑ z : ZMod m, cycleStepSign (f z) (f (z + 1)) := rfl
    _ = ∑ t : Fin m, cycleStepSign (f (e t)) (f (e t + 1)) := (e.sum_comp _).symm
    _ = ∑ t : Fin m, cycleStepSign (f ((a + t.val : ℕ) : ZMod m))
          (f ((a + t.val + 1 : ℕ) : ZMod m)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hcast : ((a + t.val + 1 : ℕ) : ZMod m) = e t + 1 := by
          simp [e, Nat.cast_add, add_assoc]
        rw [hcast]; rfl
    _ = ∑ t ∈ Finset.range m,
          cycleStepSign (f ((a + t : ℕ) : ZMod m)) (f ((a + t + 1 : ℕ) : ZMod m)) :=
        Fin.sum_univ_eq_sum_range (fun t ↦
          cycleStepSign (f ((a + t : ℕ) : ZMod m)) (f ((a + t + 1 : ℕ) : ZMod m))) m

/-- **Corollary 2.3 (`\label{uptomono2}`, `main.tex:401-403`)**: From any homomorphism `φ` with
`homWind φ ≥ 0`, there is a path of up edges in `homGraph` to a homomorphism `φ'` having no
decreasing edges (`∀ i, cycleStepSign (φ' i) (φ' (i + 1)) ≠ -1`) and preserving `homIncrease`
(so `IsIncreasingHom φ'` if `homWind φ > 0`, and `φ'` is constant if `homWind φ = 0`). -/
theorem corollary_2_3_uptomono2 {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hw : 0 ≤ homWind φ) :
    ∃ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      Relation.ReflTransGen (fun p q ↦ IsUpEdge p q) φ φ' ∧
      homIncrease φ' = homIncrease φ ∧
      (∀ i : ZMod m, cycleStepSign (φ' i) (φ' (i + 1)) ≠ -1) ∧
      (0 < homWind φ → IsIncreasingHom φ') ∧
      (homWind φ = 0 → ∀ i j : ZMod m, φ' i = φ' j) := by
  have hinc_nonneg : 0 ≤ homIncrease φ := by
    have hmul := Int.ediv_mul_le (homIncrease φ) (by omega : (n : ℤ) ≠ 0)
    rw [homWind_def] at hw
    nlinarith
  let decCount : ((reflexiveCycle m x).Hom (reflexiveCycle n y)) → ℕ :=
    fun ψ ↦ (Finset.univ.filter fun i : ZMod m ↦ cycleStepSign (ψ i) (ψ (i + 1)) = -1).card
  have hstep : ∀ N : ℕ, ∀ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      decCount ψ ≤ N →
      homIncrease ψ = homIncrease φ →
      ∃ ψ' : (reflexiveCycle m x).Hom (reflexiveCycle n y),
        Relation.ReflTransGen (fun p q ↦ IsUpEdge p q) ψ ψ' ∧
        homIncrease ψ' = homIncrease ψ ∧
        (∀ i : ZMod m, cycleStepSign (ψ' i) (ψ' (i + 1)) ≠ -1) := by
    intro N
    induction N with
    | zero =>
      intro ψ hdec _
      refine ⟨ψ, .refl, rfl, fun i hi ↦ ?_⟩
      have hcard : 0 < decCount ψ := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      omega
    | succ N ih =>
      intro ψ hdec hinc
      by_cases hnone : ∀ i : ZMod m, cycleStepSign (ψ i) (ψ (i + 1)) ≠ -1
      · exact ⟨ψ, .refl, rfl, hnone⟩
      · push Not at hnone
        obtain ⟨i₀, hi₀⟩ := hnone
        let a := i₀.val
        have ha : (a : ZMod m) = i₀ := ZMod.natCast_zmod_val i₀
        let P : ℕ → ℤ := fun k ↦ ∑ t ∈ Finset.range k,
          cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m))
        have hP1 : P 1 = -1 := by
          simp only [P, Finset.sum_range_one, Nat.add_zero, ha]
          simpa [Nat.cast_add, ha] using hi₀
        have hPm : P m = homIncrease ψ := (homIncrease_eq_shifted_sum a ψ).symm
        have hPm_nonneg : 0 ≤ P m := by rw [hPm, hinc]; exact hinc_nonneg
        let zeroSet : Finset ℕ := (Finset.Icc 2 m).filter fun k ↦ 0 ≤ P k
        have hzero_ne : zeroSet.Nonempty := ⟨m, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hPm_nonneg⟩⟩
        let len := zeroSet.min' hzero_ne
        have hlen_mem : len ∈ Finset.Icc 2 m ∧ 0 ≤ P len :=
          Finset.mem_filter.mp (Finset.min'_mem zeroSet hzero_ne)
        have hlen2 : 2 ≤ len := (Finset.mem_Icc.mp hlen_mem.1).1
        have hlenm : len ≤ m := (Finset.mem_Icc.mp hlen_mem.1).2
        have hP_neg : ∀ k, 1 ≤ k → k < len → P k < 0 := by
          intro k hk1 hk2
          by_contra hge
          have hk2' : 2 ≤ k := by
            rcases eq_or_lt_of_le hk1 with rfl | h2
            · rw [hP1] at hge; omega
            · omega
          have hmem : k ∈ zeroSet := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hk2', by omega⟩, by omega⟩
          have hmin : len ≤ k := Finset.min'_le zeroSet k hmem
          omega
        have hP_len0 : P len = 0 := by
          have hprev := hP_neg (len - 1) (by omega) (by omega)
          have hdiff : P len - P (len - 1) =
              cycleStepSign (ψ ((a + (len - 1) : ℕ) : ZMod m))
                (ψ ((a + (len - 1) + 1 : ℕ) : ZMod m)) := by
            have hlen_eq : (len - 1) + 1 = len := by omega
            calc P len - P (len - 1)
                = P ((len - 1) + 1) - P (len - 1) := by rw [hlen_eq]
              _ = _ := by simp only [P, Finset.sum_range_succ]; ring
          have hm0 := cycleStepSign_hom_mem hn ψ ((a + (len - 1) : ℕ) : ZMod m)
          have hcast : ((a + (len - 1) : ℕ) : ZMod m) + 1 =
              ((a + (len - 1) + 1 : ℕ) : ZMod m) := by push_cast; ring
          rw [hcast] at hm0
          have hge0 := hlen_mem.2
          rcases hm0 with h | h | h <;> omega
        obtain ⟨ψ₁, hpath₁, hconst₁, hout₁⟩ :=
          lift_valley_segment hm hn a len hlen2 hlenm ψ hP_len0 hP_neg
        have hinc₁ : homIncrease ψ₁ = homIncrease ψ := by
          rw [homIncrease_eq_shifted_sum a ψ₁, homIncrease_eq_shifted_sum a ψ]
          have hsplit₁ := Finset.sum_range_add_sum_Ico
            (fun t ↦ cycleStepSign (ψ₁ ((a + t : ℕ) : ZMod m))
              (ψ₁ ((a + t + 1 : ℕ) : ZMod m)))
            hlenm
          have hsplit := Finset.sum_range_add_sum_Ico
            (fun t ↦ cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)))
            hlenm
          rw [← hsplit₁, ← hsplit]
          have h1 : ∑ t ∈ Finset.range len,
              cycleStepSign (ψ₁ ((a + t : ℕ) : ZMod m))
                (ψ₁ ((a + t + 1 : ℕ) : ZMod m)) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            rw [hconst₁ t (by omega), show ((a + t + 1 : ℕ) : ZMod m) =
                ((a + (t + 1) : ℕ) : ZMod m) by ring_nf, hconst₁ (t + 1) (by omega),
              cycleStepSign_self hn]
          have h2 : ∑ t ∈ Finset.Ico len m,
              cycleStepSign (ψ₁ ((a + t : ℕ) : ZMod m))
                (ψ₁ ((a + t + 1 : ℕ) : ZMod m)) =
              ∑ t ∈ Finset.Ico len m,
                cycleStepSign (ψ ((a + t : ℕ) : ZMod m))
                  (ψ ((a + t + 1 : ℕ) : ZMod m)) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.mem_Ico] at ht
            have hnot1 : ¬ ∃ k, 1 ≤ k ∧ k < len ∧
                ((a + t : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) := by
              rintro ⟨k, hk1, hk2, hk3⟩
              have heq := zmod_add_nat_inj a ht.2 (by omega) hk3
              omega
            have hnot2 : ¬ ∃ k, 1 ≤ k ∧ k < len ∧
                ((a + t + 1 : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) := by
              rintro ⟨k, hk1, hk2, hk3⟩
              by_cases htm : t + 1 < m
              · have hadd : ((a + (t + 1) : ℕ) : ZMod m) = ((a + k : ℕ) : ZMod m) := by
                  simpa [Nat.add_assoc] using hk3
                have heq := zmod_add_nat_inj a htm (by omega) hadd
                omega
              · have htm_eq : t + 1 = m := by omega
                have hzero : ((a + t + 1 : ℕ) : ZMod m) = ((a + 0 : ℕ) : ZMod m) := by
                  have hadd : a + t + 1 = a + m := by omega
                  rw [hadd, Nat.add_zero]; simp
                have heq := zmod_add_nat_inj a (by omega) (by omega) (hzero.symm.trans hk3)
                omega
            rw [hout₁ _ hnot1, hout₁ _ hnot2]
          have hP_len0' : ∑ t ∈ Finset.range len,
              cycleStepSign (ψ ((a + t : ℕ) : ZMod m)) (ψ ((a + t + 1 : ℕ) : ZMod m)) = 0 :=
            hP_len0
          rw [h1, hP_len0', h2]
        have hdec₁ : decCount ψ₁ ≤ N := by
          have hsub : (Finset.univ.filter fun i : ZMod m ↦
              cycleStepSign (ψ₁ i) (ψ₁ (i + 1)) = -1) ⊆
              (Finset.univ.filter fun i : ZMod m ↦
                cycleStepSign (ψ i) (ψ (i + 1)) = -1).erase i₀ := by
            intro z hz
            rw [Finset.mem_erase, Finset.mem_filter]
            rw [Finset.mem_filter] at hz
            have hne_i0 : z ≠ i₀ := by
              rintro rfl
              have heq0 : ψ₁ (a : ZMod m) = ψ (a : ZMod m) := hconst₁ 0 (by omega)
              have heq1 : ψ₁ ((a + 1 : ℕ) : ZMod m) = ψ (a : ZMod m) := hconst₁ 1 (by omega)
              have hcast : ((a : ZMod m) + 1) = ((a + 1 : ℕ) : ZMod m) := by push_cast; ring
              rw [← ha, hcast, heq0, heq1, cycleStepSign_self hn] at hz
              omega
            refine ⟨hne_i0, Finset.mem_univ _, ?_⟩
            by_contra hnot
            have hnot_z : ¬ ∃ k, 1 ≤ k ∧ k < len ∧ z = ((a + k : ℕ) : ZMod m) := by
              rintro ⟨k, hk1, hk2, rfl⟩
              rw [hconst₁ k (by omega), show ((a + k : ℕ) : ZMod m) + 1 =
                  ((a + (k + 1) : ℕ) : ZMod m) by push_cast; ring, hconst₁ (k + 1) (by omega),
                cycleStepSign_self hn] at hz
              omega
            have hnot_z1 : ¬ ∃ k, 1 ≤ k ∧ k < len ∧ z + 1 = ((a + k : ℕ) : ZMod m) := by
              rintro ⟨k, hk1, hk2, hk3⟩
              rcases eq_or_lt_of_le hk1 with rfl | hk_gt
              · apply hne_i0
                have : (a : ZMod m) + 1 = ((a + 1 : ℕ) : ZMod m) := by push_cast; ring
                rw [← this] at hk3
                exact (add_right_cancel hk3).trans ha
              · have hz' : z = ((a + (k - 1) : ℕ) : ZMod m) := by
                  have : ((a + (k - 1) : ℕ) : ZMod m) + 1 = ((a + k : ℕ) : ZMod m) := by
                    have hkm : k - 1 + 1 = k := by omega
                    calc ((a + (k - 1) : ℕ) : ZMod m) + 1
                        = ((a + (k - 1 + 1) : ℕ) : ZMod m) := by push_cast; ring
                      _ = ((a + k : ℕ) : ZMod m) := by rw [hkm]
                  exact add_right_cancel (hk3.trans this.symm)
                rw [hz', hconst₁ (k - 1) (by omega),
                  show ((a + (k - 1) : ℕ) : ZMod m) + 1 = ((a + k : ℕ) : ZMod m) by
                    have hkm : k - 1 + 1 = k := by omega
                    calc ((a + (k - 1) : ℕ) : ZMod m) + 1
                        = ((a + (k - 1 + 1) : ℕ) : ZMod m) := by push_cast; ring
                      _ = ((a + k : ℕ) : ZMod m) := by rw [hkm],
                  hconst₁ k (by omega), cycleStepSign_self hn] at hz
                omega
            rw [hout₁ z hnot_z, hout₁ (z + 1) hnot_z1] at hz
            exact hnot hz.2
          have hi0_mem : i₀ ∈ Finset.univ.filter (fun i : ZMod m ↦
              cycleStepSign (ψ i) (ψ (i + 1)) = -1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
          have hcard_lt : decCount ψ₁ ≤ decCount ψ - 1 := by
            calc decCount ψ₁ ≤ ((Finset.univ.filter fun i : ZMod m ↦
                    cycleStepSign (ψ i) (ψ (i + 1)) = -1).erase i₀).card := Finset.card_le_card hsub
              _ = decCount ψ - 1 := Finset.card_erase_of_mem hi0_mem
          omega
        obtain ⟨ψ', hpath₂, hinc₂, hnone₂⟩ := ih ψ₁ hdec₁ (hinc₁.trans hinc)
        exact ⟨ψ', hpath₁.trans hpath₂, hinc₂.trans hinc₁, hnone₂⟩
  obtain ⟨φ', hpath, hinc, hnone⟩ := hstep (decCount φ) φ le_rfl rfl
  refine ⟨φ', hpath, hinc, hnone, fun hw_pos ↦ ?_, fun hw_zero i j ↦ ?_⟩
  · have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
    have hinc_pos : 0 < homIncrease φ' := by
      rw [hinc]
      have : 1 ≤ homWind φ := by omega
      rw [homWind_def] at this
      nlinarith [Int.ediv_mul_le (homIncrease φ) (by omega : (n : ℤ) ≠ 0)]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases cycleStepSign_hom_mem hn φ' i with h | h | h
      · exact .inr h
      · exact .inl h
      · exact absurd h (hnone i)
    · by_contra hno
      push Not at hno
      have hall0 : ∀ i : ZMod m, cycleStepSign (φ' i) (φ' (i + 1)) = 0 := by
        intro i
        rcases cycleStepSign_hom_mem hn φ' i with h | h | h
        · exact h
        · exact absurd h (hno i)
        · exact absurd h (hnone i)
      have hsum0 : homIncrease φ' = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
      omega
  · have h_dvd' : (n : ℤ) ∣ homIncrease φ' := by
      have hsum_zmod : (homIncrease φ' : ZMod n) = 0 := by
        have hcast_sum : (homIncrease φ' : ZMod n) =
            ∑ i : ZMod m, (cycleStepSign (φ' i) (φ' (i + 1)) : ZMod n) := by
          rw [homIncrease_def, Int.cast_sum]
        have hterm : ∑ i : ZMod m, (cycleStepSign (φ' i) (φ' (i + 1)) : ZMod n) =
            ∑ i : ZMod m, (φ' (i + 1) - φ' i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ' k).symm
        have hshift : ∑ k : ZMod m, φ' (k + 1) = ∑ k : ZMod m, φ' k :=
          Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ'
        rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ') n).mp hsum_zmod
    have hsum0 : homIncrease φ' = 0 := by
      rcases h_dvd' with ⟨q, hq⟩
      have hq0 : homWind φ = q := by
        rw [homWind_def, ← hinc, hq]
        exact Int.mul_ediv_cancel_left q (by omega)
      rw [hw_zero] at hq0
      rw [hq, ← hq0, mul_zero]
    have hnonneg : ∀ k : ZMod m, 0 ≤ cycleStepSign (φ' k) (φ' (k + 1)) := by
      intro k
      rcases cycleStepSign_hom_mem hn φ' k with h | h | h
      · omega
      · omega
      · exact absurd h (hnone k)
    have hall0 : ∀ k : ZMod m, cycleStepSign (φ' k) (φ' (k + 1)) = 0 := by
      intro k
      have hle := Finset.single_le_sum (fun t _ ↦ hnonneg t) (Finset.mem_univ k)
      change cycleStepSign (φ' k) (φ' (k + 1)) ≤ homIncrease φ' at hle
      have hk0 := hnonneg k
      omega
    have heq_next : ∀ k : ZMod m, φ' (k + 1) = φ' k :=
      fun k ↦ eq_of_cycleStepSign_eq_zero hn φ' k (hall0 k)
    have hconst0 : ∀ k : ℕ, φ' (k : ZMod m) = φ' 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        push_cast; rw [heq_next _, ihk]
    have hi := hconst0 i.val
    have hj := hconst0 j.val
    rw [ZMod.natCast_zmod_val] at hi hj
    exact hi.trans hj.symm

end Papers.arxiv_2501_01599

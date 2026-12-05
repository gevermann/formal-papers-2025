module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Small Distance-3 Constant-Excitation CSS Code Constructions

Explicit constructions and parameter proofs for the smallest distance-3 constant-excitation (CE)
CSS stabilizer codes obtained via dual-rail concatenation:
1. The `[[6, 1, 2]]` base CSS code `baseCSS612` and its dual-rail concatenation `ceCSS1213`, a
   `[[12, 1, 3]]` `6`-CE CSS code with $d_X = 4$, $d_Z = 3$, explicit `11`-element stabilizer
   generating set `ceCSS1213Gen`, and anticommuting logical operators `ceCSS1213LogicalX` and
   `ceCSS1213LogicalZ`.
2. The `[7, 3, 4]` binary simplex code `simplex73`, the `[[7, 1, 3]]` Steane CSS code
   `steaneBaseCSS713` and its `[[14, 1, 3]]` `7`-CE dual-rail concatenation `ceCSS1413`, and the
   `[[7, 3, 2]]` even-weight/simplex base CSS code `baseCSS73` whose dual-rail concatenation
   `ceCSS1433` is a `[[14, 3, 3]]` `7`-CE CSS code with $d_X = 4$, $d_Z = 3$, and explicit
   `11`-element stabilizer generating set `ceCSS1433Gen`.
3. Concrete CSS degeneracy witnesses establishing $\mathrm{wt}_{\min}(C_2^\perp) = 2 < 3 = d$ for
   both `ceCSS1213` and `ceCSS1433`, together with the combined existence theorem
   `exists_twelve_one_three_and_fourteen_three_three_ce_css`.

## Main declarations

- `base6XGen`, `baseCSS612`, `hasParams_baseCSS612`: the `[[6, 1, 2]]` base CSS code.
- `ceCSS1213`, `isCECSSCode_ceCSS1213`, `cssXDistance_ceCSS1213`, `cssZDistance_ceCSS1213`,
  `cssDistance_ceCSS1213`, `stabilizerDistance_ceCSS1213`, `hasParams_ceCSS1213`: the
  `[[12, 1, 3]]` `6`-CE CSS code and its exact distance parameters.
- `ceCSS1213Gen`, `closure_range_ceCSS1213Gen`, `ceCSS1213LogicalX`, `ceCSS1213LogicalZ`,
  `ceCSS1213LogicalX_mem_normalizer`, `ceCSS1213LogicalZ_mem_normalizer`,
  `phasePow_mul_ceCSS1213LogicalX_notMem`, `phasePow_mul_ceCSS1213LogicalZ_notMem`,
  `ceCSS1213LogicalX_mul_ceCSS1213LogicalZ`: explicit `11` stabilizer generators and logical
  Pauli operators for `ceCSS1213`.
- `simplex73Gen`, `simplex73`, `steaneBaseCSS713`, `ceCSS1413`, `hasParams_steaneBaseCSS713`,
  `isCECSSCode_ceCSS1413`, `hasParams_ceCSS1413`: the `[[7, 1, 3]]` Steane CSS code and its
  `[[14, 1, 3]]` `7`-CE dual-rail CSS code.
- `baseCSS73`, `hasParams_baseCSS73`, `ceCSS1433`, `isCECSSCode_ceCSS1433`,
  `cssXDistance_ceCSS1433`, `cssZDistance_ceCSS1433`, `cssDistance_ceCSS1433`,
  `stabilizerDistance_ceCSS1433`, `hasParams_ceCSS1433`, `ceCSS1433Gen`,
  `closure_range_ceCSS1433Gen`: the `[[14, 3, 3]]` `7`-CE CSS code and its `11` table generators.
- `exists_twelve_one_three_and_fourteen_three_three_ce_css`,
  `hammingMinDist_euclideanDual_C2_ceCSS1213`, `hammingMinDist_euclideanDual_C2_ceCSS1433`,
  `ceCSS1213_and_ceCSS1433_degenerate`: existence summary and CSS degeneracy proofs.

## Source correspondence

- `arXiv:2507.10395v2`, Section IV (Theorem 5 `\label{thm-6-CE-12-14construction}`) and
  Appendix `\label{app:constructions}` (explicit constructions and generator tables for
  `[[12, 1, 3]]`, `[[14, 1, 3]]`, and `[[14, 3, 3]]`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_10395

section SharedHelpers

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private lemma zmod2_three_sum_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) : a + c = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> (revert h; decide)

private lemma cssXDistance_eq {n : ℕ} (C : CSSCode n) :
    C.cssXDistance = sInf { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d } := by rfl

private lemma cssZDistance_eq {n : ℕ} (C : CSSCode n) :
    C.cssZDistance = sInf { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
      z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d } := by rfl

private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := by rfl
private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := by rfl
private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := by rfl

private lemma shiftedPauliZVec_phase {n : ℕ} (y h : Fin n → ZMod 2) :
    (shiftedPauliZVec y h).phase = if h ⬝ᵥ y = 0 then 0 else 2 := by rfl
private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := by rfl
private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := by rfl

private lemma mem_evenWeight_iff {n : ℕ} (x : Fin n → ZMod 2) :
    x ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin n ↦ 1}) ↔
      ∑ i : Fin n, x i = 0 := by
  rw [Submodule.mem_euclideanDual_span]
  simp [dotProduct]

private lemma finrank_evenWeight {n : ℕ} [NeZero n] :
    Module.finrank (ZMod 2)
      (Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin n ↦ 1})) = n - 1 := by
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {fun _ : Fin n ↦ 1}
  have hsum := Submodule.finrank_add_finrank_euclideanDual S
  rw [Fintype.card_fin] at hsum
  have hS : Module.finrank (ZMod 2) S = 1 := by
    dsimp [S]
    rw [finrank_span_singleton]
    intro h0
    have h1 := congrFun h0 (0 : Fin n)
    simp only [Pi.zero_apply] at h1
    exact one_ne_zero h1
  rw [hS] at hsum
  dsimp [S] at hsum
  have hn : n ≠ 0 := NeZero.ne n
  omega

private lemma even_hammingNorm_of_sum_eq_zero {n : ℕ} {x : Fin n → ZMod 2}
    (hx : ∑ i : Fin n, x i = 0) : Even (hammingNorm x) := by
  have hcast : ((hammingNorm x : ℕ) : ZMod 2) = ∑ i : Fin n, x i := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_cases (x i) with h | h <;> simp [h]
  exact ZMod.natCast_eq_zero_iff_even.mp (hcast.trans hx)

private lemma two_le_hammingNorm_of_sum_eq_zero_of_ne_zero {n : ℕ} {x : Fin n → ZMod 2}
    (hsum : ∑ i : Fin n, x i = 0) (hne : x ≠ 0) : 2 ≤ hammingNorm x := by
  have hev : Even (hammingNorm x) := even_hammingNorm_of_sum_eq_zero hsum
  have hpos : hammingNorm x ≠ 0 := hammingNorm_ne_zero_iff.mpr hne
  rcases hev with ⟨m, hm⟩
  omega

private lemma mem_span_allOnes_iff {n : ℕ} (z : Fin n → ZMod 2) :
    z ∈ Submodule.span (ZMod 2) {fun _ : Fin n ↦ 1} ↔ z = 0 ∨ z = fun _ ↦ 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · left; ext; simp
    · right; ext; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by ext; simp⟩
    · exact ⟨1, by ext; simp⟩

private lemma dualRailCSS_subgroup_eq_closure {n k : ℕ} (C : CSSCode n)
    (bX : Fin k → Fin n → ZMod 2) (gen : Fin (k + 1 + n) → PauliOp (2 * n))
    (hshift : C.shift = 0)
    (hC2 : C.C₂ = Submodule.span (ZMod 2) (Set.range bX))
    (hC1dual : Submodule.euclideanDual C.C₁ = Submodule.span (ZMod 2) {fun _ : Fin n ↦ 1})
    (hgenX : ∀ i : Fin k,
      gen ⟨i.1, by omega⟩ = dualRailTau n (pauliXVec (bX i)))
    (hgenZ : gen ⟨k, by omega⟩ =
      dualRailTau n (shiftedPauliZVec 0 (fun _ : Fin n ↦ 1)))
    (hgenP : ∀ j : Fin n, gen ⟨k + 1 + j.1, by omega⟩ = dualRailPairZ j) :
    Subgroup.closure (Set.range gen) = (dualRailCSS C).toStabilizerCode.subgroup := by
  rw [dualRailCSS_toStabilizerCode]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨m, rfl⟩
    by_cases hm1 : m.1 < k
    · have hm_eq : m = ⟨m.1, by omega⟩ := Fin.ext rfl
      rw [hm_eq, hgenX ⟨m.1, hm1⟩]
      apply dualRailTau_mem_dualRailStabilizer
      rw [CSSCode.mem_toStabilizerCode_iff]
      refine ⟨bX ⟨m.1, hm1⟩, ?_, 0, (Submodule.euclideanDual C.C₁).zero_mem, by simp⟩
      rw [hC2]; exact Submodule.subset_span ⟨⟨m.1, hm1⟩, rfl⟩
    · by_cases hm2 : m.1 = k
      · have hm_eq : m = ⟨k, by omega⟩ := Fin.ext hm2
        rw [hm_eq, hgenZ]
        apply dualRailTau_mem_dualRailStabilizer
        rw [CSSCode.mem_toStabilizerCode_iff, hshift]
        refine ⟨0, C.C₂.zero_mem, fun _ ↦ 1, ?_, by simp⟩
        rw [hC1dual]; exact Submodule.subset_span rfl
      · let j : Fin n := ⟨m.1 - (k + 1), by omega⟩
        have hm_eq : m = ⟨k + 1 + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hm_eq, hgenP j]
        exact dualRailPairZ_mem_dualRailStabilizer C.toStabilizerCode j
  · intro f hf
    rw [mem_dualRailStabilizer_iff] at hf
    rcases hf with ⟨g, hg, b, rfl⟩
    set H := Subgroup.closure (Set.range gen)
    refine H.mul_mem ?_ ?_
    · rw [CSSCode.mem_toStabilizerCode_iff, hshift] at hg
      rcases hg with ⟨a, ha, h, hh, rfl⟩
      rw [map_mul]
      refine H.mul_mem ?_ ?_
      · rw [hC2] at ha
        induction ha using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          rw [← hgenX i]
          exact Subgroup.subset_closure ⟨⟨i.1, by omega⟩, rfl⟩
        | zero => simp [H.one_mem]
        | add x y _ _ ihx ihy =>
          rw [pauliXVec_add, map_mul]
          exact H.mul_mem ihx ihy
        | smul c x _ ihx =>
          rcases zmod2_cases c with rfl | rfl
          · simp [H.one_mem]
          · simpa using ihx
      · rw [hC1dual, mem_span_allOnes_iff] at hh
        rcases hh with rfl | rfl
        · simp [H.one_mem]
        · rw [← hgenZ]
          exact Subgroup.subset_closure ⟨⟨k, by omega⟩, rfl⟩
    · rw [dualRailPairZProd_def]
      refine H.list_prod_mem fun x hx ↦ ?_
      rw [List.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      split_ifs
      · rw [← hgenP j]
        exact Subgroup.subset_closure ⟨⟨k + 1 + j.1, by omega⟩, rfl⟩
      · exact H.one_mem

private lemma mem_normalizer_of_closure_eq {n k : ℕ} {S : StabilizerCode n}
    {gen : Fin k → PauliOp n} (hclos : Subgroup.closure (Set.range gen) = S.subgroup)
    {L : PauliOp n} (hcomm : ∀ i : Fin k, Commute L (gen i)) :
    L ∈ S.normalizer := by
  rw [S.mem_normalizer_iff]
  intro s hs
  have hcs : Commute L s := by
    rw [← hclos] at hs
    induction hs using Subgroup.closure_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact hcomm i
    | one => exact Commute.one_right L
    | mul x y _ _ ihx ihy => exact ihx.mul_right ihy
    | inv x _ ihx => exact ihx.inv_right
  rw [hcs.eq, mul_inv_cancel_right]
  exact hs

private lemma phasePow_mul_notMem_of_anticommute {n : ℕ} {S : StabilizerCode n}
    {L M : PauliOp n} (hM : M ∈ S.normalizer)
    (hanti : L * M = negOne * (M * L)) (p : ZMod 4) :
    phasePow p * L ∉ S.subgroup := by
  intro hmem
  have hconj : M * (phasePow p * L) * M⁻¹ ∈ S.subgroup :=
    (S.mem_normalizer_iff M).mp hM _ hmem
  rcases PauliOp.commute_or_anticommute M (phasePow p * L) with hc | ha
  · have hc' : Commute M L := (PauliOp.commute_phasePow_mul_left M p L).mp hc
    have heq : 1 * (M * L) = negOne * (M * L) :=
      (one_mul (M * L)).trans (hc'.eq.trans hanti)
    exact negOne_ne_one (mul_right_cancel heq).symm
  · apply S.negOne_notMem
    have h1 : M * (phasePow p * L) * M⁻¹ = negOne * (phasePow p * L) := by
      rw [ha, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    have h2 : negOne * (phasePow p * L) * (phasePow p * L)⁻¹ = negOne :=
      mul_inv_cancel_right negOne (phasePow p * L)
    exact h2 ▸ S.subgroup.mul_mem (h1 ▸ hconj) (S.subgroup.inv_mem hmem)

private lemma hammingMinDist_euclideanDual_dualRailCSS_C2 {n : ℕ} [NeZero n] (C : CSSCode n)
    (hcov : ∀ j : Fin n, ∃ a ∈ C.C₂, a j ≠ 0) :
    Set.hammingMinDist
      (Submodule.euclideanDual (dualRailCSS C).C₂ : Set (Fin (2 * n) → ZMod 2)) = 2 := by
  let D := Submodule.euclideanDual (dualRailCSS C).C₂
  let p₀ : Fin (2 * n) → ZMod 2 := fun m ↦ if m.1 / 2 = 0 then 1 else 0
  have hz0 : (0 : Fin n).1 = 0 := Fin.val_zero n
  have he0 : (evenIdx (0 : Fin n)).1 / 2 = 0 := by rw [evenIdx_val, hz0]
  have ho0 : (oddIdx (0 : Fin n)).1 / 2 = 0 := by rw [oddIdx_val, hz0]
  have hp₀_mem : p₀ ∈ D := by
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [dualRailCSS_C2, Submodule.mem_map] at hx
    rcases hx with ⟨v, _, rfl⟩
    rw [dotProduct, sum_fin_two_mul, Finset.sum_eq_single (0 : Fin n)]
    · rw [dupVec_apply, dupVec_apply, evenIdx_div_two, oddIdx_div_two]
      simp only [p₀, he0, ho0, ↓reduceIte, mul_one]
      exact (zmod2_add_eq_zero_iff _ _).mpr rfl
    · intro j _ hj0
      have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext (h.trans hz0.symm))
      have he : (evenIdx j).1 / 2 ≠ 0 := by rw [evenIdx_val]; omega
      have ho : (oddIdx j).1 / 2 ≠ 0 := by rw [oddIdx_val]; omega
      simp only [p₀, he, ho, ↓reduceIte, mul_zero, add_zero]
    · intro hbad; exact absurd (Finset.mem_univ (0 : Fin n)) hbad
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 (evenIdx (0 : Fin n))
    rw [Pi.zero_apply] at hval
    simp only [p₀, he0, ↓reduceIte] at hval
    exact one_ne_zero hval
  have hp₀_wt : hammingNorm p₀ = 2 := by
    rw [hammingNorm, Finset.card_filter, sum_fin_two_mul,
      Finset.sum_eq_single (0 : Fin n)]
    · simp only [p₀, he0, ho0, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    · intro j _ hj0
      have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext (h.trans hz0.symm))
      have he : (evenIdx j).1 / 2 ≠ 0 := by rw [evenIdx_val]; omega
      have ho : (oddIdx j).1 / 2 ≠ 0 := by rw [oddIdx_val]; omega
      simp only [p₀, he, ho, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
    · intro hbad; exact absurd (Finset.mem_univ (0 : Fin n)) hbad
  have hle : Set.hammingMinDist (D : Set (Fin (2 * n) → ZMod 2)) ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm D.zero_mem hp₀_mem hp₀_ne).trans_eq hp₀_wt
  have hne_bot : D.toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hp₀_zero : p₀ ∈ (⊥ : AddSubgroup (Fin (2 * n) → ZMod 2)) := hbot ▸ hp₀_mem
    exact hp₀_ne (AddSubgroup.mem_bot.mp hp₀_zero)
  have hge : 2 ≤ Set.hammingMinDist (D : Set (Fin (2 * n) → ZMod 2)) := by
    change 2 ≤ Set.hammingMinDist (D.toAddSubgroup : Set (Fin (2 * n) → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro z hz hzne
    by_contra hlt
    have hpos : hammingNorm z ≠ 0 := hammingNorm_ne_zero_iff.mpr hzne
    have hwt1 : hammingNorm z = 1 := by omega
    rw [hammingNorm, Finset.card_eq_one] at hwt1
    rcases hwt1 with ⟨m₀, hm₀⟩
    have hzm₀ : z m₀ ≠ 0 := by
      have hmem : m₀ ∈ Finset.univ.filter (fun i ↦ z i ≠ 0) := by rw [hm₀]; simp
      exact (Finset.mem_filter.mp hmem).2
    have hzm_other : ∀ m : Fin (2 * n), m ≠ m₀ → z m = 0 := by
      intro m hm
      by_contra hnz
      have hmem : m ∈ Finset.univ.filter (fun i ↦ z i ≠ 0) :=
        Finset.mem_filter.mpr ⟨by simp, hnz⟩
      rw [hm₀, Finset.mem_singleton] at hmem
      exact hm hmem
    obtain ⟨a, ha, haj⟩ := hcov ⟨m₀.1 / 2, by omega⟩
    have horth : dupVec a ⬝ᵥ z = 0 :=
      Submodule.mem_euclideanDual.mp hz (dupVec a)
        (by rw [dualRailCSS_C2]; exact Submodule.mem_map_of_mem ha)
    rw [dotProduct, Finset.sum_eq_single m₀
      (fun m _ hm ↦ by rw [hzm_other m hm, mul_zero])
      (fun hbad ↦ absurd (Finset.mem_univ m₀) hbad), dupVec_apply] at horth
    exact mul_ne_zero haj hzm₀ horth
  exact le_antisymm hle hge

end SharedHelpers

/-! ## The `[[6, 1, 2]]` Base Code and `[[12, 1, 3]]` `6`-CE CSS Code -/

section TwelveOneThreeCode

/-- The four binary $X$-stabilizer generator vectors of the `6`-qubit base CSS code:
`110000`, `011000`, `000110`, and `000011`. -/
def base6XGen : Fin 4 → Fin 6 → ZMod 2 :=
  ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1]]

/-- Definitional expansion of `base6XGen`. -/
lemma base6XGen_def :
    base6XGen =
      ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0],
        ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1]] := by rfl

private lemma mem_span_base6XGen_iff (x : Fin 6 → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) (Set.range base6XGen) ↔
      x 0 + x 1 + x 2 = 0 ∧ x 3 + x 4 + x 5 = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨i, rfl⟩
      fin_cases i <;> decide
    | zero => simp
    | add u v _ _ ihu ihv =>
      exact ⟨by simp only [Pi.add_apply]; linear_combination ihu.1 + ihv.1,
        by simp only [Pi.add_apply]; linear_combination ihu.2 + ihv.2⟩
    | smul c u _ ihu =>
      exact ⟨by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ihu.1,
        by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ihu.2⟩
  · rintro ⟨h1, h2⟩
    have hdecomp : x = x 0 • base6XGen 0 + x 2 • base6XGen 1 +
        x 3 • base6XGen 2 + x 5 • base6XGen 3 := by
      have hx1 : x 0 + x 2 = x 1 := zmod2_three_sum_eq_zero h1
      have hx4 : x 3 + x 5 = x 4 := zmod2_three_sum_eq_zero h2
      ext j
      fin_cases j
      · simp [base6XGen]
      · simpa [base6XGen] using hx1.symm
      · simp [base6XGen]
      · simp [base6XGen]
      · simpa [base6XGen] using hx4.symm
      · simp [base6XGen]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

private lemma linearIndependent_base6XGen : LinearIndependent (ZMod 2) base6XGen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  have h5 := congrFun hc 5
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, base6XGen] at h0 h2 h3 h5
  fin_cases i
  · simpa using h0
  · simpa using h2
  · simpa using h3
  · simpa using h5

private lemma span_base6XGen_le_evenWeight :
    Submodule.span (ZMod 2) (Set.range base6XGen) ≤
      Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 6 ↦ 1}) := by
  intro x hx
  rw [mem_span_base6XGen_iff] at hx
  rw [mem_evenWeight_iff, Fin.sum_univ_six]
  linear_combination hx.1 + hx.2

/-- Six-qubit `[[6, 1, 2]]` CSS base code with even-weight outer code $C_1$, four-generator
inner code $C_2 = \langle 110000, 011000, 000110, 000011 \rangle$, and zero shift vector. -/
def baseCSS612 : CSSCode 6 where
  C₁ := Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 6 ↦ 1})
  C₂ := Submodule.span (ZMod 2) (Set.range base6XGen)
  hsub := span_base6XGen_le_evenWeight
  shift := 0

/-- Outer code $C_1$ of `baseCSS612`. -/
@[simp] lemma baseCSS612_C1 :
    baseCSS612.C₁ =
      Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 6 ↦ 1}) := by rfl

/-- Inner code $C_2$ of `baseCSS612`. -/
@[simp] lemma baseCSS612_C2 :
    baseCSS612.C₂ = Submodule.span (ZMod 2) (Set.range base6XGen) := by rfl

/-- Shift vector $\mathbf{y} = 0$ of `baseCSS612`. -/
@[simp] lemma baseCSS612_shift : baseCSS612.shift = 0 := by rfl

private lemma mem_euclideanDual_baseCSS612_C2_iff (z : Fin 6 → ZMod 2) :
    z ∈ Submodule.euclideanDual baseCSS612.C₂ ↔
      z 0 = z 1 ∧ z 1 = z 2 ∧ z 3 = z 4 ∧ z 4 = z 5 := by
  rw [baseCSS612_C2, Submodule.mem_euclideanDual_span]
  constructor
  · intro hz
    have h0 : z 0 + z 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using hz ⟨0, rfl⟩
    have h1 : z 1 + z 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using hz ⟨1, rfl⟩
    have h2 : z 3 + z 4 = 0 := by
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using hz ⟨2, rfl⟩
    have h3 : z 4 + z 5 = 0 := by
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using hz ⟨3, rfl⟩
    exact ⟨(zmod2_add_eq_zero_iff _ _).mp h0, (zmod2_add_eq_zero_iff _ _).mp h1,
      (zmod2_add_eq_zero_iff _ _).mp h2, (zmod2_add_eq_zero_iff _ _).mp h3⟩
  · rintro ⟨h01, h12, h34, h45⟩ _ ⟨i, rfl⟩
    fin_cases i
    · change base6XGen 0 ⬝ᵥ z = 0
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using (zmod2_add_eq_zero_iff _ _).mpr h01
    · change base6XGen 1 ⬝ᵥ z = 0
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using (zmod2_add_eq_zero_iff _ _).mpr h12
    · change base6XGen 2 ⬝ᵥ z = 0
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using (zmod2_add_eq_zero_iff _ _).mpr h34
    · change base6XGen 3 ⬝ᵥ z = 0
      simpa [dotProduct, Fin.sum_univ_six, base6XGen] using (zmod2_add_eq_zero_iff _ _).mpr h45

/-- The CSS $X$-distance of `baseCSS612` equals $2$. -/
theorem cssXDistance_baseCSS612 : baseCSS612.cssXDistance = 2 := by
  rw [cssXDistance_eq]
  set S : Set ℕ := { d | ∃ x ∈ baseCSS612.C₁, x ∉ baseCSS612.C₂ ∧ hammingNorm x = d }
  have hmem : (2 : ℕ) ∈ S := by
    refine ⟨![0, 0, 1, 0, 0, 1], ?_, ?_, ?_⟩
    · rw [baseCSS612_C1, mem_evenWeight_iff]; decide
    · rw [baseCSS612_C2, mem_span_base6XGen_iff]; decide
    · rw [hammingNorm]; decide
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro d ⟨x, hx1, hx2, rfl⟩
  rw [baseCSS612_C1, mem_evenWeight_iff] at hx1
  exact two_le_hammingNorm_of_sum_eq_zero_of_ne_zero hx1
    (fun h0 ↦ hx2 (h0 ▸ baseCSS612.C₂.zero_mem))

/-- The CSS $Z$-distance of `baseCSS612` equals $3$. -/
theorem cssZDistance_baseCSS612 : baseCSS612.cssZDistance = 3 := by
  rw [cssZDistance_eq]
  set S : Set ℕ := { d | ∃ z ∈ Submodule.euclideanDual baseCSS612.C₂,
    z ∉ Submodule.euclideanDual baseCSS612.C₁ ∧ hammingNorm z = d }
  have hC1dual : Submodule.euclideanDual baseCSS612.C₁ =
      Submodule.span (ZMod 2) {fun _ : Fin 6 ↦ 1} := by
    rw [baseCSS612_C1, Submodule.euclideanDual_euclideanDual]
  have hmem : (3 : ℕ) ∈ S := by
    refine ⟨![1, 1, 1, 0, 0, 0], ?_, ?_, ?_⟩
    · rw [mem_euclideanDual_baseCSS612_C2_iff]; decide
    · rw [hC1dual, mem_span_allOnes_iff]
      rintro (h0 | h1)
      · exact absurd (congrFun h0 0) (by decide)
      · exact absurd (congrFun h1 3) (by decide)
    · rw [hammingNorm]; decide
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ ?_)
  rintro d ⟨z, hz2, hz1, rfl⟩
  rw [mem_euclideanDual_baseCSS612_C2_iff] at hz2
  rw [hC1dual, mem_span_allOnes_iff] at hz1
  rcases hz2 with ⟨h01, h12, h34, h45⟩
  rcases zmod2_cases (z 0) with hz0 | hz0 <;> rcases zmod2_cases (z 3) with hz3 | hz3
  · exfalso; apply hz1; left
    ext j; fin_cases j <;> simp_all
  · have hz_eq : z = ![0, 0, 0, 1, 1, 1] := by ext j; fin_cases j <;> simp_all
    rw [hz_eq, hammingNorm]; decide
  · have hz_eq : z = ![1, 1, 1, 0, 0, 0] := by ext j; fin_cases j <;> simp_all
    rw [hz_eq, hammingNorm]; decide
  · exfalso; apply hz1; right
    ext j; fin_cases j <;> simp_all

/-- The CSS minimum distance of `baseCSS612` equals $2$. -/
theorem cssDistance_baseCSS612 : baseCSS612.cssDistance = 2 := by
  rw [CSSCode.cssDistance_def, cssXDistance_baseCSS612, cssZDistance_baseCSS612]
  decide

/-- `baseCSS612` is a `[[6, 1, 2]]` CSS stabilizer code. -/
theorem hasParams_baseCSS612 : baseCSS612.HasParams 1 2 := by
  rw [CSSCode.hasParams_iff, baseCSS612_C1, finrank_evenWeight, baseCSS612_C2,
    finrank_span_eq_card linearIndependent_base6XGen, Fintype.card_fin, cssDistance_baseCSS612]
  exact ⟨rfl, rfl⟩

/-- The `[[12, 1, 3]]` `6`-CE CSS stabilizer code obtained by dual-rail concatenation of
`baseCSS612`. -/
def ceCSS1213 : CSSCode 12 := dualRailCSS baseCSS612

/-- Definitional expansion of `ceCSS1213` as `dualRailCSS baseCSS612`. -/
lemma ceCSS1213_def : ceCSS1213 = dualRailCSS baseCSS612 := by rfl

/-- `ceCSS1213` is a `6`-constant-excitation CSS stabilizer code. -/
theorem isCECSSCode_ceCSS1213 : IsCECSSCode 6 ceCSS1213 := by
  rw [ceCSS1213_def]
  exact isCECSSCode_dualRailCSS baseCSS612

/-- The CSS $X$-distance of `ceCSS1213` equals $4$. -/
theorem cssXDistance_ceCSS1213 : ceCSS1213.cssXDistance = 4 := by
  rw [ceCSS1213_def, cssXDistance_dualRailCSS, cssXDistance_baseCSS612]

/-- The CSS $Z$-distance of `ceCSS1213` equals $3$. -/
theorem cssZDistance_ceCSS1213 : ceCSS1213.cssZDistance = 3 := by
  rw [ceCSS1213_def, cssZDistance_dualRailCSS, cssZDistance_baseCSS612]

/-- The CSS minimum distance of `ceCSS1213` equals $3$. -/
theorem cssDistance_ceCSS1213 : ceCSS1213.cssDistance = 3 := by
  rw [CSSCode.cssDistance_def, cssXDistance_ceCSS1213, cssZDistance_ceCSS1213]
  decide

/-- The stabilizer minimum distance of `ceCSS1213` equals $3$. -/
theorem stabilizerDistance_ceCSS1213 : ceCSS1213.toStabilizerCode.stabilizerDistance = 3 := by
  rw [CSSCode.stabilizerDistance_toStabilizerCode, cssDistance_ceCSS1213]

/-- `ceCSS1213` is a `[[12, 1, 3]]` CSS stabilizer code. -/
theorem hasParams_ceCSS1213 : ceCSS1213.HasParams 1 3 := by
  rw [CSSCode.hasParams_iff]
  have hc1 : Module.finrank (ZMod 2) ceCSS1213.C₁ = Module.finrank (ZMod 2) baseCSS612.C₁ := by
    rw [ceCSS1213_def]; exact finrank_C1_dualRailCSS baseCSS612
  have hc2 : Module.finrank (ZMod 2) ceCSS1213.C₂ = Module.finrank (ZMod 2) baseCSS612.C₂ := by
    rw [ceCSS1213_def]; exact finrank_C2_dualRailCSS baseCSS612
  rw [hc1, hc2, baseCSS612_C1, finrank_evenWeight, baseCSS612_C2,
    finrank_span_eq_card linearIndependent_base6XGen, Fintype.card_fin, cssDistance_ceCSS1213]
  exact ⟨rfl, rfl⟩

/-- Explicit `11`-element stabilizer generator family $g_1, \dots, g_{11}$ for `ceCSS1213`
consisting of four weight-$4$ $X$ generators, the weight-$6$ even-site $Z$ generator, and six
dual-rail pair generators $-Z_{2j} Z_{2j+1}$. -/
def ceCSS1213Gen : Fin 11 → PauliOp 12 :=
  ![pauliX 0 * pauliX 1 * pauliX 2 * pauliX 3,
    pauliX 2 * pauliX 3 * pauliX 4 * pauliX 5,
    pauliX 6 * pauliX 7 * pauliX 8 * pauliX 9,
    pauliX 8 * pauliX 9 * pauliX 10 * pauliX 11,
    pauliZ 0 * pauliZ 2 * pauliZ 4 * pauliZ 6 * pauliZ 8 * pauliZ 10,
    negOne * (pauliZ 0 * pauliZ 1),
    negOne * (pauliZ 2 * pauliZ 3),
    negOne * (pauliZ 4 * pauliZ 5),
    negOne * (pauliZ 6 * pauliZ 7),
    negOne * (pauliZ 8 * pauliZ 9),
    negOne * (pauliZ 10 * pauliZ 11)]

/-- Definitional expansion of `ceCSS1213Gen`. -/
lemma ceCSS1213Gen_def :
    ceCSS1213Gen =
      ![pauliX 0 * pauliX 1 * pauliX 2 * pauliX 3,
        pauliX 2 * pauliX 3 * pauliX 4 * pauliX 5,
        pauliX 6 * pauliX 7 * pauliX 8 * pauliX 9,
        pauliX 8 * pauliX 9 * pauliX 10 * pauliX 11,
        pauliZ 0 * pauliZ 2 * pauliZ 4 * pauliZ 6 * pauliZ 8 * pauliZ 10,
        negOne * (pauliZ 0 * pauliZ 1),
        negOne * (pauliZ 2 * pauliZ 3),
        negOne * (pauliZ 4 * pauliZ 5),
        negOne * (pauliZ 6 * pauliZ 7),
        negOne * (pauliZ 8 * pauliZ 9),
        negOne * (pauliZ 10 * pauliZ 11)] := by rfl

/-- The `11` explicit generators `ceCSS1213Gen` generate the full stabilizer subgroup of
`ceCSS1213`. -/
theorem closure_range_ceCSS1213Gen :
    Subgroup.closure (Set.range ceCSS1213Gen) = ceCSS1213.toStabilizerCode.subgroup := by
  rw [ceCSS1213_def]
  refine dualRailCSS_subgroup_eq_closure baseCSS612 base6XGen ceCSS1213Gen
    baseCSS612_shift baseCSS612_C2 ?_ ?_ ?_ ?_
  · rw [baseCSS612_C1, Submodule.euclideanDual_euclideanDual]
  · intro i
    fin_cases i <;>
      · dsimp only
        ext m
        · rw [dualRailTau_phase, pauliXVec_phase]; decide
        · rw [dualRailTau_xVec, pauliXVec_xVec, zmod2ToBool_apply]
          revert m; decide
        · rw [dualRailTau_zVec, pauliXVec_zVec, Bool.and_false]
          revert m; decide
  · ext m
    · rw [dualRailTau_phase, shiftedPauliZVec_phase]; decide
    · rw [dualRailTau_xVec, shiftedPauliZVec_xVec]; revert m; decide
    · rw [dualRailTau_zVec, shiftedPauliZVec_zVec, zmod2ToBool_apply]
      revert m; decide
  · intro j
    fin_cases j <;>
      · dsimp only
        ext m
        · rw [dualRailPairZ_phase]; decide
        · rw [dualRailPairZ_xVec]; revert m; decide
        · rw [dualRailPairZ_zVec]; revert m; decide

/-- Explicit logical Pauli-$X$ operator $\bar{X} = X_4 X_5 X_{10} X_{11}$ on `12` qubits
(`0`-indexed corresponding to $X_5 X_6 X_{11} X_{12}$). -/
def ceCSS1213LogicalX : PauliOp 12 := pauliX 4 * pauliX 5 * pauliX 10 * pauliX 11

/-- Definitional expansion of `ceCSS1213LogicalX`. -/
lemma ceCSS1213LogicalX_def :
    ceCSS1213LogicalX = pauliX 4 * pauliX 5 * pauliX 10 * pauliX 11 := by rfl

/-- Explicit logical Pauli-$Z$ operator $\bar{Z} = Z_6 Z_8 Z_{11}$ on `12` qubits (`0`-indexed
corresponding to $Z_7 Z_9 Z_{12}$). -/
def ceCSS1213LogicalZ : PauliOp 12 := pauliZ 6 * pauliZ 8 * pauliZ 11

/-- Definitional expansion of `ceCSS1213LogicalZ`. -/
lemma ceCSS1213LogicalZ_def :
    ceCSS1213LogicalZ = pauliZ 6 * pauliZ 8 * pauliZ 11 := by rfl

/-- `ceCSS1213LogicalX` lies in the normalizer of `ceCSS1213.toStabilizerCode`. -/
theorem ceCSS1213LogicalX_mem_normalizer :
    ceCSS1213LogicalX ∈ ceCSS1213.toStabilizerCode.normalizer := by
  refine mem_normalizer_of_closure_eq closure_range_ceCSS1213Gen fun i ↦ ?_
  rw [PauliOp.commute_iff]
  fin_cases i <;> decide

/-- `ceCSS1213LogicalZ` lies in the normalizer of `ceCSS1213.toStabilizerCode`. -/
theorem ceCSS1213LogicalZ_mem_normalizer :
    ceCSS1213LogicalZ ∈ ceCSS1213.toStabilizerCode.normalizer := by
  refine mem_normalizer_of_closure_eq closure_range_ceCSS1213Gen fun i ↦ ?_
  rw [PauliOp.commute_iff]
  fin_cases i <;> decide

/-- `ceCSS1213LogicalX` and `ceCSS1213LogicalZ` anticommute in $\mathcal{G}_{12}$. -/
theorem ceCSS1213LogicalX_mul_ceCSS1213LogicalZ :
    ceCSS1213LogicalX * ceCSS1213LogicalZ =
      negOne * (ceCSS1213LogicalZ * ceCSS1213LogicalX) := by
  ext m
  · decide
  · simp [ceCSS1213LogicalX_def, ceCSS1213LogicalZ_def]
  · simp [ceCSS1213LogicalX_def, ceCSS1213LogicalZ_def]

/-- No scalar phase multiple of `ceCSS1213LogicalX` belongs to the stabilizer subgroup of
`ceCSS1213`. -/
theorem phasePow_mul_ceCSS1213LogicalX_notMem (p : ZMod 4) :
    phasePow p * ceCSS1213LogicalX ∉ ceCSS1213.toStabilizerCode.subgroup := by
  exact phasePow_mul_notMem_of_anticommute ceCSS1213LogicalZ_mem_normalizer
    ceCSS1213LogicalX_mul_ceCSS1213LogicalZ p

/-- No scalar phase multiple of `ceCSS1213LogicalZ` belongs to the stabilizer subgroup of
`ceCSS1213`. -/
theorem phasePow_mul_ceCSS1213LogicalZ_notMem (p : ZMod 4) :
    phasePow p * ceCSS1213LogicalZ ∉ ceCSS1213.toStabilizerCode.subgroup := by
  have hanti : ceCSS1213LogicalZ * ceCSS1213LogicalX =
      negOne * (ceCSS1213LogicalX * ceCSS1213LogicalZ) := by
    ext m
    · decide
    · simp [ceCSS1213LogicalX_def, ceCSS1213LogicalZ_def]
    · simp [ceCSS1213LogicalX_def, ceCSS1213LogicalZ_def]
  exact phasePow_mul_notMem_of_anticommute ceCSS1213LogicalX_mem_normalizer hanti p

end TwelveOneThreeCode

/-! ## The Steane `[[14, 1, 3]]` Code and the `[[14, 3, 3]]` `7`-CE CSS Code -/

section FourteenThreeThreeCode

/-- The three generator rows of the `[7, 3, 4]` binary simplex code (parity-check rows of the
`[7, 4, 3]` Hamming code). -/
def simplex73Gen : Fin 3 → Fin 7 → ZMod 2 :=
  ![![1, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 1, 1]]

/-- Definitional expansion of `simplex73Gen`. -/
lemma simplex73Gen_def :
    simplex73Gen =
      ![![1, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 1, 1]] := by rfl

/-- The `[7, 3, 4]` binary simplex linear code spanned by `simplex73Gen`. -/
def simplex73 : TauCeti.LinearCode (ZMod 2) (Fin 7) :=
  Submodule.span (ZMod 2) (Set.range simplex73Gen)

/-- Definitional expansion of `simplex73`. -/
lemma simplex73_def : simplex73 = Submodule.span (ZMod 2) (Set.range simplex73Gen) := by rfl

private lemma linearIndependent_simplex73Gen : LinearIndependent (ZMod 2) simplex73Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h3 := congrFun hc 3
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, simplex73Gen] at h0 h1 h3
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h3

private lemma finrank_simplex73 : Module.finrank (ZMod 2) simplex73 = 3 := by
  rw [simplex73_def, finrank_span_eq_card linearIndependent_simplex73Gen, Fintype.card_fin]

private lemma finrank_euclideanDual_simplex73 :
    Module.finrank (ZMod 2) (Submodule.euclideanDual simplex73) = 4 := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual simplex73
  rw [finrank_simplex73, Fintype.card_fin] at hsum
  omega

private lemma simplex73_decomp {x : Fin 7 → ZMod 2} (hx : x ∈ simplex73) :
    x = x 0 • simplex73Gen 0 + x 1 • simplex73Gen 1 + x 3 • simplex73Gen 2 := by
  rw [simplex73_def] at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i, rfl⟩
    fin_cases i <;> decide
  | zero => decide
  | add u v _ _ ihu ihv =>
    ext j
    have hu := congrFun ihu j
    have hv := congrFun ihv j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    linear_combination hu + hv
  | smul c u _ ihu =>
    ext j
    have hu := congrFun ihu j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
    linear_combination c * hu

private lemma eq_zero_or_hammingNorm_eq_four_of_mem_simplex73 {x : Fin 7 → ZMod 2}
    (hx : x ∈ simplex73) : x = 0 ∨ hammingNorm x = 4 := by
  have hdec := simplex73_decomp hx
  rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 3) with h3 | h3
  · left
    rw [hdec, h0, h1, h3]
    simp
  all_goals
    right
    rw [hdec, h0, h1, h3, hammingNorm]
    decide

private lemma simplex73_le_evenWeight :
    simplex73 ≤ Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 7 ↦ 1}) := by
  rw [simplex73_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_evenWeight_iff]
  fin_cases i <;> decide

private lemma simplex73_le_euclideanDual : simplex73 ≤ Submodule.euclideanDual simplex73 := by
  rw [simplex73_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
  rintro _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> decide

private def hammingCol (j : Fin 7) : Fin 3 → ZMod 2 := fun i ↦ simplex73Gen i j

private lemma hammingCol_ne_zero (j : Fin 7) : hammingCol j ≠ 0 := by
  intro h
  fin_cases j
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 2) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)

private lemma hammingCol_injective : Function.Injective hammingCol := by
  intro j k h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases j <;> fin_cases k <;> simp [hammingCol, simplex73Gen] at h0 h1 h2 ⊢

private lemma three_le_hammingNorm_of_mem_euclideanDual_simplex73 {z : Fin 7 → ZMod 2}
    (hz : z ∈ Submodule.euclideanDual simplex73) (hzne : z ≠ 0) : 3 ≤ hammingNorm z := by
  rw [simplex73_def, Submodule.mem_euclideanDual_span] at hz
  have hcol_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ z j ≠ 0), hammingCol j = 0 := by
    ext i
    rw [Finset.sum_apply, Pi.zero_apply]
    calc
      (∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ z j ≠ 0), hammingCol j i)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ z j ≠ 0), simplex73Gen i j * z j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hzj : z j ≠ 0 := (Finset.mem_filter.mp hj).2
            rcases zmod2_cases (z j) with h | h
            · exact absurd h hzj
            · rw [h, mul_one]; rfl
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ z j ≠ 0), simplex73Gen i j * z j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ ¬ z j ≠ 0),
              simplex73Gen i j * z j) := by
            have hrest : (∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ ¬ z j ≠ 0),
                simplex73Gen i j * z j) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rw [not_not.mp (Finset.mem_filter.mp hj).2, mul_zero]
            rw [hrest, add_zero]
      _ = ∑ j : Fin 7, simplex73Gen i j * z j :=
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 7 ↦ z j ≠ 0) _
      _ = 0 := hz ⟨i, rfl⟩
  by_contra hlt
  have hpos : hammingNorm z ≠ 0 := hammingNorm_ne_zero_iff.mpr hzne
  have hcases : hammingNorm z = 1 ∨ hammingNorm z = 2 := by omega
  rcases hcases with h1 | h2
  · rw [hammingNorm, Finset.card_eq_one] at h1
    rcases h1 with ⟨a, ha⟩
    rw [ha, Finset.sum_singleton] at hcol_sum
    exact hammingCol_ne_zero a hcol_sum
  · rw [hammingNorm, Finset.card_eq_two] at h2
    rcases h2 with ⟨a, b, hab, hab_eq⟩
    rw [hab_eq, Finset.sum_pair hab] at hcol_sum
    have heq : hammingCol a = hammingCol b := by
      ext i
      exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hcol_sum i)
    exact hab (hammingCol_injective heq)

private lemma mem_euclideanDual_simplex73_weight_three :
    (![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ZMod 2) ∈ Submodule.euclideanDual simplex73 ∧
      (![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ZMod 2) ∉ simplex73 ∧
      hammingNorm (![1, 1, 1, 0, 0, 0, 0] : Fin 7 → ZMod 2) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [simplex73_def, Submodule.mem_euclideanDual_span]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> decide
  · intro hmem
    rcases eq_zero_or_hammingNorm_eq_four_of_mem_simplex73 hmem with h0 | h4
    · exact absurd (congrFun h0 0) (by decide)
    · revert h4; rw [hammingNorm]; decide
  · rw [hammingNorm]; decide

/-- The `[[7, 1, 3]]` Steane CSS code with outer `[7, 4, 3]` Hamming code
`Submodule.euclideanDual simplex73`, inner `[7, 3, 4]` simplex code `simplex73`, and zero
shift. -/
def steaneBaseCSS713 : CSSCode 7 where
  C₁ := Submodule.euclideanDual simplex73
  C₂ := simplex73
  hsub := simplex73_le_euclideanDual
  shift := 0

/-- Outer code $C_1$ of `steaneBaseCSS713`. -/
@[simp] lemma steaneBaseCSS713_C1 :
    steaneBaseCSS713.C₁ = Submodule.euclideanDual simplex73 := by rfl

/-- Inner code $C_2$ of `steaneBaseCSS713`. -/
@[simp] lemma steaneBaseCSS713_C2 : steaneBaseCSS713.C₂ = simplex73 := by rfl

/-- Shift vector $\mathbf{y} = 0$ of `steaneBaseCSS713`. -/
@[simp] lemma steaneBaseCSS713_shift : steaneBaseCSS713.shift = 0 := by rfl

private lemma cssXDistance_steaneBaseCSS713 : steaneBaseCSS713.cssXDistance = 3 := by
  rw [cssXDistance_eq]
  set S : Set ℕ :=
    { d | ∃ x ∈ steaneBaseCSS713.C₁, x ∉ steaneBaseCSS713.C₂ ∧ hammingNorm x = d }
  have hmem : (3 : ℕ) ∈ S := ⟨![1, 1, 1, 0, 0, 0, 0], mem_euclideanDual_simplex73_weight_three⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ ?_)
  rintro d ⟨x, hx1, hx2, rfl⟩
  exact three_le_hammingNorm_of_mem_euclideanDual_simplex73 hx1
    (fun h0 ↦ hx2 (h0 ▸ steaneBaseCSS713.C₂.zero_mem))

private lemma cssZDistance_steaneBaseCSS713 : steaneBaseCSS713.cssZDistance = 3 := by
  rw [cssZDistance_eq]
  have hdual1 : Submodule.euclideanDual steaneBaseCSS713.C₁ = simplex73 := by
    rw [steaneBaseCSS713_C1, Submodule.euclideanDual_euclideanDual]
  set S : Set ℕ := { d | ∃ z ∈ Submodule.euclideanDual steaneBaseCSS713.C₂,
    z ∉ Submodule.euclideanDual steaneBaseCSS713.C₁ ∧ hammingNorm z = d }
  have hmem : (3 : ℕ) ∈ S := by
    refine ⟨![1, 1, 1, 0, 0, 0, 0], mem_euclideanDual_simplex73_weight_three.1, ?_,
      mem_euclideanDual_simplex73_weight_three.2.2⟩
    rw [hdual1]; exact mem_euclideanDual_simplex73_weight_three.2.1
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ ?_)
  rintro d ⟨z, hz2, hz1, rfl⟩
  exact three_le_hammingNorm_of_mem_euclideanDual_simplex73 hz2
    (fun h0 ↦ hz1 (h0 ▸ (Submodule.euclideanDual steaneBaseCSS713.C₁).zero_mem))

/-- The Steane code `steaneBaseCSS713` is a `[[7, 1, 3]]` CSS stabilizer code. -/
theorem hasParams_steaneBaseCSS713 : steaneBaseCSS713.HasParams 1 3 := by
  rw [CSSCode.hasParams_iff, steaneBaseCSS713_C1, steaneBaseCSS713_C2,
    finrank_simplex73, finrank_euclideanDual_simplex73, CSSCode.cssDistance_def,
    cssXDistance_steaneBaseCSS713, cssZDistance_steaneBaseCSS713, min_self]
  exact ⟨rfl, rfl⟩

/-- The `[[14, 1, 3]]` `7`-CE CSS code obtained by dual-rail concatenation of the `[[7, 1, 3]]`
Steane CSS code `steaneBaseCSS713`. -/
def ceCSS1413 : CSSCode 14 := dualRailCSS steaneBaseCSS713

/-- Definitional expansion of `ceCSS1413` as `dualRailCSS steaneBaseCSS713`. -/
lemma ceCSS1413_def : ceCSS1413 = dualRailCSS steaneBaseCSS713 := by rfl

/-- `ceCSS1413` is a `7`-constant-excitation CSS stabilizer code. -/
theorem isCECSSCode_ceCSS1413 : IsCECSSCode 7 ceCSS1413 := by
  rw [ceCSS1413_def]
  exact isCECSSCode_dualRailCSS steaneBaseCSS713

/-- Dual-rail concatenation of `steaneBaseCSS713` yields a `[[14, 1, 3]]` CSS stabilizer code. -/
theorem hasParams_ceCSS1413 : ceCSS1413.HasParams 1 3 := by
  rw [CSSCode.hasParams_iff]
  have hc1 : Module.finrank (ZMod 2) ceCSS1413.C₁ =
      Module.finrank (ZMod 2) steaneBaseCSS713.C₁ := by
    rw [ceCSS1413_def]; exact finrank_C1_dualRailCSS steaneBaseCSS713
  have hc2 : Module.finrank (ZMod 2) ceCSS1413.C₂ =
      Module.finrank (ZMod 2) steaneBaseCSS713.C₂ := by
    rw [ceCSS1413_def]; exact finrank_C2_dualRailCSS steaneBaseCSS713
  have hd : ceCSS1413.cssDistance = 3 := by
    rw [CSSCode.cssDistance_def, ceCSS1413_def, cssXDistance_dualRailCSS,
      cssZDistance_dualRailCSS, cssXDistance_steaneBaseCSS713, cssZDistance_steaneBaseCSS713]
    decide
  rw [hc1, hc2, steaneBaseCSS713_C1, steaneBaseCSS713_C2, finrank_simplex73,
    finrank_euclideanDual_simplex73, hd]
  exact ⟨rfl, rfl⟩

/-- `dualRailCSS steaneBaseCSS713` is a `[[14, 1, 3]]` `7`-CE CSS stabilizer code. -/
theorem hasParams_dualRailCSS_steaneBaseCSS713 :
    (dualRailCSS steaneBaseCSS713).HasParams 1 3 ∧
      IsCECSSCode 7 (dualRailCSS steaneBaseCSS713) := by
  rw [← ceCSS1413_def]
  exact ⟨hasParams_ceCSS1413, isCECSSCode_ceCSS1413⟩

/-- Seven-qubit `[[7, 3, 2]]` CSS base code with `[7, 6, 2]` even-weight outer code $C_1$,
`[7, 3, 4]` simplex inner code $C_2$, and zero shift vector. -/
def baseCSS73 : CSSCode 7 where
  C₁ := Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 7 ↦ 1})
  C₂ := simplex73
  hsub := simplex73_le_evenWeight
  shift := 0

/-- Outer code $C_1$ of `baseCSS73`. -/
@[simp] lemma baseCSS73_C1 :
    baseCSS73.C₁ =
      Submodule.euclideanDual (Submodule.span (ZMod 2) {fun _ : Fin 7 ↦ 1}) := by rfl

/-- Inner code $C_2$ of `baseCSS73`. -/
@[simp] lemma baseCSS73_C2 : baseCSS73.C₂ = simplex73 := by rfl

/-- Shift vector $\mathbf{y} = 0$ of `baseCSS73`. -/
@[simp] lemma baseCSS73_shift : baseCSS73.shift = 0 := by rfl

/-- The CSS $X$-distance of `baseCSS73` equals $2$. -/
theorem cssXDistance_baseCSS73 : baseCSS73.cssXDistance = 2 := by
  rw [cssXDistance_eq]
  set S : Set ℕ := { d | ∃ x ∈ baseCSS73.C₁, x ∉ baseCSS73.C₂ ∧ hammingNorm x = d }
  have hmem : (2 : ℕ) ∈ S := by
    refine ⟨![1, 1, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
    · rw [baseCSS73_C1, mem_evenWeight_iff]; decide
    · rw [baseCSS73_C2]
      intro hx
      rcases eq_zero_or_hammingNorm_eq_four_of_mem_simplex73 hx with h0 | h4
      · exact absurd (congrFun h0 0) (by decide)
      · revert h4; rw [hammingNorm]; decide
    · rw [hammingNorm]; decide
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro d ⟨x, hx1, hx2, rfl⟩
  rw [baseCSS73_C1, mem_evenWeight_iff] at hx1
  exact two_le_hammingNorm_of_sum_eq_zero_of_ne_zero hx1
    (fun h0 ↦ hx2 (h0 ▸ baseCSS73.C₂.zero_mem))

/-- The CSS $Z$-distance of `baseCSS73` equals $3$. -/
theorem cssZDistance_baseCSS73 : baseCSS73.cssZDistance = 3 := by
  rw [cssZDistance_eq]
  have hdual1 : Submodule.euclideanDual baseCSS73.C₁ =
      Submodule.span (ZMod 2) {fun _ : Fin 7 ↦ 1} := by
    rw [baseCSS73_C1, Submodule.euclideanDual_euclideanDual]
  set S : Set ℕ := { d | ∃ z ∈ Submodule.euclideanDual baseCSS73.C₂,
    z ∉ Submodule.euclideanDual baseCSS73.C₁ ∧ hammingNorm z = d }
  have hmem : (3 : ℕ) ∈ S := by
    refine ⟨![1, 1, 1, 0, 0, 0, 0], mem_euclideanDual_simplex73_weight_three.1, ?_,
      mem_euclideanDual_simplex73_weight_three.2.2⟩
    rw [hdual1, mem_span_allOnes_iff]
    rintro (h0 | h1)
    · exact absurd (congrFun h0 0) (by decide)
    · exact absurd (congrFun h1 3) (by decide)
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨3, hmem⟩ ?_)
  rintro d ⟨z, hz2, hz1, rfl⟩
  exact three_le_hammingNorm_of_mem_euclideanDual_simplex73 hz2
    (fun h0 ↦ hz1 (h0 ▸ (Submodule.euclideanDual baseCSS73.C₁).zero_mem))

/-- `baseCSS73` is a `[[7, 3, 2]]` CSS stabilizer code. -/
theorem hasParams_baseCSS73 : baseCSS73.HasParams 3 2 := by
  rw [CSSCode.hasParams_iff, baseCSS73_C1, finrank_evenWeight, baseCSS73_C2, finrank_simplex73,
    CSSCode.cssDistance_def, cssXDistance_baseCSS73, cssZDistance_baseCSS73]
  exact ⟨rfl, by decide⟩

/-- The `[[14, 3, 3]]` `7`-CE CSS stabilizer code obtained by dual-rail concatenation of
`baseCSS73`. -/
def ceCSS1433 : CSSCode 14 := dualRailCSS baseCSS73

/-- Definitional expansion of `ceCSS1433` as `dualRailCSS baseCSS73`. -/
lemma ceCSS1433_def : ceCSS1433 = dualRailCSS baseCSS73 := by rfl

/-- `ceCSS1433` is a `7`-constant-excitation CSS stabilizer code. -/
theorem isCECSSCode_ceCSS1433 : IsCECSSCode 7 ceCSS1433 := by
  rw [ceCSS1433_def]
  exact isCECSSCode_dualRailCSS baseCSS73

/-- The CSS $X$-distance of `ceCSS1433` equals $4$. -/
theorem cssXDistance_ceCSS1433 : ceCSS1433.cssXDistance = 4 := by
  rw [ceCSS1433_def, cssXDistance_dualRailCSS, cssXDistance_baseCSS73]

/-- The CSS $Z$-distance of `ceCSS1433` equals $3$. -/
theorem cssZDistance_ceCSS1433 : ceCSS1433.cssZDistance = 3 := by
  rw [ceCSS1433_def, cssZDistance_dualRailCSS, cssZDistance_baseCSS73]

/-- The CSS minimum distance of `ceCSS1433` equals $3$. -/
theorem cssDistance_ceCSS1433 : ceCSS1433.cssDistance = 3 := by
  rw [CSSCode.cssDistance_def, cssXDistance_ceCSS1433, cssZDistance_ceCSS1433]
  decide

/-- The stabilizer minimum distance of `ceCSS1433` equals $3$. -/
theorem stabilizerDistance_ceCSS1433 : ceCSS1433.toStabilizerCode.stabilizerDistance = 3 := by
  rw [CSSCode.stabilizerDistance_toStabilizerCode, cssDistance_ceCSS1433]

/-- `ceCSS1433` is a `[[14, 3, 3]]` CSS stabilizer code. -/
theorem hasParams_ceCSS1433 : ceCSS1433.HasParams 3 3 := by
  rw [CSSCode.hasParams_iff]
  have hc1 : Module.finrank (ZMod 2) ceCSS1433.C₁ = Module.finrank (ZMod 2) baseCSS73.C₁ := by
    rw [ceCSS1433_def]; exact finrank_C1_dualRailCSS baseCSS73
  have hc2 : Module.finrank (ZMod 2) ceCSS1433.C₂ = Module.finrank (ZMod 2) baseCSS73.C₂ := by
    rw [ceCSS1433_def]; exact finrank_C2_dualRailCSS baseCSS73
  rw [hc1, hc2, baseCSS73_C1, finrank_evenWeight, baseCSS73_C2, finrank_simplex73,
    cssDistance_ceCSS1433]
  exact ⟨rfl, rfl⟩

/-- Explicit `11`-element stabilizer generator family $g_1, \dots, g_{11}$ for `ceCSS1433`
consisting of three weight-$8$ $X$ generators, the weight-$7$ even-site $Z$ generator, and seven
dual-rail pair generators $-Z_{2j} Z_{2j+1}$. -/
def ceCSS1433Gen : Fin 11 → PauliOp 14 :=
  ![pauliX 0 * pauliX 1 * pauliX 4 * pauliX 5 * pauliX 8 * pauliX 9 * pauliX 12 * pauliX 13,
    pauliX 2 * pauliX 3 * pauliX 4 * pauliX 5 * pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13,
    pauliX 6 * pauliX 7 * pauliX 8 * pauliX 9 * pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13,
    pauliZ 0 * pauliZ 2 * pauliZ 4 * pauliZ 6 * pauliZ 8 * pauliZ 10 * pauliZ 12,
    negOne * (pauliZ 0 * pauliZ 1),
    negOne * (pauliZ 2 * pauliZ 3),
    negOne * (pauliZ 4 * pauliZ 5),
    negOne * (pauliZ 6 * pauliZ 7),
    negOne * (pauliZ 8 * pauliZ 9),
    negOne * (pauliZ 10 * pauliZ 11),
    negOne * (pauliZ 12 * pauliZ 13)]

/-- Definitional expansion of `ceCSS1433Gen`. -/
lemma ceCSS1433Gen_def :
    ceCSS1433Gen =
      ![pauliX 0 * pauliX 1 * pauliX 4 * pauliX 5 *
          pauliX 8 * pauliX 9 * pauliX 12 * pauliX 13,
        pauliX 2 * pauliX 3 * pauliX 4 * pauliX 5 *
          pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13,
        pauliX 6 * pauliX 7 * pauliX 8 * pauliX 9 *
          pauliX 10 * pauliX 11 * pauliX 12 * pauliX 13,
        pauliZ 0 * pauliZ 2 * pauliZ 4 * pauliZ 6 * pauliZ 8 * pauliZ 10 * pauliZ 12,
        negOne * (pauliZ 0 * pauliZ 1),
        negOne * (pauliZ 2 * pauliZ 3),
        negOne * (pauliZ 4 * pauliZ 5),
        negOne * (pauliZ 6 * pauliZ 7),
        negOne * (pauliZ 8 * pauliZ 9),
        negOne * (pauliZ 10 * pauliZ 11),
        negOne * (pauliZ 12 * pauliZ 13)] := by rfl

/-- The `11` explicit table generators `ceCSS1433Gen` generate the full stabilizer subgroup of
`ceCSS1433`. -/
theorem closure_range_ceCSS1433Gen :
    Subgroup.closure (Set.range ceCSS1433Gen) = ceCSS1433.toStabilizerCode.subgroup := by
  rw [ceCSS1433_def]
  refine dualRailCSS_subgroup_eq_closure baseCSS73 simplex73Gen ceCSS1433Gen
    baseCSS73_shift baseCSS73_C2 ?_ ?_ ?_ ?_
  · rw [baseCSS73_C1, Submodule.euclideanDual_euclideanDual]
  · intro i
    fin_cases i <;>
      · dsimp only
        ext m
        · rw [dualRailTau_phase, pauliXVec_phase]; decide
        · rw [dualRailTau_xVec, pauliXVec_xVec, zmod2ToBool_apply]
          revert m; decide
        · rw [dualRailTau_zVec, pauliXVec_zVec, Bool.and_false]
          revert m; decide
  · ext m
    · rw [dualRailTau_phase, shiftedPauliZVec_phase]; decide
    · rw [dualRailTau_xVec, shiftedPauliZVec_xVec]; revert m; decide
    · rw [dualRailTau_zVec, shiftedPauliZVec_zVec, zmod2ToBool_apply]
      revert m; decide
  · intro j
    fin_cases j <;>
      · dsimp only
        ext m
        · rw [dualRailPairZ_phase]; decide
        · rw [dualRailPairZ_xVec]; revert m; decide
        · rw [dualRailPairZ_zVec]; revert m; decide

end FourteenThreeThreeCode

/-! ## Existence Summary and Degenerate CSS Distance Verification -/

section SummaryAndDegeneracy

/-- Existence of both a `[[12, 1, 3]]` constant-excitation CSS code and a `[[14, 3, 3]]`
constant-excitation CSS code. -/
theorem exists_twelve_one_three_and_fourteen_three_three_ce_css :
    (∃ w₁, ∃ C₁₂ : CSSCode 12, IsCECSSCode w₁ C₁₂ ∧ C₁₂.HasParams 1 3) ∧
      (∃ w₂, ∃ C₁₄ : CSSCode 14, IsCECSSCode w₂ C₁₄ ∧ C₁₄.HasParams 3 3) := by
  exact ⟨⟨6, ceCSS1213, isCECSSCode_ceCSS1213, hasParams_ceCSS1213⟩,
    ⟨7, ceCSS1433, isCECSSCode_ceCSS1433, hasParams_ceCSS1433⟩⟩

/-- Classical minimum Hamming distance of $C_2^\perp$ for `ceCSS1213` equals $2$, strictly
smaller than its quantum CSS distance $3$ due to weight-$2$ pair stabilizers in $C_1^\perp$. -/
theorem hammingMinDist_euclideanDual_C2_ceCSS1213 :
    Set.hammingMinDist (Submodule.euclideanDual ceCSS1213.C₂ : Set (Fin 12 → ZMod 2)) = 2 := by
  rw [ceCSS1213_def]
  refine hammingMinDist_euclideanDual_dualRailCSS_C2 baseCSS612 fun j ↦ ?_
  fin_cases j
  · exact ⟨base6XGen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩
  · exact ⟨base6XGen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩
  · exact ⟨base6XGen 1, Submodule.subset_span ⟨1, rfl⟩, by decide⟩
  · exact ⟨base6XGen 2, Submodule.subset_span ⟨2, rfl⟩, by decide⟩
  · exact ⟨base6XGen 2, Submodule.subset_span ⟨2, rfl⟩, by decide⟩
  · exact ⟨base6XGen 3, Submodule.subset_span ⟨3, rfl⟩, by decide⟩

/-- Classical minimum Hamming distance of $C_2^\perp$ for `ceCSS1433` equals $2$, strictly
smaller than its quantum CSS distance $3$ due to weight-$2$ pair stabilizers in $C_1^\perp$. -/
theorem hammingMinDist_euclideanDual_C2_ceCSS1433 :
    Set.hammingMinDist (Submodule.euclideanDual ceCSS1433.C₂ : Set (Fin 14 → ZMod 2)) = 2 := by
  rw [ceCSS1433_def]
  refine hammingMinDist_euclideanDual_dualRailCSS_C2 baseCSS73 fun j ↦ ?_
  fin_cases j
  · exact ⟨simplex73Gen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 1, Submodule.subset_span ⟨1, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 2, Submodule.subset_span ⟨2, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 1, Submodule.subset_span ⟨1, rfl⟩, by decide⟩
  · exact ⟨simplex73Gen 0, Submodule.subset_span ⟨0, rfl⟩, by decide⟩

/-- Both `ceCSS1213` and `ceCSS1433` are genuinely degenerate distance-$3$ CSS codes: in each
case $\mathrm{wt}_{\min}(C_2^\perp) = 2$ while the CSS minimum distance equals $3$. -/
theorem ceCSS1213_and_ceCSS1433_degenerate :
    Set.hammingMinDist (Submodule.euclideanDual ceCSS1213.C₂ : Set (Fin 12 → ZMod 2)) = 2 ∧
      ceCSS1213.cssDistance = 3 ∧
      Set.hammingMinDist (Submodule.euclideanDual ceCSS1433.C₂ : Set (Fin 14 → ZMod 2)) = 2 ∧
      ceCSS1433.cssDistance = 3 := by
  exact ⟨hammingMinDist_euclideanDual_C2_ceCSS1213, cssDistance_ceCSS1213,
    hammingMinDist_euclideanDual_C2_ceCSS1433, cssDistance_ceCSS1433⟩

end SummaryAndDegeneracy

end Papers.arxiv_2507_10395

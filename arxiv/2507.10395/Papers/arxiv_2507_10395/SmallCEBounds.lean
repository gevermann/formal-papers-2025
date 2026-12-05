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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Small Constant-Excitation CSS Codes and Nonexistence Bounds

Formalization of the smallest distance-2 constant-excitation CSS code and the nonexistence
theorems for small distance-3 and distance-4 constant-excitation CSS codes:
1. Construction of the `[[4, 1, 2]]` 2-CE CSS code `ceCSS412` by dual-rail concatenation of
   the 2-qubit Bell base code `bellBaseCSS`, with exact parameters, stabilizer generators
   ($XXXX$, $-ZZII$, $-IIZZ$), and anticommuting logical operators ($\bar{X} = XXII$,
   $\bar{Z} = IZZI$).
2. Constant-weight binary code theory ($A(n, d, w)$ parity invariance, Johnson recurrence,
   complement symmetry, $A(8, 4, w) \le 14$, $A(9, 4, w) \le 18$), sphere-packing bounds for
   lengths $8$ and $9$, and an unconditional atom-balance proof of nonexistence for $n \le 9$
   at CSS distance $\ge 3$ and $n \le 7$ at CSS distance $\ge 4$ (covering both non-degenerate
   and degenerate CSS codes).
3. Nonexistence of `[[10, 1, 3]]` dual-rail concatenated 5-CE CSS codes, together with the
   classical $[5, 3]$ even-weight subcode dual-distance obstruction.

## Main declarations

- `bellBaseCSS`, `ceCSS412`, `isCECSSCode_ceCSS412`, `hasParams_ceCSS412`: the `[[4, 1, 2]]`
  2-CE CSS code and its exact parameters.
- `IsConstantWeightCode`, `maxConstantWeightCard`, `hammingDist_even_of_hammingNorm_eq`,
  `maxConstantWeightCard_odd_eq_succ`, `maxConstantWeightCard_johnson_succ`,
  `maxConstantWeightCard_eight_four_le`, `maxConstantWeightCard_nine_four_le`,
  `exists_nonzero_hammingNorm_le_two_of_card_ge_64`: constant-weight code bounds and sphere
  packing for lengths $8$ and $9$.
- `no_ce_css_le_nine_dist_three`, `no_ce_css_hasParams_one_three_of_le_nine`,
  `no_ce_css_le_seven_dist_four`: unconditional nonexistence of CE CSS codes of length
  $n \le 9$ with distance $\ge 3$ and length $n \le 7$ with distance $\ge 4$.
- `no_five_three_even_with_dual_dist_three`, `no_ten_one_three_dualRail_ce_css`,
  `no_ten_one_three_dualRail_ce_css_hasParams`: nonexistence of $[[10, 1, 3]]$ dual-rail
  concatenated CE CSS codes.

## Source correspondence

- `arXiv:2507.10395v2`, Section IV (Lemma 4 `\label{non-existence of 8,9 CE CSS}`, Lemma 5
  `\label{non-existence-10CE}`) and Appendix (`\label{app:CE_codes}`, proofs of Lemma 4 and
  Lemma 5, including the length-$7$ distance-$4$ bound).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_10395

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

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

private lemma pauliZVec_phase {n : ℕ} (h : Fin n → ZMod 2) : (pauliZVec h).phase = 0 := by rfl
private lemma pauliZVec_xVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).xVec j = false := by rfl
private lemma pauliZVec_zVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).zVec j = zmod2ToBool n h j := by rfl

private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := by rfl
private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := by rfl

private lemma exists_dual_diff_of_lt {n : ℕ}
    {D₁ D₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hlt : D₁ < D₂) :
    ∃ z ∈ Submodule.euclideanDual D₁, z ∉ Submodule.euclideanDual D₂ := by
  have hle : Submodule.euclideanDual D₂ ≤ Submodule.euclideanDual D₁ := fun z hz ↦
    Submodule.mem_euclideanDual.mpr fun x hx ↦ Submodule.mem_euclideanDual.mp hz x (hlt.le hx)
  have hlt_dual : Submodule.euclideanDual D₂ < Submodule.euclideanDual D₁ :=
    lt_of_le_of_ne hle fun heq ↦ hlt.ne <| by
      rw [← Submodule.euclideanDual_euclideanDual D₁,
        ← Submodule.euclideanDual_euclideanDual D₂, heq]
  exact IsConcreteLE.exists_of_lt hlt_dual

section CE412Code

/-- Two-qubit base CSS code with $C_1 = \mathbb{F}_2^2$, $C_2 = \langle 11 \rangle$, and
zero shift vector, whose dual-rail concatenation yields the `[[4, 1, 2]]` 2-CE CSS code. -/
def bellBaseCSS : CSSCode 2 where
  C₁ := ⊤
  C₂ := Submodule.span (ZMod 2) {fun _ : Fin 2 ↦ 1}
  hsub := le_top
  shift := 0

/-- Definitional expansion of `bellBaseCSS`. -/
lemma bellBaseCSS_def :
    bellBaseCSS =
      { C₁ := ⊤
        C₂ := Submodule.span (ZMod 2) {fun _ : Fin 2 ↦ 1}
        hsub := le_top
        shift := 0 } := by rfl

/-- Outer code $C_1 = \mathbb{F}_2^2$ of `bellBaseCSS`. -/
@[simp, grind =] lemma bellBaseCSS_C1 : bellBaseCSS.C₁ = ⊤ := by rfl

/-- Inner code $C_2 = \langle 11 \rangle$ of `bellBaseCSS`. -/
@[simp, grind =] lemma bellBaseCSS_C2 :
    bellBaseCSS.C₂ = Submodule.span (ZMod 2) {fun _ : Fin 2 ↦ 1} := by rfl

/-- Shift vector $\mathbf{y} = 0$ of `bellBaseCSS`. -/
@[simp, grind =] lemma bellBaseCSS_shift : bellBaseCSS.shift = 0 := by rfl

/-- The `[[4, 1, 2]]` 2-CE CSS stabilizer code obtained by dual-rail concatenation of
`bellBaseCSS`. -/
def ceCSS412 : CSSCode 4 := dualRailCSS bellBaseCSS

/-- Definitional expansion of `ceCSS412`. -/
lemma ceCSS412_def : ceCSS412 = dualRailCSS bellBaseCSS := by rfl

/-- `ceCSS412` is a `2`-constant-excitation CSS stabilizer code. -/
theorem isCECSSCode_ceCSS412 : IsCECSSCode 2 ceCSS412 := by
  rw [ceCSS412_def]
  exact isCECSSCode_dualRailCSS bellBaseCSS

private lemma mem_bellBaseCSS_C2_iff (x : Fin 2 → ZMod 2) :
    x ∈ bellBaseCSS.C₂ ↔ x 0 = x 1 := by
  rw [bellBaseCSS_C2, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun h ↦ ⟨x 0, by ext j; fin_cases j <;> simp [h]⟩⟩

private lemma mem_euclideanDual_bellBaseCSS_C2_iff (z : Fin 2 → ZMod 2) :
    z ∈ Submodule.euclideanDual bellBaseCSS.C₂ ↔ z 0 = z 1 := by
  rw [Submodule.mem_euclideanDual]
  constructor
  · intro hz
    have h1 := hz (fun _ ↦ 1) ((mem_bellBaseCSS_C2_iff _).mpr rfl)
    simp only [dotProduct, Fin.sum_univ_two, one_mul] at h1
    rcases zmod2_cases (z 0) with h0 | h0 <;> rcases zmod2_cases (z 1) with h2 | h2 <;>
      simp [h0, h2] at h1 ⊢
  · intro h x hx
    rw [mem_bellBaseCSS_C2_iff] at hx
    simp only [dotProduct, Fin.sum_univ_two, hx, h]
    rcases zmod2_cases (x 1) with h1 | h1 <;> rcases zmod2_cases (z 1) with h2 | h2 <;>
      · rw [h1, h2]; decide

private lemma bellBaseCSS_cssXDistance : bellBaseCSS.cssXDistance = 1 := by
  rw [cssXDistance_eq]
  set S : Set ℕ := { d | ∃ x ∈ bellBaseCSS.C₁, x ∉ bellBaseCSS.C₂ ∧ hammingNorm x = d }
  have h1 : (1 : ℕ) ∈ S := by
    refine ⟨![1, 0], Submodule.mem_top, ?_, ?_⟩
    · rw [mem_bellBaseCSS_C2_iff]; decide
    · rw [hammingNorm, Finset.card_filter, Fin.sum_univ_two]; decide
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ ?_)
  rintro d ⟨x, _, hx2, rfl⟩
  by_contra hlt
  have h0 : hammingNorm x = 0 := by omega
  rw [hammingNorm_eq_zero] at h0
  exact hx2 (h0 ▸ bellBaseCSS.C₂.zero_mem)

private lemma bellBaseCSS_cssZDistance : bellBaseCSS.cssZDistance = 2 := by
  rw [cssZDistance_eq]
  set S : Set ℕ :=
    { d | ∃ z ∈ Submodule.euclideanDual bellBaseCSS.C₂,
      z ∉ Submodule.euclideanDual bellBaseCSS.C₁ ∧ hammingNorm z = d }
  have h2 : (2 : ℕ) ∈ S := by
    refine ⟨fun _ ↦ 1, (mem_euclideanDual_bellBaseCSS_C2_iff _).mpr rfl, ?_, ?_⟩
    · rw [bellBaseCSS_C1, Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot]
      exact fun h0 ↦ absurd (congrFun h0 0) (by decide)
    · rw [hammingNorm, Finset.card_filter, Fin.sum_univ_two]; decide
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro d ⟨z, hz2, hz1, rfl⟩
  rw [mem_euclideanDual_bellBaseCSS_C2_iff] at hz2
  rw [bellBaseCSS_C1, Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at hz1
  have hne : z 0 ≠ 0 := fun hz0 ↦ hz1 (by ext j; fin_cases j <;> simp [hz0, ← hz2])
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_two]
  simp [hne, ← hz2]

/-- The CSS $X$-distance of `ceCSS412` equals $2$. -/
theorem ceCSS412_cssXDistance : ceCSS412.cssXDistance = 2 := by
  rw [ceCSS412_def, cssXDistance_dualRailCSS, bellBaseCSS_cssXDistance]

/-- The CSS $Z$-distance of `ceCSS412` equals $2$. -/
theorem ceCSS412_cssZDistance : ceCSS412.cssZDistance = 2 := by
  rw [ceCSS412_def, cssZDistance_dualRailCSS, bellBaseCSS_cssZDistance]

/-- The CSS minimum distance of `ceCSS412` equals $2$. -/
theorem ceCSS412_cssDistance : ceCSS412.cssDistance = 2 := by
  rw [CSSCode.cssDistance_def, ceCSS412_cssXDistance, ceCSS412_cssZDistance]
  exact min_self 2

/-- The stabilizer minimum distance of `ceCSS412` equals $2$. -/
theorem ceCSS412_stabilizerDistance : ceCSS412.toStabilizerCode.stabilizerDistance = 2 := by
  rw [CSSCode.stabilizerDistance_toStabilizerCode, ceCSS412_cssDistance]

/-- `ceCSS412` is a valid `[[4, 1, 2]]` CSS stabilizer code. -/
theorem hasParams_ceCSS412 : ceCSS412.HasParams 1 2 := by
  rw [CSSCode.hasParams_iff]
  have hc1 : Module.finrank (ZMod 2) ceCSS412.C₁ = Module.finrank (ZMod 2) bellBaseCSS.C₁ :=
    finrank_C1_dualRailCSS bellBaseCSS
  have hc2 : Module.finrank (ZMod 2) ceCSS412.C₂ = Module.finrank (ZMod 2) bellBaseCSS.C₂ :=
    finrank_C2_dualRailCSS bellBaseCSS
  have h1 : Module.finrank (ZMod 2) bellBaseCSS.C₁ = 2 := by
    rw [bellBaseCSS_C1, finrank_top, Module.finrank_fin_fun]
  have h2 : Module.finrank (ZMod 2) bellBaseCSS.C₂ = 1 := by
    rw [bellBaseCSS_C2, finrank_span_singleton]
    exact fun h0 ↦ absurd (congrFun h0 0) (by decide)
  rw [hc1, hc2, h1, h2, ceCSS412_cssDistance]
  exact ⟨rfl, rfl⟩

private lemma dupVec_fin4_apply (v : Fin 2 → ZMod 2) (m : Fin 4) :
    dupVec v m = v ⟨m.1 / 2, by omega⟩ := dupVec_apply v m

/-- The transversal $X$ operator $XXXX$ belongs to the stabilizer subgroup of `ceCSS412`. -/
theorem pauliXVec_allOnes_mem_ceCSS412 :
    pauliXVec (fun _ : Fin 4 ↦ 1) ∈ ceCSS412.toStabilizerCode.subgroup := by
  rw [ceCSS412_def, CSSCode.mem_toStabilizerCode_iff]
  refine ⟨fun _ ↦ 1, ?_, 0, (Submodule.euclideanDual _).zero_mem, by simp⟩
  rw [dualRailCSS_C2, Submodule.mem_map]
  refine ⟨fun _ ↦ 1, (mem_bellBaseCSS_C2_iff _).mpr rfl, ?_⟩
  ext j
  exact dupVec_fin4_apply (fun _ : Fin 2 ↦ (1 : ZMod 2)) j

/-- The pair stabilizer $-ZZII$ belongs to the stabilizer subgroup of `ceCSS412`. -/
theorem dualRailPairZ_zero_mem_ceCSS412 :
    dualRailPairZ (0 : Fin 2) ∈ ceCSS412.toStabilizerCode.subgroup := by
  rw [ceCSS412_def, dualRailCSS_toStabilizerCode]
  exact dualRailPairZ_mem_dualRailStabilizer bellBaseCSS.toStabilizerCode 0

/-- The pair stabilizer $-IIZZ$ belongs to the stabilizer subgroup of `ceCSS412`. -/
theorem dualRailPairZ_one_mem_ceCSS412 :
    dualRailPairZ (1 : Fin 2) ∈ ceCSS412.toStabilizerCode.subgroup := by
  rw [ceCSS412_def, dualRailCSS_toStabilizerCode]
  exact dualRailPairZ_mem_dualRailStabilizer bellBaseCSS.toStabilizerCode 1

private lemma ceCSS412_logicalX_eq_pauliXVec :
    pauliX (0 : Fin 4) * pauliX 1 = pauliXVec ![1, 1, 0, 0] := by
  ext j
  · simp [pauliXVec_phase]
  · simp only [mul_xVec, pauliX_xVec, pauliXVec_xVec, zmod2ToBool_apply]; fin_cases j <;> decide
  · simp [pauliXVec_zVec]

private lemma ceCSS412_logicalZ_eq_pauliZVec :
    pauliZ (1 : Fin 4) * pauliZ 2 = pauliZVec ![0, 1, 1, 0] := by
  ext j
  · simp [pauliZVec_phase]
  · simp [pauliZVec_xVec]
  · simp only [mul_zVec, pauliZ_zVec, pauliZVec_zVec, zmod2ToBool_apply]; fin_cases j <;> decide

private lemma commute_norm_iff {n : ℕ} (S : StabilizerCode n) (g : PauliOp n) :
    (∀ s ∈ S.subgroup, Commute g s) ↔ g ∈ S.normalizer := by
  rw [S.mem_normalizer_iff]
  constructor
  · intro h s hs; rw [(h s hs).eq, mul_inv_cancel_right]; exact hs
  · intro h s hs
    rcases PauliOp.commute_or_anticommute g s with hcomm | hanti
    · exact hcomm
    · exfalso; apply S.negOne_notMem
      have h1 : g * s * g⁻¹ = negOne * s := by
        rw [hanti, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have h2 : (negOne * s) * s⁻¹ = negOne := mul_inv_cancel_right negOne s
      exact h2 ▸ S.subgroup.mul_mem (h1 ▸ h s hs) (S.subgroup.inv_mem hs)

/-- The logical-$X$ operator $\bar{X} = XXII$ commutes with every stabilizer of `ceCSS412`. -/
theorem commute_ceCSS412LogicalX_subgroup :
    ∀ s ∈ ceCSS412.toStabilizerCode.subgroup, Commute (pauliX (0 : Fin 4) * pauliX 1) s := by
  rw [ceCSS412_logicalX_eq_pauliXVec, commute_norm_iff, ceCSS412_def,
    dualRailCSS_toStabilizerCode, mem_dualRailStabilizer_normalizer_iff]
  refine ⟨pauliX (0 : Fin 2), ?_, fun _ ↦ false, ?_⟩
  · rw [← commute_norm_iff]
    intro s hs
    rw [CSSCode.mem_toStabilizerCode_iff] at hs
    rcases hs with ⟨a, _, h, hh, rfl⟩
    rw [bellBaseCSS_C1, Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at hh
    subst hh
    rw [shiftedPauliZVec_zero, mul_one, PauliOp.commute_iff]
    simp [pauliXVec_xVec, pauliXVec_zVec]
  · rw [dualRailPairZProd_false, mul_one, dualRailTau_pauliX]
    ext j
    · simp [pauliXVec_phase]
    · simp only [mul_xVec, pauliX_xVec, pauliXVec_xVec, zmod2ToBool_apply]
      fin_cases j <;> simp [Fin.ext_iff, evenIdx_val, oddIdx_val]
    · simp [pauliXVec_zVec]

/-- No scalar phase multiple of $\bar{X} = XXII$ lies in the stabilizer subgroup of `ceCSS412`. -/
theorem phasePow_mul_ceCSS412LogicalX_notMem (α : ZMod 4) :
    phasePow α * (pauliX (0 : Fin 4) * pauliX 1) ∉ ceCSS412.toStabilizerCode.subgroup := by
  rw [ceCSS412_logicalX_eq_pauliXVec, CSSCode.mem_toStabilizerCode_iff]
  rintro ⟨a, ha, h, _, heq⟩
  rw [ceCSS412_def, dualRailCSS_C2, Submodule.mem_map] at ha
  rcases ha with ⟨b, hb, hba⟩
  have hba' : a = ![b 0, b 0, b 1, b 1] := by
    rw [← hba]; ext j; have hj := dupVec_apply b j; fin_cases j <;> exact hj
  rw [hba'] at heq
  rw [mem_bellBaseCSS_C2_iff] at hb
  have hx0 := congrArg (fun op : PauliOp 4 ↦ op.xVec 0) heq
  have hx2 := congrArg (fun op : PauliOp 4 ↦ op.xVec 2) heq
  simp only [mul_xVec, phasePow_xVec, Bool.false_xor, pauliXVec_xVec,
    shiftedPauliZVec_xVec, Bool.xor_false, zmod2ToBool_apply] at hx0 hx2
  change decide ((1 : ZMod 2) ≠ 0) = decide (b 0 ≠ 0) at hx0
  change decide ((0 : ZMod 2) ≠ 0) = decide (b 1 ≠ 0) at hx2
  have h01 : b 0 = 1 := by
    rcases zmod2_cases (b 0) with h0 | h0
    · rw [h0] at hx0; exact absurd hx0 (by decide)
    · exact h0
  have h10 : b 1 = 0 := by
    rcases zmod2_cases (b 1) with h1 | h1
    · exact h1
    · rw [h1] at hx2; exact absurd hx2 (by decide)
  rw [h01, h10] at hb
  exact absurd hb (by decide)

/-- The logical-$Z$ operator $\bar{Z} = IZZI$ commutes with every stabilizer of `ceCSS412`. -/
theorem commute_ceCSS412LogicalZ_subgroup :
    ∀ s ∈ ceCSS412.toStabilizerCode.subgroup, Commute (pauliZ (1 : Fin 4) * pauliZ 2) s := by
  intro s hs
  rw [ceCSS412_def, CSSCode.mem_toStabilizerCode_iff] at hs
  rcases hs with ⟨a, ha, h, _, rfl⟩
  rw [dualRailCSS_C2, Submodule.mem_map] at ha
  rcases ha with ⟨b, hb, hba⟩
  have hba' : a = ![b 0, b 0, b 1, b 1] := by
    rw [← hba]; ext j; have hj := dupVec_apply b j; fin_cases j <;> exact hj
  rw [hba']
  rw [mem_bellBaseCSS_C2_iff] at hb
  rw [ceCSS412_logicalZ_eq_pauliZVec, PauliOp.commute_iff, Fin.sum_univ_four]
  simp only [pauliZVec_xVec, pauliZVec_zVec, mul_xVec, mul_zVec, pauliXVec_xVec,
    pauliXVec_zVec, shiftedPauliZVec_xVec, shiftedPauliZVec_zVec, zmod2ToBool_apply,
    Bool.bne_false, Bool.false_bne, Bool.false_eq_true, ite_false, zero_mul, zero_add]
  rcases zmod2_cases (b 0) with h0 | h0
  · rw [← hb, h0]; decide
  · rw [← hb, h0]; decide

/-- No scalar phase multiple of $\bar{Z} = IZZI$ lies in the stabilizer subgroup of `ceCSS412`. -/
theorem phasePow_mul_ceCSS412LogicalZ_notMem (α : ZMod 4) :
    phasePow α * (pauliZ (1 : Fin 4) * pauliZ 2) ∉ ceCSS412.toStabilizerCode.subgroup := by
  rw [ceCSS412_logicalZ_eq_pauliZVec, CSSCode.mem_toStabilizerCode_iff]
  rintro ⟨a, _, h, hh, heq⟩
  rw [ceCSS412_def, dualRailCSS_C1, bellBaseCSS_C1, Submodule.mem_euclideanDual] at hh
  have hz0 := congrArg (fun op : PauliOp 4 ↦ op.zVec 0) heq
  have hz1 := congrArg (fun op : PauliOp 4 ↦ op.zVec 1) heq
  simp only [mul_zVec, phasePow_zVec, Bool.false_xor, pauliZVec_zVec, pauliXVec_zVec,
    shiftedPauliZVec_zVec, zmod2ToBool_apply] at hz0 hz1
  have h0 : h 0 = 0 := by
    rcases zmod2_cases (h 0) with hc | hc
    · exact hc
    · rw [hc] at hz0; exact absurd hz0 (by decide)
  have h1 : h 1 = 1 := by
    rcases zmod2_cases (h 1) with hc | hc
    · rw [hc] at hz1; exact absurd hz1 (by decide)
    · exact hc
  have hdup10 : (dupVec ![1, 0] : Fin 4 → ZMod 2) = ![1, 1, 0, 0] := by
    ext j; rw [dupVec_fin4_apply]; fin_cases j <;> decide
  have hdot := hh (dupVec ![1, 0]) (Submodule.mem_map_of_mem Submodule.mem_top)
  rw [hdup10] at hdot
  simp [dotProduct, Fin.sum_univ_four, h0, h1] at hdot

/-- The logical operators $\bar{X} = XXII$ and $\bar{Z} = IZZI$ anticommute. -/
theorem ceCSS412LogicalX_mul_ceCSS412LogicalZ :
    (pauliX (0 : Fin 4) * pauliX 1) * (pauliZ (1 : Fin 4) * pauliZ 2) =
      negOne * ((pauliZ (1 : Fin 4) * pauliZ 2) * (pauliX (0 : Fin 4) * pauliX 1)) := by
  rw [ceCSS412_logicalX_eq_pauliXVec, ceCSS412_logicalZ_eq_pauliZVec]
  ext j
  · simp only [mul_phase, negOne_phase, pauliXVec_phase, pauliXVec_xVec, pauliXVec_zVec,
      pauliZVec_phase, pauliZVec_xVec, pauliZVec_zVec, zmod2ToBool_apply]
    decide
  · simp [pauliXVec_xVec, pauliZVec_xVec]
  · simp [pauliXVec_zVec, pauliZVec_zVec]

end CE412Code

section ConstantWeightCodes

/-- Predicate asserting that a finite set `W` of binary length-`n` vectors forms a constant-weight
code of Hamming weight `w` and minimum Hamming distance at least `d`. -/
def IsConstantWeightCode (n d w : ℕ) (W : Finset (Fin n → ZMod 2)) : Prop :=
  (∀ x ∈ W, hammingNorm x = w) ∧ (∀ x ∈ W, ∀ y ∈ W, x ≠ y → d ≤ hammingDist x y)

/-- Definitional expansion of `IsConstantWeightCode`. -/
lemma isConstantWeightCode_def (n d w : ℕ) (W : Finset (Fin n → ZMod 2)) :
    IsConstantWeightCode n d w W ↔
      (∀ x ∈ W, hammingNorm x = w) ∧ (∀ x ∈ W, ∀ y ∈ W, x ≠ y → d ≤ hammingDist x y) := by rfl

/-- Characterization of `IsConstantWeightCode`. -/
@[simp, grind =] lemma isConstantWeightCode_iff (n d w : ℕ) (W : Finset (Fin n → ZMod 2)) :
    IsConstantWeightCode n d w W ↔
      (∀ x ∈ W, hammingNorm x = w) ∧ (∀ x ∈ W, ∀ y ∈ W, x ≠ y → d ≤ hammingDist x y) := by rfl

/-- Maximum cardinality $A(n, d, w)$ of a binary constant-weight code of length `n`, minimum
Hamming distance at least `d`, and constant weight `w`. -/
noncomputable def maxConstantWeightCard (n d w : ℕ) : ℕ :=
  sSup { m | ∃ W : Finset (Fin n → ZMod 2), IsConstantWeightCode n d w W ∧ W.card = m }

/-- Definitional expansion of `maxConstantWeightCard`. -/
lemma maxConstantWeightCard_def (n d w : ℕ) :
    maxConstantWeightCard n d w =
      sSup { m | ∃ W : Finset (Fin n → ZMod 2), IsConstantWeightCode n d w W ∧ W.card = m } := by
  rfl

private lemma constantWeightSet_nonempty (n d w : ℕ) :
    { m | ∃ W : Finset (Fin n → ZMod 2), IsConstantWeightCode n d w W ∧ W.card = m }.Nonempty :=
  ⟨0, ∅, ⟨fun _ hx ↦ absurd hx (Finset.notMem_empty _),
    fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩, rfl⟩

private lemma constantWeightSet_bddAbove (n d w : ℕ) :
    BddAbove { m | ∃ W : Finset (Fin n → ZMod 2), IsConstantWeightCode n d w W ∧ W.card = m } :=
  ⟨Fintype.card (Fin n → ZMod 2), fun _ ⟨W, _, h⟩ ↦ h ▸ Finset.card_le_univ W⟩

/-- Cardinality of any `(n, d, w)` constant-weight code is at most `maxConstantWeightCard n d w`.
-/
theorem card_le_maxConstantWeightCard {n d w : ℕ} {W : Finset (Fin n → ZMod 2)}
    (hW : IsConstantWeightCode n d w W) :
    W.card ≤ maxConstantWeightCard n d w := by
  rw [maxConstantWeightCard_def]
  exact le_csSup (constantWeightSet_bddAbove n d w) ⟨W, hW, rfl⟩

/-- Existence of an `(n, d, w)` constant-weight code achieving `maxConstantWeightCard n d w`. -/
theorem exists_isConstantWeightCode_card_eq (n d w : ℕ) :
    ∃ W : Finset (Fin n → ZMod 2),
      IsConstantWeightCode n d w W ∧ W.card = maxConstantWeightCard n d w := by
  rw [maxConstantWeightCard_def]
  exact Nat.sSup_mem (constantWeightSet_nonempty n d w) (constantWeightSet_bddAbove n d w)

/-- Two binary vectors of equal Hamming weight have even Hamming distance. -/
theorem hammingDist_even_of_hammingNorm_eq {n : ℕ} {x y : Fin n → ZMod 2}
    (hxy : hammingNorm x = hammingNorm y) : Even (hammingDist x y) := by
  have hsum : hammingDist x y +
      2 * (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 ∧ y j ≠ 0).card =
      hammingNorm x + hammingNorm y := by
    simp only [hammingDist, hammingNorm, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases (x j) with hx | hx <;> rcases zmod2_cases (y j) with hy | hy <;>
      simp [hx, hy]
  rw [hxy, ← two_mul] at hsum
  refine ⟨hammingNorm y - (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 ∧ y j ≠ 0).card, ?_⟩
  omega

/-- Parity invariance of $A(n, d, w)$ for odd minimum distance:
$A(n, 2m + 1, w) = A(n, 2m + 2, w)$. -/
theorem maxConstantWeightCard_odd_eq_succ (n m w : ℕ) :
    maxConstantWeightCard n (2 * m + 1) w = maxConstantWeightCard n (2 * m + 2) w := by
  apply le_antisymm
  · obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n (2 * m + 1) w
    rw [← hcard]
    refine card_le_maxConstantWeightCard ⟨hW.1, fun x hx y hy hne ↦ ?_⟩
    have hd := hW.2 x hx y hy hne
    rcases hammingDist_even_of_hammingNorm_eq ((hW.1 x hx).trans (hW.1 y hy).symm) with ⟨k, hk⟩
    omega
  · obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n (2 * m + 2) w
    rw [← hcard]
    exact card_le_maxConstantWeightCard ⟨hW.1, fun x hx y hy hne ↦ by
      have := hW.2 x hx y hy hne; omega⟩

/-- Specialization of odd-distance parity invariance to $A(n, 3, w) = A(n, 4, w)$. -/
theorem maxConstantWeightCard_three_eq_four (n w : ℕ) :
    maxConstantWeightCard n 3 w = maxConstantWeightCard n 4 w :=
  maxConstantWeightCard_odd_eq_succ n 1 w

/-- Johnson recurrence for binary constant-weight codes:
$(w + 1) A(n + 1, d, w + 1) \le (n + 1) A(n, d, w)$. -/
theorem maxConstantWeightCard_johnson_succ (n d w : ℕ) :
    (w + 1) * maxConstantWeightCard (n + 1) d (w + 1) ≤
      (n + 1) * maxConstantWeightCard n d w := by
  classical
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq (n + 1) d (w + 1)
  rw [← hcard]
  let punct : Fin (n + 1) → (Fin (n + 1) → ZMod 2) → (Fin n → ZMod 2) :=
    fun i x j ↦ x (i.succAbove j)
  have hbound : ∀ i : Fin (n + 1),
      (W.filter fun x ↦ x i ≠ 0).card ≤ maxConstantWeightCard n d w := by
    intro i
    let Wi := W.filter fun x ↦ x i ≠ 0
    have hinj : Set.InjOn (punct i) (Wi : Set (Fin (n + 1) → ZMod 2)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext k
      by_cases hki : k = i
      · subst hki
        rcases zmod2_cases (x k) with hx0 | hx0 <;> rcases zmod2_cases (y k) with hy0 | hy0 <;>
          simp_all
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        exact congrFun hxy j
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le_maxConstantWeightCard ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hwt := hW.1 x hx.1
      rw [hammingNorm, Finset.card_filter, Fin.sum_univ_succAbove _ i, ite_eq_left hx.2] at hwt
      rw [hammingNorm, Finset.card_filter]
      dsimp only [punct]
      omega
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hx hy
      have hd := hW.2 x hx.1 y hy.1 (fun hxy ↦ huv (congrArg (punct i) hxy))
      rw [hammingDist, Finset.card_filter, Fin.sum_univ_succAbove _ i] at hd
      have hxyi : x i = y i := by
        rcases zmod2_cases (x i) with hx0 | hx0 <;> rcases zmod2_cases (y i) with hy0 | hy0 <;>
          simp_all
      rw [hxyi] at hd
      simpa [hammingDist, Finset.card_filter, punct] using hd
  have hsum : (w + 1) * W.card = ∑ i : Fin (n + 1), (W.filter fun x ↦ x i ≠ 0).card := by
    calc (w + 1) * W.card
        = ∑ x ∈ W, hammingNorm x := by
          rw [← Finset.sum_congr rfl (fun x hx ↦ (hW.1 x hx).symm), Finset.sum_const, smul_eq_mul,
            mul_comm]
      _ = ∑ x ∈ W, ∑ i : Fin (n + 1), if x i ≠ 0 then 1 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hammingNorm, Finset.card_filter]
      _ = ∑ i : Fin (n + 1), ∑ x ∈ W, if x i ≠ 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin (n + 1), (W.filter fun x ↦ x i ≠ 0).card :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  calc (w + 1) * W.card
      = ∑ i : Fin (n + 1), (W.filter fun x ↦ x i ≠ 0).card := hsum
    _ ≤ ∑ _ : Fin (n + 1), maxConstantWeightCard n d w := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = (n + 1) * maxConstantWeightCard n d w := by simp

/-- Weakened Johnson recurrence $w A(n + 1, d, w + 1) \le (n + 1) A(n, d, w)$. -/
theorem maxConstantWeightCard_johnson (n d w : ℕ) :
    w * maxConstantWeightCard (n + 1) d (w + 1) ≤ (n + 1) * maxConstantWeightCard n d w :=
  (Nat.mul_le_mul_right _ (Nat.le_succ w)).trans (maxConstantWeightCard_johnson_succ n d w)

private lemma maxConstantWeightCard_compl_le (n d w : ℕ) (hw : w ≤ n) :
    maxConstantWeightCard n d w ≤ maxConstantWeightCard n d (n - w) := by
  classical
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n d w
  rw [← hcard]
  let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x i ↦ x i + 1
  have hinj : Function.Injective flip := fun x y hxy ↦ by
    ext i
    have hi := congrFun hxy i
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
      simp_all [flip]
  rw [← Finset.card_image_of_injOn (fun x _ y _ h ↦ hinj h)]
  refine card_le_maxConstantWeightCard ⟨?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hwt := hW.1 x hx
    have hsum : hammingNorm (flip x) + hammingNorm x = n := by
      simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib, flip]
      calc ∑ i : Fin n, ((if x i + 1 ≠ 0 then 1 else 0) + (if x i ≠ 0 then 1 else 0))
          = ∑ _ : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by
              rcases zmod2_cases (x i) with h | h <;> · rw [h]; decide
        _ = n := by simp
    omega
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hd : hammingDist (flip x) (flip y) = hammingDist x y := by
      simp only [hammingDist, Finset.card_filter, flip]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod2_cases (x i) with h1 | h1 <;> rcases zmod2_cases (y i) with h2 | h2 <;>
        simp [h1, h2]
    rw [hd]
    exact hW.2 x hx y hy (fun h ↦ huv (congrArg flip h))

/-- Complement symmetry of $A(n, d, w)$: for $w \le n$,
`maxConstantWeightCard n d (n - w) = maxConstantWeightCard n d w`. -/
theorem maxConstantWeightCard_compl (n d : ℕ) {w : ℕ} (hw : w ≤ n) :
    maxConstantWeightCard n d (n - w) = maxConstantWeightCard n d w := by
  apply le_antisymm
  · have h := maxConstantWeightCard_compl_le n d (n - w) (Nat.sub_le n w)
    rwa [Nat.sub_sub_self hw] at h
  · exact maxConstantWeightCard_compl_le n d w hw

private lemma hammingDist_le_add_hammingNorm {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist x y ≤ hammingNorm x + hammingNorm y := by
  simp only [hammingDist, hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases zmod2_cases (x i) with h1 | h1 <;> rcases zmod2_cases (y i) with h2 | h2 <;>
    simp [h1, h2]

/-- Base case $A(n, 4, 0) \le 1$. -/
theorem maxConstantWeightCard_four_zero_le (n : ℕ) : maxConstantWeightCard n 4 0 ≤ 1 := by
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n 4 0
  rw [← hcard, Finset.card_le_one]
  intro x hx y hy; by_contra hne
  have := hW.2 x hx y hy hne; have := hammingDist_le_add_hammingNorm x y
  rw [hW.1 x hx, hW.1 y hy] at *; omega

/-- Base case $A(n, 4, 1) \le 1$. -/
theorem maxConstantWeightCard_four_one_le (n : ℕ) : maxConstantWeightCard n 4 1 ≤ 1 := by
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n 4 1
  rw [← hcard, Finset.card_le_one]
  intro x hx y hy; by_contra hne
  have := hW.2 x hx y hy hne; have := hammingDist_le_add_hammingNorm x y
  rw [hW.1 x hx, hW.1 y hy] at *; omega

/-- Base case $A(n, 4, 2) \le \lfloor n / 2 \rfloor$. -/
theorem maxConstantWeightCard_four_two_le (n : ℕ) : maxConstantWeightCard n 4 2 ≤ n / 2 := by
  classical
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n 4 2
  rw [← hcard]
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  have hdisj : (W : Set (Fin n → ZMod 2)).PairwiseDisjoint supp := by
    intro x hx y hy hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hxi hyi
    rw [Finset.mem_filter] at hxi hyi
    have hinter : supp x ∩ supp y = Finset.univ.filter fun j ↦ x j ≠ 0 ∧ y j ≠ 0 := by
      ext j; simp [supp]
    have hsum : hammingDist x y + 2 * (supp x ∩ supp y).card = hammingNorm x + hammingNorm y := by
      rw [hinter]
      simp only [hammingDist, hammingNorm, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases zmod2_cases (x j) with h1 | h1 <;> rcases zmod2_cases (y j) with h2 | h2 <;>
        simp [h1, h2]
    have hd := hW.2 x hx y hy hne
    rw [hW.1 x hx, hW.1 y hy] at hsum
    have hpos : 0 < (supp x ∩ supp y).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr hxi,
        Finset.mem_filter.mpr hyi⟩⟩
    omega
  have hbi : (W.biUnion supp).card = 2 * W.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ x ∈ W, (supp x).card = ∑ _ ∈ W, 2 := Finset.sum_congr rfl fun x hx ↦ hW.1 x hx
      _ = 2 * W.card := by simp [mul_comm]
  have hle : (W.biUnion supp).card ≤ n := (Finset.card_le_univ _).trans_eq (by simp)
  omega

private lemma maxConstantWeightCard_eq_zero_of_lt {n d w : ℕ} (hw : n < w) :
    maxConstantWeightCard n d w = 0 := by
  obtain ⟨W, hW, hcard⟩ := exists_isConstantWeightCode_card_eq n d w
  rw [← hcard]
  by_cases hne : W.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hle : hammingNorm x ≤ n := by
      rw [hammingNorm]; exact (Finset.card_le_univ _).trans_eq (by simp)
    exact absurd (hW.1 x hx) (Nat.ne_of_lt (hle.trans_lt hw))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]

private lemma eight_four_le_of_le_four {u : ℕ} (hu : u ≤ 4) :
    maxConstantWeightCard 8 4 u ≤ 14 := by
  have hj73 := maxConstantWeightCard_johnson_succ 6 4 2
  have h62 := maxConstantWeightCard_four_two_le 6
  have hj83 := maxConstantWeightCard_johnson_succ 7 4 2
  have h72 := maxConstantWeightCard_four_two_le 7
  have hj84 := maxConstantWeightCard_johnson_succ 7 4 3
  change 3 * maxConstantWeightCard 7 4 3 ≤ 7 * maxConstantWeightCard 6 4 2 at hj73
  change 3 * maxConstantWeightCard 8 4 3 ≤ 8 * maxConstantWeightCard 7 4 2 at hj83
  change 4 * maxConstantWeightCard 8 4 4 ≤ 8 * maxConstantWeightCard 7 4 3 at hj84
  interval_cases u
  · exact (maxConstantWeightCard_four_zero_le 8).trans (by omega)
  · exact (maxConstantWeightCard_four_one_le 8).trans (by omega)
  · exact (maxConstantWeightCard_four_two_le 8).trans (by omega)
  · omega
  · omega

/-- Upper bound $A(8, 4, w) \le 14$ for every weight $w$. -/
theorem maxConstantWeightCard_eight_four_le (w : ℕ) : maxConstantWeightCard 8 4 w ≤ 14 := by
  by_cases hw4 : w ≤ 4
  · exact eight_four_le_of_le_four hw4
  · by_cases hw8 : w ≤ 8
    · rw [← maxConstantWeightCard_compl 8 4 hw8]
      exact eight_four_le_of_le_four (by omega)
    · rw [maxConstantWeightCard_eq_zero_of_lt (by omega)]
      exact Nat.zero_le 14

private lemma nine_four_le_of_le_four {u : ℕ} (hu : u ≤ 4) :
    maxConstantWeightCard 9 4 u ≤ 18 := by
  have hj83 := maxConstantWeightCard_johnson_succ 7 4 2
  have h72 := maxConstantWeightCard_four_two_le 7
  have hj93 := maxConstantWeightCard_johnson_succ 8 4 2
  have h82 := maxConstantWeightCard_four_two_le 8
  have hj94 := maxConstantWeightCard_johnson_succ 8 4 3
  change 3 * maxConstantWeightCard 8 4 3 ≤ 8 * maxConstantWeightCard 7 4 2 at hj83
  change 3 * maxConstantWeightCard 9 4 3 ≤ 9 * maxConstantWeightCard 8 4 2 at hj93
  change 4 * maxConstantWeightCard 9 4 4 ≤ 9 * maxConstantWeightCard 8 4 3 at hj94
  interval_cases u
  · exact (maxConstantWeightCard_four_zero_le 9).trans (by omega)
  · exact (maxConstantWeightCard_four_one_le 9).trans (by omega)
  · exact (maxConstantWeightCard_four_two_le 9).trans (by omega)
  · omega
  · omega

/-- Upper bound $A(9, 4, w) \le 18$ for every weight $w$. -/
theorem maxConstantWeightCard_nine_four_le (w : ℕ) : maxConstantWeightCard 9 4 w ≤ 18 := by
  by_cases hw4 : w ≤ 4
  · exact nine_four_le_of_le_four hw4
  · by_cases hw9 : w ≤ 9
    · rw [← maxConstantWeightCard_compl 9 4 hw9]
      exact nine_four_le_of_le_four (by omega)
    · rw [maxConstantWeightCard_eq_zero_of_lt (by omega)]
      exact Nat.zero_le 18

/-- Sphere-packing bound for binary linear codes of length $8$ or $9$: any binary linear code
with at least $64$ codewords contains a nonzero codeword of Hamming weight at most $2$. -/
theorem exists_nonzero_hammingNorm_le_two_of_card_ge_64 {n : ℕ} (hn : n = 8 ∨ n = 9)
    (D : TauCeti.LinearCode (ZMod 2) (Fin n)) (hcard : 64 ≤ Nat.card D) :
    ∃ z ∈ D, z ≠ 0 ∧ hammingNorm z ≤ 2 := by
  by_contra hno
  push Not at hno
  have hne : D.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hD : D = ⊥ := Submodule.ext fun x ↦ by
      change x ∈ D.toAddSubgroup ↔ x ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))
      rw [hbot, AddSubgroup.mem_bot, Submodule.mem_bot]
    have h1 : Nat.card (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 1 := by simp
    rw [hD, h1] at hcard; omega
  have hd3 : 3 ≤ Set.hammingMinDist (D : Set (Fin n → ZMod 2)) :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := D.toAddSubgroup) hne).mpr fun z hz hz0 ↦
      by have := hno z hz hz0; omega
  have hd : 2 * 1 + 1 ≤ Set.hammingMinDist (D : Set (Fin n → ZMod 2)) := hd3
  have hsp := TauCeti.sphere_packing_bound (C := (D : Set (Fin n → ZMod 2))) (t := 1) (Or.inr hd)
  rw [ZMod.card 2, Fintype.card_fin] at hsp
  have hvol : TauCeti.hammingBallVolume 2 n 1 = 1 + n := by
    rw [TauCeti.hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hvol] at hsp
  rcases hn with rfl | rfl <;> nlinarith

end ConstantWeightCodes

section AtomBalanceAndSmallCEBounds

private def bitVal (a : ZMod 2) : ℤ := if a = 0 then 0 else 1
private def shiftSign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma bitVal_add_sub (a x : ZMod 2) :
    bitVal (a + x) - bitVal a = shiftSign a * bitVal x := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;> decide

private lemma two_mul_bitVal_mul (u v : ZMod 2) :
    2 * (bitVal u * bitVal v) = bitVal u + bitVal v - bitVal (u + v) := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide

private lemma shiftSign_eq_one_sub (a : ZMod 2) : shiftSign a = 1 - 2 * bitVal a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma sum_shiftSign_mul_bitVal_eq_zero {n w : ℕ} {C : CSSCode n} (hCE : IsCECSSCode w C)
    {x : Fin n → ZMod 2} (hx : x ∈ C.C₁) :
    ∑ j : Fin n, shiftSign (C.shift j) * bitVal (x j) = 0 := by
  rw [isCECSSCode_iff] at hCE
  have h0 : hammingNorm C.shift = w := by simpa using hCE 0 C.C₁.zero_mem
  have h1 : hammingNorm (C.shift + x) = hammingNorm C.shift := by rw [hCE x hx, h0]
  have hnorm : ∀ v : Fin n → ZMod 2, (hammingNorm v : ℤ) = ∑ j : Fin n, bitVal (v j) := fun v ↦ by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases (v j) with h | h <;> simp [bitVal, h]
  have hz : (hammingNorm (C.shift + x) : ℤ) - (hammingNorm C.shift : ℤ) = 0 := by omega
  rw [hnorm, hnorm, ← Finset.sum_sub_distrib] at hz
  exact (Finset.sum_congr rfl fun j _ ↦ (bitVal_add_sub (C.shift j) (x j)).symm).trans hz

private lemma sum_shiftSign_mul_listProd_eq_zero {n w : ℕ} {C : CSSCode n}
    (hCE : IsCECSSCode w C) :
    ∀ k : ℕ, ∀ vs : List (Fin n → ZMod 2), vs.length = k → vs ≠ [] → (∀ v ∈ vs, v ∈ C.C₁) →
      ∑ j : Fin n, shiftSign (C.shift j) * (vs.map fun v ↦ bitVal (v j)).prod = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro vs hlen hne hmem
    rcases vs with _ | ⟨u, vs'⟩
    · exact absurd rfl hne
    · rcases vs' with _ | ⟨v, rest⟩
      · simpa using sum_shiftSign_mul_bitVal_eq_zero hCE (hmem u (by simp))
      · have hu : u ∈ C.C₁ := hmem u (by simp)
        have hv : v ∈ C.C₁ := hmem v (by simp)
        have hrest : ∀ r ∈ rest, r ∈ C.C₁ := fun r hr ↦ hmem r (by simp [hr])
        have hlen_lt : rest.length + 1 < k := by simp at hlen; omega
        have h1 := ih (rest.length + 1) hlen_lt (u :: rest) (by simp) (List.cons_ne_nil _ _)
          (fun r hr ↦ by
            rcases List.mem_cons.mp hr with rfl | hr <;> [exact hu; exact hrest r hr])
        have h2 := ih (rest.length + 1) hlen_lt (v :: rest) (by simp) (List.cons_ne_nil _ _)
          (fun r hr ↦ by
            rcases List.mem_cons.mp hr with rfl | hr <;> [exact hv; exact hrest r hr])
        have h3 := ih (rest.length + 1) hlen_lt ((u + v) :: rest) (by simp) (List.cons_ne_nil _ _)
          (fun r hr ↦ by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact C.C₁.add_mem hu hv
            · exact hrest r hr)
        have h2mul : 2 * ∑ j : Fin n,
            shiftSign (C.shift j) * ((u :: v :: rest).map fun w ↦ bitVal (w j)).prod = 0 := by
          rw [Finset.mul_sum]
          calc ∑ j : Fin n,
                2 * (shiftSign (C.shift j) * ((u :: v :: rest).map fun w ↦ bitVal (w j)).prod)
              = ∑ j : Fin n,
                  (shiftSign (C.shift j) * ((u :: rest).map fun w ↦ bitVal (w j)).prod +
                    shiftSign (C.shift j) * ((v :: rest).map fun w ↦ bitVal (w j)).prod -
                    shiftSign (C.shift j) *
                      (((u + v) :: rest).map fun w ↦ bitVal (w j)).prod) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [List.map_cons, List.prod_cons, Pi.add_apply]
                have hbv := two_mul_bitVal_mul (u j) (v j)
                set P := (rest.map fun w ↦ bitVal (w j)).prod
                linear_combination shiftSign (C.shift j) * P * hbv
            _ = (∑ j : Fin n,
                  shiftSign (C.shift j) * ((u :: rest).map fun w ↦ bitVal (w j)).prod) +
                (∑ j : Fin n,
                  shiftSign (C.shift j) * ((v :: rest).map fun w ↦ bitVal (w j)).prod) -
                ∑ j : Fin n,
                  shiftSign (C.shift j) *
                    (((u + v) :: rest).map fun w ↦ bitVal (w j)).prod := by
                simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            _ = 0 := by rw [h1, h2, h3]; ring
        omega

private lemma prod_one_sub_eq_sum_powerset {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ x ∈ s, (1 - f x) = ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ∏ x ∈ t, f x := by
  classical
  have h1 : (∏ x ∈ s, (1 - f x)) = ∏ x ∈ s, ((-f x) + 1) :=
    Finset.prod_congr rfl fun x _ ↦ by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma finset_prod_eq_toList_prod {α : Type*} (t : Finset α) (f : α → ℤ) :
    ∏ x ∈ t, f x = (t.toList.map f).prod := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList t, Multiset.map_coe, Multiset.prod_coe]

private noncomputable def activeCoords {n : ℕ} (C : CSSCode n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i : Fin n ↦ ∃ x ∈ C.C₁, x i ≠ 0

private noncomputable def atomOf {n : ℕ} (C : CSSCode n) (i : Fin n) : Finset (Fin n) := by
  classical exact (activeCoords C).filter fun j ↦ ∀ x ∈ C.C₁, x j = x i

private lemma mem_atomOf_self {n : ℕ} {C : CSSCode n} {i : Fin n} (hi : i ∈ activeCoords C) :
    i ∈ atomOf C i := by
  classical
  rw [atomOf, Finset.mem_filter]
  exact ⟨hi, fun _ _ ↦ rfl⟩

private lemma even_card_atomOf_of_isCECSSCode {n w : ℕ} {C : CSSCode n} (hCE : IsCECSSCode w C)
    {i : Fin n} (hi : i ∈ activeCoords C) : Even (atomOf C i).card := by
  classical
  rw [activeCoords, Finset.mem_filter] at hi
  obtain ⟨x₀, hx₀1, hx₀2⟩ := hi.2
  let K : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ x ∈ C.C₁ ∧ x i = 0
  have hind : ∀ j : Fin n,
      (if j ∈ atomOf C i then (1 : ℤ) else 0) =
        bitVal (x₀ j) * ∏ x ∈ K, (1 - bitVal (x j)) := by
    intro j
    have hprod01 : ∀ s : Finset (Fin n → ZMod 2),
        (∏ x ∈ s, (1 - bitVal (x j))) = if ∀ x ∈ s, x j = 0 then (1 : ℤ) else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, ih]
        by_cases ha : a j = 0 <;> by_cases hs : ∀ x ∈ s, x j = 0 <;> simp [bitVal, ha, hs]
    rw [hprod01]
    have heqv : j ∈ atomOf C i ↔ x₀ j ≠ 0 ∧ ∀ x ∈ K, x j = 0 := by
      constructor
      · intro hj
        rw [atomOf, Finset.mem_filter] at hj
        refine ⟨fun hz ↦ hx₀2 (hz ▸ (hj.2 x₀ hx₀1).symm), fun x hx ↦ ?_⟩
        rw [Finset.mem_filter] at hx
        exact (hj.2 x hx.2.1).trans hx.2.2
      · rintro ⟨hx0j, hKj⟩
        rw [atomOf, Finset.mem_filter, activeCoords, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ j, x₀, hx₀1, hx0j⟩, fun x hx ↦ ?_⟩
        rcases zmod2_cases (x i) with hxi0 | hxi1
        · exact (hKj x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxi0⟩)).trans hxi0.symm
        · have hx0i1 : x₀ i = 1 := (zmod2_cases (x₀ i)).resolve_left hx₀2
          have hx0j1 : x₀ j = 1 := (zmod2_cases (x₀ j)).resolve_left hx0j
          have hsum_i : (x + x₀) i = 0 := by simp only [Pi.add_apply, hxi1, hx0i1]; decide
          have hyj := hKj (x + x₀) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, C.C₁.add_mem hx hx₀1, hsum_i⟩)
          simp only [Pi.add_apply, hx0j1] at hyj
          rw [hxi1]
          rcases zmod2_cases (x j) with h0 | h1
          · rw [h0] at hyj; exact absurd hyj (by decide)
          · exact h1
    by_cases hj : j ∈ atomOf C i
    · have h1 := heqv.mp hj
      rw [ite_eq_left hj, ite_eq_left h1.2, mul_one]
      simp [bitVal, h1.1]
    · have h1 : ¬ (x₀ j ≠ 0 ∧ ∀ x ∈ K, x j = 0) := fun h ↦ hj (heqv.mpr h)
      by_cases hx0j : x₀ j = 0
      · simp [hj, bitVal, hx0j]
      · have hnot : ¬ ∀ x ∈ K, x j = 0 := fun h ↦ h1 ⟨hx0j, h⟩
        simp [hj, hnot]
  have hsum0 : ∑ j ∈ atomOf C i, shiftSign (C.shift j) = 0 := by
    calc ∑ j ∈ atomOf C i, shiftSign (C.shift j)
        = ∑ j : Fin n, if j ∈ atomOf C i then shiftSign (C.shift j) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ j : Fin n, shiftSign (C.shift j) *
            (bitVal (x₀ j) * ∏ x ∈ K, (1 - bitVal (x j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hind j]
          split_ifs <;> ring
      _ = ∑ t ∈ K.powerset, (-1 : ℤ) ^ t.card *
            ∑ j : Fin n, shiftSign (C.shift j) * (bitVal (x₀ j) * ∏ x ∈ t, bitVal (x j)) := by
          trans ∑ j : Fin n, ∑ t ∈ K.powerset, (-1 : ℤ) ^ t.card *
              (shiftSign (C.shift j) * (bitVal (x₀ j) * ∏ x ∈ t, bitVal (x j)))
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [prod_one_sub_eq_sum_powerset, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun t ht ↦ by
          rw [Finset.mem_powerset] at ht
          have hterm : ∑ j : Fin n,
              shiftSign (C.shift j) * (bitVal (x₀ j) * ∏ x ∈ t, bitVal (x j)) = 0 := by
            have heq : ∀ j : Fin n,
                bitVal (x₀ j) * ∏ x ∈ t, bitVal (x j) =
                  ((x₀ :: t.toList).map fun x ↦ bitVal (x j)).prod := fun j ↦ by
              rw [List.map_cons, List.prod_cons, ← finset_prod_eq_toList_prod]
            simp_rw [heq]
            refine sum_shiftSign_mul_listProd_eq_zero hCE (x₀ :: t.toList).length (x₀ :: t.toList)
              rfl (List.cons_ne_nil _ _) fun v hv ↦ ?_
            rcases List.mem_cons.mp hv with rfl | hvL
            · exact hx₀1
            · exact (Finset.mem_filter.mp (ht (Finset.mem_toList.mp hvL))).2.1
          rw [hterm, mul_zero]
  have heven : ((atomOf C i).card : ℤ) = 2 * ∑ j ∈ atomOf C i, bitVal (C.shift j) := by
    have h1 : ∑ j ∈ atomOf C i, (1 - 2 * bitVal (C.shift j)) = 0 := by
      simpa only [shiftSign_eq_one_sub] using hsum0
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h1
    omega
  refine ⟨(∑ j ∈ atomOf C i, bitVal (C.shift j)).natAbs, ?_⟩
  have hnonneg : 0 ≤ ∑ j ∈ atomOf C i, bitVal (C.shift j) :=
    Finset.sum_nonneg fun j _ ↦ by rcases zmod2_cases (C.shift j) with h | h <;> simp [bitVal, h]
  omega

private lemma atomOf_eq_or_disjoint {n : ℕ} (C : CSSCode n) (i k : Fin n) :
    atomOf C i = atomOf C k ∨ Disjoint (atomOf C i) (atomOf C k) := by
  classical
  by_cases h : ∀ x ∈ C.C₁, x i = x k
  · left; ext j
    simp only [atomOf, Finset.mem_filter, and_congr_right_iff]
    exact fun _ ↦ ⟨fun hj x hx ↦ (hj x hx).trans (h x hx),
      fun hj x hx ↦ (hj x hx).trans (h x hx).symm⟩
  · right
    rw [Finset.disjoint_left]
    intro j hji hjk
    rw [atomOf, Finset.mem_filter] at hji hjk
    exact h fun x hx ↦ (hji.2 x hx).symm.trans (hjk.2 x hx)

private lemma no_css_le_five_dist_two_three {n' : ℕ} (hn' : n' ≤ 5) (Q : CSSCode n')
    (hlt : Q.C₂ < Q.C₁) (hx : 2 ≤ Q.cssXDistance) : Q.cssZDistance < 3 := by
  classical
  by_contra hge
  have hZ : 3 ≤ Q.cssZDistance := by omega
  obtain ⟨z₀, hz₀2, hz₀1⟩ := exists_dual_diff_of_lt hlt
  have hdual_le : Submodule.euclideanDual Q.C₁ ≤ Submodule.euclideanDual Q.C₂ := fun z hz ↦
    Submodule.mem_euclideanDual.mpr fun x hx1 ↦ Submodule.mem_euclideanDual.mp hz x (Q.hsub hx1)
  have hwt_coset : ∀ h ∈ Submodule.euclideanDual Q.C₁, 3 ≤ hammingNorm (z₀ + h) := fun h hh ↦ by
    have hnmem : z₀ + h ∉ Submodule.euclideanDual Q.C₁ := fun hbad ↦ hz₀1 <| by
      rw [show z₀ = (z₀ + h) - h by abel]
      exact (Submodule.euclideanDual Q.C₁).sub_mem hbad hh
    exact hZ.trans (Nat.sInf_le
      ⟨z₀ + h, (Submodule.euclideanDual Q.C₂).add_mem hz₀2 (hdual_le hh), hnmem, rfl⟩)
  have hcoord : ∀ i : Fin n',
      2 * ∑ h : Submodule.euclideanDual Q.C₁, (if z₀ i + h.1 i ≠ 0 then 1 else 0) ≤
        Fintype.card (Submodule.euclideanDual Q.C₁) := by
    intro i
    by_cases hall : ∀ h ∈ Submodule.euclideanDual Q.C₁, h i = 0
    · let ei : Fin n' → ZMod 2 := Pi.single i (1 : ZMod 2)
      have hei1 : ei ∈ Q.C₁ := by
        rw [← Submodule.euclideanDual_euclideanDual Q.C₁, Submodule.mem_euclideanDual]
        intro h hh
        simp only [dotProduct, ei, Pi.single_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = i
        · subst hk; simp [hall h hh]
        · simp [hk]
      have hei2 : ei ∈ Q.C₂ := by
        by_contra hn2
        have hwt1 : hammingNorm ei = 1 := by
          rw [hammingNorm, Finset.card_filter, Finset.sum_eq_single i]
          · simp [ei]
          · intro j _ hij; simp [ei, hij]
          · intro hbad; exact absurd (Finset.mem_univ i) hbad
        have hle : Q.cssXDistance ≤ 1 := Nat.sInf_le ⟨ei, hei1, hn2, hwt1⟩
        omega
      have hz0i : z₀ i = 0 := by
        have hdot := Submodule.mem_euclideanDual.mp hz₀2 ei hei2
        simp only [dotProduct, ei, Pi.single_apply] at hdot
        rw [Finset.sum_eq_single i] at hdot
        · simpa using hdot
        · intro j _ hj; simp [hj]
        · intro hbad; exact absurd (Finset.mem_univ i) hbad
      have hsum0 : (∑ h : Submodule.euclideanDual Q.C₁,
          if z₀ i + h.1 i ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by simp [hz0i, hall h.1 h.2]
      rw [hsum0, mul_zero]; exact Nat.zero_le _
    · push Not at hall
      obtain ⟨h₀, hh₀, hh₀i⟩ := hall
      let e : Submodule.euclideanDual Q.C₁ ≃ Submodule.euclideanDual Q.C₁ :=
        { toFun := fun h ↦ ⟨h.1 + h₀, (Submodule.euclideanDual Q.C₁).add_mem h.2 hh₀⟩
          invFun := fun h ↦ ⟨h.1 - h₀, (Submodule.euclideanDual Q.C₁).sub_mem h.2 hh₀⟩
          left_inv := fun h ↦ Subtype.ext (add_sub_cancel_right _ _)
          right_inv := fun h ↦ Subtype.ext (sub_add_cancel _ _) }
      have hflip : ∀ h : Submodule.euclideanDual Q.C₁,
          (if z₀ i + h.1 i ≠ 0 then 1 else 0) + (if z₀ i + (e h).1 i ≠ 0 then 1 else 0) = 1 := by
        intro h
        have h01 : h₀ i = 1 := (zmod2_cases (h₀ i)).resolve_left hh₀i
        change (if z₀ i + h.1 i ≠ 0 then 1 else 0) +
          (if z₀ i + (h.1 i + h₀ i) ≠ 0 then 1 else 0) = 1
        rw [h01, ← add_assoc]
        rcases zmod2_cases (z₀ i + h.1 i) with hz | hz <;> rw [hz] <;> decide
      have heq : (∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + (e h).1 i ≠ 0 then 1 else 0) =
          ∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + h.1 i ≠ 0 then 1 else 0 :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      apply le_of_eq
      calc 2 * ∑ h : Submodule.euclideanDual Q.C₁, (if z₀ i + h.1 i ≠ 0 then 1 else 0)
          = (∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + h.1 i ≠ 0 then 1 else 0) +
              ∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + h.1 i ≠ 0 then 1 else 0 :=
            two_mul _
        _ = (∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + h.1 i ≠ 0 then 1 else 0) +
              ∑ h : Submodule.euclideanDual Q.C₁, if z₀ i + (e h).1 i ≠ 0 then 1 else 0 := by
            rw [← heq]
        _ = ∑ h : Submodule.euclideanDual Q.C₁, ((if z₀ i + h.1 i ≠ 0 then 1 else 0) +
              (if z₀ i + (e h).1 i ≠ 0 then 1 else 0)) := by
            rw [← Finset.sum_add_distrib]
        _ = Fintype.card (Submodule.euclideanDual Q.C₁) := by simp_rw [hflip]; simp
  have hlower : 6 * Fintype.card (Submodule.euclideanDual Q.C₁) ≤
      2 * ∑ h : Submodule.euclideanDual Q.C₁, hammingNorm (z₀ + h.1) := by
    calc 6 * Fintype.card (Submodule.euclideanDual Q.C₁)
        = 2 * ∑ _ : Submodule.euclideanDual Q.C₁, 3 := by simp [mul_comm]; ring
      _ ≤ 2 * ∑ h : Submodule.euclideanDual Q.C₁, hammingNorm (z₀ + h.1) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun h _ ↦ hwt_coset h.1 h.2)
  have hupper : 2 * ∑ h : Submodule.euclideanDual Q.C₁, hammingNorm (z₀ + h.1) ≤
      n' * Fintype.card (Submodule.euclideanDual Q.C₁) := by
    calc 2 * ∑ h : Submodule.euclideanDual Q.C₁, hammingNorm (z₀ + h.1)
        = 2 * ∑ h : Submodule.euclideanDual Q.C₁, ∑ i : Fin n',
            if z₀ i + h.1 i ≠ 0 then 1 else 0 := by
          congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_
          simp only [hammingNorm, Finset.card_filter, Pi.add_apply]
      _ = ∑ i : Fin n', 2 * ∑ h : Submodule.euclideanDual Q.C₁,
            if z₀ i + h.1 i ≠ 0 then 1 else 0 := by rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ : Fin n', Fintype.card (Submodule.euclideanDual Q.C₁) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = n' * Fintype.card (Submodule.euclideanDual Q.C₁) := by simp
  have hpos : 0 < Fintype.card (Submodule.euclideanDual Q.C₁) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, (Submodule.euclideanDual Q.C₁).zero_mem⟩⟩
  nlinarith

private structure AtomPartition {n : ℕ} (C : CSSCode n) where
  m : ℕ
  atoms : Fin m → Finset (Fin n)
  rep : Fin m → Fin n
  rep_mem : ∀ α, rep α ∈ atoms α
  even_card : ∀ α, Even (atoms α).card
  two_le_card : ∀ α, 2 ≤ (atoms α).card
  disjoint : Pairwise (fun α β ↦ Disjoint (atoms α) (atoms β))
  const_on : ∀ α, ∀ j ∈ atoms α, ∀ x ∈ C.C₁, x j = x (rep α)
  cover_active : ∀ x ∈ C.C₁, ∀ j, x j ≠ 0 → ∃ α, j ∈ atoms α
  sum_card_le : ∑ α, (atoms α).card ≤ n

private noncomputable def buildAtomPartition {n w : ℕ} (C : CSSCode n) (hCE : IsCECSSCode w C) :
    AtomPartition C := by
  classical
  let Atoms : Finset (Finset (Fin n)) := (activeCoords C).image (atomOf C)
  let m := Atoms.card
  let e : Fin m ≃ Atoms := (Atoms.equivFin).symm
  let atoms : Fin m → Finset (Fin n) := fun α ↦ (e α).1
  have hatom_mem : ∀ α, ∃ i ∈ activeCoords C, atoms α = atomOf C i := fun α ↦ by
    rcases Finset.mem_image.mp (e α).2 with ⟨i, hi, heq⟩; exact ⟨i, hi, heq.symm⟩
  have hne : ∀ α, (atoms α).Nonempty := fun α ↦ by
    obtain ⟨i, hi, heq⟩ := hatom_mem α; exact ⟨i, heq ▸ mem_atomOf_self hi⟩
  let rep : Fin m → Fin n := fun α ↦ (hne α).choose
  have hrep : ∀ α, rep α ∈ atoms α := fun α ↦ (hne α).choose_spec
  have heven : ∀ α, Even (atoms α).card := fun α ↦ by
    obtain ⟨i, hi, heq⟩ := hatom_mem α; exact heq ▸ even_card_atomOf_of_isCECSSCode hCE hi
  have htwo : ∀ α, 2 ≤ (atoms α).card := fun α ↦ by
    rcases heven α with ⟨k, hk⟩; have := Finset.card_pos.mpr (hne α); omega
  have hdisj : Pairwise (fun α β ↦ Disjoint (atoms α) (atoms β)) := fun α β hne_ab ↦ by
    obtain ⟨i, _, heq1⟩ := hatom_mem α; obtain ⟨k, _, heq2⟩ := hatom_mem β
    rcases atomOf_eq_or_disjoint C i k with hsame | hdis
    · exact absurd (e.injective (Subtype.ext (heq1.trans (hsame.trans heq2.symm)))) hne_ab
    · rwa [heq1, heq2]
  have hconst : ∀ α, ∀ j ∈ atoms α, ∀ x ∈ C.C₁, x j = x (rep α) := fun α j hj x hx ↦ by
    obtain ⟨i, _, heq⟩ := hatom_mem α
    have hj' := Finset.mem_filter.mp (heq ▸ hj)
    have hr' := Finset.mem_filter.mp (heq ▸ hrep α)
    exact (hj'.2 x hx).trans (hr'.2 x hx).symm
  have hcover : ∀ x ∈ C.C₁, ∀ j, x j ≠ 0 → ∃ α, j ∈ atoms α := fun x hx j hxj ↦ by
    have hj_act : j ∈ activeCoords C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, hx, hxj⟩
    have hj_in : atomOf C j ∈ Atoms := Finset.mem_image_of_mem (atomOf C) hj_act
    refine ⟨e.symm ⟨atomOf C j, hj_in⟩, ?_⟩
    change j ∈ (e (e.symm ⟨atomOf C j, hj_in⟩)).1
    rw [e.apply_symm_apply]; exact mem_atomOf_self hj_act
  have hsum : ∑ α : Fin m, (atoms α).card ≤ n := by
    have hdisj_set : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint atoms :=
      fun α _ β _ h ↦ hdisj h
    rw [← Finset.card_biUnion hdisj_set]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  exact ⟨m, atoms, rep, hrep, heven, htwo, hdisj, hconst, hcover, hsum⟩

private def projAtom {n m : ℕ} (rep : Fin m → Fin n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun x α := x (rep α)
  map_add' _ _ := by ext α; rfl
  map_smul' _ _ := by ext α; rfl

private def liftAtom {n m : ℕ} (rep : Fin m → Fin n) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun u j := ∑ α : Fin m, if j = rep α then u α else 0
  map_add' u v := by
    ext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp
  map_smul' c u := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp

private def quotCSS {n : ℕ} {C : CSSCode n} (P : AtomPartition C) : CSSCode P.m where
  C₁ := C.C₁.map (projAtom P.rep)
  C₂ := C.C₂.map (projAtom P.rep)
  hsub := Submodule.map_mono C.hsub
  shift := 0

private lemma atomPartition_hammingNorm_eq {n : ℕ} {C : CSSCode n} (P : AtomPartition C)
    {x : Fin n → ZMod 2} (hx : x ∈ C.C₁) :
    hammingNorm x = ∑ α : Fin P.m, if x (P.rep α) ≠ 0 then (P.atoms α).card else 0 := by
  classical
  have hsupp : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) =
      (Finset.univ.filter fun α : Fin P.m ↦ x (P.rep α) ≠ 0).biUnion P.atoms := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hxj ↦ let ⟨α, hα⟩ := P.cover_active x hx j hxj
      ⟨α, by rwa [← P.const_on α j hα x hx], hα⟩,
      fun ⟨α, hxα, hjα⟩ ↦ by rwa [P.const_on α j hjα x hx]⟩
  rw [hammingNorm, hsupp, Finset.card_biUnion (fun α _ β _ h ↦ P.disjoint h), Finset.sum_filter]

private lemma atomPartition_projAtom_injOn {n : ℕ} {C : CSSCode n} (P : AtomPartition C)
    {x : Fin n → ZMod 2} (hx : x ∈ C.C₁) (h0 : projAtom P.rep x = 0) : x = 0 := by
  ext j; by_contra hxj
  obtain ⟨α, hjα⟩ := P.cover_active x hx j hxj
  exact hxj ((P.const_on α j hjα x hx).trans (congrFun h0 α))

private lemma atomPartition_rep_injective {n : ℕ} {C : CSSCode n} (P : AtomPartition C) :
    Function.Injective P.rep := fun α β heq ↦ by
  by_contra hne
  have hdis : Disjoint (P.atoms α) (P.atoms β) := P.disjoint hne
  exact (Finset.disjoint_left.mp hdis) (P.rep_mem α) (heq ▸ P.rep_mem β)

private lemma atomPartition_dotProduct_liftAtom {n : ℕ} {C : CSSCode n} (P : AtomPartition C)
    (x : Fin n → ZMod 2) (u : Fin P.m → ZMod 2) :
    x ⬝ᵥ liftAtom P.rep u = projAtom P.rep x ⬝ᵥ u := by
  simp only [dotProduct, liftAtom, projAtom, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (P.rep α)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hbad; exact absurd (Finset.mem_univ (P.rep α)) hbad

private lemma atomPartition_hammingNorm_liftAtom {n : ℕ} {C : CSSCode n} (P : AtomPartition C)
    (u : Fin P.m → ZMod 2) :
    hammingNorm (liftAtom P.rep u) = hammingNorm u := by
  have hinj := atomPartition_rep_injective P
  have hval : ∀ α : Fin P.m, liftAtom P.rep u (P.rep α) = u α := fun α ↦ by
    simp only [liftAtom, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hinj.ne hβα.symm]
    · intro hbad; exact absurd (Finset.mem_univ α) hbad
  rw [hammingNorm, hammingNorm]
  symm
  refine Finset.card_bij (fun α _ ↦ P.rep α) ?_ ?_ ?_
  · intro α hα; rw [Finset.mem_filter] at hα ⊢
    exact ⟨Finset.mem_univ _, by rw [hval α]; exact hα.2⟩
  · intro α _ β _ h; exact hinj h
  · intro j hj; rw [Finset.mem_filter] at hj
    have hex : ∃ α : Fin P.m, j = P.rep α := by
      by_contra hno; push Not at hno
      have hj0 : (liftAtom P.rep u) j = 0 := by
        simp only [liftAtom, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_eq_zero fun α _ ↦ ite_eq_right fun heq ↦ absurd heq (hno α)
      exact hj.2 hj0
    obtain ⟨α, rfl⟩ := hex
    refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have h2 := hj.2; rwa [hval α] at h2

private lemma atomPartition_quotCSS_props {n : ℕ} {C : CSSCode n} (P : AtomPartition C)
    (hlt : C.C₂ < C.C₁) :
    (quotCSS P).C₂ < (quotCSS P).C₁ ∧ C.cssZDistance ≤ (quotCSS P).cssZDistance := by
  have hltQ : (quotCSS P).C₂ < (quotCSS P).C₁ := by
    refine lt_of_le_of_ne (quotCSS P).hsub fun heq ↦ ?_
    obtain ⟨x₀, hx₀1, hx₀2⟩ := IsConcreteLE.exists_of_lt hlt
    have hmem : projAtom P.rep x₀ ∈ (quotCSS P).C₂ := heq ▸ Submodule.mem_map_of_mem hx₀1
    rcases hmem with ⟨y, hy2, hyx⟩
    have heq0 := atomPartition_projAtom_injOn P (C.C₁.sub_mem hx₀1 (C.hsub hy2))
      (by rw [map_sub, hyx, sub_self])
    exact hx₀2 ((sub_eq_zero.mp heq0) ▸ hy2)
  refine ⟨hltQ, ?_⟩
  obtain ⟨z₀, hz₀2, hz₀1⟩ := exists_dual_diff_of_lt hltQ
  rw [cssZDistance_eq]
  refine le_csInf ⟨hammingNorm z₀, z₀, hz₀2, hz₀1, rfl⟩ ?_
  rintro d ⟨u, hu2, hu1, rfl⟩
  have hl2 : liftAtom P.rep u ∈ Submodule.euclideanDual C.C₂ := by
    rw [Submodule.mem_euclideanDual]
    intro x hx2; rw [atomPartition_dotProduct_liftAtom]
    exact Submodule.mem_euclideanDual.mp hu2 (projAtom P.rep x) (Submodule.mem_map_of_mem hx2)
  have hl1 : liftAtom P.rep u ∉ Submodule.euclideanDual C.C₁ := fun hbad ↦ hu1 <| by
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨x, hx1, rfl⟩; rw [← atomPartition_dotProduct_liftAtom]
    exact Submodule.mem_euclideanDual.mp hbad x hx1
  rw [← atomPartition_hammingNorm_liftAtom P u, ← cssZDistance_eq]
  exact Nat.sInf_le ⟨liftAtom P.rep u, hl2, hl1, rfl⟩

/-- **Nonexistence of small CE CSS codes**: no $w$-constant-excitation CSS code of length
$n \le 9$ with $C_2 < C_1$ can have CSS minimum distance $3$ or greater. -/
theorem no_ce_css_le_nine_dist_three {n w : ℕ} (hn : n ≤ 9) (C : CSSCode n)
    (hlt : C.C₂ < C.C₁) (hCE : IsCECSSCode w C) : C.cssDistance < 3 := by
  classical
  by_contra hge
  rw [CSSCode.cssDistance_def] at hge
  have hX : 3 ≤ C.cssXDistance := by omega
  have hZ : 3 ≤ C.cssZDistance := by omega
  let P := buildAtomPartition C hCE
  let Q := quotCSS P
  obtain ⟨hltQ, hZQ⟩ := atomPartition_quotCSS_props P hlt
  have hZQ3 : 3 ≤ Q.cssZDistance := hZ.trans hZQ
  have h2m : 2 * P.m ≤ n := calc
    2 * P.m = ∑ _ : Fin P.m, 2 := by simp [mul_comm]
    _ ≤ ∑ α : Fin P.m, (P.atoms α).card := Finset.sum_le_sum fun α _ ↦ P.two_le_card α
    _ ≤ n := P.sum_card_le
  have hm_pos : 1 ≤ P.m := by
    by_contra hm0
    obtain ⟨u, _, hu2⟩ := IsConcreteLE.exists_of_lt hltQ
    exact hu2 ((by ext α; exact absurd α.2 (by omega) : u = 0) ▸ Q.C₂.zero_mem)
  obtain ⟨z₀, hz₀2, hz₀1⟩ := exists_dual_diff_of_lt hltQ
  have hwt_le_m : hammingNorm z₀ ≤ P.m := by
    rw [hammingNorm]; exact (Finset.card_le_univ _).trans_eq (by simp)
  have hz0_wt : 3 ≤ hammingNorm z₀ := hZQ3.trans (Nat.sInf_le ⟨z₀, hz₀2, hz₀1, rfl⟩)
  rcases (by omega : P.m = 3 ∨ P.m = 4) with hm3 | hm4
  · have hz_all : ∀ z ∈ Submodule.euclideanDual Q.C₂,
        z ∉ Submodule.euclideanDual Q.C₁ → z = fun _ ↦ 1 := by
      intro z hz2 hz1
      have hw : 3 ≤ hammingNorm z := hZQ3.trans (Nat.sInf_le ⟨z, hz2, hz1, rfl⟩)
      have hcard : (Finset.univ.filter fun α : Fin P.m ↦ z α ≠ 0).card =
          (Finset.univ : Finset (Fin P.m)).card := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun α : Fin P.m ↦ z α ≠ 0)
        rw [Fintype.card_fin] at hle
        rw [Finset.card_univ, Fintype.card_fin]
        rw [hammingNorm] at hw; omega
      have huniv := Finset.eq_univ_of_card _ hcard
      ext α
      have hmem : α ∈ Finset.univ.filter fun α : Fin P.m ↦ z α ≠ 0 := by
        rw [huniv]; exact Finset.mem_univ α
      exact (zmod2_cases (z α)).resolve_left (Finset.mem_filter.mp hmem).2
    have hdual_le : Submodule.euclideanDual Q.C₁ ≤ Submodule.euclideanDual Q.C₂ := fun z hz ↦
      Submodule.mem_euclideanDual.mpr fun x hx1 ↦ Submodule.mem_euclideanDual.mp hz x (Q.hsub hx1)
    have hQ1_bot : Submodule.euclideanDual Q.C₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro h hh; by_contra hh0
      have hadd1 : z₀ + h ∉ Submodule.euclideanDual Q.C₁ := fun hbad ↦ hz₀1 <| by
        rw [show z₀ = (z₀ + h) - h by abel]
        exact (Submodule.euclideanDual Q.C₁).sub_mem hbad hh
      have heq := (hz_all (z₀ + h) ((Submodule.euclideanDual Q.C₂).add_mem hz₀2 (hdual_le hh))
        hadd1).trans (hz_all z₀ hz₀2 hz₀1).symm
      exact hh0 (by simpa using congrArg (· - z₀) heq)
    have hQ1_top : Q.C₁ = ⊤ := by
      rw [← Submodule.euclideanDual_euclideanDual Q.C₁, hQ1_bot,
        Submodule.euclideanDual_bot_eq_top]
    have hall_four : ∀ α : Fin P.m, 4 ≤ (P.atoms α).card := by
      intro α
      let eα : Fin P.m → ZMod 2 := Pi.single α (1 : ZMod 2)
      have he1 : eα ∈ Q.C₁ := hQ1_top ▸ Submodule.mem_top
      have he2 : eα ∉ Q.C₂ := fun hbad ↦ by
        have hdot := Submodule.mem_euclideanDual.mp (hz_all z₀ hz₀2 hz₀1 ▸ hz₀2) eα hbad
        simp [dotProduct, eα] at hdot
      rcases he1 with ⟨x, hx1, hpx⟩
      have hx_le : C.cssXDistance ≤ hammingNorm x :=
        Nat.sInf_le ⟨x, hx1, fun hmem ↦ he2 (hpx ▸ Submodule.mem_map_of_mem hmem), rfl⟩
      have hx_wt : hammingNorm x = (P.atoms α).card := by
        rw [atomPartition_hammingNorm_eq P hx1, Finset.sum_eq_single α]
        · have h1 : projAtom P.rep x α = 1 := by simpa [eα] using congrFun hpx α
          simp [projAtom] at h1; simp [h1]
        · intro β _ hβα
          have h0 : projAtom P.rep x β = 0 := by
            simpa [eα, Pi.single_apply, hβα] using congrFun hpx β
          simp [projAtom] at h0; simp [h0]
        · intro hbad; exact absurd (Finset.mem_univ α) hbad
      rcases P.even_card α with ⟨k, hk⟩; omega
    have hsum12 : 12 ≤ ∑ α : Fin P.m, (P.atoms α).card := calc
      12 = ∑ _ : Fin P.m, 4 := by simp [hm3]
      _ ≤ ∑ α : Fin P.m, (P.atoms α).card := Finset.sum_le_sum fun α _ ↦ hall_four α
    have := P.sum_card_le; omega
  · have hall_two : ∀ α : Fin P.m, (P.atoms α).card = 2 := by
      intro α; by_contra hne2
      have h4 : 4 ≤ (P.atoms α).card := by
        have h2 := P.two_le_card α; rcases P.even_card α with ⟨k, hk⟩; omega
      have hsplit : ∑ β : Fin P.m, (P.atoms β).card =
          (P.atoms α).card + ∑ β ∈ Finset.univ.erase α, (P.atoms β).card :=
        (Finset.add_sum_erase Finset.univ (fun β ↦ (P.atoms β).card) (Finset.mem_univ α)).symm
      have hrest : 6 ≤ ∑ β ∈ Finset.univ.erase α, (P.atoms β).card := calc
        6 = ∑ _ ∈ Finset.univ.erase α, 2 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ α), hm4]
        _ ≤ ∑ β ∈ Finset.univ.erase α, (P.atoms β).card :=
            Finset.sum_le_sum fun β _ ↦ P.two_le_card β
      have := P.sum_card_le; omega
    have hx_double : ∀ x ∈ C.C₁, hammingNorm x = 2 * hammingNorm (projAtom P.rep x) := by
      intro x hx; rw [atomPartition_hammingNorm_eq P hx]
      simp_rw [hall_two, hammingNorm, Finset.card_filter, projAtom, LinearMap.coe_mk,
        AddHom.coe_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hα : x (P.rep α) = 0 <;> simp [hα]
    have hXQ2 : 2 ≤ Q.cssXDistance := by
      rw [cssXDistance_eq]
      refine le_csInf ?_ ?_
      · obtain ⟨x₀, hx₀1, hx₀2⟩ := IsConcreteLE.exists_of_lt hlt
        refine ⟨hammingNorm (projAtom P.rep x₀), projAtom P.rep x₀,
          Submodule.mem_map_of_mem hx₀1, fun ⟨y, hy2, hyx⟩ ↦ hx₀2 ?_, rfl⟩
        exact (sub_eq_zero.mp (atomPartition_projAtom_injOn P (C.C₁.sub_mem hx₀1 (C.hsub hy2))
          (by rw [map_sub, hyx, sub_self]))) ▸ hy2
      · rintro d ⟨u, ⟨x, hx1, rfl⟩, hu2, rfl⟩
        have hle := hX.trans (Nat.sInf_le
          ⟨x, hx1, fun hm ↦ hu2 (Submodule.mem_map_of_mem hm), rfl⟩)
        rw [hx_double x hx1] at hle; omega
    have hZlt := no_css_le_five_dist_two_three (by omega) Q hltQ hXQ2
    omega

/-- Corollary of nonexistence for `[[n, 1, 3]]`: no $w$-constant-excitation CSS code of length
$n \le 9$ has parameters `[[n, 1, 3]]`. -/
theorem no_ce_css_hasParams_one_three_of_le_nine {n w : ℕ} (hn : n ≤ 9) (C : CSSCode n)
    (hCE : IsCECSSCode w C) : ¬ C.HasParams 1 3 := by
  intro hp
  rw [CSSCode.hasParams_iff] at hp
  have hlt : C.C₂ < C.C₁ := lt_of_le_of_ne C.hsub fun heq ↦ by rw [heq] at hp; omega
  have hd := no_ce_css_le_nine_dist_three hn C hlt hCE
  omega

/-- Nonexistence of distance-4 constant-excitation CSS codes of length $n \le 7$. -/
theorem no_ce_css_le_seven_dist_four {n w : ℕ} (hn : n ≤ 7) (C : CSSCode n)
    (hlt : C.C₂ < C.C₁) (hCE : IsCECSSCode w C) : C.cssDistance < 4 := by
  let P := buildAtomPartition C hCE
  obtain ⟨hltQ, hZQ⟩ := atomPartition_quotCSS_props P hlt
  obtain ⟨z₀, hz₀2, hz₀1⟩ := exists_dual_diff_of_lt hltQ
  have hQZ_le_m : (quotCSS P).cssZDistance ≤ P.m := by
    rw [cssZDistance_eq]
    have hmem : hammingNorm z₀ ∈
        { d | ∃ z ∈ Submodule.euclideanDual (quotCSS P).C₂,
          z ∉ Submodule.euclideanDual (quotCSS P).C₁ ∧ hammingNorm z = d } :=
      ⟨z₀, hz₀2, hz₀1, rfl⟩
    refine (Nat.sInf_le hmem).trans ?_
    rw [hammingNorm]; exact (Finset.card_le_univ _).trans_eq (by simp)
  have h2m : 2 * P.m ≤ n := calc
    2 * P.m = ∑ _ : Fin P.m, 2 := by simp [mul_comm]
    _ ≤ ∑ α : Fin P.m, (P.atoms α).card := Finset.sum_le_sum fun α _ ↦ P.two_le_card α
    _ ≤ n := P.sum_card_le
  have hCd_le : C.cssDistance ≤ C.cssZDistance := by
    rw [CSSCode.cssDistance_def]; exact min_le_right _ _
  omega

end AtomBalanceAndSmallCEBounds

section TenQubitDualRailNonexistence

/-- There is no $[5, 3]$ binary even-weight linear code whose dual has minimum weight at least
$3$. -/
theorem no_five_three_even_with_dual_dist_three (C₂ : TauCeti.LinearCode (ZMod 2) (Fin 5))
    (hdim : Module.finrank (ZMod 2) C₂ = 3) (heven : ∀ c ∈ C₂, Even (hammingNorm c)) :
    ¬ ∀ z ∈ Submodule.euclideanDual C₂, z ≠ 0 → 3 ≤ hammingNorm z := by
  intro hdist
  let allOnes : Fin 5 → ZMod 2 := fun _ ↦ 1
  have hall : allOnes ∈ Submodule.euclideanDual C₂ := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have hsum : (∑ j : Fin 5, c j) = ((hammingNorm c : ℕ) : ZMod 2) := by
      rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rcases zmod2_cases (c j) with h | h <;> simp [h]
    simp only [dotProduct, allOnes, mul_one, hsum]
    exact ZMod.natCast_eq_zero_iff_even.mpr (heven c hc)
  have hdual_dim : Module.finrank (ZMod 2) (Submodule.euclideanDual C₂) = 2 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual C₂
    rw [Fintype.card_fin, hdim] at hadd; omega
  have hdual_card : Nat.card (Submodule.euclideanDual C₂) = 4 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2,
      hdual_dim]
    decide
  have hex : ∃ z ∈ Submodule.euclideanDual C₂, z ≠ 0 ∧ z ≠ allOnes := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Submodule.euclideanDual C₂)).image Subtype.val ⊆
        ({0, allOnes} : Finset (Fin 5 → ZMod 2)) := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact by_cases (fun hz0 : z' = 0 ↦ Or.inl hz0) (fun hz0 ↦ Or.inr (hno z' hz' hz0))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hdual_card] at hle
    have hcard2 : ({0, allOnes} : Finset (Fin 5 → ZMod 2)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz, hz0, hz1⟩ := hex
  have hzw : z + allOnes ∈ Submodule.euclideanDual C₂ :=
    (Submodule.euclideanDual C₂).add_mem hz hall
  have hzw0 : z + allOnes ≠ 0 := fun heq ↦ hz1 <| by
    ext j; have hj := congrFun heq j
    rcases zmod2_cases (z j) with h | h <;> simp [allOnes, h] at hj ⊢
  have hsum5 : hammingNorm z + hammingNorm (z + allOnes) = 5 := by
    simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib, Pi.add_apply, allOnes]
    calc ∑ j : Fin 5, ((if z j ≠ 0 then 1 else 0) + (if z j + 1 ≠ 0 then 1 else 0))
        = ∑ _ : Fin 5, 1 := Finset.sum_congr rfl fun j _ ↦ by
            rcases zmod2_cases (z j) with h | h <;> · rw [h]; decide
      _ = 5 := by simp
  have := hdist z hz hz0; have := hdist (z + allOnes) hzw hzw0; omega

/-- No `5`-qubit CSS code with $C_2 < C_1$ yields a dual-rail concatenated `10`-qubit 5-CE CSS
code of distance $3$ or greater. -/
theorem no_ten_one_three_dualRail_ce_css (C : CSSCode 5) (hlt : C.C₂ < C.C₁) :
    (dualRailCSS C).cssDistance < 3 := by
  by_contra hge
  rw [CSSCode.cssDistance_def] at hge
  have hX : 3 ≤ (dualRailCSS C).cssXDistance := by omega
  have hZ : 3 ≤ (dualRailCSS C).cssZDistance := by omega
  rw [cssXDistance_dualRailCSS] at hX
  rw [cssZDistance_dualRailCSS] at hZ
  have hZlt := no_css_le_five_dist_two_three le_rfl C hlt (by omega)
  omega

/-- No `5`-qubit CSS code yields a dual-rail concatenated `[[10, 1, 3]]` 5-CE CSS code. -/
theorem no_ten_one_three_dualRail_ce_css_hasParams (C : CSSCode 5) :
    ¬ (dualRailCSS C).HasParams 1 3 := by
  intro hp
  rw [CSSCode.hasParams_iff, finrank_C1_dualRailCSS, finrank_C2_dualRailCSS] at hp
  have hlt : C.C₂ < C.C₁ := lt_of_le_of_ne C.hsub fun heq ↦ by rw [heq] at hp; omega
  have hd := no_ten_one_three_dualRail_ce_css C hlt
  omega

end TenQubitDualRailNonexistence

end Papers.arxiv_2507_10395

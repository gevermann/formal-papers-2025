module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20980.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Refutation of the L = 1 Zero-Capacity Claim (`eq:L=1-Re0`)

Constructive feedback key-distillation + one-time-pad code `otpL1Code` refuting
`main.tex:353-360` (`eq:L=1-Re0`: "$C_s = 0$ when $L = 1$") in `arXiv:2508.20980v1`
under all standing hypotheses (`not_eq_L1_Re0`).
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section
/-! ### Part A: Refutation of `eq:L=1-Re0` ($C_s = 0$ when $L = 1$) -/

private def bitsToNat : ∀ (m : ℕ), (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat m (fun r ↦ f r.succ)

private lemma bitsToNat_lt : ∀ (m : ℕ) (f : Fin m → Bool), bitsToNat m f < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, f => by
      have h := bitsToNat_lt m (fun r ↦ f r.succ)
      simp only [bitsToNat, pow_succ']; cases f 0 <;> simp <;> omega

private lemma bitsToNat_testBit :
    ∀ (m n : ℕ), n < 2 ^ m → bitsToNat m (fun r : Fin m ↦ Nat.testBit n r.val) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | m + 1, n, hn => by
      have hd : n / 2 < 2 ^ m := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ, mul_comm] using hn
      have hs : (fun r : Fin m ↦ Nat.testBit n (r.succ : Fin (m + 1)).val) =
          fun r : Fin m ↦ Nat.testBit (n / 2) r.val :=
        funext fun r ↦ by rw [Fin.val_succ, Nat.testBit_succ]
      simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero, hs, bitsToNat_testBit m (n / 2) hd]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> simp [h0] <;> omega

private def oneHotZeroAllowed : AllowedInput 2 2 :=
  ⟨oneHotBeam 0, by rw [bbpCost_oneHotBeam]; norm_num⟩

private def boolConstAllowed (b : Bool) : AllowedInput 2 2 :=
  ⟨fun _ ↦ b, by
    rw [bbpCost_def, bbpCostNat_def]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin 2))
      fun _ ↦ b = true).trans (by simp)⟩

/-- Explicit feedback key-distillation + one-time-pad code for `K = 2`, `L = 1`, `B = 2`
transmitting `ℓ / 2` secret bits across `ℓ` channel uses. -/
def otpL1Code (ℓ : ℕ) : BBPFeedbackCode (2 ^ (ℓ / 2)) 2 ℓ 1 2 where
  encoder t w hist :=
    if _ht : t.val < 2 * (ℓ / 2) then
      if _hev : t.val % 2 = 0 then PMF.pure oneHotZeroAllowed
      else
        let k : Bool := (hist ⟨t.val - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.1
        PMF.pure (boolConstAllowed (xor (Nat.testBit w.val (t.val / 2)) k))
    else PMF.pure (zeroAllowedInput 2 (by norm_num))
  decoder _sL yL :=
    ⟨bitsToNat (ℓ / 2) fun r : Fin (ℓ / 2) ↦
        xor (yL ⟨2 * r.val + 1, by omega⟩) (yL ⟨2 * r.val, by omega⟩),
      bitsToNat_lt _ _⟩

private lemma otpL1Code_decode_eq_of_ne_zero {ℓ : ℕ}
    {ω : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2}
    (hω : codeJointPMF (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) ω ≠ 0) :
    (otpL1Code ℓ).decoder ω.sL (sampleYL Nat.one_pos ω) = ω.w := by
  rw [codeJointPMF_apply] at hω
  have hfac : ∀ t : Fin (ℓ * 1),
      (otpL1Code ℓ).encoder t ω.w (codeHistory Nat.one_pos ω t) (ω.x t) ≠ 0 := fun t h0 ↦
    hω (by rw [Finset.prod_eq_zero (Finset.mem_univ t) h0, mul_zero])
  ext; change bitsToNat (ℓ / 2) (fun r : Fin (ℓ / 2) ↦ xor (sampleYL Nat.one_pos ω
    ⟨2 * r.val + 1, by omega⟩) (sampleYL Nat.one_pos ω ⟨2 * r.val, by omega⟩)) = ω.w.val
  have hbits : (fun r : Fin (ℓ / 2) ↦ xor (sampleYL Nat.one_pos ω ⟨2 * r.val + 1, by omega⟩)
      (sampleYL Nat.one_pos ω ⟨2 * r.val, by omega⟩)) =
      fun r : Fin (ℓ / 2) ↦ Nat.testBit ω.w.val r.val := funext fun r ↦ by
    let tO : Fin (ℓ * 1) := ⟨2 * r.val + 1, by omega⟩
    have hO := hfac tO; simp only [otpL1Code] at hO; split_ifs at hO with ht hev
    · dsimp [tO] at hev; omega
    · simp only [PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Decidable.not_not] at hO
      let tP : Fin (ℓ * 1) :=
        ⟨(⟨tO.val - 1, by simp [tO]⟩ : Fin tO.val).val,
          Nat.lt_trans (Nat.sub_lt (by dsimp [tO]; omega) Nat.one_pos) tO.isLt⟩
      have ht' : tP = ⟨2 * r.val, by have := r.isLt; omega⟩ := by ext; simp [tP, tO]
      have hk : (codeHistory Nat.one_pos ω tO ⟨tO.val - 1, by simp [tO]⟩).2.1 =
          sampleYL Nat.one_pos ω ⟨2 * r.val, by have := r.isLt; omega⟩ := by
        change bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1 =
          sampleYL Nat.one_pos ω ⟨2 * r.val, by have := r.isLt; omega⟩
        rw [sampleYL_def, ht']
      have hyO : sampleYL Nat.one_pos ω tO = xor (Nat.testBit ω.w.val r.val)
          (sampleYL Nat.one_pos ω ⟨2 * r.val, by have := r.isLt; omega⟩) := by
        change bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tO)) (ω.x tO).1 = _
        rw [hO, hk, bbpOutput_def]
        simp [boolConstAllowed, show tO.val / 2 = r.val by dsimp [tO]; omega]
      rw [hyO]; cases Nat.testBit ω.w.val r.val <;>
        cases sampleYL Nat.one_pos ω ⟨2 * r.val, by have := r.isLt; omega⟩ <;> rfl
    · exfalso; exact ht (by dsimp [tO]; have := r.isLt; omega)
  rw [hbits]; exact bitsToNat_testBit (ℓ / 2) ω.w.val ω.w.isLt

/-- Zero decoding error probability for `otpL1Code ℓ`. -/
theorem otpL1Code_errorProb_eq_zero (ℓ : ℕ) :
    codeErrorProb (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) = 0 := by
  rw [codeErrorProb_def, Measure.real, codeMeasure_def]
  have hz : (codeJointPMF (Nat.pow_pos (by decide)) (by decide) Nat.one_pos
      (otpL1Code ℓ)).toMeasure
      {ω | (otpL1Code ℓ).decoder ω.sL (sampleYL Nat.one_pos ω) ≠ ω.w} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    exact fun ω hs hm ↦ hm (otpL1Code_decode_eq_of_ne_zero ((PMF.mem_support_iff _ ω).1 hs))
  simp [hz]

private def flipSL {ℓ : ℕ} (d : Fin (2 ^ (ℓ / 2))) (sL : Fin ℓ → Fin 2) : Fin ℓ → Fin 2 :=
  fun i ↦ if _ : i.val < 2 * (ℓ / 2) ∧ i.val % 2 = 0 ∧ Nat.testBit d.val (i.val / 2) then
    ⟨1 - (sL i).val, by omega⟩ else sL i

private def flipSample {ℓ : ℕ} (d : Fin (2 ^ (ℓ / 2)))
    (ω : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2) : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2 :=
  ⟨⟨ω.w.val ^^^ d.val, Nat.xor_lt_two_pow ω.w.isLt d.isLt⟩, flipSL d ω.sL, ω.sE, ω.x⟩

private lemma flipSample_flipSample {ℓ : ℕ} (d : Fin (2 ^ (ℓ / 2)))
    (ω : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2) : flipSample d (flipSample d ω) = ω := by
  have hsl : flipSL d (flipSL d ω.sL) = ω.sL := funext fun i ↦ by
    simp only [flipSL]; split_ifs with h
    · ext; have := (ω.sL i).isLt; dsimp only; omega
    · rfl
  ext <;> simp [flipSample, Nat.xor_assoc, hsl]

private lemma codeJointPMF_otpL1Code_flipSample {ℓ : ℕ} (d : Fin (2 ^ (ℓ / 2)))
    (ω : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2) :
    codeJointPMF (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ)
        (flipSample d ω) =
      codeJointPMF (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) ω := by
  rw [codeJointPMF_apply, codeJointPMF_apply]; congr 1
  by_cases hE : ∀ r : Fin (ℓ / 2), ω.x ⟨2 * r.val, by omega⟩ = oneHotZeroAllowed
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [otpL1Code, flipSample]; split_ifs with ht hev
    · rfl
    · let tP : Fin (ℓ * 1) := ⟨t.val - 1, by omega⟩
      have hxP : ω.x tP = oneHotZeroAllowed := by
        simpa [tP, show 2 * (t.val / 2) = t.val - 1 by omega] using hE ⟨t.val / 2, by omega⟩
      have hidx : bbpBlockIdx Nat.one_pos tP = ⟨t.val - 1, by omega⟩ := by
        ext; rw [bbpBlockIdx_def, Nat.div_one]
      have hf : bbpOutput (flipSL d ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1 = xor
          (bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1)
          (Nat.testBit d.val (t.val / 2)) := by
        rw [hxP, hidx]; simp only [flipSL, bbpOutput_def, oneHotZeroAllowed, oneHotBeam_apply]
        have hd : (t.val - 1) / 2 = t.val / 2 := by omega
        split_ifs with hc
        · have hlt := (ω.sL ⟨t.val - 1, by omega⟩).isLt
          have htb : Nat.testBit d.val (t.val / 2) = true := by simpa [hd] using hc.2.2
          rw [htb]; rcases (by omega : (ω.sL ⟨t.val - 1, by omega⟩).val = 0 ∨
            (ω.sL ⟨t.val - 1, by omega⟩).val = 1) with ha | ha <;> simp [Fin.ext_iff, ha]
        · have htb : Nat.testBit d.val (t.val / 2) = false :=
            Bool.eq_false_iff.2 fun h ↦ hc ⟨by omega, by omega, by simpa [hd] using h⟩
          simp [htb]
      have hx : xor (Nat.testBit (ω.w.val ^^^ d.val) (t.val / 2))
            (bbpOutput (flipSL d ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1) =
          xor (Nat.testBit ω.w.val (t.val / 2))
            (bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1) := by
        rw [Nat.testBit_xor, hf]
        cases Nat.testBit ω.w.val (t.val / 2) <;> cases Nat.testBit d.val (t.val / 2) <;>
          cases bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1 <;> rfl
      change PMF.pure (boolConstAllowed (xor (Nat.testBit (ω.w.val ^^^ d.val) (t.val / 2))
        (bbpOutput (flipSL d ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1))) (ω.x t) =
        PMF.pure (boolConstAllowed (xor (Nat.testBit ω.w.val (t.val / 2))
          (bbpOutput (ω.sL (bbpBlockIdx Nat.one_pos tP)) (ω.x tP).1))) (ω.x t)
      rw [hx]
    · rfl
  · push Not at hE; obtain ⟨r, hr⟩ := hE; let t0 : Fin (ℓ * 1) := ⟨2 * r.val, by omega⟩
    have hz : ∀ ω' : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2, ω'.x t0 = ω.x t0 →
        (otpL1Code ℓ).encoder t0 ω'.w (codeHistory Nat.one_pos ω' t0) (ω'.x t0) = 0 := by
      intro ω' hx; simp only [otpL1Code, dite_eq_left (by dsimp [t0]; omega : t0.val < 2 * (ℓ / 2)),
        dite_eq_left (by simp [t0] : t0.val % 2 = 0), PMF.pure_apply, hx]
      simpa [t0, eq_comm] using hr
    rw [Finset.prod_eq_zero (Finset.mem_univ t0) (hz (flipSample d ω) rfl),
      Finset.prod_eq_zero (Finset.mem_univ t0) (hz ω rfl)]

private lemma codeMeasure_w_sL {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (w : Fin M) (sL : Fin ℓ → Fin K) :
    codeMeasure hM hK hL C {ω | ω.w = w ∧ ω.sL = sL} =
      (M : ℝ≥0∞)⁻¹ * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let q : BBPSample M K ℓ L B → Fin M × (Fin ℓ → Fin K) := fun ω ↦ (ω.w, ω.sL)
  rw [codeMeasure_def, show {ω : BBPSample M K ℓ L B | ω.w = w ∧ ω.sL = sL} = q ⁻¹' {(w, sL)} by
      ext ω; simp [q], ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    show q = (fun z : Fin M × (Fin ℓ → Fin K) × (Fin ℓ → Fin K) ↦ (z.1, z.2.1)) ∘
      (fun ω ↦ (ω.w, ω.sL, ω.sE)) from rfl, ← PMF.map_comp, PMF.map_apply,
    tsum_fintype (L := .unconditional _), Fintype.sum_prod_type,
    Finset.sum_eq_single w _ (by simp), Fintype.sum_prod_type, Finset.sum_eq_single sL _ (by simp)]
  · have hc : ((K ^ ℓ : ℕ) : ℝ≥0∞) * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.pow_pos hK).ne') (ENNReal.natCast_ne_top _)
    simp only [ite_true, map_wSLSE_codeJointPMF_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm, hc, mul_one]
  · exact fun sL' _ hsL' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsL'.symm]
  · exact fun w' _ hw' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hw'.symm]

private lemma codeMeasure_w {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L)
    (C : BBPFeedbackCode M K ℓ L B) (w : Fin M) :
    codeMeasure hM hK hL C {ω | ω.w = w} = (M : ℝ≥0∞)⁻¹ := by
  classical
  have hpart : {ω : BBPSample M K ℓ L B | ω.w = w} =
      ⋃ sL ∈ (Finset.univ : Finset (Fin ℓ → Fin K)), {ω | ω.w = w ∧ ω.sL = sL} := by
    ext ω; simp [eq_comm]
  rw [hpart, MeasureTheory.measure_biUnion_finset ?_ (fun _ _ ↦ MeasurableSet.of_discrete)]
  · simp_rw [codeMeasure_w_sL hM hK hL C w _]
    have hc : ((K ^ ℓ : ℕ) : ℝ≥0∞) * ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.pow_pos hK).ne') (ENNReal.natCast_ne_top _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_left_comm, hc, mul_one]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.2.symm.trans h2.2)

private lemma codeMeasure_w_indep_sL {M K ℓ L : ℕ} {B : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (C : BBPFeedbackCode M K ℓ L B) :
    (·.w) ⟂ᵢ[codeMeasure hM hK hL C] (·.sL) := by
  classical
  rw [← mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, mutualInfoRV_def, mutualInfo_eq_zero_iff,
    Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Measure.ext_iff_singleton]
  intro ⟨w, sL⟩
  conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (w, sL)),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton w),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton sL),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  have hsL : codeMeasure hM hK hL C (BBPSample.sL ⁻¹' {sL}) = ((K ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
    have hp : BBPSample.sL ⁻¹' ({sL} : Set _) = ⋃ w' ∈ (Finset.univ : Finset (Fin M)),
        {ω : BBPSample M K ℓ L B | ω.w = w' ∧ ω.sL = sL} := by ext ω; simp
    rw [hp, MeasureTheory.measure_biUnion_finset ?_ (fun _ _ ↦ MeasurableSet.of_discrete)]
    · simp_rw [codeMeasure_w_sL hM hK hL C _ sL]
      have hc : (M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, hc, one_mul]
    · intro a _ b _ hab
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.1.symm.trans h2.1)
  have hinter : BBPSample.w ⁻¹' {w} ∩ BBPSample.sL ⁻¹' {sL} =
      {ω : BBPSample M K ℓ L B | ω.w = w ∧ ω.sL = sL} := rfl
  have hw : codeMeasure hM hK hL C (BBPSample.w ⁻¹' {w}) = (M : ℝ≥0∞)⁻¹ :=
    codeMeasure_w hM hK hL C w
  rw [hinter, codeMeasure_w_sL, hw, hsL]

/-- Under `otpL1Code ℓ`, the secret message `W` is independent of `(Y^{(e), n}, S^{(e), ℓ})`. -/
theorem otpL1Code_w_indep_eve (ℓ : ℕ) :
    (·.w) ⟂ᵢ[codeMeasure (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ)]
      (fun ω ↦ (sampleYE Nat.one_pos ω, ω.sE)) := by
  classical
  let _ : Fintype (BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2) := Fintype.ofFinite _
  let μ := codeMeasure (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ)
  let Z : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2 → (Fin (ℓ * 1) → Bool) × (Fin ℓ → Fin 2) :=
    fun ω ↦ (sampleYE Nat.one_pos ω, ω.sE)
  have hfib : ∀ w z, μ ((·.w) ⁻¹' {w} ∩ Z ⁻¹' {z}) = μ ((·.w) ⁻¹' {0} ∩ Z ⁻¹' {z}) := by
    intro w z
    let e : BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2 ≃ BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2 :=
      ⟨flipSample w, flipSample w, flipSample_flipSample w, flipSample_flipSample w⟩
    simp only [μ, codeMeasure_def, PMF.toMeasure_apply_fintype]
    refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun ω _ ↦ ?_)
    have hev : (flipSample w ω).w = w ↔ ω.w = 0 := by
      simp only [flipSample, Fin.ext_iff, Fin.val_zero]
      exact ⟨fun h ↦ by simpa [Nat.xor_assoc] using congrArg (· ^^^ w.val) h, fun h ↦ by simp [h]⟩
    have hZ : Z (flipSample w ω) = Z ω := by simp [Z, sampleYE_def, flipSample]
    simp only [e, Equiv.coe_fn_symm_mk, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, hev, hZ, codeJointPMF_otpL1Code_flipSample]
  have hsing : ∀ w z, μ ((·.w) ⁻¹' {w} ∩ Z ⁻¹' {z}) = μ ((·.w) ⁻¹' {w}) * μ (Z ⁻¹' {z}) := by
    intro w z
    have hpart : μ (Z ⁻¹' {z}) = ∑ w' : Fin (2 ^ (ℓ / 2)), μ ((·.w) ⁻¹' {w'} ∩ Z ⁻¹' {z}) := by
      simp only [μ, codeMeasure_def, PMF.toMeasure_apply_fintype]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_eq_single ω.w _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      · by_cases h : Z ω = z <;> simp [h]
      · intro w' _ hw'; simp [hw'.symm]
    have hmul : ((2 ^ (ℓ / 2) : ℕ) : ℝ≥0∞) * μ ((·.w) ⁻¹' {w} ∩ Z ⁻¹' {z}) = μ (Z ⁻¹' {z}) := by
      rw [hpart]; simp_rw [fun w' ↦ (hfib w' z).trans (hfib w z).symm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hw : μ ((·.w) ⁻¹' {w}) = ((2 ^ (ℓ / 2) : ℕ) : ℝ≥0∞)⁻¹ :=
      codeMeasure_w (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) w
    rw [hw, ← hmul, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr
        (Nat.pow_pos (by decide)).ne') (ENNReal.natCast_ne_top _), one_mul]
  rw [← mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, mutualInfoRV_def, mutualInfo_eq_zero_iff,
    Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    Measure.ext_iff_singleton]
  intro ⟨w, z⟩; conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (w, z)),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton w),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton z),
    ← Set.singleton_prod_singleton, Set.mk_preimage_prod, hsing w z]

/-- Exact equivocation rate `((ℓ / 2 : ℕ) : ℝ) / (ℓ : ℝ)` for `otpL1Code ℓ`. -/
theorem otpL1Code_equivocationRate {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    equivocationRate (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) =
      ((ℓ / 2 : ℕ) : ℝ) / (ℓ : ℝ) := by
  rw [equivocationRate_def]
  let _ : Fintype (BBPSample (2 ^ (ℓ / 2)) 2 ℓ 1 2) := Fintype.ofFinite _
  let μ := codeMeasure (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ)
  have hcond : bitCondEntropyRV (·.w) (fun ω ↦ (sampleYE Nat.one_pos ω, ω.sE)) μ =
      bitEntropyRV (·.w) μ := by
    rw [bitCondEntropyRV_def, bitEntropyRV_def,
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).2 (otpL1Code_w_indep_eve ℓ)]
  have hmap : ∀ w : Fin (2 ^ (ℓ / 2)),
      (μ.map (·.w)) {w} = (Fintype.card (Fin (2 ^ (ℓ / 2))) : ℝ≥0∞)⁻¹ := fun w ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), Fintype.card_fin]
    exact codeMeasure_w (Nat.pow_pos (by decide)) (by decide) Nat.one_pos (otpL1Code ℓ) w
  have hent : bitEntropyRV (·.w) μ = ((ℓ / 2 : ℕ) : ℝ) := by
    rw [bitEntropyRV_def, shannonEntropyRVReal_def,
      (shannonEntropyReal_eq_log_card_iff (μ.map (·.w))).2 hmap, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hcond, hent, mul_one]

/-- Secrecy rate `1 / 3` is achievable at `K = 2`, `L = 1`, `B = 2`. -/
theorem isAchievableSecrecyRate_two_one_two_third :
    IsAchievableSecrecyRate 2 1 2 (1 / 3) := by
  rw [isAchievableSecrecyRate_def]
  refine ⟨by norm_num, by omega, by omega, by norm_num, fun _ _ ε hε ↦ ⟨3, by omega, fun ℓ hℓ ↦ ?_⟩⟩
  refine ⟨2 ^ (ℓ / 2), Nat.pow_pos (by decide), otpL1Code ℓ, ?_, ?_, ?_⟩
  · have hlog : Real.logb 2 ((2 ^ (ℓ / 2) : ℕ) : ℝ) = ((ℓ / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h3 : (ℓ : ℝ) ≤ 3 * ((ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 3 * (ℓ / 2))
    rw [hlog, mul_one, le_div_iff₀ (by positivity)]; linarith
  · rw [otpL1Code_errorProb_eq_zero ℓ]; exact hε.le
  · rw [otpL1Code_equivocationRate (by omega)]
    have h3 : (ℓ : ℝ) ≤ 3 * ((ℓ / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 3 * (ℓ / 2))
    have : (1 / 3 : ℝ) ≤ ((ℓ / 2 : ℕ) : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- Every achievable secrecy rate at `(K = 2, L = 1, B = 2)` is at most `1` (via Fano). -/
theorem bddAbove_isAchievableSecrecyRate_L1 :
    BddAbove {R : ℝ | IsAchievableSecrecyRate 2 1 2 R} := by
  refine ⟨1, fun R hR ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let ε : ℝ := min ((R - 1) / (R + 2)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_bound : ε * (R + 2) ≤ R - 1 := (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
  change IsAchievableSecrecyRate 2 1 2 R at hR; rw [isAchievableSecrecyRate_def] at hR
  obtain ⟨_, _, _, _, hspec⟩ := hR
  obtain ⟨ℓ₀, _, hcodes⟩ := hspec (by decide) Nat.one_pos ε hε_pos
  let ℓ : ℕ := max ℓ₀ (Nat.ceil (1 / ε) + 1)
  have hℓ_eps : 1 / (ℓ : ℝ) < ε := by
    have h2 : ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast le_max_right ℓ₀ (Nat.ceil (1 / ε) + 1)
    have hceil : (1 / ε : ℝ) < (ℓ : ℝ) := by push_cast at h2; linarith [Nat.le_ceil (1 / ε)]
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε_pos).1 hceil]
  obtain ⟨M, hM, C, hRate, hErr, _⟩ := hcodes ℓ (le_max_left _ _)
  rcases Nat.lt_or_ge M 2 with hM1 | hM2
  · have : M = 1 := by omega
    subst this; simp at hRate; linarith
  · let μ := codeMeasure hM (by decide) Nat.one_pos C
    let _ : Fintype (BBPSample M 2 ℓ 1 2) := Fintype.ofFinite _
    let W : BBPSample M 2 ℓ 1 2 → Fin M := (·.w)
    let YL : BBPSample M 2 ℓ 1 2 → (Fin (ℓ * 1) → Bool) := sampleYL Nat.one_pos
    let sLYL : BBPSample M 2 ℓ 1 2 → (Fin (ℓ * 1) → Bool) × (Fin ℓ → Fin 2) := fun ω ↦ (YL ω, ω.sL)
    have hW_m : AEMeasurable W μ := Measurable.of_discrete.aemeasurable
    have hYL_m : AEMeasurable YL μ := Measurable.of_discrete.aemeasurable
    have hsL_m : AEMeasurable (fun ω : BBPSample M 2 ℓ 1 2 ↦ ω.sL) μ :=
      Measurable.of_discrete.aemeasurable
    have hsLYL_m : AEMeasurable sLYL μ := Measurable.of_discrete.aemeasurable
    have hind : W ⟂ᵢ[μ] (·.sL) := codeMeasure_w_indep_sL hM (by decide) Nat.one_pos C
    have hW_le : shannonEntropyRVReal W μ ≤
        shannonEntropyRVReal YL μ + condEntropyRVReal W sLYL μ := by
      have hcond_sL : condEntropyRVReal W (·.sL) μ = shannonEntropyRVReal W μ :=
        (condEntropyRVReal_eq_shannonEntropyRVReal_iff hW_m hsL_m).2 hind
      have hcomp : shannonEntropyRVReal (fun ω ↦ (W ω, ω.sL)) μ ≤
          shannonEntropyRVReal (fun ω ↦ (W ω, sLYL ω)) μ :=
        shannonEntropyRVReal_comp_le (hW_m.prodMk hsLYL_m)
          (f := fun p : Fin M × (Fin (ℓ * 1) → Bool) × (Fin ℓ → Fin 2) ↦ (p.1, p.2.2))
          Measurable.of_discrete
      linarith [shannonEntropyRVReal_prod_eq_right hW_m hsL_m,
        shannonEntropyRVReal_prod_eq_right hW_m hsLYL_m,
        shannonEntropyRVReal_prod_le_add hYL_m hsL_m]
    have hYL_le : shannonEntropyRVReal YL μ ≤ (ℓ : ℝ) * Real.log 2 := by
      have hcard := bitEntropyRV_le_logb_card YL μ hYL_m
      rw [bitEntropyRV_def, div_le_iff₀ (Real.log_pos (by norm_num))] at hcard
      have hc : Real.logb 2 (Fintype.card (Fin (ℓ * 1) → Bool) : ℝ) = (ℓ : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_one, Nat.cast_pow,
          Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rwa [hc] at hcard
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log (X := Fin M) (by simpa using hM2)
      hW_m hsLYL_m (gHat := fun p ↦ C.decoder p.2 p.1) Measurable.of_discrete
    have hpe_le : μ.real {ω | C.decoder (sLYL ω).2 (sLYL ω).1 ≠ W ω} ≤ ε := by
      simpa [μ, codeErrorProb_def, sLYL, YL, W] using hErr
    have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hW_unif : ∀ w : Fin M, μ.map W {w} = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := fun w ↦ by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), Fintype.card_fin]
      exact codeMeasure_w hM (by decide) Nat.one_pos C w
    have hlogM_le : Real.logb 2 M ≤ (ℓ : ℝ) + 1 + ε * Real.logb 2 M := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hb := Real.binEntropy_le_log_two
        (p := μ.real {ω | C.decoder (sLYL ω).2 (sLYL ω).1 ≠ W ω})
      have hm1 : μ.real {ω | C.decoder (sLYL ω).2 (sLYL ω).1 ≠ W ω} *
          Real.log ((Fintype.card (Fin M) : ℝ) - 1) ≤ ε * Real.log M := by
        rw [Fintype.card_fin]
        exact mul_le_mul hpe_le (Real.log_le_log (by linarith) (by linarith))
          (Real.log_nonneg (by linarith)) hε_pos.le
      have hW_eq : shannonEntropyRVReal W μ = Real.log M := by
        rw [shannonEntropyRVReal_def]
        simpa [Fintype.card_fin] using (shannonEntropyReal_eq_log_card_iff (μ.map W)).2 hW_unif
      have hcomb : Real.log M ≤ (ℓ : ℝ) * Real.log 2 + Real.log 2 + ε * Real.log M := by linarith
      rw [Real.logb]
      have hdiv := div_le_div_of_nonneg_right hcomb hlog2_pos.le
      have hsimpl : ((ℓ : ℝ) * Real.log 2 + Real.log 2 + ε * Real.log M) / Real.log 2 =
          (ℓ : ℝ) + 1 + ε * (Real.log M / Real.log 2) := by field_simp [hlog2_pos.ne']
      linarith
    have hℓ_pos : (0 : ℝ) < ℓ := by positivity
    have hM_div : (1 - ε) * (Real.logb 2 M / (ℓ : ℝ)) ≤ 1 + 1 / (ℓ : ℝ) := by
      rw [show (1 - ε) * (Real.logb 2 M / (ℓ : ℝ)) = ((1 - ε) * Real.logb 2 M) / (ℓ : ℝ) by ring,
        show 1 + 1 / (ℓ : ℝ) = ((ℓ : ℝ) + 1) / (ℓ : ℝ) by field_simp [hℓ_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
    have hR_bound : (1 - ε) * R ≤ 1 + 1 / (ℓ : ℝ) :=
      (mul_le_mul_of_nonneg_left (by simpa using hRate) (by linarith)).trans hM_div
    linarith

/-- `1 / 3 ≤ secrecyCapacity 2 1 2`. -/
theorem one_third_le_secrecyCapacity_2_1_2 : (1 / 3 : ℝ) ≤ secrecyCapacity 2 1 2 := by
  rw [secrecyCapacity_def]
  exact le_csSup bddAbove_isAchievableSecrecyRate_L1 isAchievableSecrecyRate_two_one_two_third

/-- `0 < secrecyCapacity 2 1 2`. -/
theorem secrecyCapacity_2_1_2_pos : 0 < secrecyCapacity 2 1 2 :=
  lt_of_lt_of_le (by norm_num) one_third_le_secrecyCapacity_2_1_2

/-- **Refutation of `eq:L=1-Re0` (`main.tex:353-360`)**: It is false that
`secrecyCapacity K L B = 0` whenever `L = 1` under the standing hypotheses `0 < K`, `0 ≤ B`. -/
theorem not_eq_L1_Re0 :
    ¬ (∀ K L : ℕ, ∀ B : ℝ, 0 < K → L = 1 → 0 ≤ B → secrecyCapacity K L B = 0) := by
  intro h; linarith [h 2 1 2 (by omega) rfl (by norm_num), secrecyCapacity_2_1_2_pos]

/-- Standing-hypothesis non-vacuity witness for the `L = 1` counterexample regime
`(K = 2, L = 1, B = 2)`. -/
theorem l1_counterexample_nonvacuous :
    ∃ (K L : ℕ) (B : ℝ) (x₀ x₁ : AllowedInput K B),
      0 < K ∧ L = 1 ∧ 0 ≤ B ∧ bbpCost x₀.1 = 0 ∧ bbpCost x₁.1 = 1 ∧
        IsAchievableSecrecyRate K L B 0 ∧ 0 < secrecyCapacity K L B :=
  ⟨2, 1, 2, zeroAllowedInput 2 (by norm_num), ⟨oneHotBeam 0, by simp⟩,
    by omega, rfl, by norm_num, by simp [zeroAllowedInput_def], by simp,
    isAchievableSecrecyRate_zero (by omega) (by omega) (by norm_num),
    secrecyCapacity_2_1_2_pos⟩

end

end Papers.arxiv_2508_20980

end

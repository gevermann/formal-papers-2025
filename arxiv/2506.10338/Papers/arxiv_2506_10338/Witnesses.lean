module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.ADSecurity
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Formalization Note Counterexample and Joint Non-Vacuity Witnesses

This module provides:
1. A compiling counterexample (`trivialSkeAdversary`, `dbeAD_adCca_insecure_of_trivial_ske`)
   showing that Theorem 5.2 (`thm:dbe-adcca-sec`) strictly requires the SKE one-message
   indistinguishability (OMI) hypothesis used in Lemmas 5.4 and 5.5 (`main.tex` L1163–1166 vs.
   L1213): if `SKE` leaks the session key (`encrypt _ m = pure m`), then `DBE_AD` is broken with
   exact AD-CCA guessing advantage `1/2 - 1/(2 * |CK|)` regardless of the security of `DBE_SS` and
   `OTS`.
2. A concrete, non-degenerate joint non-vacuity witness (`p = 5`, `L = 2` users / `4` semi-static
   slots, `ℓb = 2` with `2^2 = 4 ≤ 5`, `BilinearGroup.zmod 5`, one-time pad SKE over `ZMod 5`,
   correct OTS over `ZMod 5`, and a non-trivial 1-query adversary) proving simultaneous
   inhabitability of all hypotheses of Theorems 4.1, 4.2, 5.1, 5.2, and Lemma 3.1.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Counterexample: Necessity of SKE OMI Security in Theorem 5.2 -/

section SKECounterexample

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK VK SK_OTS Sig AU : Type}

/-- Concrete 0-query AD-CCA adversary that returns `false` iff `CH*.CM.ct0 = ckChal`. -/
@[expose] def trivialSkeAdversary [DecidableEq CK] :
    ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CK Sig VK) CK AU Unit where
  phase1 _ := pure (∅, ())
  phase2 _ chal := pure (decide (chal.1.cm.ct0 ≠ chal.2))

/-- Formalization Note witness for Theorem 5.2 (`thm:dbe-adcca-sec`): if `ske.cipher.encrypt`
outputs the plaintext directly (`fun _ m ↦ pure m`), then regardless of the SS-CCA security of
`dbeSS` or the SUF security of `ots`, the explicit 0-query adversary `trivialSkeAdversary` breaks
`DBE_AD` AD-CCA security with exact guessing advantage `1/2 - 1/(2 * |CK|)` (at least `1/4`
whenever `|CK| ≥ 2`). -/
theorem dbeAD_adCca_insecure_of_trivial_ske [Fintype CK] [Nonempty CK] [DecidableEq CK]
    [DecidableEq CH_SS] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CK)
    (htriv : ∀ k m, ske.cipher.encrypt k m = pure m)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CK) Sig)
    (au₀ : AU) :
    (adCcaAdvantage (dbeADScheme dbeSS ske ots) au₀
      (trivialSkeAdversary (L := L) (PP := PP) (USK_SS := USK_SS) (UPK_SS := UPK_SS)
        (CH_SS := CH_SS) (CK := CK) (Sig := Sig) (VK := VK) (AU := AU)) : ℝ) =
      1 / 2 - 1 / (2 * (Fintype.card CK : ℝ)) := by
  let A := trivialSkeAdversary (L := L) (PP := PP) (USK_SS := USK_SS) (UPK_SS := UPK_SS)
    (CH_SS := CH_SS) (CK := CK) (Sig := Sig) (VK := VK) (AU := AU)
  have h2 : 2 * adCcaAdvantage (dbeADScheme dbeSS ske ots) au₀ A =
      Experiment.advantage
        (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A false)
        (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A true) :=
    (Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A)).symm
  have h2R := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Experiment.coe_advantage] at h2R
  have hfalse :
      ProbComp.eval (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A false) = PMF.pure false := by
    rw [eval_adCcaWorld]
    simp only [A, trivialSkeAdversary, dbeADScheme_setup, dbeADScheme_encaps, eval_dbeADEncaps,
      htriv, ProbOracleComp.runState_pure, StateT.run_pure, Finset.empty_subset, ↓reduceIte,
      Bool.false_eq_true, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ne_eq,
      not_true_eq_false, decide_false]
    simp_rw [PMF.bind_const]
  have htrue :
      ProbComp.eval (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A true) =
        (PMF.uniformOfFintype CK).bind fun ckReal ↦
          (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand) := by
    rw [eval_adCcaWorld]
    simp only [A, trivialSkeAdversary, dbeADScheme_setup, dbeADScheme_encaps, eval_dbeADEncaps,
      htriv, ProbOracleComp.runState_pure, StateT.run_pure, Finset.empty_subset, ↓reduceIte,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    trans ((ProbComp.eval dbeSS.setup).bind fun _ ↦
      (PMF.uniformOfFintype CK).bind fun ckReal ↦
        (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
    · refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
      trans ((ProbComp.eval ots.keyGen).bind fun _ ↦
        (PMF.uniformOfFintype CK).bind fun ckReal ↦
          (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
      · refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
        trans ((PMF.uniformOfFintype (Fin L → Bool)).bind fun _ ↦
          (PMF.uniformOfFintype CK).bind fun ckReal ↦
            (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
        · refine congrArg (PMF.bind _) (funext fun zRaw ↦ ?_)
          trans ((ProbComp.eval (dbeSS.encaps (adSubset0 ∅ (maskBits ∅ zRaw))
              (restrictKeys (adSubset0 ∅ (maskBits ∅ zRaw))
                (expandADKeys (restrictKeys ∅ (ADState.empty L (ADUSK USK_SS)
                  (ADUPK UPK_SS)).pks))) pp vkStar)).bind fun _ ↦
            (PMF.uniformOfFintype CK).bind fun ckReal ↦
              (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
          · refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
            trans ((ProbComp.eval (dbeSS.encaps (adSubset1 ∅ (maskBits ∅ zRaw))
                (restrictKeys (adSubset1 ∅ (maskBits ∅ zRaw))
                  (expandADKeys (restrictKeys ∅ (ADState.empty L (ADUSK USK_SS)
                    (ADUPK UPK_SS)).pks))) pp vkStar)).bind fun _ ↦
              (PMF.uniformOfFintype CK).bind fun ckReal ↦
                (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
            · refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
              trans ((ProbComp.eval (ots.sign skStar
                  ⟨ch0, ch1, ckReal, ckReal, maskBits ∅ zRaw⟩)).bind fun _ ↦
                (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand))
              · refine congrArg (PMF.bind _) (funext fun _ ↦ ?_)
                rfl
              · exact PMF.bind_const _ _
            · exact PMF.bind_const _ _
          · exact PMF.bind_const _ _
        · exact PMF.bind_const _ _
      · exact PMF.bind_const _ _
    · exact PMF.bind_const _ _
  have hp0 : Pr[adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A false] = 0 := by
    rw [hfalse]; simp
  have hp1_inner : ∀ ckReal : CK,
      ((PMF.uniformOfFintype CK).map (fun ckRand ↦ decide (ckReal ≠ ckRand))) true =
        1 - (Fintype.card CK : ℝ≥0∞)⁻¹ := by
    intro ckReal
    have hcomp :
        ((PMF.uniformOfFintype CK).map (fun ckRand ↦ decide (ckReal ≠ ckRand))) false =
          (Fintype.card CK : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single ckReal]
      · simp [PMF.uniformOfFintype_apply]
      · intro k hk; simp [hk.symm]
    have hsum := Probability.PMF.apply_true_add_apply_false
      ((PMF.uniformOfFintype CK).map (fun ckRand ↦ decide (ckReal ≠ ckRand)))
    rw [hcomp] at hsum
    have hne : (Fintype.card CK : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ENNReal.inv_eq_top, Fintype.card_ne_zero]
    exact ENNReal.eq_sub_of_add_eq hne hsum
  have hp1 : Pr[adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A true] =
      1 - 1 / (Fintype.card CK : ℝ) := by
    rw [htrue]
    have hval :
        ((PMF.uniformOfFintype CK).bind fun ckReal ↦
          (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand)) true =
        1 - (Fintype.card CK : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hp1_inner]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hle1 : (Fintype.card CK : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast Fintype.card_pos (α := CK)
    change (((PMF.uniformOfFintype CK).bind fun ckReal ↦
      (PMF.uniformOfFintype CK).map fun ckRand ↦ decide (ckReal ≠ ckRand)) true).toReal = _
    rw [hval, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hpos : (0 : ℝ) < (Fintype.card CK : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hge1 : (1 : ℝ) ≤ (Fintype.card CK : ℝ) := by exact_mod_cast Fintype.card_pos (α := CK)
  have hnonneg : 0 ≤ 1 - 1 / (Fintype.card CK : ℝ) := by
    rw [sub_nonneg, div_le_one hpos]; exact hge1
  rw [hp0, hp1, zero_sub, abs_neg, abs_of_nonneg hnonneg] at h2R
  linarith [show (1 - 1 / (Fintype.card CK : ℝ)) / 2 = 1 / 2 - 1 / (2 * (Fintype.card CK : ℝ)) by
    field_simp]

end SKECounterexample

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witness (`p = 5`, `L = 2`, `ℓb = 2`) -/

section ConcreteWitness

/-- Concrete one-time-pad SKE over `ZMod 5` used in `concrete_joint_nonvacuity_witness`. -/
noncomputable def witnessSKE : SKEScheme (ZMod 5) (ZMod 5) (ZMod 5) where
  genKey := $ᵗ ZMod 5
  cipher := {
    encrypt := fun k m ↦ pure (k + m)
    decrypt := fun k c ↦ some (c - k)
  }
  validLen := fun _ _ ↦ true

private theorem witnessSKE_cipher_correct : witnessSKE.cipher.Correct := by
  intro k m c hc
  simp only [witnessSKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  simp [witnessSKE]

private theorem witnessSKE_correct : witnessSKE.Correct :=
  SKEScheme.correct_of_cipher_correct witnessSKE_cipher_correct

private theorem witnessSKE_genKey :
    ProbComp.eval witnessSKE.genKey = PMF.uniformOfFintype (ZMod 5) := by
  simp [witnessSKE]

/-- Concrete MAC-style OTS over `ZMod 5` used in `concrete_joint_nonvacuity_witness`. -/
noncomputable def witnessOTS :
    OTSScheme (ZMod 5) (ZMod 5) (ADCM 2 (SSCH (ZMod 5) (ZMod 5)) (ZMod 5)) (ZMod 5) where
  keyGen := do
    let k ← $ᵗ ZMod 5
    return (k, k)
  sign := fun sk m ↦ pure (sk + m.ch0.c1 + m.ct0)
  verify := fun vk m sig ↦ decide (sig = vk + m.ch0.c1 + m.ct0)

private theorem witnessOTS_correct : witnessOTS.Correct := by
  intro keys hks m sig hsig
  rcases keys with ⟨vk, sk⟩
  simp only [witnessOTS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hks hsig
  obtain ⟨k, -, hk⟩ := hks
  rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
  subst hsig
  simp [witnessOTS]

/-- Concrete 1-query AD-CCA adversary on `L = 2`, `p = 5` used in
`concrete_joint_nonvacuity_witness`. -/
def witnessADAdversary :
    ADCCAAdversary 2
      (SSPP (2 * 2) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5))
      (ADUSK (SSUSK (ZMod 5)))
      (ADUPK (SSUPK (2 * 2) (ZMod 5) (ZMod 5)))
      (ADCH 2 (SSCH (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) (ZMod 5))
      (ZMod 5) Unit Unit where
  phase1 _ := do
    let _ ← ProbOracleComp.query
      (spec := ADQuery1Resp 2 (ADUSK (SSUSK (ZMod 5)))
        (ADUPK (SSUPK (2 * 2) (ZMod 5) (ZMod 5)))
        (ADCH 2 (SSCH (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) (ZMod 5)) (ZMod 5) Unit)
      (.genKey 0)
    return ({0}, ())
  phase2 _ chal := pure (decide (chal.1.cm.ct0 ≠ chal.2))

private theorem witnessADAdversary_bounded :
    ∀ pp, (witnessADAdversary.phase1 pp).IsQueryBounded 1 := by
  intro pp
  have hq := ProbOracleComp.isCostBounded_query
    (spec := ADQuery1Resp 2 (ADUSK (SSUSK (ZMod 5)))
      (ADUPK (SSUPK (2 * 2) (ZMod 5) (ZMod 5)))
      (ADCH 2 (SSCH (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) (ZMod 5)) (ZMod 5) Unit)
    (fun _ ↦ 1) (.genKey 0)
  exact (hq.bind fun _ ↦ OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Concrete non-degenerate joint non-vacuity witness on prime order `p = 5`, `L = 2` users
(`2 * L = 4` underlying semi-static slots), and batch parameter `ℓb = 2` (`2^2 = 4 ≤ 5`):
simultaneously satisfies all hypotheses of Theorems 4.1, 4.2, 5.1, 5.2, and Lemma 3.1, and
instantiates the end-to-end AD-CCA security bound on a concrete 1-query adversary. -/
theorem concrete_joint_nonvacuity_witness :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let bg := BilinearGroup.zmod 5
    let genHK₁ : ProbComp (ZMod 5) := $ᵗ ZMod 5
    let genHK₂ : ProbComp (ZMod 5) := $ᵗ ZMod 5
    let H₁ : ZMod 5 → ZMod 5 × ZMod 5 → ZMod 5 := fun hk p ↦ hk * p.1 + p.2
    let H₂ : ZMod 5 → ZMod 5 → ZMod 5 := fun hk r ↦ r + hk
    let dbeSS := dbeSSScheme bg (2 * 2) genHK₁ genHK₂ H₁ H₂ 2
    let dbeAD := dbeADScheme (AU := Unit) dbeSS witnessSKE witnessOTS
    dbeSS.Correct ∧
    dbeAD.Correct ∧
    witnessSKE.Correct ∧
    witnessOTS.Correct ∧
    (∀ hk₂ ∈ (ProbComp.eval genHK₂).support,
      (PMF.uniformOfFintype (ZMod 5)).map (H₂ hk₂) = PMF.uniformOfFintype (ZMod 5)) ∧
    (∀ pp, (witnessADAdversary.phase1 pp).IsQueryBounded 1) ∧
    ((adCcaAdvantage dbeAD () witnessADAdversary : ℝ) ≤
      (otsSufAdvantage witnessOTS (adOtsForgerExp dbeSS witnessSKE witnessOTS .g0
        witnessADAdversary) : ℝ) +
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux
        (adSSSimExp dbeSS witnessSKE witnessOTS false witnessADAdversary) : ℝ) +
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux
        (adSSSimExp dbeSS witnessSKE witnessOTS true witnessADAdversary) : ℝ) +
      2 * (witnessSKE.omiAdvantage
        (adOmiAdversary23 dbeSS witnessSKE witnessOTS true witnessADAdversary) : ℝ) +
      2 * (witnessSKE.omiAdvantage
        (adOmiAdversary34 dbeSS witnessSKE witnessOTS true witnessADAdversary) : ℝ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let bg := BilinearGroup.zmod 5
  let genHK₁ : ProbComp (ZMod 5) := $ᵗ ZMod 5
  let genHK₂ : ProbComp (ZMod 5) := $ᵗ ZMod 5
  let H₁ : ZMod 5 → ZMod 5 × ZMod 5 → ZMod 5 := fun hk p ↦ hk * p.1 + p.2
  let H₂ : ZMod 5 → ZMod 5 → ZMod 5 := fun hk r ↦ r + hk
  let dbeSS := dbeSSScheme bg (2 * 2) genHK₁ genHK₂ H₁ H₂ 2
  have hℓ : 1 ≤ 2 := by omega
  have hle : 2 ^ 2 ≤ 5 := by omega
  have hSS : dbeSS.Correct := dbeSS_correct bg (2 * 2) genHK₁ genHK₂ H₁ H₂ hℓ hle
  have hAD : (dbeADScheme (AU := Unit) dbeSS witnessSKE witnessOTS).Correct :=
    dbeAD_correct (AU := Unit) dbeSS witnessSKE witnessOTS hSS witnessSKE_cipher_correct
      witnessOTS_correct
  have hunif : ∀ hk₂ ∈ (ProbComp.eval genHK₂).support,
      (PMF.uniformOfFintype (ZMod 5)).map (H₂ hk₂) = PMF.uniformOfFintype (ZMod 5) := by
    intro hk₂ _
    exact Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight hk₂)
  refine ⟨hSS, hAD, witnessSKE_correct, witnessOTS_correct, hunif, witnessADAdversary_bounded, ?_⟩
  exact dbeAD_adCcaAdvantage_le dbeSS witnessSKE witnessOTS hSS witnessSKE_genKey (fun _ _ ↦ rfl) ()
    witnessADAdversary

end ConcreteWitness

end Papers.arxiv_2506_10338

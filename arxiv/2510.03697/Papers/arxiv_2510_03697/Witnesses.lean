module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03697.Defs
public import Papers.arxiv_2510_03697.HashAndConsensus
public import Papers.arxiv_2510_03697.Forking
public import Papers.arxiv_2510_03697.EUFCMA
public import Papers.arxiv_2510_03697.StackelbergMEV
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Tactic.PPT
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Provides concrete, intended-domain, non-degenerate unconditional witnesses confirming that all
custom structures, predicates, and headline theorem hypotheses across the `arxiv-2510.03697`
formalization are jointly inhabited under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_03697.uniformTenCDF`: concrete bounded-support `InclusionThresholdCDF`
  for the uniform distribution on `[0, 10]`.
* `Papers.arxiv_2510_03697.hyperbolicMEVCurve`: concrete strictly growing
  `MEVExtractionCurve` vanishing for `t ≤ 5` and converging monotonically to `10`.
* `Papers.arxiv_2510_03697.sampleSchnorrGroupDesc`: concrete valid Schnorr group `(23, 11, 2)`
  in `Cslib.Crypto.schnorrGroups`.
* `Papers.arxiv_2510_03697.sampleAlgebraicTBForger`: concrete non-degenerate inhabitant of
  `AlgebraicTBForger` over `Cslib.Crypto.schnorrGroups`.

## Main results

* `Papers.arxiv_2510_03697.witness_tbSig_protocol`: joint non-vacuity of TB-Sig completeness,
  expiry rejection, expiry-tampering rejection, and counterfactual malleability over `ZMod 7`.
* `Papers.arxiv_2510_03697.witness_agm_and_extraction`: joint non-vacuity of
  `AlgebraicRepresentation`, `algebraic_extract_single_transcript`, and `tbExtract_eq_secret`.
* `Papers.arxiv_2510_03697.witness_blockchainClock_and_consensus`: joint non-vacuity of
  `BlockchainChain`, `LamportClock`, PoW/PoS honest-majority decay (`α = 3/5`), and BFT
  quorum safety (`N = 4, f = 1`).
* `Papers.arxiv_2510_03697.witness_tbRom_forking_counterexample`: concrete instantiation of
  the Lemma 1 counterexample (`tbRom_literal_forking_bound_false`) over `ZMod 7`.
* `Papers.arxiv_2510_03697.uniformTenCDF_hasMonotoneDensity`: witness inhabiting
  `InclusionThresholdCDF.HasMonotoneDensity` for `uniformTenCDF`.
* `Papers.arxiv_2510_03697.witness_stackelberg_mev_and_tb_equilibrium`: joint non-vacuity of
  Lemma 2 and Propositions 1–3 on `uniformTenCDF`, `hyperbolicMEVCurve`, and a 3-bidder
  EIP-1559 steady-state market.
-/

public section

namespace Papers.arxiv_2510_03697

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Concrete TB-Sig protocol and AGM witnesses over `ZMod 7` -/

/-- **Joint witness for TB-Sig protocol properties** (`Defs.lean`, `HashAndConsensus.lean`)
over the prime-order group `ZMod 7` (`g = 1 ≠ 0`, `s = 3 ≠ 0`, `Y = 3 ≠ 0`, `k = 5`,
`m = 42`, `tc₀ = 5 ≤ 10 = te`, `tc = 8 ≤ 10`, `tc_exp = 11 > 10`, `te' = 20`). -/
theorem witness_tbSig_protocol :
    let H : TBChallengeInput (ZMod 7) ℕ → ZMod 7 :=
      fun x => (x.expiry : ZMod 7) + if x.timeValid then 1 else 2
    let Hno : TBChallengeInputNoExpiry (ZMod 7) ℕ → ZMod 7 :=
      fun x => if x.timeValid then 4 else 6
    let g : ZMod 7 := 1
    let s : ZMod 7 := 3
    let k : ZMod 7 := 5
    let σ := tbSign g (Function.Embedding.refl (ZMod 7)) H s k 42 5 10
    tbVerify g (Function.Embedding.refl (ZMod 7)) H (s • g) 42 σ 8 = true ∧
      tbVerify g (Function.Embedding.refl (ZMod 7)) H (s • g) 42 σ 11 = false ∧
      tbVerify g (Function.Embedding.refl (ZMod 7)) H (s • g) 42
        ⟨σ.commitment, σ.response, 20⟩ 11 = false ∧
      tbVerifyWithoutExpiry g (Function.Embedding.refl (ZMod 7)) Hno (s • g) 42
        ⟨5, 5 + 3 * 4, 20⟩ 11 = true ∧
      ((oracle (ZMod 7) (TBChallengeInput.mk (k • g) (s • g) (42 : ℕ) 10
          (timeCheck 8 10))).run []).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (ZMod 7) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H : TBChallengeInput (ZMod 7) ℕ → ZMod 7 :=
    fun x => (x.expiry : ZMod 7) + if x.timeValid then 1 else 2
  let Hno : TBChallengeInputNoExpiry (ZMod 7) ℕ → ZMod 7 :=
    fun x => if x.timeValid then 4 else 6
  let g : ZMod 7 := 1
  let s : ZMod 7 := 3
  let k : ZMod 7 := 5
  have hY : s • g ≠ 0 := by dsimp [g, s]; decide
  have hH_bit : H ⟨k • g, s • g, 42, 10, false⟩ ≠ H ⟨k • g, s • g, 42, 10, true⟩ := by
    dsimp [H, g, s, k]; decide
  have hH_exp : H ⟨k • g, s • g, 42, 20, timeCheck 11 20⟩ ≠
      H ⟨k • g, s • g, 42, 10, true⟩ := by
    rw [timeCheck_of_le (show 11 ≤ 20 by omega)]
    dsimp [H, g, s, k]; decide
  refine ⟨tbSign_verify_of_le g (Function.Embedding.refl (ZMod 7)) H s k 42
      (by omega) (by omega),
    tbVerify_false_of_gt g (Function.Embedding.refl (ZMod 7)) H s k 42
      (by omega) (by omega) hY hH_bit,
    tbVerify_false_of_expiry_ne g (Function.Embedding.refl (ZMod 7)) H s k 42
      (by omega) hY hH_exp, ?_,
    rom_challenge_uniform_with_timeCheck (C := ZMod 7) (k • g) (s • g) (42 : ℕ) 8 10 [] rfl⟩
  have hbase : tbVerifyWithoutExpiry g (Function.Embedding.refl (ZMod 7)) Hno (s • g) 42
      ⟨5, 5 + 3 * 4, 10⟩ 8 = true := by
    rw [tbVerifyWithoutExpiry_eq_true_iff, timeCheck_of_le (show 8 ≤ 10 by omega)]
    dsimp [Hno, g, s]; decide
  exact uncommitted_expiry_malleable g (Function.Embedding.refl (ZMod 7)) Hno (s • g) 42
    ⟨5, 5 + 3 * 4, 10⟩ (show 8 ≤ 10 by omega) (by omega) hbase

/-- **Joint witness for AGM representation and two-transcript discrete-log extraction** over
`ZMod 7` (`g = 1`, `s = 3`, `Y = 3`, `R = 5 • 1 + 2 • 3 = 4`, challenges `c₁ = 2 ≠ 5 = c₂`). -/
theorem witness_agm_and_extraction :
    ∃ rep : AlgebraicRepresentation 7 2 ![(1 : ZMod 7), (3 : ZMod 7)],
      rep.element = 4 ∧
      (rep.coeffs 1 + 2)⁻¹ * ((3 : ZMod 7) - rep.coeffs 0) = 3 ∧
      ((2 : ZMod 7) - 5)⁻¹ * ((3 : ZMod 7) - 5) = 3 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let rep : AlgebraicRepresentation 7 2 ![(1 : ZMod 7), (3 : ZMod 7)] :=
    ⟨4, ![5, 2], by decide⟩
  have hsingle := algebraic_extract_single_transcript (q := 7) (g := (1 : ZMod 7)) (Y := 3)
    (by decide) rep (c := 2) (z := 3) (by decide) (by decide) (s := 3) (by decide)
  have hfork := (tbExtract_eq_secret (q := 7) (G := ZMod 7) (C := ZMod 7)
    (g := 1) (by decide) (Function.Embedding.refl (ZMod 7)) (s := 3) (R := 4)
    (c₁ := 2) (c₂ := 5) (z₁ := 3) (z₂ := 5) (by decide) (by decide) (by decide)).2
  exact ⟨rep, rfl, hsingle, hfork⟩

/-! ### 2. Concrete Schnorr group and `AlgebraicTBForger` witness -/

/-- Concrete valid Schnorr-group description `(p = 23, q = 11, g = 2)` in
`Cslib.Crypto.schnorrGroups`. -/
def sampleSchnorrGroupDesc : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Concrete non-degenerate `AlgebraicTBForger` inhabitant over `Cslib.Crypto.schnorrGroups`
(constant-time oracle-PPT forger paired with exact algebraic representations via
`PrimeOrderGroupFamily.smul_generator_surjective`). -/
noncomputable def sampleAlgebraicTBForger :
    AlgebraicTBForger schnorrGroups (fun _ => sampleSchnorrGroupDesc) where
  forger _ _ := pure ([true], [false])
  isOraclePPT :=
    (ComputableInPolyTime.const (encIn := encPair encUnary encBits)
      (encOut := encPair encBits encBits) ([true], [false])).isPPTOn.isOraclePPTOn
  reprCoeffs n _ w :=
    by
      classical
      exact if h : ∃ R, schnorrGroups.encode sampleSchnorrGroupDesc R = w then
        ((schnorrGroups.smul_generator_surjective sampleSchnorrGroupDesc h.choose).choose, 0)
      else (0, 0)
  repr_sound n Y R := by
    classical
    have hex : ∃ R', schnorrGroups.encode sampleSchnorrGroupDesc R' =
        schnorrGroups.encode sampleSchnorrGroupDesc R := ⟨R, rfl⟩
    have hch : hex.choose = R :=
      schnorrGroups.encode_injective sampleSchnorrGroupDesc hex.choose_spec
    simp only [hex, ↓reduceDIte, zero_smul, add_zero]
    rw [hch]
    exact (schnorrGroups.smul_generator_surjective sampleSchnorrGroupDesc R).choose_spec.symm

/-! ### 3. Concrete BlockchainClock, Consensus, and Lemma 1 counterexample witnesses -/

/-- **Joint witness for Claims 3 and 4**: canonical blockchain clock (`height = id`), PoW/PoS
honest majority (`α = 3/5 > 1/2`, `β = 2/5`), and BFT consensus (`N = 4, f = 1 < 4/3`). -/
theorem witness_blockchainClock_and_consensus :
    let C : BlockchainChain ℕ := ⟨id, id, fun _ => rfl⟩
    let malicious : Finset (Fin 4) := {0}
    let Q₁ : Finset (Fin 4) := {0, 1, 2}
    let Q₂ : Finset (Fin 4) := {0, 2, 3}
    timeCheck (C.height (C.blockAt 10)) 10 = true ∧
      timeCheck (C.height (C.blockAt 11)) 10 = false ∧
      timeCheck (C.height (C.blockAt 100)) 10 = false ∧
      ((3 / 5 : ℝ) / (3 / 5 + 2 / 5) = 3 / 5 ∧ (1 / 2 : ℝ) < (3 / 5) / (3 / 5 + 2 / 5)) ∧
      Negligible (fun k => (((2 / 5 : ℝ≥0) / (3 / 5 : ℝ≥0)) ^ k)) ∧
      (malicious.card < 2 * malicious.card + 1 ∧
        malicious.card < Fintype.card (Fin 4) - malicious.card) ∧
      ∃ v ∈ Q₁ ∩ Q₂, v ∉ malicious := by
  let C : BlockchainChain ℕ := ⟨id, id, fun _ => rfl⟩
  let malicious : Finset (Fin 4) := {0}
  let Q₁ : Finset (Fin 4) := {0, 1, 2}
  let Q₂ : Finset (Fin 4) := {0, 2, 3}
  have hclk10 : timeCheck (C.height (C.blockAt 10)) 10 = true :=
    (blockchainClock_timeCheck_iff C 10 10).mpr le_rfl
  have hclk11 : timeCheck (C.height (C.blockAt 11)) 10 = false :=
    timeCheck_of_gt (by rw [C.height_blockAt]; omega)
  have hclk100 : timeCheck (C.height (C.blockAt 100)) 10 = false :=
    blockchainClock_expiry_irreversible C hclk11 (by omega)
  have hpow := honest_block_prob_gt_half (α := (3 / 5 : ℝ)) (β := (2 / 5 : ℝ))
    (by norm_num) (by norm_num)
  have hneg := (negligible_nakamotoCatchupProb (α := (3 / 5 : ℝ≥0)) (β := (2 / 5 : ℝ≥0))
    (by norm_num) (by norm_num)).1
  have hbft1 := bft_malicious_not_quorum malicious malicious (by decide) Finset.Subset.rfl
  have hbft2 := bft_quorum_intersection_honest malicious Q₁ Q₂ (by decide) (by decide) (by decide)
  exact ⟨hclk10, hclk11, hclk100, ⟨hpow.1, hpow.2.1⟩, hneg, hbft1, hbft2⟩

/-- **Concrete instantiation of the Lemma 1 counterexample** (`tbRom_literal_forking_bound_false`)
over the prime-order group `ZMod 7` with `g = 1 ≠ 0` and message `m₀ = 0`. -/
theorem witness_tbRom_forking_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let A := tbGuessingForger (q := 7) (G := ZMod 7) (C := ZMod 7) (0 : ℕ)
    A.CallBounded 0 1 ∧
      0 < (Game.succProbability
        (eufCmaGame (tbRomScheme (1 : ZMod 7) (Function.Embedding.refl (ZMod 7)) 0) A) : ℝ) ^ 2 /
        (1 + 0 + 1) ∧
      ∀ (s c₁ c₂ : ZMod 7),
        (schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).Accepts (s • 1) 0 c₁ 1 →
        (schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)).Accepts (s • 1) 0 c₂ 1 →
        c₁ = c₂ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact tbRom_literal_forking_bound_false (q := 7) (G := ZMod 7) (Msg := ℕ) (C := ZMod 7)
    (g := 1) (by decide) (Function.Embedding.refl (ZMod 7)) 0 ⟨1, rfl⟩

/-! ### 4. Concrete Stackelberg EIP-1559 + MEV witnesses -/

/-- Concrete bounded-support `InclusionThresholdCDF`: uniform distribution on `[0, 10]`,
with continuous monotone CDF `x ↦ min 1 (max 0 (x / 10))`. -/
noncomputable def uniformTenCDF : InclusionThresholdCDF where
  cdf x := min 1 (max 0 (x / 10))
  continuous := by
    fun_prop
  monotone := fun a b hab => by
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    linarith
  nonneg x := le_min (by norm_num) (le_max_left 0 _)
  le_one x := min_le_left 1 _
  lowerBound := 0
  upperBound := 10
  cdf_eq_zero_of_le x hx := by
    have h1 : max (0 : ℝ) (x / 10) = 0 := max_eq_left (by linarith)
    rw [h1]
    norm_num
  cdf_eq_one_of_ge x hx := by
    have h1 : (1 : ℝ) ≤ x / 10 := by linarith
    have h2 : max (0 : ℝ) (x / 10) = x / 10 := max_eq_right (by linarith)
    rw [h2]
    exact min_eq_left h1

/-- Witness inhabiting `InclusionThresholdCDF.HasMonotoneDensity` for `uniformTenCDF` with
constant monotone density `1 / 10` on `[0, 10]`. -/
theorem uniformTenCDF_hasMonotoneDensity :
    uniformTenCDF.HasMonotoneDensity (fun _ => 1 / 10) := by
  rw [InclusionThresholdCDF.hasMonotoneDensity_iff]
  refine ⟨fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
  have hderiv : HasDerivWithinAt (fun y : ℝ => y / 10) (1 / 10)
      (Set.Icc uniformTenCDF.lowerBound uniformTenCDF.upperBound) x := by
    simpa [div_eq_mul_inv] using
      HasDerivWithinAt.mul_const
        (hasDerivWithinAt_id x (Set.Icc uniformTenCDF.lowerBound uniformTenCDF.upperBound))
        (1 / 10 : ℝ)
  have heq : ∀ y ∈ Set.Icc uniformTenCDF.lowerBound uniformTenCDF.upperBound,
      uniformTenCDF.cdf y = y / 10 := by
    intro y hy
    simp only [uniformTenCDF, Set.mem_Icc] at hy ⊢
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  exact hderiv.congr heq (heq x hx)

/-- Concrete monotone `MEVExtractionCurve` vanishing for `t ≤ 5` and converging monotonically
to asymptote `10` via `t ↦ 10 * (1 - 1 / (t - 5 + 1))`. -/
noncomputable def hyperbolicMEVCurve : MEVExtractionCurve where
  issueHeight := 5
  extract t := if t ≤ 5 then 0 else 10 * (1 - 1 / ((t - 5 + 1 : ℕ) : ℝ))
  asymptote := 10
  zero_of_le t ht := by simp [ht]
  tendsto_asymptote := by
    have hdiv : Filter.Tendsto (fun t : ℕ => (1 : ℝ) / ((t - 5 + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun t : ℕ => ((t - 5 + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.mpr fun b => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine Filter.eventually_atTop.mpr ⟨N + 5, fun t ht => ?_⟩
        have hle : N ≤ t - 5 + 1 := by omega
        exact (le_of_lt hN).trans (by exact_mod_cast hle)
      exact tendsto_const_nhds.div_atTop hnat
    have hlim : Filter.Tendsto (fun t : ℕ => (10 : ℝ) * (1 - 1 / ((t - 5 + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 10) := by
      simpa using
        (tendsto_const_nhds (x := (10 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 6] with t ht
    have hnot : ¬ t ≤ 5 := by omega
    simp [hnot]
  monotone := fun a b hab => by
    by_cases ha : a ≤ 5
    · by_cases hb : b ≤ 5
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ ((b - 5 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - 5 + 1 by omega)
        have hdiv : (1 : ℝ) / ((b - 5 + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact h1
        linarith
    · have hb : ¬ b ≤ 5 := by omega
      simp only [ha, hb, ↓reduceIte]
      have hpos : (0 : ℝ) < ((a - 5 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < a - 5 + 1 by omega)
      have hle : ((a - 5 + 1 : ℕ) : ℝ) ≤ ((b - 5 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a - 5 + 1 ≤ b - 5 + 1 by omega)
      have hinv : (1 : ℝ) / ((b - 5 + 1 : ℕ) : ℝ) ≤ 1 / ((a - 5 + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos hle
      linarith

/-- **Joint witness for Lemma 2 and Propositions 1–3** on `uniformTenCDF`,
`hyperbolicMEVCurve`, and a 3-bidder EIP-1559 steady-state market (`bf = 10`, valuations
`![15, 20, 8]`, stake `ρ = 1/4`, MEV estimates `![4, 8, 2]`, issue heights `![5, 5, 5]`). -/
theorem witness_stackelberg_mev_and_tb_equilibrium :
    let F := uniformTenCDF
    let vBar : Fin 3 → ℝ := ![15, 20, 8]
    let Δ : Fin 3 → ℝ := ![4, 8, 2]
    let t_i : Fin 3 → ℕ := ![5, 5, 5]
    (hyperbolicMEVCurve.extract 5 = 0 ∧ 0 < hyperbolicMEVCurve.extract 10 ∧
      hyperbolicMEVCurve.extract 10 ≤ 10) ∧
    (∃ Δ₁ > 0, producerTxUtilityPublic 1 Δ₁ F.cdf (1 / 4) true <
      producerTxUtilityPublic 1 Δ₁ F.cdf (1 / 4) false) ∧
    (∃ Δ₂ > 0, producerTxUtilityPrivate 1 Δ₂ F.cdf true <
      producerTxUtilityPrivate 1 Δ₂ F.cdf false) ∧
    (∀ i : Fin 3,
      tbProducerEquilibriumRule 10 (Δ i) F.cdf (1 / 4) (t_i i) ⟨vBar i, 0, t_i i⟩ = true ↔
        10 ≤ vBar i) := by
  have hcurve0 : hyperbolicMEVCurve.extract 5 = 0 := hyperbolicMEVCurve.zero_of_le 5 le_rfl
  have hcurve10_pos : 0 < hyperbolicMEVCurve.extract 10 := by
    simp only [hyperbolicMEVCurve, show ¬ (10 : ℕ) ≤ 5 by omega, ↓reduceIte]
    norm_num
  have hcurve10_le : hyperbolicMEVCurve.extract 10 ≤ 10 :=
    hyperbolicMEVCurve.extract_le_asymptote 10
  have hpub := public_mempool_exists_mev_delayed uniformTenCDF (τ := 1) (ρ := 1 / 4)
    (by norm_num) (by norm_num)
  have hpriv := private_mempool_exists_mev_delayed uniformTenCDF (τ := 1) (by norm_num)
  have heq := (timeBound_stackelberg_equilibrium 10 (![15, 20, 8] : Fin 3 → ℝ)
    (![4, 8, 2] : Fin 3 → ℝ) uniformTenCDF (1 / 4) (![5, 5, 5] : Fin 3 → ℕ)).2.1
  exact ⟨⟨hcurve0, hcurve10_pos, hcurve10_le⟩, hpub, hpriv, heq⟩

end Papers.arxiv_2510_03697

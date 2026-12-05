module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.WeakCoinFlipping
public import Papers.arxiv_2507_04015.BalancingComplete
public import Papers.arxiv_2507_04015.BalancingAlice
public import Papers.arxiv_2507_04015.BalancingBob
public import Papers.arxiv_2507_04015.ProtocolCKSBob
public import Papers.arxiv_2507_04015.KitaevLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing Lemma and Optimal Cheating Advantage Bounds for Quantum ROT

Combines optimal unbalanced weak coin flipping (`WeakCoinFlipping.lean`) with the completeness and
dishonest-party bounds for `composeBalanceROT` (`BalancingComplete.lean`, `BalancingAlice.lean`,
`BalancingBob.lean`) to prove the Balancing Lemma (Lemma 1.2) and its consequences (Theorem 1.4,
Theorem 1.6, and Corollary 1.10 of `arXiv:2507.04015`), together with sharp numerical interval
witnesses for the decimal approximations reported in `main.tex`.

## Main results

* `balancing_lemma`: Lemma 1.2 (`lemma:balancing`, `main.tex:235-244`), including the exact
  characterization of strict improvement `γ_bal < min (rotGamma P₁) (rotGamma P₂)`.
* `exists_rot_gamma_near_five_fourths`: Theorem 1.4 (`main.tex:315-317`), balancing Protocols 1
  and 2 to approach `γ = 5/4`.
* `exists_rot_gamma_near_cks_balanced`: Theorem 1.6 (`thm:ROTWithCKSAndBalance`,
  `main.tex:447-449`), balancing Protocol 2 and Protocol 3 to approach `γ = (48 + 2√2) / 41`.
* `optimal_rot_gamma_bounds`: Corollary 1.10 (`main.tex:605-607`), bounding the infimal quantum ROT
  cheating advantage `γ* ∈ [(2/3)(√7 - 1), (48 + 2√2) / 41]` (and numerically in `(1.097, 1.240)`).
* `cks_balanced_gamma_bounds`, `lower_bound_lt_1098`, `cos_sq_pi_div_eight_bounds`: sharp decimal
  witnesses for `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2507_04015

/-! ### Lemma 1.2: The Balancing Lemma (`main.tex:235-244`) -/

/-- Target coin-flipping bias `z` for balancing `P₁` and `P₂` in Lemma 1.2 (`main.tex:237`). -/
@[expose] noncomputable def balancingBias (P₁ P₂ : ROTProtocol) : ℝ :=
  (rotGammaB P₂ - rotGammaA P₂) /
    (rotGammaB P₂ - rotGammaA P₂ + rotGammaA P₁ - rotGammaB P₁)

/-- Limiting balanced cheating advantage `γ_bal` in Lemma 1.2 (`main.tex:240`). -/
@[expose] noncomputable def balancingGamma (P₁ P₂ : ROTProtocol) : ℝ :=
  (rotGammaA P₁ * rotGammaB P₂ - rotGammaB P₁ * rotGammaA P₂) /
    (rotGammaB P₂ - rotGammaA P₂ + rotGammaA P₁ - rotGammaB P₁)

/-- **Lemma 1.2 (Balancing Lemma, `lemma:balancing`, `main.tex:235-244`)**:
Given complete quantum ROT protocols `P₁, P₂` such that Alice prefers `P₁` (`γ_A(P₂) ≤ γ_A(P₁)`),
Bob prefers `P₂` (`γ_B(P₁) ≤ γ_B(P₂)`), and `0 < balancingBias P₁ P₂ < 1`:
1. `balancingGamma P₁ P₂ ≤ min (rotGamma P₁) (rotGamma P₂)`.
2. Strict improvement `balancingGamma P₁ P₂ < min (rotGamma P₁) (rotGamma P₂)` holds if and only if
   `rotGammaA P₂ < rotGammaA P₁ ∧ rotGammaB P₁ < rotGammaB P₂`.
3. For every `ε > 0`, there exists a complete quantum ROT protocol `P` with
   `rotGammaA P ≤ balancingGamma P₁ P₂ + ε`, `rotGammaB P ≤ balancingGamma P₁ P₂ + ε`, and
   `rotGamma P ≤ balancingGamma P₁ P₂ + ε`. -/
theorem balancing_lemma {P₁ P₂ : ROTProtocol}
    (hP₁ : IsROTComplete P₁) (hP₂ : IsROTComplete P₂)
    (hA : rotGammaA P₂ ≤ rotGammaA P₁) (hB : rotGammaB P₁ ≤ rotGammaB P₂)
    (hz0 : 0 < balancingBias P₁ P₂) (hz1 : balancingBias P₁ P₂ < 1) :
    balancingGamma P₁ P₂ ≤ min (rotGamma P₁) (rotGamma P₂) ∧
    (balancingGamma P₁ P₂ < min (rotGamma P₁) (rotGamma P₂) ↔
      rotGammaA P₂ < rotGammaA P₁ ∧ rotGammaB P₁ < rotGammaB P₂) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P : ROTProtocol,
      IsROTComplete P ∧
      rotGammaA P ≤ balancingGamma P₁ P₂ + ε ∧
      rotGammaB P ≤ balancingGamma P₁ P₂ + ε ∧
      rotGamma P ≤ balancingGamma P₁ P₂ + ε) := by
  set a₁ := rotGammaA P₁
  set b₁ := rotGammaB P₁
  set a₂ := rotGammaA P₂
  set b₂ := rotGammaB P₂
  set d := b₂ - a₂ + a₁ - b₁
  set z := balancingBias P₁ P₂
  set γ := balancingGamma P₁ P₂
  have hz_eq : z = (b₂ - a₂) / d := rfl
  have hγ_eq : γ = (a₁ * b₂ - b₁ * a₂) / d := rfl
  have hd_nn : 0 ≤ d := by dsimp only [d]; linarith
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hz_eq, hd0, div_zero] at hz0
    exact lt_irrefl 0 hz0
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd_ne)
  have hu_pos : 0 < b₂ - a₂ := by
    rw [hz_eq, div_pos_iff_of_pos_right hd_pos] at hz0
    exact hz0
  have hv_pos : 0 < a₁ - b₁ := by
    rw [hz_eq, div_lt_one hd_pos] at hz1
    dsimp only [d] at hz1
    linarith
  have hγ1 : rotGamma P₁ = a₁ := by
    rw [rotGamma_eq]; exact max_eq_left (by linarith)
  have hγ2 : rotGamma P₂ = b₂ := by
    rw [rotGamma_eq]; exact max_eq_right (by linarith)
  have hmixA : z * a₁ + (1 - z) * a₂ = γ := by
    rw [hz_eq, hγ_eq]; field_simp [hd_pos.ne']; dsimp only [d]; ring
  have hmixB : z * b₁ + (1 - z) * b₂ = γ := by
    rw [hz_eq, hγ_eq]; field_simp [hd_pos.ne']; dsimp only [d]; ring
  have hdiff1 : a₁ - γ = (1 - z) * (a₁ - a₂) := by linarith
  have hdiff2 : b₂ - γ = z * (b₂ - b₁) := by linarith
  have hle_min : γ ≤ min (rotGamma P₁) (rotGamma P₂) := by
    rw [hγ1, hγ2, le_min_iff]
    constructor <;> nlinarith
  have hstrict_iff : γ < min (rotGamma P₁) (rotGamma P₂) ↔ a₂ < a₁ ∧ b₁ < b₂ := by
    rw [hγ1, hγ2, lt_min_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hle_min, hstrict_iff, ?_⟩
  intro ε hε
  set M := (a₁ - a₂) + (b₂ - b₁) + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  set δ := ε / M
  have hδ_pos : 0 < δ := div_pos hε hM_pos
  obtain ⟨W, hW_comp, hWA, hWB⟩ := exists_unbalanced_wcf hz0 hz1 hδ_pos
  refine ⟨composeBalanceROT W P₁ P₂, composeBalanceROT_complete hW_comp hP₁ hP₂, ?_⟩
  have hPA : rotAliceCheatingProb P₂ ≤ rotAliceCheatingProb P₁ := by
    have h : rotGammaA P₂ ≤ rotGammaA P₁ := hA
    rw [rotGammaA_eq, rotGammaA_eq] at h
    linarith
  have hPB : rotBobCheatingProb P₁ ≤ rotBobCheatingProb P₂ := by
    have h : rotGammaB P₁ ≤ rotGammaB P₂ := hB
    rw [rotGammaB_eq, rotGammaB_eq] at h
    linarith
  have hCA := composeBalanceROT_aliceCheatingProb_le (W := W) hP₂ hPA
  have hCB := composeBalanceROT_bobCheatingProb_le (W := W) hPB
  have hδM : δ * M = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hγA_le : rotGammaA (composeBalanceROT W P₁ P₂) ≤ γ + ε := by
    have hdiv : rotGammaA (composeBalanceROT W P₁ P₂) ≤
        cfAliceCheatingProb W false * a₁ + (1 - cfAliceCheatingProb W false) * a₂ := by
      rw [rotGammaA_eq]
      have h1 : rotAliceCheatingProb P₁ = (3 / 4 : ℝ) * a₁ := by
        dsimp only [a₁]; rw [rotGammaA_eq]; ring
      have h2 : rotAliceCheatingProb P₂ = (3 / 4 : ℝ) * a₂ := by
        dsimp only [a₂]; rw [rotGammaA_eq]; ring
      rw [h1, h2] at hCA
      linarith
    have hstep : cfAliceCheatingProb W false * a₁ + (1 - cfAliceCheatingProb W false) * a₂ ≤
        γ + δ * (a₁ - a₂) := by
      have hrew : cfAliceCheatingProb W false * a₁ + (1 - cfAliceCheatingProb W false) * a₂ =
          a₂ + cfAliceCheatingProb W false * (a₁ - a₂) := by ring
      have hrew2 : γ + δ * (a₁ - a₂) = a₂ + (z + δ) * (a₁ - a₂) := by linarith
      rw [hrew, hrew2]
      have hmul := mul_le_mul_of_nonneg_right hWA (sub_nonneg.mpr hA)
      linarith
    have hδA : δ * (a₁ - a₂) ≤ ε := by
      have hle : a₁ - a₂ ≤ M := by dsimp only [M]; linarith
      calc δ * (a₁ - a₂) ≤ δ * M := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = ε := hδM
    linarith
  have hγB_le : rotGammaB (composeBalanceROT W P₁ P₂) ≤ γ + ε := by
    have hdiv : rotGammaB (composeBalanceROT W P₁ P₂) ≤
        (1 - cfBobCheatingProb W true) * b₁ + cfBobCheatingProb W true * b₂ := by
      rw [rotGammaB_eq]
      have h1 : rotBobCheatingProb P₁ = (1 / 2 : ℝ) * b₁ := by
        dsimp only [b₁]; rw [rotGammaB_eq]; ring
      have h2 : rotBobCheatingProb P₂ = (1 / 2 : ℝ) * b₂ := by
        dsimp only [b₂]; rw [rotGammaB_eq]; ring
      rw [h1, h2] at hCB
      linarith
    have hstep : (1 - cfBobCheatingProb W true) * b₁ + cfBobCheatingProb W true * b₂ ≤
        γ + δ * (b₂ - b₁) := by
      have hrew : (1 - cfBobCheatingProb W true) * b₁ + cfBobCheatingProb W true * b₂ =
          b₁ + cfBobCheatingProb W true * (b₂ - b₁) := by ring
      have hrew2 : γ + δ * (b₂ - b₁) = b₁ + (1 - z + δ) * (b₂ - b₁) := by linarith
      rw [hrew, hrew2]
      have hmul := mul_le_mul_of_nonneg_right hWB (sub_nonneg.mpr hB)
      linarith
    have hδB : δ * (b₂ - b₁) ≤ ε := by
      have hle : b₂ - b₁ ≤ M := by dsimp only [M]; linarith
      calc δ * (b₂ - b₁) ≤ δ * M := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = ε := hδM
    linarith
  exact ⟨hγA_le, hγB_le, by rw [rotGamma_eq]; exact max_le hγA_le hγB_le⟩

/-! ### Theorem 1.4: Balancing Protocols 1 and 2 (`main.tex:315-317`) -/

/-- **Theorem 1.4 (`main.tex:315-317`)**: Balancing Protocol 2 (`γ_A = 4/3, γ_B = 1`) and
Protocol 1 (`γ_A = 1, γ_B = 2`) yields a family of complete quantum ROT protocols approaching
cheating advantage `γ = 5/4`. -/
theorem exists_rot_gamma_near_five_fourths :
    ∀ ε : ℝ, 0 < ε → ∃ P : ROTProtocol, IsROTComplete P ∧ rotGamma P ≤ 5 / 4 + ε := by
  have ⟨hA1, hB1, _⟩ := protocolFirstBad_gammas
  have ⟨hA2, hB2, _⟩ := protocolSecondBad_gammas
  have hz : balancingBias protocolSecondBad protocolFirstBad = 3 / 4 := by
    simp only [balancingBias, hA1, hB1, hA2, hB2]; norm_num
  have hγ : balancingGamma protocolSecondBad protocolFirstBad = 5 / 4 := by
    simp only [balancingGamma, hA1, hB1, hA2, hB2]; norm_num
  have ⟨_, _, hfam⟩ := balancing_lemma protocolSecondBad_complete protocolFirstBad_complete
    (by rw [hA1, hA2]; norm_num) (by rw [hB1, hB2]; norm_num)
    (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  intro ε hε
  obtain ⟨P, hcomp, _, _, hle⟩ := hfam ε hε
  rw [hγ] at hle
  exact ⟨P, hcomp, hle⟩

/-! ### Theorem 1.6: Balancing Protocol 2 and Protocol 3 (`main.tex:447-449`) -/

/-- Exact value of the balanced cheating advantage between Protocol 2 (`γ_A = 4/3, γ_B = 1`) and
Protocol 3 (`γ_A = (2 + √2)/3, γ_B = 3/2`): `(48 + 2√2) / 41 ≈ 1.23972`. -/
theorem balancingGamma_secondBad_cks :
    balancingGamma protocolSecondBad protocolReductionFromCKS = (48 + 2 * Real.sqrt 2) / 41 := by
  have ⟨hA2, hB2, _⟩ := protocolSecondBad_gammas
  have ⟨_, _, hA3, _, hB3, _⟩ := protocolReductionFromCKS_security
  simp only [balancingGamma, hA2, hB2, hA3, hB3]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : (3 / 2 : ℝ) - (2 + Real.sqrt 2) / 3 + 4 / 3 - 1 ≠ 0 := by
    have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith [hsq]

/-- **Theorem 1.6 (`thm:ROTWithCKSAndBalance`, `main.tex:447-449`)**: Balancing Protocol 2 and
Protocol 3 yields a family of complete quantum ROT protocols approaching cheating advantage
`(48 + 2√2) / 41 ≈ 1.23972`. -/
theorem exists_rot_gamma_near_cks_balanced :
    ∀ ε : ℝ, 0 < ε → ∃ P : ROTProtocol,
      IsROTComplete P ∧ rotGamma P ≤ (48 + 2 * Real.sqrt 2) / 41 + ε := by
  have ⟨hA2, hB2, _⟩ := protocolSecondBad_gammas
  have ⟨_, _, hA3, hA3_bds, hB3, _⟩ := protocolReductionFromCKS_security
  have hA_le : rotGammaA protocolReductionFromCKS ≤ rotGammaA protocolSecondBad := by
    rw [hA2]; linarith [hA3_bds.2]
  have hB_le : rotGammaB protocolSecondBad ≤ rotGammaB protocolReductionFromCKS := by
    rw [hB2, hB3]; norm_num
  have hden_pos : 0 < rotGammaB protocolReductionFromCKS - rotGammaA protocolReductionFromCKS +
      rotGammaA protocolSecondBad - rotGammaB protocolSecondBad := by
    rw [hA2, hB2, hB3]; linarith [hA3_bds.2]
  have hz0 : 0 < balancingBias protocolSecondBad protocolReductionFromCKS := by
    rw [balancingBias, div_pos_iff_of_pos_right hden_pos, hB3]
    linarith [hA3_bds.2]
  have hz1 : balancingBias protocolSecondBad protocolReductionFromCKS < 1 := by
    rw [balancingBias, div_lt_one hden_pos, hA2, hB2]
    linarith
  have ⟨_, _, hfam⟩ := balancing_lemma protocolSecondBad_complete protocolReductionFromCKS_complete
    hA_le hB_le hz0 hz1
  intro ε hε
  obtain ⟨P, hcomp, _, _, hle⟩ := hfam ε hε
  rw [balancingGamma_secondBad_cks] at hle
  exact ⟨P, hcomp, hle⟩

/-! ### Corollary 1.10: Optimal Quantum ROT Cheating Advantage Bounds (`main.tex:605-607`) -/

/-- The set of cheating advantages `γ` achievable by complete quantum ROT protocols. -/
@[expose] def achievableROTGammaSet : Set ℝ :=
  { γ : ℝ | ∃ P : ROTProtocol, IsROTComplete P ∧ γ = rotGamma P }

/-- **Corollary 1.10 (`main.tex:605-607`)**: The optimal (infimal) cheating advantage `γ*` over all
complete quantum ROT protocols satisfies
`(2/3)(√7 - 1) ≤ γ* ≤ (48 + 2√2) / 41`. -/
theorem optimal_rot_gamma_bounds :
    (2 / 3 : ℝ) * (Real.sqrt 7 - 1) ≤ sInf achievableROTGammaSet ∧
    sInf achievableROTGammaSet ≤ (48 + 2 * Real.sqrt 2) / 41 := by
  have hne : achievableROTGammaSet.Nonempty :=
    ⟨rotGamma protocolFirstBad, protocolFirstBad, protocolFirstBad_complete, rfl⟩
  have hlb : ∀ γ ∈ achievableROTGammaSet, (2 / 3 : ℝ) * (Real.sqrt 7 - 1) ≤ γ := by
    rintro γ ⟨P, hP, rfl⟩
    exact rotGamma_ge_lower_bound P hP
  have hbdd : BddBelow achievableROTGammaSet := ⟨(2 / 3 : ℝ) * (Real.sqrt 7 - 1), hlb⟩
  constructor
  · exact le_csInf hne hlb
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P, hP, hle⟩ := exists_rot_gamma_near_cks_balanced ε hε
    exact le_trans (csInf_le hbdd ⟨P, hP, rfl⟩) hle

/-! ### Sharp Numerical Witnesses for `## Formalization Notes` -/

/-- Exact 3-decimal bracket for the Theorem 1.6 balanced cheating advantage:
`1.239 < (48 + 2√2) / 41 < 1.240` (since `(48 + 2√2) / 41 ≈ 1.23972`). -/
theorem cks_balanced_gamma_bounds :
    (1.239 : ℝ) < (48 + 2 * Real.sqrt 2) / 41 ∧
    (48 + 2 * Real.sqrt 2) / 41 < 1.240 := by
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Upper 3-decimal bracket for the Theorem 1.9 lower bound: `(2/3)(√7 - 1) < 1.098`
(complementing `lower_bound_gt_1097`, since `(2/3)(√7 - 1) ≈ 1.09717`). -/
theorem lower_bound_lt_1098 : (2 / 3 : ℝ) * (Real.sqrt 7 - 1) < 1.098 := by
  have hhi : Real.sqrt 7 < (2.646 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Sharp 3-decimal bracket for `cos²(π/8) = (2 + √2)/4 ≈ 0.85355` (`main.tex:811`). -/
theorem cos_sq_pi_div_eight_bounds :
    (0.853 : ℝ) < Real.cos (Real.pi / 8) ^ 2 ∧ Real.cos (Real.pi / 8) ^ 2 < 0.854 := by
  rw [cos_sq_pi_div_eight]
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Numerical form of Corollary 1.10: the optimal cheating advantage lies strictly in
`(1.097, 1.240)`. -/
theorem optimal_rot_gamma_numerical_bounds :
    (1.097 : ℝ) < sInf achievableROTGammaSet ∧ sInf achievableROTGammaSet < 1.240 :=
  ⟨lt_of_lt_of_le lower_bound_gt_1097 optimal_rot_gamma_bounds.1,
    lt_of_le_of_lt optimal_rot_gamma_bounds.2 cks_balanced_gamma_bounds.2⟩

end Papers.arxiv_2507_04015

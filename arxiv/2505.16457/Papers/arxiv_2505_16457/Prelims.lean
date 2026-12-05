module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Newman
public import CslibFrontier.Computability.PCP.ParallelRepetition
public import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
public import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
public import CslibFrontier.Computability.PCP.TwoProverGame.MagicSquare
public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_16457.Models
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Preliminaries: Newman's Theorem, Parallel Repetition, and Game Upper Bounds (`arXiv:2505.16457`)

This module formalizes the preliminary facts, propositions, and lemmas of
*Maximum Separation of Quantum Communication Complexity With and Without Shared Entanglement*
(`arXiv:2505.16457`, Section 2 and Lemma 6 of Section 3):

## Main results

* `Papers.arxiv_2505_16457.fact_newman_function`: Fact 1 (`body.tex:35-37`), Newman's theorem
  for Boolean functions (`Cslib.Communication.PrivateCoin.ecomplexity_le_add_clog`).
* `Papers.arxiv_2505_16457.fact_hoeffding`: Fact 2 (`body.tex:41-46`),
  Hoeffding's inequality for independent `[0, 1]`-valued random variables.
* `Papers.arxiv_2505_16457.proposition_newman_relation`: Proposition 3 (`body.tex:48-62`),
  Newman's theorem for two-party relations `R ⊆ X × Y × Z × W`.
* `theorem_parallel_repetition`: Theorem 4 (`body.tex:82-88`), Raz–Holenstein parallel
  repetition theorem.
* `lemma_parallel_repetition_magic`: Lemma 6 (`body.tex:120-122`), exponential decay `2^{-c n}`
  for the repeated magic
  square game.
* `Papers.arxiv_2505_16457.entangledComplexity_magicSquarePow_eq_zero`: zero-error
  entanglement-assisted protocol for `magicSquare.pow n`.
* `Papers.arxiv_2505_16457.quantumValue_chsh_eq`: `ω_q(CHSH) = (2 + √2) / 4`.
* `Papers.arxiv_2505_16457.quantumComplexity_magicSquarePow_le` and
  `Papers.arxiv_2505_16457.quantumComplexity_chshPow_le`: explicit `O(n)` zero-error upper
  bounds for `magicSquare.pow n` and `chsh.pow n`.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker

/-! ### Fact 1 & Fact 2: Newman's theorem for functions and Hoeffding's bound -/

/-- **Fact 1** (`body.tex:35-37`, [New91]): Newman's theorem for Boolean functions on inputs of at
most `n` bits. -/
theorem fact_newman_function {X Y : Type*} [Finite X] [Finite Y] {n : ℕ}
    (hX : Nat.card X ≤ 2 ^ n) (hY : Nat.card Y ≤ 2 ^ n)
    (F : X → Y → Bool) {ε δ : ℝ} (hδ : 0 < δ) :
    Cslib.Communication.PrivateCoin.ecomplexityFun (ε + δ) F ≤
      Cslib.Communication.PublicCoin.ecomplexityFun ε F + Nat.clog 2 ⌈n / δ ^ 2⌉₊ :=
  Cslib.Communication.PrivateCoin.ecomplexity_le_add_clog hX hY hδ

/-- **Fact 2** (`body.tex:41-46`, [Hoe63]): Hoeffding's bound for
independent `[0, 1]`-valued random variables `x_1, ..., x_t`. -/
theorem fact_hoeffding {t : ℕ} (ht : 0 < t) {α : Fin t → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i → ℝ)
    (hx : ∀ i a, a ∈ (p i).support → x i a ∈ Set.Icc 0 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Probability.PMF.pi p).toOuterMeasure
      {ω | δ ≤ |(1 / (t : ℝ)) * ((∑ i, x i (ω i)) -
        ∑ i, ∑ a, (p i a).toReal * x i a)|}).toReal ≤
      2 * Real.exp (-2 * δ ^ 2 * t) := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hev : {ω : ∀ i, α i | δ ≤ |(1 / (t : ℝ)) * ((∑ i, x i (ω i)) -
        ∑ i, ∑ a, (p i a).toReal * x i a)|} =
      {ω | (t : ℝ) * δ ≤
        |(∑ i, x i (ω i)) - ∑ i, ∑ a, (p i a).toReal * x i a|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, one_div, abs_inv, abs_of_pos htR]
    rw [inv_mul_eq_div, le_div_iff₀' htR]
  rw [hev]
  have h := Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p x hx hδ
  rw [Fintype.card_fin] at h
  refine h.trans_eq ?_
  congr 2
  ring

/-! ### Proposition 3: Newman's theorem for two-party relations (`body.tex:48-62`) -/

private theorem pi_sum_err_twoParty_le {X Y Z W : Type*} [Finite X] [Finite Y]
    {μ : PublicCoinTwoParty X Y Z W} {R : X → Y → Z → W → Prop} {ε δ : ℝ} (k : ℕ)
    (hμ : μ.Solves ε R) (hδ : 0 ≤ δ) (x : X) (y : Y) :
    let err : TwoPartyProtocol X Y Z W → X × Y → Bool :=
      fun p q => @decide (¬ R q.1 q.2 (p.run q.1 q.2).1 (p.run q.1 q.2).2) (Classical.dec _)
    let S : PMF (BitString k → X × Y → Bool) := Probability.PMF.pi fun _ => μ.map err
    (S.toOuterMeasure {s | 2 ^ k * (ε + δ) ≤ ∑ i, if s i (x, y) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-2 * δ ^ 2 * 2 ^ k) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  intro err S
  let ν : PMF (X × Y → Bool) := μ.map err
  have hcard : (Fintype.card (BitString k) : ℝ) = 2 ^ k := by simp
  have hmean : ∑ s, (ν s).toReal * (if s (x, y) then (1 : ℝ) else 0) ≤ ε := by
    refine le_trans (le_of_eq ?_) (hμ x y)
    exact PublicCoinTwoParty.errorProb_eq_sum_map err (fun s => s (x, y)) x y fun p => by
      simp [err]
  have h := Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : BitString k => ν)
    (fun _ s => if s (x, y) then (1 : ℝ) else 0) (fun _ _ _ => by split_ifs <;> simp) hδ
  rw [hcard] at h
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun s hs => ?_).trans
    (h.trans_eq (congrArg Real.exp (by ring)))
  simp only [Set.mem_ofPred_eq] at hs ⊢
  have hsum : ∑ _i : BitString k, ∑ s, (ν s).toReal * (if s (x, y) then (1 : ℝ) else 0) ≤
      2 ^ k * ε := by
    simpa [Finset.sum_const, hcard] using
      mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ 2 ^ k)
  linarith

/-- **Proposition 3** (construction, `body.tex:48-62`): given a public-coin two-way protocol `μ`
solving a relation `R ⊆ X × Y × Z × W` with error `ε` and cost `≤ c`, whenever
`|X| |Y| exp(-2 δ² 2^k) < 1`, there exists a private-coin protocol using `k` private bits for
Alice (and `0` for Bob) solving `R` with error `ε + δ` and cost `≤ k + c`. -/
theorem newman_relation_exists_privateCoin {X Y Z W : Type*} [Finite X] [Finite Y]
    {μ : PublicCoinTwoParty X Y Z W} {R : X → Y → Z → W → Prop} {ε δ : ℝ} {c k : ℕ}
    (hμ : μ.Solves ε R) (hc : μ.depth ≤ c) (hδ : 0 ≤ δ)
    (hk : Nat.card X * Nat.card Y * Real.exp (-2 * δ ^ 2 * 2 ^ k) < 1) :
    ∃ P : PrivateCoinTwoParty k 0 X Y Z W, P.Solves (ε + δ) R ∧ P.depth ≤ k + c := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let err : TwoPartyProtocol X Y Z W → X × Y → Bool :=
    fun p q => @decide (¬ R q.1 q.2 (p.run q.1 q.2).1 (p.run q.1 q.2).2) (Classical.dec _)
  let S : PMF (BitString k → X × Y → Bool) := Probability.PMF.pi fun _ => μ.map err
  let bad (q : X × Y) : Set (BitString k → X × Y → Bool) :=
    {s | 2 ^ k * (ε + δ) ≤ ∑ i, if s i q then (1 : ℝ) else 0}
  have hunion : (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q)).toReal < 1 :=
    calc (S.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q)).toReal
        ≤ ∑ q ∈ (Finset.univ : Finset (X × Y)), (S.toOuterMeasure (bad q)).toReal :=
          Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le S Finset.univ bad
      _ ≤ ∑ _q ∈ (Finset.univ : Finset (X × Y)), Real.exp (-2 * δ ^ 2 * 2 ^ k) :=
          Finset.sum_le_sum fun q _ => pi_sum_err_twoParty_le k hμ hδ q.1 q.2
      _ = Nat.card X * Nat.card Y * Real.exp (-2 * δ ^ 2 * 2 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod]
          simp [Nat.card_eq_fintype_card]
      _ < 1 := hk
  obtain ⟨s, hs, hgood⟩ : ∃ s ∈ S.support,
      s ∉ ⋃ q ∈ (Finset.univ : Finset (X × Y)), bad q := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  have hcount : ∀ x y, (∑ i : BitString k, if s i (x, y) then (1 : ℝ) else 0) < 2 ^ k * (ε + δ) :=
    fun x y => not_le.mp fun h => hgood (Set.mem_biUnion (Finset.mem_univ (x, y)) h)
  choose p hp hps using fun i : BitString k =>
    (PMF.mem_support_map_iff _ _ _).mp ((Probability.PMF.mem_support_pi_iff _ s).mp hs i)
  refine ⟨TwoPartyProtocol.aliceSend k Prod.snd fun m => (p m).comap Prod.fst Prod.fst,
    fun x y => ?_, TwoPartyProtocol.depth_aliceSend_le k Prod.snd _ fun m => by
      have hm : ((p m).depth : ℕ∞) ≤ c := (PublicCoinTwoParty.depth_le_depth (hp m)).trans hc
      simpa only [TwoPartyProtocol.depth_comap] using Nat.cast_le.mp hm⟩
  rw [PrivateCoinTwoParty.errorProb_zero_eq_avg]
  calc _ = ((2 : ℝ) ^ k)⁻¹ * ∑ i : BitString k, if s i (x, y) then (1 : ℝ) else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : s i (x, y) = err (p i) (x, y) := congrFun (hps i).symm (x, y)
        simp only [TwoPartyProtocol.run_aliceSend, TwoPartyProtocol.run_comap]
        dsimp only [err] at hi
        by_cases hr : R x y ((p i).run x y).1 ((p i).run x y).2 <;> simp [hi, hr]
    _ ≤ ε + δ := (inv_mul_le_iff₀ (by positivity)).mpr (hcount x y).le

private theorem four_pow_lt_exp_two_mul {n : ℕ} (hn : 0 < n) :
    (4 : ℝ) ^ n < Real.exp (2 * n) := by
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h4 (by norm_num) hn.ne'

/-- **Proposition 3** (`body.tex:48-62`): Newman's theorem for two-party relations
`R ⊆ X × Y × Z × W`: private-coin communication complexity exceeds public-coin complexity by at
most `⌈log₂ ⌈n / δ²⌉⌉ = O(log(log |X| + log |Y|) + log(1/δ))` bits for an extra error `δ > 0`. -/
theorem proposition_newman_relation {X Y Z W : Type*} [Finite X] [Finite Y] {n : ℕ}
    (hX : Nat.card X ≤ 2 ^ n) (hY : Nat.card Y ≤ 2 ^ n)
    (R : X → Y → Z → W → Prop) {ε δ : ℝ} (hδ : 0 < δ) :
    PrivateCoinTwoParty.ecomplexity (ε + δ) R ≤
      PublicCoinTwoParty.ecomplexity ε R + Nat.clog 2 ⌈(n : ℝ) / δ ^ 2⌉₊ := by
  set k := Nat.clog 2 ⌈(n : ℝ) / δ ^ 2⌉₊
  have hk : Nat.card X * Nat.card Y * Real.exp (-2 * δ ^ 2 * 2 ^ k) < 1 := by
    set T : ℝ := 2 ^ k with hTdef
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hT : (n : ℝ) ≤ δ ^ 2 * T := by
      have h1 : (n : ℝ) / δ ^ 2 ≤ T := (Nat.le_ceil _).trans (by
        rw [hTdef]
        exact_mod_cast Nat.le_pow_clog one_lt_two _)
      exact (div_le_iff₀ hδ2).mp h1 |>.trans_eq (mul_comm _ _)
    have hcard : (Nat.card X * Nat.card Y : ℝ) ≤ 4 ^ n := by
      exact_mod_cast
        calc Nat.card X * Nat.card Y ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hX hY
          _ = 4 ^ n := by rw [← mul_pow]; norm_num
    calc (Nat.card X * Nat.card Y : ℝ) * Real.exp (-2 * δ ^ 2 * T)
        ≤ 4 ^ n * Real.exp (-2 * δ ^ 2 * T) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [pow_zero, one_mul, Real.exp_lt_one_iff]
          have hTpos : 0 < T := by positivity
          nlinarith [mul_pos hδ2 hTpos]
        · calc (4 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 * T)
              ≤ 4 ^ n * Real.exp (-2 * n) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
            _ < 1 := by
              simpa only [show (-2 * n : ℝ) = -(2 * n) by ring, Real.exp_neg, ← div_eq_mul_inv,
                div_lt_one (Real.exp_pos _)] using four_pow_lt_exp_two_mul hn
  cases h : PublicCoinTwoParty.ecomplexity ε R using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨μ, hμ, hc⟩ := PublicCoinTwoParty.ecomplexity_le_iff.mp h.le
    obtain ⟨P, hP, hd⟩ := newman_relation_exists_privateCoin hμ hc hδ.le hk
    refine (PrivateCoinTwoParty.ecomplexity_le_depth hP).trans ?_
    exact_mod_cast (by omega : P.depth ≤ c + k)

/-! ### Theorem 4 & Lemma 6: Parallel repetition theorem and Magic Square exponential decay -/

/-- **Theorem 4** (`body.tex:82-88`, [Raz98, Hol09]):
for any non-local game `G` with classical value at most `1 - ε` (`0 < ε ≤ 1/2`), the classical
value of the `n`-fold parallel repetition `G^{\otimes n}` is at most
`(1 - ε^3) ^ (n / (12000 * (log₂(|A| · |B|) + 1)))`. -/
theorem theorem_parallel_repetition {X Y A B : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hval : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤
      (1 - ε ^ 3) ^ ((n : ℝ) / (12000 * (Real.logb 2 (Fintype.card A * Fintype.card B) + 1))) := by
  have hε3_pos : 0 < ε ^ 3 := by positivity
  have hε3_le : ε ^ 3 ≤ 1 / 8 :=
    (pow_le_pow_left₀ hε0.le hε1 3).trans_eq (by norm_num)
  have hbase_pos : 0 < 1 - ε ^ 3 := by linarith
  have hbase_le : 1 - ε ^ 3 ≤ 1 := by linarith
  have hAB_pos : 1 ≤ Fintype.card A * Fintype.card B :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card A * Fintype.card B) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hAB_pos)
  have hs_pos : 0 < Real.logb 2 (Fintype.card A * Fintype.card B) + 1 := by linarith
  by_cases hAB : 2 ≤ Fintype.card A * Fintype.card B
  · have hpr := G.value_pow_le_of_value_le hAB hval n
    have hlog_pos : 0 < Real.logb 2 (Fintype.card A * Fintype.card B) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < Fintype.card A * Fintype.card B))
    have h6000 : 1 - ε ^ 3 / 6000 ≤ (1 - ε ^ 3) ^ ((1 : ℝ) / 12000) := by
      have h1 : 0 < 1 - ε ^ 3 / 6000 := by linarith
      rw [← Real.exp_log h1, Real.rpow_def_of_pos hbase_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog1 : Real.log (1 - ε ^ 3 / 6000) ≤ -(ε ^ 3 / 6000) := by
        have := Real.log_le_sub_one_of_pos h1
        linarith
      have hlog2 : -(2 * ε ^ 3) ≤ Real.log (1 - ε ^ 3) := by
        have hexp : Real.exp (-(2 * ε ^ 3)) ≤ 1 - ε ^ 3 := by
          have h2 : 1 + 2 * ε ^ 3 ≤ Real.exp (2 * ε ^ 3) := by
            linarith [Real.add_one_le_exp (2 * ε ^ 3)]
          have hmul : (1 - ε ^ 3) * (1 + 2 * ε ^ 3) ≥ 1 := by nlinarith
          have hpos : 0 < 1 + 2 * ε ^ 3 := by linarith
          calc Real.exp (-(2 * ε ^ 3)) = (Real.exp (2 * ε ^ 3))⁻¹ := Real.exp_neg _
            _ ≤ (1 + 2 * ε ^ 3)⁻¹ := inv_anti₀ hpos h2
            _ ≤ 1 - ε ^ 3 := (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
        have := Real.log_le_log (Real.exp_pos _) hexp
        rwa [Real.log_exp] at this
      linarith
    have hexp_pos : 0 ≤ (n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B) := by positivity
    calc (G.pow n).value
        ≤ (1 - ε ^ 3 / 6000) ^ ((n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B)) := hpr
      _ ≤ ((1 - ε ^ 3) ^ ((1 : ℝ) / 12000)) ^
            ((n : ℝ) / Real.logb 2 (Fintype.card A * Fintype.card B)) :=
          Real.rpow_le_rpow (by linarith) h6000 hexp_pos
      _ = (1 - ε ^ 3) ^
            ((n : ℝ) / (12000 * Real.logb 2 (Fintype.card A * Fintype.card B))) := by
          rw [← Real.rpow_mul hbase_pos.le]
          congr 1; ring
      _ ≤ (1 - ε ^ 3) ^
            ((n : ℝ) / (12000 * (Real.logb 2 (Fintype.card A * Fintype.card B) + 1))) := by
          refine Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le ?_
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  · have hAB1 : Fintype.card A * Fintype.card B = 1 := by omega
    have hA1 : Fintype.card A = 1 := (mul_eq_one.mp hAB1).1
    have hB1 : Fintype.card B = 1 := (mul_eq_one.mp hAB1).2
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA1.le
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hB1.le
    obtain ⟨ha, hb, hwin⟩ := (G.pow n).exists_winProb_eq_value
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    have hha : ha = fun _ _ => a₀ := funext fun _ => funext fun _ => Subsingleton.elim _ _
    have hhb : hb = fun _ _ => b₀ := funext fun _ => funext fun _ => Subsingleton.elim _ _
    rw [← hwin, hha, hhb, G.winProb_pow n (fun _ => a₀) (fun _ => b₀)]
    have hwle : G.winProb (fun _ => a₀) (fun _ => b₀) ≤ 1 - ε :=
      (G.winProb_le_value _ _).trans hval
    have hε3_le_ε : ε ^ 3 ≤ ε := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    calc G.winProb (fun _ => a₀) (fun _ => b₀) ^ n
        ≤ (1 - ε) ^ n := pow_le_pow_left₀ (G.winProb_nonneg _ _) hwle n
      _ ≤ (1 - ε ^ 3) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = (1 - ε ^ 3) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
      _ ≤ (1 - ε ^ 3) ^
            ((n : ℝ) / (12000 * (Real.logb 2 (Fintype.card A * Fintype.card B) + 1))) := by
          refine Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le ?_
          have hden : 1 ≤ 12000 * (Real.logb 2 (Fintype.card A * Fintype.card B) + 1) := by
            linarith
          exact div_le_self (Nat.cast_nonneg n) hden

/-- Explicit positive exponential-decay constant for the parallel repetition of the magic square
game (`Lemma 6`, `body.tex:120-122`). -/
noncomputable def magicSquareDecayConst : ℝ :=
  -Real.logb 2 (1 - (1 / 9 : ℝ) ^ 3 / 6000) / 6

theorem magicSquareDecayConst_pos : 0 < magicSquareDecayConst := by
  unfold magicSquareDecayConst
  have hlt : 1 - (1 / 9 : ℝ) ^ 3 / 6000 < 1 := by norm_num
  have hpos : 0 < 1 - (1 / 9 : ℝ) ^ 3 / 6000 := by norm_num
  have hlog : Real.logb 2 (1 - (1 / 9 : ℝ) ^ 3 / 6000) < 0 :=
    Real.logb_neg one_lt_two hpos hlt
  linarith

/-- **Lemma 6** (`body.tex:120-122`): for the magic
square game `G`, there exists a constant `c > 0` such that the classical value of `G^{\otimes n}`
is at most `2^{-c n}` for all `n`. -/
theorem lemma_parallel_repetition_magic_explicit (n : ℕ) :
    (TwoProverGame.magicSquare.pow n).value ≤ (2 : ℝ) ^ (-magicSquareDecayConst * n) := by
  have hcard : Fintype.card (Bool × Bool × Bool) * Fintype.card (Bool × Bool × Bool) = 64 := by
    decide
  have hAB : 2 ≤ Fintype.card (Bool × Bool × Bool) * Fintype.card (Bool × Bool × Bool) := by
    omega
  have hval : TwoProverGame.magicSquare.value ≤ 1 - (1 / 9 : ℝ) := by
    rw [TwoProverGame.value_magicSquare]; norm_num
  have hpr := TwoProverGame.magicSquare.value_pow_le_of_value_le hAB hval n
  have hlog64 : Real.logb 2 ((Fintype.card (Bool × Bool × Bool) *
      Fintype.card (Bool × Bool × Bool) : ℕ) : ℝ) = 6 := by
    rw [hcard, show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hbase_pos : 0 < 1 - (1 / 9 : ℝ) ^ 3 / 6000 := by norm_num
  refine hpr.trans_eq ?_
  have hcard' : (Fintype.card (Bool × Bool × Bool) : ℝ) *
      (Fintype.card (Bool × Bool × Bool) : ℝ) =
      ((Fintype.card (Bool × Bool × Bool) * Fintype.card (Bool × Bool × Bool) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcard', hlog64]
  have hpow : 1 - (1 / 9 : ℝ) ^ 3 / 6000 =
      (2 : ℝ) ^ Real.logb 2 (1 - (1 / 9 : ℝ) ^ 3 / 6000) :=
    (Real.rpow_logb zero_lt_two (by norm_num) hbase_pos).symm
  conv_lhs => rw [hpow]
  rw [← Real.rpow_mul zero_le_two]
  congr 1
  unfold magicSquareDecayConst
  ring

/-- **Lemma 6** (`body.tex:120-122`), existential form:
there exists `c > 0` such that `(magicSquare.pow n).value ≤ 2^{-c n}` for every `n`. -/
theorem lemma_parallel_repetition_magic :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (TwoProverGame.magicSquare.pow n).value ≤ (2 : ℝ) ^ (-c * n) :=
  ⟨magicSquareDecayConst, magicSquareDecayConst_pos, lemma_parallel_repetition_magic_explicit⟩

/-! ### Exact quantum value of CHSH and zero-communication entangled magic square strategy -/

/-- Exact quantum value of the CHSH game (`body.tex:115`, [cirel1980quantum]):
`ω_q(CHSH) = (2 + √2) / 4`. -/
theorem quantumValue_chsh_eq : TwoProverGame.chsh.quantumValue = (2 + Real.sqrt 2) / 4 := by
  rw [TwoProverGame.quantumValue_chsh]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hdouble : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    have := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at this
    exact this
  linarith

/-- Recursive Hilbert-space index type for the `n`-fold independent magic square strategy. -/
@[expose] def MagicSquareSpace : ℕ → Type
  | 0 => Fin 1
  | n + 1 => (Bool × Bool) × MagicSquareSpace n

instance instFintypeMagicSquareSpace : ∀ n, Fintype (MagicSquareSpace n)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | n + 1 => @instFintypeProd _ _ _ (instFintypeMagicSquareSpace n)

instance instDecidableEqMagicSquareSpace : ∀ n, DecidableEq (MagicSquareSpace n)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | n + 1 => @instDecidableEqProd _ _ _ (instDecidableEqMagicSquareSpace n)

/-- The `n`-fold independent Mermin–Peres quantum strategy for `magicSquare.pow n`, using `2n`
shared EPR pairs and zero communication. -/
noncomputable def magicSquareStrategyPow : (n : ℕ) →
    QuantumStrategy (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool)
      (MagicSquareSpace n) (MagicSquareSpace n)
  | 0 => QuantumStrategy.ofDeterministic (fun _ => Fin.elim0) (fun _ => Fin.elim0)
  | n + 1 => TwoProverGame.magicSquareStrategy.cons (magicSquareStrategyPow n)

/-- The `n`-fold Mermin–Peres quantum strategy wins `magicSquare.pow n` with probability `1`. -/
theorem quantumWinProb_magicSquareStrategyPow (n : ℕ) :
    (TwoProverGame.magicSquare.pow n).quantumWinProb (magicSquareStrategyPow n) = 1 := by
  induction n with
  | zero =>
    change (TwoProverGame.magicSquare.pow 0).quantumWinProb
      (QuantumStrategy.ofDeterministic (fun _ => Fin.elim0) (fun _ => Fin.elim0)) = 1
    rw [TwoProverGame.quantumWinProb_ofDeterministic,
      ← TwoProverGame.magicSquare.winProbOn_univ, Finset.univ_eq_empty,
      TwoProverGame.magicSquare.winProbOn_empty]
  | succ n ih =>
    change (TwoProverGame.magicSquare.pow (n + 1)).quantumWinProb
      (TwoProverGame.magicSquareStrategy.cons (magicSquareStrategyPow n)) = 1
    rw [TwoProverGame.quantumWinProb_pow_cons,
      TwoProverGame.quantumWinProb_magicSquareStrategy, ih, one_mul]

/-- The `n`-fold Mermin–Peres strategy solves `(magicSquare.pow n).accepts` with zero error on
every input pair `(x, y)`. -/
theorem magicSquareStrategyPow_solves_zero (n : ℕ) :
    (QuantumProtocol.ofQuantumStrategy (magicSquareStrategyPow n)).Solves 0
      (TwoProverGame.magicSquare.pow n).accepts := by
  classical
  have hwin := quantumWinProb_magicSquareStrategyPow n
  have hqpos : ∀ q : (Fin n → Fin 3) × (Fin n → Fin 3),
      0 < ((TwoProverGame.magicSquare.pow n).questions q).toReal := by
    intro ⟨x, y⟩
    have hq : (TwoProverGame.magicSquare.pow n).questions (x, y) =
        ∏ i : Fin n, TwoProverGame.magicSquare.questions (x i, y i) := by
      change ((Probability.PMF.pi fun _ : Fin n => TwoProverGame.magicSquare.questions).map
        (fun f => (fun i => (f i).1, fun i => (f i).2))) (x, y) = _
      let e : (Fin n → Fin 3 × Fin 3) ≃ (Fin n → Fin 3) × (Fin n → Fin 3) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      change ((Probability.PMF.pi fun _ : Fin n => TwoProverGame.magicSquare.questions).map e)
        (x, y) = _
      rw [Probability.PMF.map_equiv_apply, Probability.PMF.pi_apply]
      rfl
    rw [hq, ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ => by
      rw [TwoProverGame.magicSquare_questions_apply]; positivity
  have herr_sum : ∑ q : (Fin n → Fin 3) × (Fin n → Fin 3),
      ((TwoProverGame.magicSquare.pow n).questions q).toReal *
        (((magicSquareStrategyPow n).answers q.1 q.2).toOuterMeasure
          {ab | ¬ (TwoProverGame.magicSquare.pow n).accepts q.1 q.2 ab.1 ab.2}).toReal = 0 := by
    have h1 : (TwoProverGame.magicSquare.pow n).quantumWinProb (magicSquareStrategyPow n) =
        ∑ q : (Fin n → Fin 3) × (Fin n → Fin 3),
          ((TwoProverGame.magicSquare.pow n).questions q).toReal *
            (1 - (((magicSquareStrategyPow n).answers q.1 q.2).toOuterMeasure
              {ab | ¬ (TwoProverGame.magicSquare.pow n).accepts q.1 q.2 ab.1 ab.2}).toReal) := by
      rw [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq_sum,
        ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      congr 1
      have htot := Probability.PMF.toOuterMeasure_toReal_add_compl
        ((magicSquareStrategyPow n).answers x y)
        {ab | (TwoProverGame.magicSquare.pow n).accepts x y ab.1 ab.2}
      have hacc : (((magicSquareStrategyPow n).answers x y).toOuterMeasure
          {ab | (TwoProverGame.magicSquare.pow n).accepts x y ab.1 ab.2}).toReal =
          ∑ a, ∑ b, if (TwoProverGame.magicSquare.pow n).accepts x y a b
            then ((magicSquareStrategyPow n).answers x y (a, b)).toReal else 0 := by
        rw [Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
        rfl
      rw [← hacc]
      have hcomp : ({ab : (Fin n → Bool × Bool × Bool) × (Fin n → Bool × Bool × Bool) |
          (TwoProverGame.magicSquare.pow n).accepts x y ab.1 ab.2})ᶜ =
          {ab | ¬ (TwoProverGame.magicSquare.pow n).accepts x y ab.1 ab.2} := rfl
      rw [hcomp] at htot
      linarith
    have hsum1 : ∑ q : (Fin n → Fin 3) × (Fin n → Fin 3),
        ((TwoProverGame.magicSquare.pow n).questions q).toReal = 1 :=
      Probability.PMF.sum_toReal _
    rw [hwin] at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1] at h1
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
    mul_nonneg (hqpos q).le ENNReal.toReal_nonneg).mp herr_sum
  intro x y
  have hxy := hall (x, y) (Finset.mem_univ _)
  have h0 : (((magicSquareStrategyPow n).answers x y).toOuterMeasure
      {ab | ¬ (TwoProverGame.magicSquare.pow n).accepts x y ab.1 ab.2}).toReal = 0 :=
    (mul_eq_zero.mp hxy).resolve_left (hqpos (x, y)).ne'
  rw [QuantumProtocol.errorProb_ofQuantumStrategy, h0]

/-- Zero-error entanglement-assisted communication complexity of `magicSquare.pow n` is `0`
(`Q^*(G^{\otimes n}) = 0`, `body.tex:190`). -/
theorem entangledComplexity_magicSquarePow_eq_zero (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    entangledComplexity ε (TwoProverGame.magicSquare.pow n).accepts = 0 := by
  refine le_antisymm ?_ (bot_le)
  have hsol : (QuantumProtocol.ofQuantumStrategy (magicSquareStrategyPow n)).Solves ε
      (TwoProverGame.magicSquare.pow n).accepts :=
    fun x y => (magicSquareStrategyPow_solves_zero n x y).trans hε
  simpa [QuantumProtocol.qubits_ofQuantumStrategy] using
    entangledComplexity_le (QuantumProtocol.ofQuantumStrategy (magicSquareStrategyPow n)) hsol

/-! ### Deterministic one-way quantum/classical `O(n)` upper bounds -/

private def boolXorEquiv (c : Bool) : Bool ≃ Bool where
  toFun b := b ^^ c
  invFun b := b ^^ c
  left_inv b := by cases b <;> cases c <;> rfl
  right_inv b := by cases b <;> cases c <;> rfl

private noncomputable def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) :
    unitaryGroup α ℂ :=
  ⟨Matrix.of fun p q => if p = σ q then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm p)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, Ne.symm hpq]
    · intro r _ hr
      have hne : p ≠ σ r := fun h => hr (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- A one-way deterministic protocol in which Alice sends `k` bits `msg x : BitString k` and
outputs `aliceOut x : A`, while Bob outputs `bobOut y (msg x) : B`, realized as an unentangled
`k`-qubit `QuantumProtocol` with zero error. -/
noncomputable def oneWayQuantumProtocol {X Y A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (k : ℕ) (msg : X → BitString k)
    (aliceOut : X → A) (bobOut : Y → BitString k → B) :
    QuantumProtocol X Y A B (Fin 1) (Fin 1) where
  qubits := k
  dir := fun _ => false
  initState := prodState (ket (0 : Fin 1)) (ket (0 : Fin 1))
  norm_initState := by rw [norm_prodState, norm_ket, mul_one]
  aliceStep t x :=
    if ht : (t : ℕ) = 0 then
      permUnitary (Equiv.prodCongr (Equiv.refl (Fin 1))
        (Equiv.piCongrRight fun j => boolXorEquiv (msg x j.1)))
    else 1
  bobStep _ _ := 1
  alicePOVM x := POVM.const (aliceOut x)
  bobPOVM y :=
    let e : BobReg (fun _ : Fin k => false) k (Fin 1) ≃ BitString k :=
      (Equiv.uniqueProd _ (Fin 1)).trans
        (Equiv.piCongrLeft' (fun _ => Bool)
          (Equiv.subtypeUnivEquiv fun j : Fin k => aliceOwns_of_lt (fun _ => false) j.isLt))
    ((POVM.basis (ι := BobReg (fun _ : Fin k => false) k (Fin 1))).map fun p => bobOut y (e p))

/-- The qubit count of `oneWayQuantumProtocol k ...` is `k`. -/
theorem qubits_oneWayQuantumProtocol {X Y A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (k : ℕ) (msg : X → BitString k)
    (aliceOut : X → A) (bobOut : Y → BitString k → B) :
    (oneWayQuantumProtocol k msg aliceOut bobOut).qubits = k := by rfl

/-- Helper: `oneWayQuantumProtocol` is unentangled. -/
theorem isUnentangled_oneWayQuantumProtocol {X Y A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (k : ℕ) (msg : X → BitString k)
    (aliceOut : X → A) (bobOut : Y → BitString k → B) :
    (oneWayQuantumProtocol k msg aliceOut bobOut).IsUnentangled := by
  exact ⟨ket (0 : Fin 1), ket (0 : Fin 1), norm_ket 0, norm_ket 0, rfl⟩

/-- `oneWayQuantumProtocol` deterministically outputs `(aliceOut x, bobOut y (msg x))`. -/
theorem answers_oneWayQuantumProtocol {X Y A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (k : ℕ) (msg : X → BitString k)
    (aliceOut : X → A) (bobOut : Y → BitString k → B) (x : X) (y : Y) :
    (oneWayQuantumProtocol k msg aliceOut bobOut).answers x y =
      PMF.pure (aliceOut x, bobOut y (msg x)) := by
  let dir0 : Fin k → Bool := fun _ => false
  let U0 : unitaryGroup (AliceReg dir0 0 (Fin 1)) ℂ :=
    permUnitary (Equiv.prodCongr (Equiv.refl (Fin 1))
      (Equiv.piCongrRight fun r => boolXorEquiv (msg x r.1)))
  let V0 : unitaryGroup (BobReg dir0 0 (Fin 1)) ℂ := 1
  have hstep0 : (oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y 1
      (Nat.succ_le_succ (Nat.zero_le k)) = ket (((0 : Fin 1), (0 : Fin 1)), msg x) := by
    classical
    ext ⟨⟨i, j⟩, m⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    change (Matrix.reindex (splitEquiv dir0 0 (Fin 1) (Fin 1)).symm
        (splitEquiv dir0 0 (Fin 1) (Fin 1)).symm
        ((U0 : Matrix _ _ ℂ) ⊗ₖ (V0 : Matrix _ _ ℂ)) *ᵥ
        (prodState (prodState (ket (0 : Fin 1)) (ket (0 : Fin 1)))
          (ket (fun _ : Fin k => false))).ofLp)
        (((0 : Fin 1), (0 : Fin 1)), m) =
      (ket (((0 : Fin 1), (0 : Fin 1)), msg x)).ofLp (((0 : Fin 1), (0 : Fin 1)), m)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single (((0 : Fin 1), (0 : Fin 1)), fun _ : Fin k => false)]
    · have hinit : (prodState (prodState (ket (0 : Fin 1)) (ket (0 : Fin 1)))
          (ket (fun _ : Fin k => false))).ofLp
            (((0 : Fin 1), (0 : Fin 1)), fun _ => false) = 1 := by
        simp [prodState_apply, ket_apply]
      rw [hinit, mul_one]
      have hbob : (V0 : Matrix _ _ ℂ)
          ((splitEquiv dir0 0 (Fin 1) (Fin 1) (((0 : Fin 1), (0 : Fin 1)), m)).2)
          ((splitEquiv dir0 0 (Fin 1) (Fin 1)
            (((0 : Fin 1), (0 : Fin 1)), fun _ => false)).2) = 1 := by
        have hsub : Subsingleton (BobReg dir0 0 (Fin 1)) := by
          refine ⟨fun ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ => Prod.ext (Subsingleton.elim a₁ a₂) (funext fun r => ?_)⟩
          have hr := r.2
          rw [aliceOwns_of_le dir0 (Nat.zero_le _)] at hr
          simp [dir0] at hr
        have heq := @Subsingleton.elim _ hsub
          ((splitEquiv dir0 0 (Fin 1) (Fin 1) (((0 : Fin 1), (0 : Fin 1)), m)).2)
          ((splitEquiv dir0 0 (Fin 1) (Fin 1)
            (((0 : Fin 1), (0 : Fin 1)), fun _ => false)).2)
        simp [V0, heq]
      rw [hbob, mul_one]
      have hiff :
          ((splitEquiv dir0 0 (Fin 1) (Fin 1) (((0 : Fin 1), (0 : Fin 1)), m)).1 =
            (Equiv.prodCongr (Equiv.refl (Fin 1))
              (Equiv.piCongrRight fun r => boolXorEquiv (msg x r.1)))
              ((splitEquiv dir0 0 (Fin 1) (Fin 1)
                (((0 : Fin 1), (0 : Fin 1)), fun _ => false)).1)) ↔
          (((0 : Fin 1), (0 : Fin 1)), m) = (((0 : Fin 1), (0 : Fin 1)), msg x) := by
        change ((0 : Fin 1), fun j : {j : Fin k // aliceOwns dir0 0 j = true} => m j.1) =
            (Equiv.prodCongr (Equiv.refl (Fin 1))
              (Equiv.piCongrRight fun r => boolXorEquiv (msg x r.1)))
              ((0 : Fin 1), fun _ => false) ↔ _
        simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Prod.mk.injEq,
          true_and]
        constructor
        · intro h
          refine Prod.ext rfl (funext fun r => ?_)
          let r' : Fin k := r
          have hr := congrFun h ⟨r', aliceOwns_of_le dir0 (Nat.zero_le r'.1)⟩
          simpa [boolXorEquiv, r'] using hr
        · intro h
          have hm' : m = msg x := congrArg Prod.snd h
          funext ⟨r, hr⟩
          have h' : m r = msg x r := congrFun hm' r
          simpa [boolXorEquiv] using h'
      rw [ket_apply]
      simp only [U0, permUnitary, Matrix.of_apply]
      exact if_congr hiff rfl rfl
    · intro q _ hq
      have h0 : (prodState (prodState (ket (0 : Fin 1)) (ket (0 : Fin 1)))
          (ket (fun _ : Fin k => false))).ofLp q = 0 := by
        rcases q with ⟨⟨i', j'⟩, m'⟩
        have : i' = 0 := Subsingleton.elim _ _
        have : j' = 0 := Subsingleton.elim _ _
        subst ‹i' = 0›; subst ‹j' = 0›
        have hm' : m' ≠ fun _ => false := fun h => hq (by rw [h])
        simp [prodState_apply, ket_apply, hm']
      rw [h0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsteps : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ k + 1),
      (oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y t ht =
        ket (((0 : Fin 1), (0 : Fin 1)), msg x) := by
    intro t ht1 ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact hstep0
      · have hunit : (liftBipartiteUnitary (splitEquiv dir0 t (Fin 1) (Fin 1))
            (1 : unitaryGroup (AliceReg dir0 t (Fin 1)) ℂ)
            (1 : unitaryGroup (BobReg dir0 t (Fin 1)) ℂ) :
              Matrix (TotalReg k (Fin 1) (Fin 1)) (TotalReg k (Fin 1) (Fin 1)) ℂ) = 1 :=
          liftBipartiteUnitary_one _
        have hstep_eq : (oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y (t + 1) ht =
            unitaryEquiv (liftBipartiteUnitary (splitEquiv dir0 t (Fin 1) (Fin 1))
                (1 : unitaryGroup (AliceReg dir0 t (Fin 1)) ℂ)
                (1 : unitaryGroup (BobReg dir0 t (Fin 1)) ℂ))
              ((oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y t
                (Nat.le_of_succ_le ht)) := by
          change unitaryEquiv (liftBipartiteUnitary (splitEquiv dir0 t (Fin 1) (Fin 1))
              (if ht0 : t = 0 then _ else (1 : unitaryGroup (AliceReg dir0 t (Fin 1)) ℂ))
              (1 : unitaryGroup (BobReg dir0 t (Fin 1)) ℂ))
            ((oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y t (Nat.le_of_succ_le ht)) = _
          simp only [htpos.ne', ↓reduceDIte]
        rw [hstep_eq, ih htpos (Nat.le_of_succ_le ht)]
        ext q
        rw [unitaryEquiv_apply, hunit, Matrix.one_mulVec]
  let q₀ : AliceReg dir0 k (Fin 1) × BobReg dir0 k (Fin 1) :=
    splitEquiv dir0 k (Fin 1) (Fin 1) (((0 : Fin 1), (0 : Fin 1)), msg x)
  have hfin : (oneWayQuantumProtocol k msg aliceOut bobOut).finalBipartiteState x y = ket q₀ := by
    change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitEquiv dir0 k (Fin 1) (Fin 1))
        ((oneWayQuantumProtocol k msg aliceOut bobOut).stateAt x y (k + 1) le_rfl) = ket q₀
    rw [hsteps (k + 1) (Nat.succ_pos k) le_rfl]
    ext p
    change (ket (((0 : Fin 1), (0 : Fin 1)), msg x)).ofLp
      ((splitEquiv dir0 k (Fin 1) (Fin 1)).symm p) = (ket q₀).ofLp p
    rw [ket_apply, ket_apply]
    by_cases hp : p = q₀
    · subst hp; simp only [q₀, Equiv.symm_apply_apply, ↓reduceIte]
    · have hp' : (splitEquiv dir0 k (Fin 1) (Fin 1)).symm p ≠ (((0 : Fin 1), (0 : Fin 1)), msg x) :=
        fun h => hp ((Equiv.symm_apply_eq _).mp h)
      simp [hp, hp']
  let e : BobReg dir0 k (Fin 1) ≃ BitString k :=
    (Equiv.uniqueProd _ (Fin 1)).trans
      (Equiv.piCongrLeft' (fun _ => Bool)
        (Equiv.subtypeUnivEquiv fun j : Fin k => aliceOwns_of_lt dir0 j.isLt))
  let MA : POVM A (AliceReg dir0 k (Fin 1)) := POVM.const (aliceOut x)
  let MB : POVM B (BobReg dir0 k (Fin 1)) := POVM.basis.map fun p => bobOut y (e p)
  have hpmf : (MA.kronecker MB).measure (ket q₀) (norm_ket q₀) =
      PMF.pure (aliceOut x, bobOut y (msg x)) := by
    ext ⟨a, b⟩
    rw [POVM.measure_apply, PMF.pure_apply]
    have hprob : (MA.kronecker MB).prob (ket q₀) (a, b) =
        if (a, b) = (aliceOut x, bobOut y (msg x)) then 1 else 0 := by
      have hket : prodState (ket q₀.1) (ket q₀.2) = ket q₀ := prodState_ket q₀.1 q₀.2
      rw [← hket, POVM.prob, POVM.kronecker, kronecker_mulVec_prodState]
      have hdot : star (prodState (ket q₀.1) (ket q₀.2)).ofLp ⬝ᵥ
          (fun p => (MA.effect a *ᵥ (ket q₀.1).ofLp) p.1 * (MB.effect b *ᵥ (ket q₀.2).ofLp) p.2) =
          (star (ket q₀.1).ofLp ⬝ᵥ (MA.effect a *ᵥ (ket q₀.1).ofLp)) *
          (star (ket q₀.2).ofLp ⬝ᵥ (MB.effect b *ᵥ (ket q₀.2).ofLp)) := by
        simp only [dotProduct, Pi.star_apply, prodState_apply, star_mul']
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hdot, ← POVM.ofReal_prob, ← POVM.ofReal_prob, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hA : MA.prob (ket q₀.1) a = if a = aliceOut x then 1 else 0 := by
        by_cases ha : a = aliceOut x
        · subst ha
          have h1 : MA.effect (aliceOut x) = 1 := by simp [MA, POVM.const]
          rw [POVM.prob, h1, Matrix.one_mulVec]
          have hnorm : (star (ket q₀.1).ofLp ⬝ᵥ (ket q₀.1).ofLp).re = ‖ket q₀.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
          rw [hnorm, norm_ket]; norm_num
        · have h0 : MA.effect a = 0 := by simp [MA, POVM.const, ha]
          rw [POVM.prob, h0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
          simp [ha]
      have hB : MB.prob (ket q₀.2) b = if b = bobOut y (msg x) then 1 else 0 := by
        have hmeas : MB.measure (ket q₀.2) (norm_ket q₀.2) = PMF.pure (bobOut y (msg x)) := by
          dsimp only [MB]
          rw [POVM.measure_map]
          have hbasis : POVM.basis.measure (ket q₀.2) (norm_ket q₀.2) = PMF.pure q₀.2 := by
            ext q
            rw [POVM.measure_apply, PMF.pure_apply, POVM.prob_basis, ket_apply]
            by_cases hqp : q = q₀.2 <;> simp [hqp]
          rw [hbasis, PMF.pure_map]
          rfl
        have h1 := congrArg (fun ν : PMF B => (ν b).toReal) hmeas
        rw [POVM.measure_apply, ENNReal.toReal_ofReal (POVM.prob_nonneg _ _ _),
          PMF.pure_apply] at h1
        rw [h1]
        by_cases hb : b = bobOut y (msg x) <;> simp [hb]
      rw [hA, hB]
      by_cases ha : a = aliceOut x <;> by_cases hb : b = bobOut y (msg x) <;> simp [ha, hb]
    rw [hprob]
    split_ifs <;> simp
  change (MA.kronecker MB).measure
      ((oneWayQuantumProtocol k msg aliceOut bobOut).finalBipartiteState x y)
      ((oneWayQuantumProtocol k msg aliceOut bobOut).norm_finalBipartiteState x y) = _
  convert hpmf using 1
  congr 1

/-- Linear `2n`-qubit zero-error unentangled upper bound for `magicSquare.pow n`: Alice encodes
`x : Fin n → Fin 3` in `2n` bits and outputs all-false rows; Bob outputs matching odd columns. -/
theorem quantumComplexity_magicSquarePow_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumComplexity ε (TwoProverGame.magicSquare.pow n).accepts ≤ 2 * n := by
  let encode (x : Fin n → Fin 3) : BitString (2 * n) := fun j =>
    let idx : Fin n := ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if j.1 % 2 = 0 then decide ((x idx).1 % 2 = 1) else decide ((x idx).1 / 2 = 1)
  let decode (m : BitString (2 * n)) : Fin n → Fin 3 := fun i =>
    let b0 := m ⟨2 * i.1, by omega⟩
    let b1 := m ⟨2 * i.1 + 1, by omega⟩
    match b0, b1 with
    | false, false => 0
    | true, false => 1
    | _, true => 2
  have hdec : ∀ x, decode (encode x) = x := by
    intro x; ext i
    have h1 : (2 * i.1) / 2 = i.1 := by omega
    have h2 : (2 * i.1) % 2 = 0 := by omega
    have h3 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have h4 : (2 * i.1 + 1) % 2 = 1 := by omega
    have hxi : x i = 0 ∨ x i = 1 ∨ x i = 2 := by
      rcases x i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hxi with h | h | h <;> simp [decode, encode, h1, h2, h3, h4, h]
  let bobOut (_ : Fin n → Fin 3) (m : BitString (2 * n)) : Fin n → Bool × Bool × Bool :=
    fun i => if (decode m i).1 = 0 then (false, false, true) else (true, false, false)
  let P : QuantumProtocol (Fin n → Fin 3) (Fin n → Fin 3)
      (Fin n → Bool × Bool × Bool) (Fin n → Bool × Bool × Bool) (Fin 1) (Fin 1) :=
    oneWayQuantumProtocol (2 * n) encode (fun _ _ => (false, false, false)) bobOut
  have hsol : P.Solves ε (TwoProverGame.magicSquare.pow n).accepts := by
    intro x y
    have hacc : (TwoProverGame.magicSquare.pow n).accepts x y
        (fun _ => (false, false, false)) (bobOut y (encode x)) := by
      intro i
      simp only [bobOut, hdec x]
      have hxi : x i = 0 ∨ x i = 1 ∨ x i = 2 := by
        rcases x i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hyi : y i = 0 ∨ y i = 1 ∨ y i = 2 := by
        rcases y i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      rcases hxi with hx | hx | hx <;> rcases hyi with hy | hy | hy <;>
        simp only [hx, hy] <;> decide
    rw [P.errorProb_eq_zero_of_answers_pure (answers_oneWayQuantumProtocol _ _ _ _ x y) hacc]
    exact hε
  simpa [P, qubits_oneWayQuantumProtocol] using
    quantumComplexity_le P (isUnentangled_oneWayQuantumProtocol _ _ _ _) hsol

/-- Linear `2n`-bit zero-error public-coin quantum upper bound for `magicSquare.pow n`. -/
theorem quantumPubComplexity_magicSquarePow_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumPubComplexity ε (TwoProverGame.magicSquare.pow n).accepts ≤ 2 * n :=
  (quantumPubComplexity_le_quantumComplexity ε _).trans
    (quantumComplexity_magicSquarePow_le n hε)

/-- Linear `n`-qubit zero-error unentangled (and entangled) upper bound for `chsh.pow n`:
Alice sends `x : Fin n → Bool` in `n` qubits and outputs `false`; Bob outputs `x_i ∧ y_i`. -/
theorem quantumComplexity_chshPow_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumComplexity ε (TwoProverGame.chsh.pow n).accepts ≤ n := by
  let P : QuantumProtocol (Fin n → Bool) (Fin n → Bool)
      (Fin n → Bool) (Fin n → Bool) (Fin 1) (Fin 1) :=
    oneWayQuantumProtocol n (fun x => x) (fun _ _ => false) (fun y m i => m i && y i)
  have hsol : P.Solves ε (TwoProverGame.chsh.pow n).accepts := by
    intro x y
    have hacc : (TwoProverGame.chsh.pow n).accepts x y
        (fun _ => false) (fun i => x i && y i) := fun i => by
      change (false ^^ (x i && y i)) = (x i && y i)
      simp
    rw [P.errorProb_eq_zero_of_answers_pure (answers_oneWayQuantumProtocol _ _ _ _ x y) hacc]
    exact hε
  simpa [P, qubits_oneWayQuantumProtocol] using
    quantumComplexity_le P (isUnentangled_oneWayQuantumProtocol _ _ _ _) hsol

theorem entangledComplexity_chshPow_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    entangledComplexity ε (TwoProverGame.chsh.pow n).accepts ≤ n := by
  let P : QuantumProtocol (Fin n → Bool) (Fin n → Bool)
      (Fin n → Bool) (Fin n → Bool) (Fin 1) (Fin 1) :=
    oneWayQuantumProtocol n (fun x => x) (fun _ _ => false) (fun y m i => m i && y i)
  have hsol : P.Solves ε (TwoProverGame.chsh.pow n).accepts := by
    intro x y
    have hacc : (TwoProverGame.chsh.pow n).accepts x y
        (fun _ => false) (fun i => x i && y i) := fun i => by
      change (false ^^ (x i && y i)) = (x i && y i)
      simp
    rw [P.errorProb_eq_zero_of_answers_pure (answers_oneWayQuantumProtocol _ _ _ _ x y) hacc]
    exact hε
  simpa [P, qubits_oneWayQuantumProtocol] using entangledComplexity_le P hsol

end Papers.arxiv_2505_16457

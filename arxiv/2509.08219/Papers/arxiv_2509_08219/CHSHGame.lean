module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.NonlocalGames

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The CHSH Game, Tsirelson's Bound, the PR Box, and Strict Cooperation Hierarchy

The two-party Clauser–Horne–Shimony–Holt (CHSH) nonlocal game and the strict containment
hierarchy of cooperation classes from Sections II-B and II-C of Nam, Park, Yun, Rai, Lee, and Bae
(`arXiv:2509.08219v3`):

1. **Classical value (`Section II-C`)**: `chshGame` has $p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) = 3/4$.
2. **Quantum value and Tsirelson's bound (`Section II-C`)**: `tsirelsonCHSHStrategy` is a two-qubit
   quantum cooperation achieving $(2 + \sqrt{2})/4$, and every quantum cooperation satisfies
   $p_w(G_{\mathrm{CHSH}}, P) \le (2 + \sqrt{2})/4$, yielding
   $p_w^{\mathrm{Q}}(G_{\mathrm{CHSH}}) = (2 + \sqrt{2})/4$.
3. **No-signaling value and PR box (`Section II-C`)**: `prBoxStrategy` is a no-signaling
   winning strategy achieving $p_w^{\mathrm{NS}}(G_{\mathrm{CHSH}}) = 1$, making `chshGame` an
   `.noSignaling`-pseudo-telepathy game with
   $p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) < p_w^{\mathrm{Q}}(G_{\mathrm{CHSH}}) <
   p_w^{\mathrm{NS}}(G_{\mathrm{CHSH}})$.
4. **Strict cooperation containment (`Section II-B`)**:
   $\mathcal{E}^{\mathrm{C}} \subsetneq \mathcal{E}^{\mathrm{Q}} \subsetneq
   \mathcal{E}^{\mathrm{NS}}$.

## Main declarations

- `Papers.arxiv_2509_08219.chshGame`,
  `Papers.arxiv_2509_08219.maxGameWinProb_classical_chshGame`,
  `Papers.arxiv_2509_08219.prBoxStrategy`,
  `Papers.arxiv_2509_08219.isNoSignalingCooperation_prBoxStrategy`,
  `Papers.arxiv_2509_08219.isWinningStrategy_noSignaling_chshGame_prBoxStrategy`,
  `Papers.arxiv_2509_08219.maxGameWinProb_noSignaling_chshGame`,
  `Papers.arxiv_2509_08219.isPseudoTelepathyGame_noSignaling_chshGame`,
  `Papers.arxiv_2509_08219.tsirelsonCHSHStrategy`,
  `Papers.arxiv_2509_08219.gameWinProb_chshGame_tsirelsonCHSHStrategy`,
  `Papers.arxiv_2509_08219.isQuantumCooperation_tsirelsonCHSHStrategy`,
  `Papers.arxiv_2509_08219.gameWinProb_chshGame_le_of_isQuantumCooperation`,
  `Papers.arxiv_2509_08219.maxGameWinProb_quantum_chshGame`,
  `Papers.arxiv_2509_08219.chshGame_win_prob_hierarchy`,
  `Papers.arxiv_2509_08219.cooperationSet_classical_ssubset_quantum`,
  `Papers.arxiv_2509_08219.cooperationSet_quantum_ssubset_noSignaling`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-B, strict cooperation containment hierarchy:
  `cooperationSet_classical_ssubset_quantum`, `cooperationSet_quantum_ssubset_noSignaling`.
- Section II-C, CHSH game and winning probability hierarchy: `chshGame`,
  `maxGameWinProb_classical_chshGame`, `maxGameWinProb_quantum_chshGame`,
  `maxGameWinProb_noSignaling_chshGame`, `chshGame_win_prob_hierarchy`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal Matrix Kronecker
open Finset Function InformationTheory Matrix Set

namespace Papers.arxiv_2509_08219

section CHSHGame

/-- The two-party Clauser–Horne–Shimony–Holt (CHSH) non-local game on binary questions and answers
`Fin 2`, with winning condition $a_0 + a_1 = q_0 q_1$ in `Fin 2`. -/
def chshGame : NonlocalGame (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  winningSet := {p | p.2 0 + p.2 1 = p.1 0 * p.1 1}

/-- Definitional expansion of `chshGame`. -/
theorem chshGame_def : chshGame = ⟨{p | p.2 0 + p.2 1 = p.1 0 * p.1 1}⟩ := rfl

/-- Membership in `chshGame.winningSet`. -/
@[simp, grind =]
theorem mem_winningSet_chshGame_iff {p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)} :
    p ∈ chshGame.winningSet ↔ p.2 0 + p.2 1 = p.1 0 * p.1 1 := Iff.rfl

instance (p : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) : Decidable (p ∈ chshGame.winningSet) :=
  inferInstanceAs (Decidable (p.2 0 + p.2 1 = p.1 0 * p.1 1))

private lemma sum_fin_two_fun_fin_two {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Fin 2) → M) :
    (∑ x : Fin 2 → Fin 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    show (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] by decide,
    show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
    show (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
    show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] by decide,
    show (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
    show (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] by decide,
    or_self, not_false_eq_true, Finset.sum_singleton]
  abel

private lemma chsh_deterministic_win_card_le (f : Fin 2 → Fin 2 → Fin 2) :
    (Finset.univ.filter fun q : Fin 2 → Fin 2 ↦ f 0 (q 0) + f 1 (q 1) = q 0 * q 1).card ≤ 3 := by
  revert f; decide

private lemma chsh_deterministic_win_card_zero :
    (Finset.univ.filter fun q : Fin 2 → Fin 2 ↦ (0 : Fin 2) + 0 = q 0 * q 1).card = 3 := by
  decide

/-- The classical maximum winning probability in the CHSH game is $3 / 4$. -/
theorem maxGameWinProb_classical_chshGame :
    maxGameWinProb .classical chshGame = 3 / 4 := by
  have hprob : ∀ f : Fin 2 → Fin 2 → Fin 2,
      gameWinProb chshGame (deterministicStrategy f) =
        ((Finset.univ.filter fun q : Fin 2 → Fin 2 ↦
          f 0 (q 0) + f 1 (q 1) = q 0 * q 1).card : ℝ) / 4 := fun f ↦ by
    rw [gameWinProb_deterministicStrategy]
    simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, Nat.reduceMul,
      Nat.cast_ofNat]
    congr 1
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [mem_winningSet_chshGame_iff]
  refine le_antisymm (maxGameWinProb_classical_le_iff.mpr fun f ↦ ?_) ?_
  · rw [hprob f]
    have hle : ((Finset.univ.filter fun q : Fin 2 → Fin 2 ↦
        f 0 (q 0) + f 1 (q 1) = q 0 * q 1).card : ℝ) ≤ 3 := by
      exact_mod_cast chsh_deterministic_win_card_le f
    linarith
  · have h0 : gameWinProb chshGame (deterministicStrategy (fun _ _ ↦ 0)) = 3 / 4 := by
      rw [hprob (fun _ _ ↦ 0), chsh_deterministic_win_card_zero]; norm_num
    rw [← h0]; exact le_maxGameWinProb (isClassicalCooperation_of_deterministic (fun _ _ ↦ 0))

private lemma prBox_filter_card (q : Fin 2 → Fin 2) :
    (Finset.univ.filter fun a : Fin 2 → Fin 2 ↦ a 0 + a 1 = q 0 * q 1).card = 2 := by
  revert q; decide

/-- For every question pair `q`, the PR box weights sum to `1`. -/
theorem sum_prBox_weights (q : Fin 2 → Fin 2) :
    (∑ a : Fin 2 → Fin 2, if a 0 + a 1 = q 0 * q 1 then (2 : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, prBox_filter_card q]
  exact two_nsmul (2 : ℝ≥0∞)⁻¹ ▸ ENNReal.inv_two_add_inv_two

/-- The Popescu–Rohrlich (PR) box strategy on binary questions and answers, assigning probability
$1/2$ to each of the two answer pairs $(a_0, a_1) \in (\mathrm{Fin}\,2)^2$ with
$a_0 + a_1 = q_0 q_1$ and $0$ otherwise. -/
def prBoxStrategy : DiscreteChannel (Fin 2 → Fin 2) (Fin 2 → Fin 2) :=
  fun q ↦ PMF.ofFintype
    (fun a ↦ if a 0 + a 1 = q 0 * q 1 then (2 : ℝ≥0∞)⁻¹ else 0) (sum_prBox_weights q)

/-- Definitional expansion of `prBoxStrategy`. -/
theorem prBoxStrategy_def : prBoxStrategy = fun q ↦ PMF.ofFintype
    (fun a ↦ if a 0 + a 1 = q 0 * q 1 then (2 : ℝ≥0∞)⁻¹ else 0) (sum_prBox_weights q) := rfl

/-- Pointwise evaluation of `prBoxStrategy q a`. -/
@[simp, grind =] theorem prBoxStrategy_apply (q a : Fin 2 → Fin 2) :
    prBoxStrategy q a = if a 0 + a 1 = q 0 * q 1 then (2 : ℝ≥0∞)⁻¹ else 0 := rfl

private lemma prBox_marginal_filter_card (i : Fin 2) (q : Fin 2 → Fin 2) (a₀ : Fin 2) :
    (Finset.univ.filter fun a : Fin 2 → Fin 2 ↦ a₀ = a i ∧ a 0 + a 1 = q 0 * q 1).card = 1 := by
  revert i q a₀; decide

/-- The Popescu–Rohrlich box `prBoxStrategy` is a no-signaling cooperation, with uniform
single-party marginals $(1/2, 1/2)$ for every question tuple. -/
theorem isNoSignalingCooperation_prBoxStrategy :
    IsNoSignalingCooperation prBoxStrategy := by
  have hmarg : ∀ (i : Fin 2) (q : Fin 2 → Fin 2) (a₀ : Fin 2),
      ((prBoxStrategy q).map (fun a ↦ a i)) a₀ = (2 : ℝ≥0∞)⁻¹ := fun i q a₀ ↦ by
    rw [PMF.map_apply, tsum_fintype]
    have hsum : (∑ b : Fin 2 → Fin 2, if a₀ = b i then prBoxStrategy q b else 0) =
        ∑ _a ∈ Finset.univ.filter (fun a : Fin 2 → Fin 2 ↦
          a₀ = a i ∧ a 0 + a 1 = q 0 * q 1), (2 : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [prBoxStrategy_apply]; split_ifs <;> simp_all
    convert hsum.trans (by rw [Finset.sum_const, prBox_marginal_filter_card i q a₀, one_smul])
  intro i q q' _; ext a₀; rw [hmarg i q a₀, hmarg i q' a₀]

/-- The Popescu–Rohrlich box `prBoxStrategy` is a no-signaling winning strategy for `chshGame`. -/
theorem isWinningStrategy_noSignaling_chshGame_prBoxStrategy :
    IsWinningStrategy .noSignaling chshGame prBoxStrategy := by
  refine ⟨isNoSignalingCooperation_prBoxStrategy, gameWinProb_eq_one_iff.mpr fun q a hnot ↦ ?_⟩
  rw [mem_winningSet_chshGame_iff] at hnot; simp [hnot]

/-- The no-signaling maximum winning probability in the CHSH game is $1$. -/
theorem maxGameWinProb_noSignaling_chshGame :
    maxGameWinProb .noSignaling chshGame = 1 :=
  isWinningStrategy_noSignaling_chshGame_prBoxStrategy.maxGameWinProb_eq_one

/-- The CHSH game is a `.noSignaling`-pseudo-telepathy game. -/
theorem isPseudoTelepathyGame_noSignaling_chshGame :
    IsPseudoTelepathyGame .noSignaling chshGame := by
  rw [isPseudoTelepathyGame_iff, maxGameWinProb_classical_chshGame]
  exact ⟨⟨prBoxStrategy, isWinningStrategy_noSignaling_chshGame_prBoxStrategy⟩, by norm_num⟩

/-- Real probability mass assigned by Tsirelson's quantum CHSH strategy to answer `a` on question
`q`: $(2 + \sqrt{2})/8$ if $a_0 + a_1 = q_0 q_1$ and $(2 - \sqrt{2})/8$ otherwise. -/
def tsirelsonCHSHProbReal (q a : Fin 2 → Fin 2) : ℝ :=
  if a 0 + a 1 = q 0 * q 1 then (2 + Real.sqrt 2) / 8 else (2 - Real.sqrt 2) / 8

private lemma tsirelsonCHSHProbReal_nonneg (q a : Fin 2 → Fin 2) :
    0 ≤ tsirelsonCHSHProbReal q a := by
  dsimp [tsirelsonCHSHProbReal]
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  split_ifs <;> [positivity; linarith]

private lemma prBox_compl_filter_card (q : Fin 2 → Fin 2) :
    (Finset.univ.filter fun a : Fin 2 → Fin 2 ↦ ¬(a 0 + a 1 = q 0 * q 1)).card = 2 := by
  revert q; decide

private lemma sum_tsirelsonCHSHProbReal (q : Fin 2 → Fin 2) :
    (∑ a : Fin 2 → Fin 2, tsirelsonCHSHProbReal q a) = 1 := by
  dsimp [tsirelsonCHSHProbReal]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, prBox_filter_card q,
    prBox_compl_filter_card q, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- For every question pair `q`, the `ENNReal.ofReal` Tsirelson CHSH weights sum to `1`. -/
theorem sum_ofReal_tsirelsonCHSHProbReal (q : Fin 2 → Fin 2) :
    (∑ a : Fin 2 → Fin 2, ENNReal.ofReal (tsirelsonCHSHProbReal q a)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ tsirelsonCHSHProbReal_nonneg q a,
    sum_tsirelsonCHSHProbReal q, ENNReal.ofReal_one]

/-- Tsirelson's optimal two-qubit quantum CHSH strategy, achieving winning probability
$(2 + \sqrt{2})/4$. -/
def tsirelsonCHSHStrategy : DiscreteChannel (Fin 2 → Fin 2) (Fin 2 → Fin 2) :=
  fun q ↦ PMF.ofFintype
    (fun a ↦ ENNReal.ofReal (tsirelsonCHSHProbReal q a)) (sum_ofReal_tsirelsonCHSHProbReal q)

/-- Definitional expansion of `tsirelsonCHSHStrategy`. -/
theorem tsirelsonCHSHStrategy_def : tsirelsonCHSHStrategy = fun q ↦ PMF.ofFintype
    (fun a ↦ ENNReal.ofReal (tsirelsonCHSHProbReal q a)) (sum_ofReal_tsirelsonCHSHProbReal q) := rfl

/-- Pointwise evaluation of `(tsirelsonCHSHStrategy q a).toReal`. -/
@[simp, grind =] theorem toReal_tsirelsonCHSHStrategy_apply (q a : Fin 2 → Fin 2) :
    (tsirelsonCHSHStrategy q a).toReal = tsirelsonCHSHProbReal q a :=
  ENNReal.toReal_ofReal (tsirelsonCHSHProbReal_nonneg q a)

/-- Tsirelson's strategy achieves winning probability $(2 + \sqrt{2}) / 4$ in `chshGame`. -/
theorem gameWinProb_chshGame_tsirelsonCHSHStrategy :
    gameWinProb chshGame tsirelsonCHSHStrategy = (2 + Real.sqrt 2) / 4 := by
  rw [gameWinProb_eq_of_decidable]
  simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, Nat.reduceMul, Nat.cast_ofNat]
  have hrow : ∀ q : Fin 2 → Fin 2, (∑ a : Fin 2 → Fin 2,
      if (q, a) ∈ chshGame.winningSet then (tsirelsonCHSHStrategy q a).toReal else 0) =
      (2 + Real.sqrt 2) / 4 := fun q ↦ by
    have hsum : (∑ a : Fin 2 → Fin 2,
        if (q, a) ∈ chshGame.winningSet then (tsirelsonCHSHStrategy q a).toReal else 0) =
        ∑ _a ∈ Finset.univ.filter (fun a : Fin 2 → Fin 2 ↦ a 0 + a 1 = q 0 * q 1),
          (2 + Real.sqrt 2) / 8 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [mem_winningSet_chshGame_iff, toReal_tsirelsonCHSHStrategy_apply,
        tsirelsonCHSHProbReal]
      split_ifs <;> rfl
    rw [hsum, Finset.sum_const, prBox_filter_card q, nsmul_eq_mul,
      show ((2 : ℕ) : ℝ) = 2 by norm_num]; ring
  rw [Finset.sum_congr rfl fun q _ ↦ hrow q, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, nsmul_eq_mul,
    show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num]
  ring

private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def chshObsA (q₀ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if q₀ = 0 then pauliZ else pauliX
private def chshObsB (q₁ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (if q₁ = 0 then pauliZ + pauliX else pauliZ - pauliX)
private def binaryProjPOVM (U : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (-1 : ℂ) ^ a.val • U)

private lemma isPOVM_binaryProjPOVM {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : Uᴴ = U) (hSq : U * U = 1) : IsPOVM (binaryProjPOVM U) := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · have hproj : (binaryProjPOVM U a)ᴴ * binaryProjPOVM U a = binaryProjPOVM U a := by
      have hU2 : ∀ i j : Fin 2, (U * U) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
        fun i j ↦ congr_fun₂ hSq i j
      fin_cases a
      · dsimp [binaryProjPOVM]
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hHerm]
        simp only [pow_zero, one_smul, star_trivial, smul_mul_smul_comm, add_mul, mul_add,
          one_mul, mul_one]
        ext i j; simp [hU2 i j]; ring
      · dsimp [binaryProjPOVM]
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hHerm]
        simp only [pow_one, neg_one_smul, star_neg, star_one, star_trivial, smul_mul_smul_comm,
          add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg]
        ext i j; simp [hU2 i j]; ring
    rw [← hproj]; exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [Fin.sum_univ_two]; ext i j; simp [binaryProjPOVM]; ring

private lemma chshObsA_hermitian_sq (q₀ : Fin 2) :
    (chshObsA q₀)ᴴ = chshObsA q₀ ∧ chshObsA q₀ * chshObsA q₀ = 1 := by
  fin_cases q₀ <;> (constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chshObsA, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two])

private lemma chshObsB_hermitian_sq (q₁ : Fin 2) :
    (chshObsB q₁)ᴴ = chshObsB q₁ ∧ chshObsB q₁ * chshObsB q₁ = 1 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hsq2]
  fin_cases q₁ <;> (constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chshObsB, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, hinv2] <;> ring)

private def bellVec : (Fin 2 → Fin 2) → ℂ :=
  fun σ ↦ if σ 0 = σ 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
private def bellRow : Matrix (Fin 1) (Fin 2 → Fin 2) ℂ := Matrix.of fun _ σ ↦ bellVec σ
private def bellDensity : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := bellRowᴴ * bellRow

/-- Tsirelson's strategy `tsirelsonCHSHStrategy` is a quantum cooperation, realized on a two-qubit
maximally entangled Bell state with planar Pauli measurements. -/
theorem isQuantumCooperation_tsirelsonCHSHStrategy :
    IsQuantumCooperation tsirelsonCHSHStrategy := by
  let d : Fin 2 → ℕ := fun _ ↦ 2
  let M : ∀ i : Fin 2, Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i q_i a_i ↦
    if i = 0 then binaryProjPOVM (chshObsA q_i) a_i else binaryProjPOVM (chshObsB q_i) a_i
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq2]
  have hbell : bellDensity.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
    rw [Matrix.trace, sum_fin_two_fun_fin_two]
    simp [bellDensity, bellRow, bellVec, Matrix.mul_apply, hinv2]; ring
  refine ⟨d, bellDensity, M, hbell, fun i q_i ↦ ?_, fun q a ↦ ?_⟩
  · fin_cases i
    · exact isPOVM_binaryProjPOVM (chshObsA_hermitian_sq q_i).1 (chshObsA_hermitian_sq q_i).2
    · exact isPOVM_binaryProjPOVM (chshObsB_hermitian_sq q_i).1 (chshObsB_hermitian_sq q_i).2
  · rw [toReal_tsirelsonCHSHStrategy_apply]
    have htr_bell : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ,
        ((Matrix.piKronecker (fun i : Fin 2 ↦ if i = 0 then P else Q)) * bellDensity).trace =
          ((1 / 2 : ℝ) : ℂ) * (P 0 0 * Q 0 0 + P 0 1 * Q 0 1 + P 1 0 * Q 1 0 + P 1 1 * Q 1 1) :=
      fun P Q ↦ by
        rw [Matrix.trace, sum_fin_two_fun_fin_two]
        simp only [Matrix.diag_apply, Matrix.mul_apply, sum_fin_two_fun_fin_two,
          Matrix.piKronecker_apply, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
          show (1 : Fin 2) = 0 ↔ False by decide, bellDensity, bellRow, bellVec, Matrix.of_apply,
          Matrix.conjTranspose_apply, Fintype.sum_unique, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero]
        simp [hinv2]; ring
    have hM_eq : (fun i : Fin 2 ↦ M i (q i) (a i)) =
        (fun i : Fin 2 ↦ if i = 0 then binaryProjPOVM (chshObsA (q 0)) (a 0)
          else binaryProjPOVM (chshObsB (q 1)) (a 1)) := by funext i; fin_cases i <;> rfl
    rw [hM_eq, htr_bell]
    have hsqrt_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [inv_eq_iff_eq_inv, inv_div]
      exact ((div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
        (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm).symm
    have hqa : ∀ q₀ q₁ a₀ a₁ : Fin 2,
        tsirelsonCHSHProbReal (fun i ↦ if i = 0 then q₀ else q₁)
          (fun i ↦ if i = 0 then a₀ else a₁) =
        RCLike.re (((1 / 2 : ℝ) : ℂ) *
          (binaryProjPOVM (chshObsA q₀) a₀ 0 0 * binaryProjPOVM (chshObsB q₁) a₁ 0 0 +
           binaryProjPOVM (chshObsA q₀) a₀ 0 1 * binaryProjPOVM (chshObsB q₁) a₁ 0 1 +
           binaryProjPOVM (chshObsA q₀) a₀ 1 0 * binaryProjPOVM (chshObsB q₁) a₁ 1 0 +
           binaryProjPOVM (chshObsA q₀) a₀ 1 1 * binaryProjPOVM (chshObsB q₁) a₁ 1 1)) :=
      fun q₀ q₁ a₀ a₁ ↦ by
        fin_cases q₀ <;> fin_cases q₁ <;> fin_cases a₀ <;> fin_cases a₁ <;>
          simp [tsirelsonCHSHProbReal, binaryProjPOVM, chshObsA, chshObsB, pauliZ, pauliX,
            hsqrt_inv] <;> ring
    have hq_eq : q = fun i ↦ if i = 0 then q 0 else q 1 := funext fun i ↦ by fin_cases i <;> rfl
    have ha_eq : a = fun i ↦ if i = 0 then a 0 else a 1 := funext fun i ↦ by fin_cases i <;> rfl
    conv_lhs => rw [hq_eq, ha_eq]
    exact hqa (q 0) (q 1) (a 0) (a 1)

private lemma posSemidef_one_sub_sq_of_isPOVM {d : ℕ}
    {E : Fin 2 → Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVM E) :
    (1 - (E 0 - E 1) * (E 0 - E 1)).PosSemidef := by
  have hsum : E 0 + E 1 = 1 := by simpa [Fin.sum_univ_two] using hE.2
  have hE1 : E 1 = 1 - E 0 := eq_sub_of_add_eq' hsum
  have hH0 : (E 0)ᴴ = E 0 := (hE.1 0).isHermitian.eq
  have hH1 : (E 1)ᴴ = E 1 := (hE.1 1).isHermitian.eq
  have hid : 1 - (E 0 - E 1) * (E 0 - E 1) =
      (4 : ℝ) • ((E 0)ᴴ * E 1 * E 0 + (E 1)ᴴ * E 0 * E 1) := by
    rw [hH0, hH1, hE1, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [sub_mul, mul_sub, one_mul, mul_one]; ext i j; simp; ring
  rw [hid]
  exact (((hE.1 1).conjTranspose_mul_mul_same (E 0)).add
    ((hE.1 0).conjTranspose_mul_mul_same (E 1))).smul (by norm_num)

private lemma subsystemLift_zero_mul_one {d : Fin 2 → ℕ}
    (U : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (V : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) :
    Matrix.subsystemLift (α := fun i ↦ Fin (d i)) 0 U *
      Matrix.subsystemLift (α := fun i ↦ Fin (d i)) 1 V =
      Matrix.piKronecker (fun i : Fin 2 ↦ match i with | 0 => U | 1 => V) := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
    Fintype.sum_eq_single (Function.update σ 0 (τ 0))]
  · have h0 : ∀ j : Fin 2, j ≠ 0 → σ j = Function.update σ 0 (τ 0) j :=
      fun j hj ↦ (Function.update_of_ne hj (τ 0) σ).symm
    have h1 : ∀ j : Fin 2, j ≠ 1 → Function.update σ 0 (τ 0) j = τ j := fun j hj ↦ by
      fin_cases j <;> [simp; exact absurd rfl hj]
    simp [Matrix.subsystemLift_apply, eq_true h0, eq_true h1]
  · intro ρ hρ
    by_cases h0 : ∀ j : Fin 2, j ≠ 0 → σ j = ρ j
    · have h1 : ¬(∀ j : Fin 2, j ≠ 1 → ρ j = τ j) := fun h1 ↦ hρ <| funext fun j ↦ by
        fin_cases j <;> [simpa using h1 0 (by decide); simpa using (h0 1 (by decide)).symm]
      simp [Matrix.subsystemLift_apply, eq_false h1]
    · simp [Matrix.subsystemLift_apply, eq_false h0]

/-- **Tsirelson's quantum bound for the CHSH game**: every quantum cooperation `P` satisfies
`gameWinProb chshGame P ≤ (2 + Real.sqrt 2) / 4`. -/
theorem gameWinProb_chshGame_le_of_isQuantumCooperation
    {P : DiscreteChannel (Fin 2 → Fin 2) (Fin 2 → Fin 2)} (hP : IsQuantumCooperation P) :
    gameWinProb chshGame P ≤ (2 + Real.sqrt 2) / 4 := by
  rcases hP with ⟨d, ρ, M, hρ, hM, hP⟩
  let E0 (x a : Fin 2) : Matrix (∀ i : Fin 2, Fin (d i)) (∀ i : Fin 2, Fin (d i)) ℂ :=
    Matrix.subsystemLift 0 (M 0 x a)
  let E1 (y b : Fin 2) : Matrix (∀ i : Fin 2, Fin (d i)) (∀ i : Fin 2, Fin (d i)) ℂ :=
    Matrix.subsystemLift 1 (M 1 y b)
  let A (x : Fin 2) := E0 x 0 - E0 x 1
  let B (y : Fin 2) := E1 y 0 - E1 y 1
  have hE0_sum : ∀ x : Fin 2, E0 x 0 + E0 x 1 = 1 := fun x ↦ by
    dsimp [E0]; rw [← Matrix.subsystemLift_add, show M 0 x 0 + M 0 x 1 = 1 by
      simpa [Fin.sum_univ_two] using (hM 0 x).2, Matrix.subsystemLift_one]
  have hE1_sum : ∀ y : Fin 2, E1 y 0 + E1 y 1 = 1 := fun y ↦ by
    dsimp [E1]; rw [← Matrix.subsystemLift_add, show M 1 y 0 + M 1 y 1 = 1 by
      simpa [Fin.sum_univ_two] using (hM 1 y).2, Matrix.subsystemLift_one]
  have hA_psd : ∀ x : Fin 2, (1 - A x * A x).PosSemidef := fun x ↦ by
    dsimp [A, E0]; rw [← Matrix.subsystemLift_sub, ← Matrix.subsystemLift_mul,
      ← Matrix.subsystemLift_one 0, ← Matrix.subsystemLift_sub]
    exact (posSemidef_one_sub_sq_of_isPOVM (hM 0 x)).subsystemLift 0
  have hB_psd : ∀ y : Fin 2, (1 - B y * B y).PosSemidef := fun y ↦ by
    dsimp [B, E1]; rw [← Matrix.subsystemLift_sub, ← Matrix.subsystemLift_mul,
      ← Matrix.subsystemLift_one 1, ← Matrix.subsystemLift_sub]
    exact (posSemidef_one_sub_sq_of_isPOVM (hM 1 y)).subsystemLift 1
  have hA_herm : ∀ x : Fin 2, (A x)ᴴ = A x := fun x ↦ by
    dsimp [A, E0]; rw [conjTranspose_sub, ← Matrix.subsystemLift_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, ((hM 0 x).1 0).isHermitian.eq,
      ((hM 0 x).1 1).isHermitian.eq]
  have hB_herm : ∀ y : Fin 2, (B y)ᴴ = B y := fun y ↦ by
    dsimp [B, E1]; rw [conjTranspose_sub, ← Matrix.subsystemLift_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, ((hM 1 y).1 0).isHermitian.eq,
      ((hM 1 y).1 1).isHermitian.eq]
  have hAB_comm : ∀ x y : Fin 2, A x * B y = B y * A x := fun x y ↦ by
    dsimp [A, B, E0, E1]; rw [← Matrix.subsystemLift_sub, ← Matrix.subsystemLift_sub]
    exact (Matrix.commute_subsystemLift_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _).eq
  have hkron : ∀ (q a : Fin 2 → Fin 2),
      Matrix.piKronecker (fun i ↦ M i (q i) (a i)) = E0 (q 0) (a 0) * E1 (q 1) (a 1) :=
    fun q a ↦ by
      dsimp [E0, E1]; rw [subsystemLift_zero_mul_one]; congr 1; funext i; fin_cases i <;> rfl
  have hwin_q : ∀ q : Fin 2 → Fin 2, (∑ a : Fin 2 → Fin 2,
        if (q, a) ∈ chshGame.winningSet then (P q a).toReal else 0) =
        RCLike.re (((if q 0 * q 1 = 0 then
          E0 (q 0) 0 * E1 (q 1) 0 + E0 (q 0) 1 * E1 (q 1) 1
        else
          E0 (q 0) 0 * E1 (q 1) 1 + E0 (q 0) 1 * E1 (q 1) 0) * ρ).trace) := fun q ↦ by
    have hcongr : (∑ a : Fin 2 → Fin 2,
        if (q, a) ∈ chshGame.winningSet then (P q a).toReal else 0) =
        ∑ a : Fin 2 → Fin 2, if a 0 + a 1 = q 0 * q 1 then
          RCLike.re (((E0 (q 0) (a 0) * E1 (q 1) (a 1)) * ρ).trace) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hP q a, hkron q a]; simp only [mem_winningSet_chshGame_iff]
    rw [hcongr, sum_fin_two_fun_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      show (0 : Fin 2) + 0 = 0 by rfl, show (0 : Fin 2) + 1 = 1 by rfl,
      show (1 : Fin 2) + 0 = 1 by rfl, show (1 : Fin 2) + 1 = 0 by rfl]
    have h01 : q 0 * q 1 = 0 ∨ q 0 * q 1 = 1 := by omega
    rcases h01 with hc | hc <;> simp [hc, add_mul]
  have hpair_pos : ∀ x y : Fin 2,
      (2 : ℂ) • (E0 x 0 * E1 y 0 + E0 x 1 * E1 y 1) = 1 + A x * B y := fun x y ↦ by
    have h1 : (E0 x 0 + E0 x 1) * (E1 y 0 + E1 y 1) = 1 := by
      rw [hE0_sum x, hE1_sum y, one_mul]
    dsimp [A, B]; rw [← h1]
    simp only [add_mul, mul_add, sub_mul, mul_sub]; ext σ τ; simp; ring
  have hpair_neg : ∀ x y : Fin 2,
      (2 : ℂ) • (E0 x 0 * E1 y 1 + E0 x 1 * E1 y 0) = 1 - A x * B y := fun x y ↦ by
    have h1 : (E0 x 0 + E0 x 1) * (E1 y 0 + E1 y 1) = 1 := by
      rw [hE0_sum x, hE1_sum y, one_mul]
    dsimp [A, B]; rw [← h1]
    simp only [add_mul, mul_add, sub_mul, mul_sub]; ext σ τ; simp; ring
  let C := A 0 * B 0 + A 0 * B 1 + A 1 * B 0 - A 1 * B 1
  have hwin_trace : 8 * gameWinProb chshGame P = 4 + RCLike.re ((C * ρ).trace) := by
    rw [gameWinProb_eq_of_decidable]
    simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, Nat.reduceMul, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl fun q _ ↦ hwin_q q, sum_fin_two_fun_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      show (0 : Fin 2) * 0 = 0 by rfl, show (0 : Fin 2) * 1 = 0 by rfl,
      show (1 : Fin 2) * 0 = 0 by rfl, show (1 : Fin 2) * 1 = 1 by rfl,
      show (1 : Fin 2) = 0 ↔ False by decide, ↓reduceIte]
    have hsum_mat :
        ((2 : ℂ) • (E0 0 0 * E1 0 0 + E0 0 1 * E1 0 1) +
          (2 : ℂ) • (E0 0 0 * E1 1 0 + E0 0 1 * E1 1 1) +
          (2 : ℂ) • (E0 1 0 * E1 0 0 + E0 1 1 * E1 0 1) +
          (2 : ℂ) • (E0 1 0 * E1 1 1 + E0 1 1 * E1 1 0)) * ρ =
          (4 : ℝ) • ρ + C * ρ := by
      rw [hpair_pos 0 0, hpair_pos 0 1, hpair_pos 1 0, hpair_neg 1 1,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      dsimp [C]; simp only [add_mul, sub_mul, one_mul]; ext σ τ; simp; ring
    have hre := congrArg (fun X : Matrix _ _ ℂ ↦ RCLike.re X.trace) hsum_mat
    have h2re : ∀ M : Matrix (∀ i : Fin 2, Fin (d i)) (∀ i : Fin 2, Fin (d i)) ℂ,
        RCLike.re (((2 : ℂ) • M).trace) = 2 * RCLike.re M.trace := fun M ↦ by
      rw [trace_smul, show (2 : ℂ) • M.trace = (2 : ℝ) • M.trace from
        (RCLike.real_smul_eq_coe_smul (2 : ℝ) M.trace).symm,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    simp only [add_mul, smul_mul_assoc, trace_add, map_add] at hre
    simp_rw [h2re, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      hρ.re_trace, mul_one] at hre
    simp only [add_mul]
    linarith
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let S₀ := A 0 + A 1 - s2 • B 0
  let S₁ := A 0 - A 1 - s2 • B 1
  let Q := S₀ᴴ * S₀ + S₁ᴴ * S₁ +
    (2 : ℝ) • (1 - A 0 * A 0) + (2 : ℝ) • (1 - A 1 * A 1) +
    (2 : ℝ) • (1 - B 0 * B 0) + (2 : ℝ) • (1 - B 1 * B 1)
  have hQ_psd : Q.PosSemidef :=
    ((((((Matrix.posSemidef_conjTranspose_mul_self S₀).add
      (Matrix.posSemidef_conjTranspose_mul_self S₁)).add
      ((hA_psd 0).smul (by norm_num))).add
      ((hA_psd 1).smul (by norm_num))).add
      ((hB_psd 0).smul (by norm_num))).add
      ((hB_psd 1).smul (by norm_num)))
  have hs2_star : star s2 = s2 := by simp [s2]
  have hS₀_herm : S₀ᴴ = S₀ := by
    dsimp [S₀]; rw [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, hA_herm 0, hA_herm 1,
      hB_herm 0, hs2_star]
  have hS₁_herm : S₁ᴴ = S₁ := by
    dsimp [S₁]; rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_smul, hA_herm 0, hA_herm 1,
      hB_herm 1, hs2_star]
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hQ_eq : Q = (8 : ℝ) • (1 : Matrix _ _ ℂ) - (2 * Real.sqrt 2 : ℝ) • C := by
    dsimp [Q]; rw [hS₀_herm, hS₁_herm]; dsimp [S₀, S₁, C]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), sub_mul, add_mul, mul_sub, mul_add,
      smul_mul_assoc, mul_smul_comm, hAB_comm 0 0, hAB_comm 0 1, hAB_comm 1 0, hAB_comm 1 1]
    ext σ τ; simp [s2]; ring_nf; rw [hs2_sq]; ring
  have htr_nonneg : 0 ≤ RCLike.re ((Q * ρ).trace) := hQ_psd.re_trace_mul_nonneg hρ.posSemidef
  rw [hQ_eq, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, trace_sub, trace_smul,
    trace_smul, map_sub, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hρ.re_trace, mul_one] at htr_nonneg
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hC_le : RCLike.re ((C * ρ).trace) ≤ 2 * Real.sqrt 2 := by
    have hmul : (2 * Real.sqrt 2) * RCLike.re ((C * ρ).trace) ≤
        (2 * Real.sqrt 2) * (2 * Real.sqrt 2) := by
      have h8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
        calc (2 * Real.sqrt 2) * (2 * Real.sqrt 2)
            = 4 * (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = 8 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  linarith

/-- The quantum maximum winning probability in the CHSH game is Tsirelson's bound
$(2 + \sqrt{2}) / 4$. -/
theorem maxGameWinProb_quantum_chshGame :
    maxGameWinProb .quantum chshGame = (2 + Real.sqrt 2) / 4 := by
  refine le_antisymm ?_ ?_
  · rw [maxGameWinProb_def]
    refine csSup_le ⟨gameWinProb chshGame tsirelsonCHSHStrategy,
      ⟨tsirelsonCHSHStrategy, isQuantumCooperation_tsirelsonCHSHStrategy, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact gameWinProb_chshGame_le_of_isQuantumCooperation hP
  · rw [← gameWinProb_chshGame_tsirelsonCHSHStrategy]
    exact le_maxGameWinProb isQuantumCooperation_tsirelsonCHSHStrategy

/-- **Strict hierarchy of maximum winning probabilities in the CHSH game**:
$p_w^{\mathrm{C}}(G_{\mathrm{CHSH}}) = 3/4 < p_w^{\mathrm{Q}}(G_{\mathrm{CHSH}}) =
(2 + \sqrt{2})/4 < p_w^{\mathrm{NS}}(G_{\mathrm{CHSH}}) = 1$. -/
theorem chshGame_win_prob_hierarchy :
    maxGameWinProb .classical chshGame = 3 / 4 ∧
      maxGameWinProb .classical chshGame < maxGameWinProb .quantum chshGame ∧
      maxGameWinProb .quantum chshGame < maxGameWinProb .noSignaling chshGame ∧
      maxGameWinProb .noSignaling chshGame = 1 := by
  rw [maxGameWinProb_classical_chshGame, maxGameWinProb_quantum_chshGame,
    maxGameWinProb_noSignaling_chshGame]
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨rfl, by linarith, by linarith, rfl⟩

/-- **Strict containment of classical cooperation in quantum cooperation**:
$\mathcal{E}^{\mathrm{C}} \subsetneq \mathcal{E}^{\mathrm{Q}}$ on two parties with binary questions
and answers. -/
theorem cooperationSet_classical_ssubset_quantum :
    cooperationSet (ι := Fin 2) (Q := fun _ ↦ Fin 2) (A := fun _ ↦ Fin 2) .classical ⊂
      cooperationSet .quantum := by
  refine ssubset_iff_subset_ne.mpr ⟨cooperationSet_classical_subset_quantum, fun heq ↦ ?_⟩
  have hprob : maxGameWinProb .classical chshGame = maxGameWinProb .quantum chshGame := by
    simp only [maxGameWinProb_def, heq]
  exact chshGame_win_prob_hierarchy.2.1.ne hprob

/-- **Strict containment of quantum cooperation in no-signaling cooperation**:
$\mathcal{E}^{\mathrm{Q}} \subsetneq \mathcal{E}^{\mathrm{NS}}$ on two parties with binary questions
and answers. -/
theorem cooperationSet_quantum_ssubset_noSignaling :
    cooperationSet (ι := Fin 2) (Q := fun _ ↦ Fin 2) (A := fun _ ↦ Fin 2) .quantum ⊂
      cooperationSet .noSignaling := by
  refine ssubset_iff_subset_ne.mpr ⟨cooperationSet_quantum_subset_noSignaling, fun heq ↦ ?_⟩
  have hprob : maxGameWinProb .quantum chshGame = maxGameWinProb .noSignaling chshGame := by
    simp only [maxGameWinProb_def, heq]
  exact chshGame_win_prob_hierarchy.2.2.1.ne hprob

end CHSHGame

end Papers.arxiv_2509_08219

end

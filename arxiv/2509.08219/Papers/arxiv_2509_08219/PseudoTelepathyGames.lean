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

import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mermin–Peres Magic Square Quantum Pseudo-Telepathy Game

The two-party Mermin–Peres magic square game from Section II-C of Nam, Park, Yun, Rai, Lee, and Bae
(`arXiv:2509.08219v3`):

- **Mermin–Peres magic square game (`Section II-C`)**: `magicSquareGame` ($K = 2$,
  $\mathcal{Q}_i = \{0, 1, 2\}$, $\mathcal{A}_i = \{0, 1\}^3$), classical maximum winning
  probability $p_w^{\mathrm{C}}(G_{\mathrm{MS}}) = 8/9$, two-Bell-pair quantum winning strategy
  `magicSquareQuantumStrategy` with $p_w^{\mathrm{Q}}(G_{\mathrm{MS}}) = 1$, and
  `isPseudoTelepathyGame_quantum_magicSquareGame`.

## Main declarations

- `Papers.arxiv_2509_08219.magicSquareGame`,
  `Papers.arxiv_2509_08219.maxGameWinProb_classical_magicSquareGame`,
  `Papers.arxiv_2509_08219.magicSquareQuantumStrategy`,
  `Papers.arxiv_2509_08219.isQuantumCooperation_magicSquareQuantumStrategy`,
  `Papers.arxiv_2509_08219.isWinningStrategy_quantum_magicSquareGame`,
  `Papers.arxiv_2509_08219.maxGameWinProb_quantum_magicSquareGame`,
  `Papers.arxiv_2509_08219.isPseudoTelepathyGame_quantum_magicSquareGame`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-C (magic square game $G_{\mathrm{MS}}$ and quantum winning strategy):
  `magicSquareGame`, `maxGameWinProb_classical_magicSquareGame`,
  `maxGameWinProb_quantum_magicSquareGame`, `isPseudoTelepathyGame_quantum_magicSquareGame`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal Matrix Kronecker
open Finset Function InformationTheory Matrix Set

namespace Papers.arxiv_2509_08219

/-! ### 1. Mermin–Peres magic square game -/

section MagicSquare

/-- The two-party Mermin–Peres magic square game $G_{\mathrm{MS}}$ on question sets `Fin 3` and
binary triple answer sets `Fin 3 → Fin 2`: player 0 outputs a row of even parity, player 1 outputs
a column of odd parity, and their entries at the queried intersection `(q 0, q 1)` agree. -/
def magicSquareGame : NonlocalGame (Fin 2) (fun _ ↦ Fin 3) (fun _ ↦ (Fin 3 → Fin 2)) where
  winningSet :=
    {p | p.2 0 0 + p.2 0 1 + p.2 0 2 = 0 ∧
      p.2 1 0 + p.2 1 1 + p.2 1 2 = 1 ∧
      p.2 0 (p.1 1) = p.2 1 (p.1 0)}

/-- Definitional expansion of `magicSquareGame`. -/
theorem magicSquareGame_def :
    magicSquareGame =
      ⟨{p | p.2 0 0 + p.2 0 1 + p.2 0 2 = 0 ∧
        p.2 1 0 + p.2 1 1 + p.2 1 2 = 1 ∧
        p.2 0 (p.1 1) = p.2 1 (p.1 0)}⟩ := rfl

/-- Membership characterization for `magicSquareGame.winningSet`. -/
@[simp, grind =]
theorem mem_winningSet_magicSquareGame_iff
    {p : (Fin 2 → Fin 3) × (Fin 2 → (Fin 3 → Fin 2))} :
    p ∈ magicSquareGame.winningSet ↔
      p.2 0 0 + p.2 0 1 + p.2 0 2 = 0 ∧
        p.2 1 0 + p.2 1 1 + p.2 1 2 = 1 ∧
        p.2 0 (p.1 1) = p.2 1 (p.1 0) := Iff.rfl

instance (p : (Fin 2 → Fin 3) × (Fin 2 → (Fin 3 → Fin 2))) :
    Decidable (p ∈ magicSquareGame.winningSet) :=
  inferInstanceAs (Decidable (p.2 0 0 + p.2 0 1 + p.2 0 2 = 0 ∧
    p.2 1 0 + p.2 1 1 + p.2 1 2 = 1 ∧ p.2 0 (p.1 1) = p.2 1 (p.1 0)))

private lemma magicSquare_deterministic_win_card_le
    (f : Fin 2 → Fin 3 → (Fin 3 → Fin 2)) :
    (Finset.univ.filter fun q : Fin 2 → Fin 3 ↦
      (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet).card ≤ 8 := by
  by_contra hgt
  have hfcard : Fintype.card (Fin 2 → Fin 3) = 9 := by decide
  have hle_card := Finset.card_filter_le (Finset.univ : Finset (Fin 2 → Fin 3))
    (fun q ↦ (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet)
  have huniv_card : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by decide
  have heq_univ : (Finset.univ.filter fun q : Fin 2 → Fin 3 ↦
      (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet) = Finset.univ :=
    Finset.eq_univ_of_card _ (by omega)
  have hall : ∀ (r c : Fin 3),
      (![r, c], fun i ↦ f i (![r, c] i)) ∈ magicSquareGame.winningSet := fun r c ↦ by
    have hm : (![r, c] : Fin 2 → Fin 3) ∈ Finset.univ.filter (fun q : Fin 2 → Fin 3 ↦
        (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet) := by rw [heq_univ]; simp
    exact (Finset.mem_filter.mp hm).2
  have hrow0 : f 0 0 0 + f 0 0 1 + f 0 0 2 = 0 := (hall 0 0).1
  have hrow1 : f 0 1 0 + f 0 1 1 + f 0 1 2 = 0 := (hall 1 0).1
  have hrow2 : f 0 2 0 + f 0 2 1 + f 0 2 2 = 0 := (hall 2 0).1
  have hcol0 : f 1 0 0 + f 1 0 1 + f 1 0 2 = 1 := (hall 0 0).2.1
  have hcol1 : f 1 1 0 + f 1 1 1 + f 1 1 2 = 1 := (hall 0 1).2.1
  have hcol2 : f 1 2 0 + f 1 2 1 + f 1 2 2 = 1 := (hall 0 2).2.1
  have hij : ∀ r c : Fin 3, f 0 r c = f 1 c r := fun r c ↦ by
    simpa using (hall r c).2.2
  have hsum_rows : (f 0 0 0 + f 0 0 1 + f 0 0 2) + (f 0 1 0 + f 0 1 1 + f 0 1 2) +
      (f 0 2 0 + f 0 2 1 + f 0 2 2) = 0 := by rw [hrow0, hrow1, hrow2]; decide
  have hsum_cols : (f 1 0 0 + f 1 0 1 + f 1 0 2) + (f 1 1 0 + f 1 1 1 + f 1 1 2) +
      (f 1 2 0 + f 1 2 1 + f 1 2 2) = 1 := by rw [hcol0, hcol1, hcol2]; decide
  have hsame : (f 0 0 0 + f 0 0 1 + f 0 0 2) + (f 0 1 0 + f 0 1 1 + f 0 1 2) +
      (f 0 2 0 + f 0 2 1 + f 0 2 2) =
      (f 1 0 0 + f 1 0 1 + f 1 0 2) + (f 1 1 0 + f 1 1 1 + f 1 1 2) +
      (f 1 2 0 + f 1 2 1 + f 1 2 2) := by
    rw [hij 0 0, hij 0 1, hij 0 2, hij 1 0, hij 1 1, hij 1 2, hij 2 0, hij 2 1, hij 2 2]
    abel
  rw [hsum_rows, hsum_cols] at hsame
  exact absurd hsame (by decide)

private def magicSquareWitnessFn : Fin 2 → Fin 3 → (Fin 3 → Fin 2)
  | 0, 0 => ![0, 0, 0]
  | 0, 1 => ![0, 0, 0]
  | 0, 2 => ![1, 1, 0]
  | 1, _ => ![0, 0, 1]

private lemma magicSquareWitnessFn_win_card :
    (Finset.univ.filter fun q : Fin 2 → Fin 3 ↦
      (q, fun i ↦ magicSquareWitnessFn i (q i)) ∈ magicSquareGame.winningSet).card = 8 := by
  decide

/-- The classical maximum winning probability in the magic square game is $8 / 9$. -/
theorem maxGameWinProb_classical_magicSquareGame :
    maxGameWinProb .classical magicSquareGame = 8 / 9 := by
  have hprob : ∀ f : Fin 2 → Fin 3 → (Fin 3 → Fin 2),
      gameWinProb magicSquareGame (deterministicStrategy f) =
        ((Finset.univ.filter fun q : Fin 2 → Fin 3 ↦
          (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet).card : ℝ) / 9 := fun f ↦ by
    rw [gameWinProb_deterministicStrategy]
    simp only [Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, Nat.reduceMul,
      Nat.cast_ofNat]
    congr 1
    rw [← Finset.sum_boole]
  refine le_antisymm (maxGameWinProb_classical_le_iff.mpr fun f ↦ ?_) ?_
  · rw [hprob f]
    have hle : ((Finset.univ.filter fun q : Fin 2 → Fin 3 ↦
        (q, fun i ↦ f i (q i)) ∈ magicSquareGame.winningSet).card : ℝ) ≤ 8 := by
      exact_mod_cast magicSquare_deterministic_win_card_le f
    linarith
  · have h0 :
        gameWinProb magicSquareGame (deterministicStrategy magicSquareWitnessFn) = 8 / 9 := by
      rw [hprob magicSquareWitnessFn, magicSquareWitnessFn_win_card]; norm_num
    rw [← h0]
    exact le_maxGameWinProb (isClassicalCooperation_of_deterministic magicSquareWitnessFn)

/-- Integer Pauli $Z$ matrix $\mathrm{diag}(1, -1)$. -/
def msPauliZZ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- Integer Pauli $X$ matrix. -/
def msPauliXZ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Integer real-skew matrix $iY = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def msPauliWZ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- Kronecker product of two $2 \times 2$ integer matrices indexed by `Fin 4`. -/
def kron2Z (A B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ A ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩
      ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ *
    B ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Integer Mermin–Peres $3 \times 3$ grid of two-qubit Hermitian observables. -/
def msObsZ : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0, 0 => kron2Z msPauliZZ 1
  | 0, 1 => kron2Z 1 msPauliZZ
  | 0, 2 => kron2Z msPauliZZ msPauliZZ
  | 1, 0 => kron2Z 1 msPauliXZ
  | 1, 1 => kron2Z msPauliXZ 1
  | 1, 2 => kron2Z msPauliXZ msPauliXZ
  | 2, 0 => -kron2Z msPauliZZ msPauliXZ
  | 2, 1 => -kron2Z msPauliXZ msPauliZZ
  | 2, 2 => -kron2Z msPauliWZ msPauliWZ

/-- Complex Mermin–Peres $3 \times 3$ grid of two-qubit Hermitian observables. -/
def msObs (r c : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  (msObsZ r c).map Int.cast

private lemma msObsZ_props :
    (∀ r c : Fin 3, (msObsZ r c)ᵀ = msObsZ r c ∧ msObsZ r c * msObsZ r c = 1) ∧
    (∀ r : Fin 3,
      msObsZ r 0 * msObsZ r 1 = msObsZ r 1 * msObsZ r 0 ∧
      msObsZ r 0 * msObsZ r 2 = msObsZ r 2 * msObsZ r 0 ∧
      msObsZ r 1 * msObsZ r 2 = msObsZ r 2 * msObsZ r 1 ∧
      msObsZ r 0 * msObsZ r 1 * msObsZ r 2 = 1) ∧
    (∀ c : Fin 3,
      msObsZ 0 c * msObsZ 1 c = msObsZ 1 c * msObsZ 0 c ∧
      msObsZ 0 c * msObsZ 2 c = msObsZ 2 c * msObsZ 0 c ∧
      msObsZ 1 c * msObsZ 2 c = msObsZ 2 c * msObsZ 1 c ∧
      msObsZ 0 c * msObsZ 1 c * msObsZ 2 c = -1) := by
  decide

private lemma map_intCast_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    A.map Int.cast * B.map Int.cast = (A * B).map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_one :
    (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_neg_one :
    (-1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
  ext i j; simp [Matrix.one_apply]

lemma msObs_herm_sq (r c : Fin 3) :
    (msObs r c)ᴴ = msObs r c ∧ msObs r c * msObs r c = 1 := by
  obtain ⟨hT, hS⟩ := msObsZ_props.1 r c
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [msObs, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      map_intCast]
    exact congrArg Int.cast (congr_fun₂ hT j i).symm
  · simp only [msObs, map_intCast_mul, hS, map_intCast_one]

lemma msObs_row_comm (r : Fin 3) :
    msObs r 0 * msObs r 1 = msObs r 1 * msObs r 0 ∧
    msObs r 0 * msObs r 2 = msObs r 2 * msObs r 0 ∧
    msObs r 1 * msObs r 2 = msObs r 2 * msObs r 1 ∧
    msObs r 0 * msObs r 1 * msObs r 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := msObsZ_props.2.1 r
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [msObs, map_intCast_mul, h1]
  · simp only [msObs, map_intCast_mul, h2]
  · simp only [msObs, map_intCast_mul, h3]
  · simp only [msObs, map_intCast_mul, h4, map_intCast_one]

lemma msObs_col_comm (c : Fin 3) :
    msObs 0 c * msObs 1 c = msObs 1 c * msObs 0 c ∧
    msObs 0 c * msObs 2 c = msObs 2 c * msObs 0 c ∧
    msObs 1 c * msObs 2 c = msObs 2 c * msObs 1 c ∧
    msObs 0 c * msObs 1 c * msObs 2 c = -1 := by
  obtain ⟨h1, h2, h3, h4⟩ := msObsZ_props.2.2 c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [msObs, map_intCast_mul, h1]
  · simp only [msObs, map_intCast_mul, h2]
  · simp only [msObs, map_intCast_mul, h3]
  · simp only [msObs, map_intCast_mul, h4, map_intCast_neg_one]

/-- Spectral projector $\frac{1}{2}(I + (-1)^b O)$ of a Hermitian involution $O$. -/
def msProj (O : Matrix (Fin 4) (Fin 4) ℂ) (b : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + (-1 : ℂ) ^ b.val • O)

/-- Alice's joint projective measurement operator on row `r` with outcome `a : Fin 3 → Fin 2`. -/
def msAlicePOVM (r : Fin 3) (a : Fin 3 → Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  msProj (msObs r 0) (a 0) * msProj (msObs r 1) (a 1) * msProj (msObs r 2) (a 2)

/-- Bob's joint projective measurement operator on column `c` with outcome `b : Fin 3 → Fin 2`. -/
def msBobPOVM (c : Fin 3) (b : Fin 3 → Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  msProj (msObs 0 c) (b 0) * msProj (msObs 1 c) (b 1) * msProj (msObs 2 c) (b 2)

lemma msProj_herm_idem {O : Matrix (Fin 4) (Fin 4) ℂ}
    (hH : Oᴴ = O) (hS : O * O = 1) (b : Fin 2) :
    (msProj O b)ᴴ = msProj O b ∧ msProj O b * msProj O b = msProj O b := by
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · constructor
    · dsimp [msProj]; rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one,
        conjTranspose_smul, hH]; simp
    · dsimp [msProj]
      rw [smul_mul_smul_comm, pow_zero, one_smul, add_mul, mul_add, mul_add, one_mul, mul_one,
        one_mul, hS,
        show (1 + O + (O + 1) : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℝ) • (1 + O) by module,
        smul_smul]
      congr 1; norm_num
  · constructor
    · dsimp [msProj]; rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one,
        conjTranspose_smul, hH]; simp
    · dsimp [msProj]
      rw [smul_mul_smul_comm, pow_one, neg_one_smul, add_mul, mul_add, mul_add, one_mul, mul_one,
        one_mul, neg_mul_neg, hS,
        show (1 + -O + (-O + 1) : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℝ) • (1 + -O) by module,
        smul_smul]
      congr 1; norm_num

lemma msProj_comm {O₁ O₂ : Matrix (Fin 4) (Fin 4) ℂ} (hc : O₁ * O₂ = O₂ * O₁)
    (b₁ b₂ : Fin 2) : msProj O₁ b₁ * msProj O₂ b₂ = msProj O₂ b₂ * msProj O₁ b₁ := by
  dsimp [msProj]
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one]
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hc,
    smul_comm ((-1 : ℂ) ^ b₁.val) ((-1 : ℂ) ^ b₂.val)]
  abel_nf

lemma msAlicePOVM_herm_idem (r : Fin 3) (a : Fin 3 → Fin 2) :
    (msAlicePOVM r a)ᴴ = msAlicePOVM r a ∧ msAlicePOVM r a * msAlicePOVM r a = msAlicePOVM r a := by
  obtain ⟨hc01, hc02, hc12, _⟩ := msObs_row_comm r
  have hP0 := msProj_herm_idem (msObs_herm_sq r 0).1 (msObs_herm_sq r 0).2 (a 0)
  have hP1 := msProj_herm_idem (msObs_herm_sq r 1).1 (msObs_herm_sq r 1).2 (a 1)
  have hP2 := msProj_herm_idem (msObs_herm_sq r 2).1 (msObs_herm_sq r 2).2 (a 2)
  have hcomm01 := msProj_comm hc01 (a 0) (a 1)
  have hcomm02 := msProj_comm hc02 (a 0) (a 2)
  have hcomm12 := msProj_comm hc12 (a 1) (a 2)
  have hherm : (msAlicePOVM r a)ᴴ = msAlicePOVM r a := by
    dsimp [msAlicePOVM]
    rw [conjTranspose_mul, conjTranspose_mul, hP0.1, hP1.1, hP2.1]
    set P0 := msProj (msObs r 0) (a 0)
    set P1 := msProj (msObs r 1) (a 1)
    set P2 := msProj (msObs r 2) (a 2)
    calc P2 * (P1 * P0)
        = (P2 * P1) * P0 := (mul_assoc _ _ _).symm
      _ = (P1 * P2) * P0 := by rw [hcomm12]
      _ = P1 * (P2 * P0) := mul_assoc _ _ _
      _ = P1 * (P0 * P2) := by rw [hcomm02]
      _ = (P1 * P0) * P2 := (mul_assoc _ _ _).symm
      _ = (P0 * P1) * P2 := by rw [hcomm01]
  refine ⟨hherm, ?_⟩
  dsimp [msAlicePOVM]
  set P0 := msProj (msObs r 0) (a 0)
  set P1 := msProj (msObs r 1) (a 1)
  set P2 := msProj (msObs r 2) (a 2)
  calc (P0 * P1 * P2) * (P0 * P1 * P2)
      = P0 * (P1 * ((P2 * P0) * P1)) * P2 := by simp only [mul_assoc]
    _ = P0 * (P1 * ((P0 * P2) * P1)) * P2 := by rw [hcomm02]
    _ = P0 * ((P1 * P0) * (P2 * P1)) * P2 := by simp only [mul_assoc]
    _ = P0 * ((P0 * P1) * (P1 * P2)) * P2 := by rw [hcomm01, hcomm12]
    _ = (P0 * P0) * (P1 * P1) * (P2 * P2) := by simp only [mul_assoc]
    _ = P0 * P1 * P2 := by rw [hP0.2, hP1.2, hP2.2]

lemma msBobPOVM_herm_idem (c : Fin 3) (b : Fin 3 → Fin 2) :
    (msBobPOVM c b)ᴴ = msBobPOVM c b ∧ msBobPOVM c b * msBobPOVM c b = msBobPOVM c b := by
  obtain ⟨hc01, hc02, hc12, _⟩ := msObs_col_comm c
  have hP0 := msProj_herm_idem (msObs_herm_sq 0 c).1 (msObs_herm_sq 0 c).2 (b 0)
  have hP1 := msProj_herm_idem (msObs_herm_sq 1 c).1 (msObs_herm_sq 1 c).2 (b 1)
  have hP2 := msProj_herm_idem (msObs_herm_sq 2 c).1 (msObs_herm_sq 2 c).2 (b 2)
  have hcomm01 := msProj_comm hc01 (b 0) (b 1)
  have hcomm02 := msProj_comm hc02 (b 0) (b 2)
  have hcomm12 := msProj_comm hc12 (b 1) (b 2)
  have hherm : (msBobPOVM c b)ᴴ = msBobPOVM c b := by
    dsimp [msBobPOVM]
    rw [conjTranspose_mul, conjTranspose_mul, hP0.1, hP1.1, hP2.1]
    set P0 := msProj (msObs 0 c) (b 0)
    set P1 := msProj (msObs 1 c) (b 1)
    set P2 := msProj (msObs 2 c) (b 2)
    calc P2 * (P1 * P0)
        = (P2 * P1) * P0 := (mul_assoc _ _ _).symm
      _ = (P1 * P2) * P0 := by rw [hcomm12]
      _ = P1 * (P2 * P0) := mul_assoc _ _ _
      _ = P1 * (P0 * P2) := by rw [hcomm02]
      _ = (P1 * P0) * P2 := (mul_assoc _ _ _).symm
      _ = (P0 * P1) * P2 := by rw [hcomm01]
  refine ⟨hherm, ?_⟩
  dsimp [msBobPOVM]
  set P0 := msProj (msObs 0 c) (b 0)
  set P1 := msProj (msObs 1 c) (b 1)
  set P2 := msProj (msObs 2 c) (b 2)
  calc (P0 * P1 * P2) * (P0 * P1 * P2)
      = P0 * (P1 * ((P2 * P0) * P1)) * P2 := by simp only [mul_assoc]
    _ = P0 * (P1 * ((P0 * P2) * P1)) * P2 := by rw [hcomm02]
    _ = P0 * ((P1 * P0) * (P2 * P1)) * P2 := by simp only [mul_assoc]
    _ = P0 * ((P0 * P1) * (P1 * P2)) * P2 := by rw [hcomm01, hcomm12]
    _ = (P0 * P0) * (P1 * P1) * (P2 * P2) := by simp only [mul_assoc]
    _ = P0 * P1 * P2 := by rw [hP0.2, hP1.2, hP2.2]

private lemma sum_three_proj_eq_one (A0 A1 B0 B1 C0 C1 : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : A0 + A1 = 1) (hB : B0 + B1 = 1) (hC : C0 + C1 = 1) :
    ((A0 * B0 * C0 + A0 * B0 * C1) + (A0 * B1 * C0 + A0 * B1 * C1)) +
    ((A1 * B0 * C0 + A1 * B0 * C1) + (A1 * B1 * C0 + A1 * B1 * C1)) = 1 := by
  rw [← mul_add (A0 * B0), hC, mul_one, ← mul_add (A0 * B1), hC, mul_one,
    ← mul_add A0, hB, mul_one, ← mul_add (A1 * B0), hC, mul_one,
    ← mul_add (A1 * B1), hC, mul_one, ← mul_add A1, hB, mul_one, hA]

lemma isPOVM_msAlicePOVM (r : Fin 3) : IsPOVM (msAlicePOVM r) := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · have h := msAlicePOVM_herm_idem r a
    have hpos := Matrix.posSemidef_conjTranspose_mul_self (msAlicePOVM r a)
    rwa [h.1, h.2] at hpos
  · have hsum2 : ∀ O : Matrix (Fin 4) (Fin 4) ℂ, msProj O 0 + msProj O 1 = 1 := fun O ↦ by
      dsimp [msProj]; rw [pow_zero, pow_one, one_smul, neg_one_smul]; module
    let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun a ↦ (a 0, a 1, a 2)
        invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        left_inv := fun a ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [msAlicePOVM, e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sum_three_proj_eq_one _ _ _ _ _ _
      (hsum2 (msObs r 0)) (hsum2 (msObs r 1)) (hsum2 (msObs r 2))

lemma isPOVM_msBobPOVM (c : Fin 3) : IsPOVM (msBobPOVM c) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · have h := msBobPOVM_herm_idem c b
    have hpos := Matrix.posSemidef_conjTranspose_mul_self (msBobPOVM c b)
    rwa [h.1, h.2] at hpos
  · have hsum2 : ∀ O : Matrix (Fin 4) (Fin 4) ℂ, msProj O 0 + msProj O 1 = 1 := fun O ↦ by
      dsimp [msProj]; rw [pow_zero, pow_one, one_smul, neg_one_smul]; module
    let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun b ↦ (b 0, b 1, b 2)
        invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        left_inv := fun b ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [msBobPOVM, e, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sum_three_proj_eq_one _ _ _ _ _ _
      (hsum2 (msObs 0 c)) (hsum2 (msObs 1 c)) (hsum2 (msObs 2 c))

private lemma msProj_mul_eq_sign {O : Matrix (Fin 4) (Fin 4) ℂ} (hS : O * O = 1) (b : Fin 2) :
    msProj O b * O = (-1 : ℂ) ^ b.val • msProj O b := by
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · dsimp [msProj]
    rw [pow_zero, one_smul, one_smul, smul_mul_assoc, add_mul, one_mul, hS, add_comm]
  · dsimp [msProj]
    rw [pow_one, neg_one_smul, smul_mul_assoc, add_mul, one_mul, neg_smul, neg_mul, hS]; module

private lemma msAlicePOVM_eq_zero_of_odd (r : Fin 3) (a : Fin 3 → Fin 2)
    (hodd : a 0 + a 1 + a 2 ≠ 0) : msAlicePOVM r a = 0 := by
  obtain ⟨hc01, hc02, hc12, hprod⟩ := msObs_row_comm r
  have hO0 := msProj_mul_eq_sign (msObs_herm_sq r 0).2 (a 0)
  have hO1 := msProj_mul_eq_sign (msObs_herm_sq r 1).2 (a 1)
  have hO2 := msProj_mul_eq_sign (msObs_herm_sq r 2).2 (a 2)
  have heig : msAlicePOVM r a * (msObs r 0 * msObs r 1 * msObs r 2) =
      ((-1 : ℂ) ^ (a 0).val * (-1 : ℂ) ^ (a 1).val * (-1 : ℂ) ^ (a 2).val) •
        msAlicePOVM r a := by
    dsimp [msAlicePOVM]
    calc msProj (msObs r 0) (a 0) * msProj (msObs r 1) (a 1) * msProj (msObs r 2) (a 2) *
          (msObs r 0 * msObs r 1 * msObs r 2)
        = (msProj (msObs r 0) (a 0) * msObs r 0) * (msProj (msObs r 1) (a 1) * msObs r 1) *
          (msProj (msObs r 2) (a 2) * msObs r 2) := by
          simp only [mul_assoc]
          have h20 : msProj (msObs r 2) (a 2) * msObs r 0 =
              msObs r 0 * msProj (msObs r 2) (a 2) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc02]
          have h10 : msProj (msObs r 1) (a 1) * msObs r 0 =
              msObs r 0 * msProj (msObs r 1) (a 1) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc01]
          have h21 : msProj (msObs r 2) (a 2) * msObs r 1 =
              msObs r 1 * msProj (msObs r 2) (a 2) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc12]
          rw [← mul_assoc (msProj (msObs r 2) (a 2)) (msObs r 0), h20,
            mul_assoc (msObs r 0), ← mul_assoc (msProj (msObs r 1) (a 1)) (msObs r 0), h10,
            mul_assoc (msObs r 0), ← mul_assoc (msProj (msObs r 2) (a 2)) (msObs r 1), h21]
          simp only [mul_assoc]
      _ = _ := by
          rw [hO0, hO1, hO2]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          ring_nf
  rw [hprod, mul_one] at heig
  have hsign : (-1 : ℂ) ^ (a 0).val * (-1 : ℂ) ^ (a 1).val * (-1 : ℂ) ^ (a 2).val = -1 := by
    rcases Fin.exists_fin_two.mp ⟨a 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨a 1, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨a 2, rfl⟩ with h2 | h2 <;>
      simp [h0, h1, h2] at hodd ⊢
  rw [hsign, neg_one_smul] at heig
  ext i j
  have hij := congr_fun₂ heig i j
  simp only [Matrix.neg_apply] at hij
  have h2z : (2 : ℂ) * msAlicePOVM r a i j = 0 := by linear_combination hij
  exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)

private lemma msBobPOVM_eq_zero_of_even (c : Fin 3) (b : Fin 3 → Fin 2)
    (heven : b 0 + b 1 + b 2 ≠ 1) : msBobPOVM c b = 0 := by
  obtain ⟨hc01, hc02, hc12, hprod⟩ := msObs_col_comm c
  have hO0 := msProj_mul_eq_sign (msObs_herm_sq 0 c).2 (b 0)
  have hO1 := msProj_mul_eq_sign (msObs_herm_sq 1 c).2 (b 1)
  have hO2 := msProj_mul_eq_sign (msObs_herm_sq 2 c).2 (b 2)
  have heig : msBobPOVM c b * (msObs 0 c * msObs 1 c * msObs 2 c) =
      ((-1 : ℂ) ^ (b 0).val * (-1 : ℂ) ^ (b 1).val * (-1 : ℂ) ^ (b 2).val) •
        msBobPOVM c b := by
    dsimp [msBobPOVM]
    calc msProj (msObs 0 c) (b 0) * msProj (msObs 1 c) (b 1) * msProj (msObs 2 c) (b 2) *
          (msObs 0 c * msObs 1 c * msObs 2 c)
        = (msProj (msObs 0 c) (b 0) * msObs 0 c) * (msProj (msObs 1 c) (b 1) * msObs 1 c) *
          (msProj (msObs 2 c) (b 2) * msObs 2 c) := by
          simp only [mul_assoc]
          have h20 : msProj (msObs 2 c) (b 2) * msObs 0 c =
              msObs 0 c * msProj (msObs 2 c) (b 2) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc02]
          have h10 : msProj (msObs 1 c) (b 1) * msObs 0 c =
              msObs 0 c * msProj (msObs 1 c) (b 1) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc01]
          have h21 : msProj (msObs 2 c) (b 2) * msObs 1 c =
              msObs 1 c * msProj (msObs 2 c) (b 2) := by
            dsimp [msProj]; simp [mul_add, add_mul, hc12]
          rw [← mul_assoc (msProj (msObs 2 c) (b 2)) (msObs 0 c), h20,
            mul_assoc (msObs 0 c), ← mul_assoc (msProj (msObs 1 c) (b 1)) (msObs 0 c), h10,
            mul_assoc (msObs 0 c), ← mul_assoc (msProj (msObs 2 c) (b 2)) (msObs 1 c), h21]
          simp only [mul_assoc]
      _ = _ := by
          rw [hO0, hO1, hO2]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          ring_nf
  rw [hprod, mul_neg, mul_one] at heig
  have hsign : (-1 : ℂ) ^ (b 0).val * (-1 : ℂ) ^ (b 1).val * (-1 : ℂ) ^ (b 2).val = 1 := by
    rcases Fin.exists_fin_two.mp ⟨b 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨b 1, rfl⟩ with h1 | h1 <;>
      rcases Fin.exists_fin_two.mp ⟨b 2, rfl⟩ with h2 | h2 <;>
      simp [h0, h1, h2] at heven ⊢
  rw [hsign, one_smul] at heig
  ext i j
  have hij := congr_fun₂ heig i j
  simp only [Matrix.neg_apply] at hij
  have h2z : (2 : ℂ) * msBobPOVM c b i j = 0 := by linear_combination -hij
  exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)

private lemma msAlicePOVM_transpose_mul_msBobPOVM_eq_zero (r c : Fin 3)
    (a b : Fin 3 → Fin 2) (hne : a c ≠ b r) :
    (msAlicePOVM r a)ᵀ * msBobPOVM c b = 0 := by
  have hproj_prod : ∀ O : Matrix (Fin 4) (Fin 4) ℂ, O * O = 1 →
      ∀ x y : Fin 2, x ≠ y → msProj O x * msProj O y = 0 := fun O hS x y hxy ↦ by
    rcases Fin.exists_fin_two.mp ⟨x, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl <;> simp at hxy
    · dsimp [msProj]
      rw [smul_mul_smul_comm, pow_zero, pow_one, one_smul, neg_one_smul,
        add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, mul_neg, hS]; module
    · dsimp [msProj]
      rw [smul_mul_smul_comm, pow_one, pow_zero, neg_one_smul, one_smul,
        add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, neg_mul, hS]; module
  have hOT : ∀ r' c' : Fin 3, (msObs r' c')ᵀ = msObs r' c' := fun r' c' ↦ by
    have hZ := (msObsZ_props.1 r' c').1
    ext i j; simp only [msObs, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg Int.cast (congr_fun₂ hZ j i).symm
  have hT : ∀ O : Matrix (Fin 4) (Fin 4) ℂ, Oᵀ = O →
      ∀ x : Fin 2, (msProj O x)ᵀ = msProj O x := fun O hOT' x ↦ by
    ext i j
    simp only [msProj, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, eq_comm]
    exact congrArg (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) •
      ((if i = j then 1 else 0) + (-1 : ℂ) ^ x.val • z)) (congr_fun₂ hOT' j i)
  obtain ⟨hcA01, hcA02, hcA12, _⟩ := msObs_row_comm r
  obtain ⟨hcB01, hcB02, hcB12, _⟩ := msObs_col_comm c
  have hA_factor : ∃ R : Matrix (Fin 4) (Fin 4) ℂ,
      (msAlicePOVM r a)ᵀ = R * msProj (msObs r c) (a c) := by
    dsimp [msAlicePOVM]
    rw [transpose_mul, transpose_mul, hT _ (hOT r 0), hT _ (hOT r 1), hT _ (hOT r 2)]
    set P0 := msProj (msObs r 0) (a 0)
    set P1 := msProj (msObs r 1) (a 1)
    set P2 := msProj (msObs r 2) (a 2)
    have hcomm01 := msProj_comm hcA01 (a 0) (a 1)
    have hcomm02 := msProj_comm hcA02 (a 0) (a 2)
    have hcomm12 := msProj_comm hcA12 (a 1) (a 2)
    rcases c with ⟨_ | _ | _ | c', hc⟩
    · refine ⟨P2 * P1, by simp [P0, P1, P2, mul_assoc]⟩
    · refine ⟨P2 * P0, ?_⟩
      change P2 * (P1 * P0) = (P2 * P0) * P1
      rw [mul_assoc, hcomm01.symm, ← mul_assoc]
    · refine ⟨P1 * P0, ?_⟩
      change P2 * (P1 * P0) = (P1 * P0) * P2
      rw [← mul_assoc P2 P1 P0, hcomm12.symm, mul_assoc P1 P2 P0, hcomm02.symm, ← mul_assoc]
    · omega
  have hB_factor : ∃ L : Matrix (Fin 4) (Fin 4) ℂ,
      msBobPOVM c b = msProj (msObs r c) (b r) * L := by
    dsimp [msBobPOVM]
    set Q0 := msProj (msObs 0 c) (b 0)
    set Q1 := msProj (msObs 1 c) (b 1)
    set Q2 := msProj (msObs 2 c) (b 2)
    have hcomm01 := msProj_comm hcB01 (b 0) (b 1)
    have hcomm02 := msProj_comm hcB02 (b 0) (b 2)
    have hcomm12 := msProj_comm hcB12 (b 1) (b 2)
    rcases r with ⟨_ | _ | _ | r', hr⟩
    · refine ⟨Q1 * Q2, by simp [Q0, Q1, Q2, mul_assoc]⟩
    · refine ⟨Q0 * Q2, ?_⟩
      change (Q0 * Q1) * Q2 = Q1 * (Q0 * Q2)
      rw [hcomm01, mul_assoc]
    · refine ⟨Q0 * Q1, ?_⟩
      change (Q0 * Q1) * Q2 = Q2 * (Q0 * Q1)
      rw [mul_assoc, hcomm12, ← mul_assoc, hcomm02, mul_assoc]
    · omega
  obtain ⟨R, hR⟩ := hA_factor
  obtain ⟨L, hL⟩ := hB_factor
  rw [hR, hL, mul_assoc, ← mul_assoc (msProj (msObs r c) (a c)),
    hproj_prod (msObs r c) (msObs_herm_sq r c).2 (a c) (b r) hne, zero_mul, mul_zero]

/-- Amplitude vector of the maximally entangled two-ququart state
$\frac{1}{2}\sum_{k=0}^3 |kk\rangle$. -/
def msBell4Vec : (Fin 2 → Fin 4) → ℂ :=
  fun σ ↦ if σ 0 = σ 1 then (1 / 2 : ℂ) else 0

/-- Row vector representation of the two-Bell-pair shared state for the magic square game. -/
def msBell4Row : Matrix (Fin 1) (Fin 2 → Fin 4) ℂ := Matrix.of fun _ σ ↦ msBell4Vec σ

/-- Density matrix of the two-Bell-pair shared state for the magic square game. -/
def msBell4Density : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ := msBell4Rowᴴ * msBell4Row

lemma msBell4Density_isDensityMatrix : msBell4Density.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [Matrix.trace, ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [msBell4Density, msBell4Row, msBell4Vec, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_unique, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_four,
    finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  norm_num

lemma msBell4Density_trace_piKronecker (P Q : Matrix (Fin 4) (Fin 4) ℂ) :
    ((Matrix.piKronecker (fun i : Fin 2 ↦ if i = 0 then P else Q)) * msBell4Density).trace =
      (1 / 4 : ℂ) * (Pᵀ * Q).trace := by
  rw [Matrix.trace, ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply,
    ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type,
    Matrix.piKronecker_apply, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) = 0 ↔ False by decide, msBell4Density, msBell4Row, msBell4Vec,
    Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_unique, Matrix.trace,
    Matrix.transpose_apply, Fin.sum_univ_four, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp; ring

lemma msKron_re_trace_nonneg (q : Fin 2 → Fin 3) (a : Fin 2 → (Fin 3 → Fin 2)) :
    0 ≤ RCLike.re ((Matrix.piKronecker
      (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1)) *
      msBell4Density).trace) := by
  set Kmat := Matrix.piKronecker
    (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1))
  have hKherm : Kmatᴴ = Kmat := by
    ext σ τ
    change star (Kmat τ σ) = Kmat σ τ
    simp only [Kmat, Matrix.piKronecker_apply, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) = 0 ↔ False by decide, star_mul']
    have hA : star (msAlicePOVM (q 0) (a 0) (τ 0) (σ 0)) = msAlicePOVM (q 0) (a 0) (σ 0) (τ 0) :=
      congr_fun₂ (msAlicePOVM_herm_idem (q 0) (a 0)).1 (σ 0) (τ 0)
    have hB : star (msBobPOVM (q 1) (a 1) (τ 1) (σ 1)) = msBobPOVM (q 1) (a 1) (σ 1) (τ 1) :=
      congr_fun₂ (msBobPOVM_herm_idem (q 1) (a 1)).1 (σ 1) (τ 1)
    rw [hA, hB, mul_comm]
  have hKidem : Kmat * Kmat = Kmat := by
    ext σ τ; simp only [Kmat, Matrix.mul_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Fin.isValue, ↓reduceIte, show (1 : Fin 2) = 0 ↔ False by decide,
      ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
    have hA := congr_fun₂ (msAlicePOVM_herm_idem (q 0) (a 0)).2 (σ 0) (τ 0)
    have hB := congr_fun₂ (msBobPOVM_herm_idem (q 1) (a 1)).2 (σ 1) (τ 1)
    simp only [Matrix.mul_apply] at hA hB
    calc ∑ x : Fin 4, ∑ y : Fin 4,
          (msAlicePOVM (q 0) (a 0) (σ 0) x * msBobPOVM (q 1) (a 1) (σ 1) y) *
          (msAlicePOVM (q 0) (a 0) x (τ 0) * msBobPOVM (q 1) (a 1) y (τ 1))
        = (∑ x : Fin 4, msAlicePOVM (q 0) (a 0) (σ 0) x * msAlicePOVM (q 0) (a 0) x (τ 0)) *
          (∑ y : Fin 4, msBobPOVM (q 1) (a 1) (σ 1) y * msBobPOVM (q 1) (a 1) y (τ 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = _ := by rw [hA, hB]
  let w : Matrix (Fin 2 → Fin 4) (Fin 1) ℂ := Kmat * msBell4Rowᴴ
  have htr : (Kmat * msBell4Density).trace = (wᴴ * w).trace := by
    calc (Kmat * msBell4Density).trace
        = ((Kmatᴴ * Kmat) * (msBell4Rowᴴ * msBell4Row)).trace := by
          rw [hKherm, hKidem]; rfl
      _ = ((Kmatᴴ * Kmat * msBell4Rowᴴ) * msBell4Row).trace := by
          congr 1; simp only [Matrix.mul_assoc]
      _ = (msBell4Row * (Kmatᴴ * Kmat * msBell4Rowᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (wᴴ * w).trace := by
          dsimp [w]
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          congr 1; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  have hcs : (star (w σ 0) * w σ 0).re = Complex.normSq (w σ 0) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  exact hcs ▸ Complex.normSq_nonneg (w σ 0)

/-- Quantum winning strategy for `magicSquareGame` realized on two maximally entangled Bell pairs
($d_0 = d_1 = 4$) with Mermin–Peres commuting Pauli measurements. -/
def magicSquareQuantumStrategy :
    DiscreteChannel (Fin 2 → Fin 3) (Fin 2 → (Fin 3 → Fin 2)) :=
  fun q ↦ PMF.ofFintype
    (fun a ↦ ENNReal.ofReal
      (RCLike.re ((Matrix.piKronecker
        (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1)) *
        msBell4Density).trace)))
    (by
      let M : ∀ i : Fin 2, Fin 3 → (Fin 3 → Fin 2) → Matrix (Fin 4) (Fin 4) ℂ :=
        fun i q_i a_i ↦ if i = 0 then msAlicePOVM q_i a_i else msBobPOVM q_i a_i
      have hM : ∀ i q_i, IsPOVM (M i q_i) := fun i q_i ↦ by
        fin_cases i
        · exact isPOVM_msAlicePOVM q_i
        · exact isPOVM_msBobPOVM q_i
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ msKron_re_trace_nonneg q a]
      have hM_eq : ∀ a : Fin 2 → (Fin 3 → Fin 2),
          (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1)) =
            fun i : Fin 2 ↦ M i (q i) (a i) := fun a ↦ by
        funext i; fin_cases i <;> rfl
      simp_rw [hM_eq]
      have hsum : (∑ a : Fin 2 → (Fin 3 → Fin 2),
          RCLike.re ((Matrix.piKronecker (fun i : Fin 2 ↦ M i (q i) (a i)) *
            msBell4Density).trace)) = 1 := by
        rw [← map_sum, ← trace_sum, ← Finset.sum_mul]
        have hkron_sum : (∑ a : Fin 2 → (Fin 3 → Fin 2),
            Matrix.piKronecker (fun i : Fin 2 ↦ M i (q i) (a i))) = 1 := by
          ext σ τ; rw [Matrix.sum_apply]; simp_rw [Matrix.piKronecker_apply]
          rw [← Fintype.prod_sum (R := ℂ)
            (f := fun i (b : Fin 3 → Fin 2) ↦ M i (q i) b (σ i) (τ i))]
          have hprod1 : (∏ i : Fin 2, ∑ b : Fin 3 → Fin 2, M i (q i) b (σ i) (τ i)) =
              ∏ i : Fin 2, (1 : Matrix (Fin 4) (Fin 4) ℂ) (σ i) (τ i) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [← Matrix.sum_apply, (hM i (q i)).2]
          rw [hprod1]
          by_cases hστ : σ = τ
          · subst hστ; simp
          · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hστ
            simp only [Matrix.one_apply, hστ, ↓reduceIte]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hkron_sum, one_mul, msBell4Density_isDensityMatrix.re_trace]
      rw [hsum, ENNReal.ofReal_one])

/-- `magicSquareQuantumStrategy` is a quantum cooperation. -/
theorem isQuantumCooperation_magicSquareQuantumStrategy :
    IsQuantumCooperation magicSquareQuantumStrategy := by
  let M : ∀ i : Fin 2, Fin 3 → (Fin 3 → Fin 2) → Matrix (Fin 4) (Fin 4) ℂ :=
    fun i q_i a_i ↦ if i = 0 then msAlicePOVM q_i a_i else msBobPOVM q_i a_i
  have hM : ∀ i q_i, IsPOVM (M i q_i) := fun i q_i ↦ by
    fin_cases i
    · exact isPOVM_msAlicePOVM q_i
    · exact isPOVM_msBobPOVM q_i
  refine ⟨fun _ ↦ 4, msBell4Density, M, msBell4Density_isDensityMatrix, hM, fun q a ↦ ?_⟩
  have hM_eq : (fun i : Fin 2 ↦ M i (q i) (a i)) =
      (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1)) := by
    funext i; fin_cases i <;> rfl
  have hnn := msKron_re_trace_nonneg q a
  dsimp [magicSquareQuantumStrategy] at hnn ⊢
  rw [ENNReal.toReal_ofReal hnn]
  congr 4
  rw [hM_eq]

/-- `magicSquareQuantumStrategy` wins `magicSquareGame` with probability `1`. -/
theorem isWinningStrategy_quantum_magicSquareGame :
    IsWinningStrategy .quantum magicSquareGame magicSquareQuantumStrategy := by
  refine ⟨isQuantumCooperation_magicSquareQuantumStrategy,
    gameWinProb_eq_one_iff.mpr fun q a hnot ↦ ?_⟩
  rw [mem_winningSet_magicSquareGame_iff] at hnot
  have hzero : ((Matrix.piKronecker
      (fun i : Fin 2 ↦ if i = 0 then msAlicePOVM (q 0) (a 0) else msBobPOVM (q 1) (a 1)) *
      msBell4Density).trace) = 0 := by
    rw [msBell4Density_trace_piKronecker]
    by_cases h1 : a 0 0 + a 0 1 + a 0 2 = 0
    · by_cases h2 : a 1 0 + a 1 1 + a 1 2 = 1
      · have h3 : a 0 (q 1) ≠ a 1 (q 0) := fun h3 ↦ hnot ⟨h1, h2, h3⟩
        rw [msAlicePOVM_transpose_mul_msBobPOVM_eq_zero (q 0) (q 1) (a 0) (a 1) h3,
          Matrix.trace_zero, mul_zero]
      · rw [msBobPOVM_eq_zero_of_even (q 1) (a 1) h2, mul_zero, Matrix.trace_zero, mul_zero]
    · rw [msAlicePOVM_eq_zero_of_odd (q 0) (a 0) h1, transpose_zero, zero_mul, Matrix.trace_zero,
        mul_zero]
  dsimp [magicSquareQuantumStrategy]
  rw [hzero, Complex.zero_re, ENNReal.ofReal_zero]

/-- The quantum maximum winning probability in `magicSquareGame` is `1`. -/
theorem maxGameWinProb_quantum_magicSquareGame :
    maxGameWinProb .quantum magicSquareGame = 1 :=
  isWinningStrategy_quantum_magicSquareGame.maxGameWinProb_eq_one

/-- `magicSquareGame` is a `.quantum`-pseudo-telepathy game. -/
theorem isPseudoTelepathyGame_quantum_magicSquareGame :
    IsPseudoTelepathyGame .quantum magicSquareGame := by
  rw [isPseudoTelepathyGame_iff, maxGameWinProb_classical_magicSquareGame]
  exact ⟨⟨magicSquareQuantumStrategy, isWinningStrategy_quantum_magicSquareGame⟩, by norm_num⟩

end MagicSquare

end Papers.arxiv_2509_08219

end

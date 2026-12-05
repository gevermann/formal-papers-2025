module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.FiberPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monomial-Curve Example $A' = \begin{pmatrix} 51 & 52 & 53 & 54 & 55 & 56 \end{pmatrix}$

This module formalizes the six-variable monomial-curve configuration
$A' = \begin{pmatrix} 51 & 52 & 53 & 54 & 55 & 56 \end{pmatrix} \in \mathbb{Z}^{1 \times 6}$
from Section 1.1 of Clarke and Milner (`arXiv:2502.19031v1`) under standard Lean axioms:

* `Papers.arxiv_2502_19031.matrix51to56`: the $1 \times 6$ integer matrix $[51, 52, 53, 54, 55,
  56]$, together with `isConfigMatrix_matrix51to56`.
* `Papers.arxiv_2502_19031.sampleBasis51to56`: the $15$-move minimal Markov basis returned by
  `randomMarkov A'`, proven to be a minimal Markov basis over any nontrivial commutative ring $k$
  (`isMinimalMarkovBasis_sampleBasis51to56`).
* `Papers.arxiv_2502_19031.generatingFiberFinset_matrix51to56`: exact classification of the $12$
  generating fibers $\{104, 105, 106, 107, 108, 109, 110, 612, 613, 614, 615, 616\}$.
* `Papers.arxiv_2502_19031.countMarkov_matrix51to56`: exact count `countMarkov = 24300`.
* `Papers.arxiv_2502_19031.indispensableSet_matrix51to56` and
  `Papers.arxiv_2502_19031.ncard_indispensableSet_matrix51to56`: exact $4$-element
  indispensable set $\{(-1,2,-1,0,0,0), (-1,1,1,-1,0,0), (0,0,-1,1,1,-1), (0,0,0,-1,2,-1)\}$.
* `Papers.arxiv_2502_19031.card_universalMarkovFinset_matrix51to56`,
  `Papers.arxiv_2502_19031.ncard_universalMarkovBasis_matrix51to56`, and
  `Papers.arxiv_2502_19031.sample_universal_moves_mem_matrix51to56`: exact cardinality $|U(A')|
  = 33$ of the universal Markov basis and verification of the four displayed binomial rows of `o9`.

## Source correspondence

* `main.tex` (`arXiv:2502.19031v1`), Section 1.1 (lines 125–169):
  monomial-curve configuration $A' = [51,52,53,54,55,56]$, `countMarkov A' = 24300`,
  `randomMarkov A'` $15$-move minimal Markov basis, $4$-element `toricIndispensableSet A'`, and
  $33$-element `toricUniversalMarkov A'` (`o9`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

section Example51to56

/-- The $1 \times 6$ monomial-curve configuration matrix
$A' = \begin{pmatrix} 51 & 52 & 53 & 54 & 55 & 56 \end{pmatrix}$. -/
def matrix51to56 : Matrix (Fin 1) (Fin 6) ℤ :=
  Matrix.of fun _ ↦ ![51, 52, 53, 54, 55, 56]

/-- Explicit unfolding of `matrix51to56`. -/
theorem matrix51to56_def : matrix51to56 = Matrix.of fun _ ↦ ![51, 52, 53, 54, 55, 56] := by
  rfl

/-- Entry evaluation of `matrix51to56`. -/
@[simp, grind =]
theorem matrix51to56_apply (i : Fin 1) (j : Fin 6) :
    matrix51to56 i j = (![51, 52, 53, 54, 55, 56] : Fin 6 → ℤ) j := by
  rfl

/-- `matrix51to56` is a configuration matrix ($\ker(A') \cap \mathbb{N}^6 = \{0\}$). -/
theorem isConfigMatrix_matrix51to56 : IsConfigMatrix matrix51to56 :=
  isConfigMatrix_of_pos_oneRow (fun j ↦ matrix51to56_apply 0 j) fun j ↦ by
    fin_cases j <;> decide

private lemma deg6_eval (u : Fin 6 →₀ ℕ) :
    (∑ j : Fin 6, (![51, 52, 53, 54, 55, 56] : Fin 6 → ℤ) j * (u j : ℤ)) =
      51 * (u 0 : ℤ) + 52 * (u 1 : ℤ) + 53 * (u 2 : ℤ) + 54 * (u 3 : ℤ) +
        55 * (u 4 : ℤ) + 56 * (u 5 : ℤ) := by
  rw [Fin.sum_univ_six]; rfl

private lemma mem_fiberFinset_matrix51to56_iff {d : ℤ} {u : Fin 6 →₀ ℕ} :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ d) ↔
      51 * (u 0 : ℤ) + 52 * (u 1 : ℤ) + 53 * (u 2 : ℤ) + 54 * (u 3 : ℤ) +
        55 * (u 4 : ℤ) + 56 * (u 5 : ℤ) = d := by
  rw [mem_fiberFinset_oneRow_iff isConfigMatrix_matrix51to56 (fun j ↦ matrix51to56_apply 0 j),
    deg6_eval]

/-- The $15$-move sample minimal Markov basis for `matrix51to56` returned by `randomMarkov A'`. -/
def sampleMoves51to56 : Finset (Fin 6 → ℤ) :=
  {![8, 4, 0, 0, 0, -11],
   ![-1, 2, -1, 0, 0, 0],
   ![-1, 1, 1, -1, 0, 0],
   ![-1, 0, 2, 0, -1, 0],
   ![-1, 1, 0, 1, -1, 0],
   ![0, -1, 1, 1, -1, 0],
   ![-1, 1, 0, 0, 1, -1],
   ![0, 0, -1, 2, -1, 0],
   ![0, -1, 0, 2, 0, -1],
   ![0, 0, -1, 1, 1, -1],
   ![0, 0, 0, -1, 2, -1],
   ![12, 0, -1, 0, -1, -9],
   ![11, 1, 0, -1, -1, -9],
   ![11, 0, 1, -1, 0, -10],
   ![9, 3, 0, 0, -1, -10]}

/-- Explicit unfolding of `sampleMoves51to56`. -/
theorem sampleMoves51to56_def : sampleMoves51to56 =
    {![8, 4, 0, 0, 0, -11], ![-1, 2, -1, 0, 0, 0], ![-1, 1, 1, -1, 0, 0],
     ![-1, 0, 2, 0, -1, 0], ![-1, 1, 0, 1, -1, 0], ![0, -1, 1, 1, -1, 0],
     ![-1, 1, 0, 0, 1, -1], ![0, 0, -1, 2, -1, 0], ![0, -1, 0, 2, 0, -1],
     ![0, 0, -1, 1, 1, -1], ![0, 0, 0, -1, 2, -1], ![12, 0, -1, 0, -1, -9],
     ![11, 1, 0, -1, -1, -9], ![11, 0, 1, -1, 0, -10], ![9, 3, 0, 0, -1, -10]} := by
  rfl

/-- The $15$-element move-pair set corresponding to `sampleMoves51to56`. -/
noncomputable def sampleBasis51to56 : Set (Sym2 (Fin 6 →₀ ℕ)) :=
  moveToPair '' (sampleMoves51to56 : Set (Fin 6 → ℤ))

private lemma spec_51to56 :
    (sampleMoves51to56 : Set (Fin 6 → ℤ)) ⊆ intKer matrix51to56 ∧
      (0 : Fin 6 → ℤ) ∉ (sampleMoves51to56 : Set (Fin 6 → ℤ)) ∧
      sampleMoves51to56.card = 15 :=
  oneRow_moves_spec (fun j ↦ matrix51to56_apply 0 j) sampleMoves51to56 15 (by decide)

private def sumVec6 (u : Fin 6 →₀ ℕ) : ℕ :=
  u 0 + u 1 + u 2 + u 3 + u 4 + u 5

private def excVec6 (u : Fin 6 →₀ ℕ) : ℕ :=
  u 1 + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5

private def isQuadNF51to56 (u : Fin 6 →₀ ℕ) : Prop :=
  u 1 + u 2 + u 3 + u 4 ≤ 1

private def isNF51to56 (u : Fin 6 →₀ ℕ) : Prop :=
  isQuadNF51to56 u ∧ excVec6 u ≤ 50

private lemma quadNF_unique {u v : Fin 6 →₀ ℕ} (hu : isQuadNF51to56 u) (hv : isQuadNF51to56 v)
    (hs : sumVec6 u = sumVec6 v) (he : excVec6 u = excVec6 v) : u = v := by
  dsimp [isQuadNF51to56, sumVec6, excVec6] at hu hv hs he
  have hmod : u 1 + 2 * u 2 + 3 * u 3 + 4 * u 4 = v 1 + 2 * v 2 + 3 * v 3 + 4 * v 4 ∧
      u 5 = v 5 := by
    omega
  have h14 : u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4 := by
    have ha1 : u 1 + u 2 + u 3 + u 4 = 0 ∨ u 1 + u 2 + u 3 + u 4 = 1 := by omega
    have hb1 : v 1 + v 2 + v 3 + v 4 = 0 ∨ v 1 + v 2 + v 3 + v 4 = 1 := by omega
    omega
  ext j; fin_cases j <;> dsimp <;> omega

private lemma reach_add6 (w : Fin 6 →₀ ℕ) (a b c d e f : ℤ)
    (hm : ![a, b, c, d, e, f] ∈ sampleMoves51to56)
    (h0 : 0 ≤ (w 0 : ℤ) + a) (h1 : 0 ≤ (w 1 : ℤ) + b) (h2 : 0 ≤ (w 2 : ℤ) + c)
    (h3 : 0 ≤ (w 3 : ℤ) + d) (h4 : 0 ≤ (w 4 : ℤ) + e) (h5 : 0 ≤ (w 5 : ℤ) + f) :
    ∃ w' : Fin 6 →₀ ℕ,
      FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) w w' ∧
        (w' 0 : ℤ) = w 0 + a ∧ (w' 1 : ℤ) = w 1 + b ∧ (w' 2 : ℤ) = w 2 + c ∧
        (w' 3 : ℤ) = w 3 + d ∧ (w' 4 : ℤ) = w 4 + e ∧ (w' 5 : ℤ) = w 5 + f := by
  refine ⟨stepAdd w ![a, b, c, d, e, f],
    fiberReach_stepAdd spec_51to56.1 hm fun j ↦ by fin_cases j <;> assumption, ?_⟩
  exact ⟨by change (((w 0 : ℤ) + a).toNat : ℤ) = _; omega,
    by change (((w 1 : ℤ) + b).toNat : ℤ) = _; omega,
    by change (((w 2 : ℤ) + c).toNat : ℤ) = _; omega,
    by change (((w 3 : ℤ) + d).toNat : ℤ) = _; omega,
    by change (((w 4 : ℤ) + e).toNat : ℤ) = _; omega,
    by change (((w 5 : ℤ) + f).toNat : ℤ) = _; omega⟩

private lemma reach_sub6 (w : Fin 6 →₀ ℕ) (a b c d e f : ℤ)
    (hm : ![a, b, c, d, e, f] ∈ sampleMoves51to56)
    (h0 : 0 ≤ (w 0 : ℤ) - a) (h1 : 0 ≤ (w 1 : ℤ) - b) (h2 : 0 ≤ (w 2 : ℤ) - c)
    (h3 : 0 ≤ (w 3 : ℤ) - d) (h4 : 0 ≤ (w 4 : ℤ) - e) (h5 : 0 ≤ (w 5 : ℤ) - f) :
    ∃ w' : Fin 6 →₀ ℕ,
      FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) w w' ∧
        (w' 0 : ℤ) = w 0 - a ∧ (w' 1 : ℤ) = w 1 - b ∧ (w' 2 : ℤ) = w 2 - c ∧
        (w' 3 : ℤ) = w 3 - d ∧ (w' 4 : ℤ) = w 4 - e ∧ (w' 5 : ℤ) = w 5 - f := by
  refine ⟨stepAdd w (-![a, b, c, d, e, f]),
    fiberReach_stepSub spec_51to56.1 hm fun j ↦ by fin_cases j <;> assumption, ?_⟩
  exact ⟨by change (((w 0 : ℤ) + -a).toNat : ℤ) = _; omega,
    by change (((w 1 : ℤ) + -b).toNat : ℤ) = _; omega,
    by change (((w 2 : ℤ) + -c).toNat : ℤ) = _; omega,
    by change (((w 3 : ℤ) + -d).toNat : ℤ) = _; omega,
    by change (((w 4 : ℤ) + -e).toNat : ℤ) = _; omega,
    by change (((w 5 : ℤ) + -f).toNat : ℤ) = _; omega⟩

private lemma quadNF_reach (u : Fin 6 →₀ ℕ) :
    ∃ v : Fin 6 →₀ ℕ, isQuadNF51to56 v ∧ sumVec6 v = sumVec6 u ∧ excVec6 v = excVec6 u ∧
      FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) u v := by
  suffices ∀ m : ℕ, ∀ w : Fin 6 →₀ ℕ, w 1 + w 2 + w 3 + w 4 = m →
      ∃ v : Fin 6 →₀ ℕ, isQuadNF51to56 v ∧ sumVec6 v = sumVec6 w ∧ excVec6 v = excVec6 w ∧
        FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) w v from
    this (u 1 + u 2 + u 3 + u 4) u rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro w hm
    by_cases hA : 2 ≤ w 1 + w 2 + w 3 + w 4
    · have hcase : 2 ≤ w 1 ∨ (1 ≤ w 1 ∧ 1 ≤ w 2) ∨ (1 ≤ w 1 ∧ 1 ≤ w 3) ∨
          (1 ≤ w 1 ∧ 1 ≤ w 4) ∨ 2 ≤ w 2 ∨ (1 ≤ w 2 ∧ 1 ≤ w 3) ∨ (1 ≤ w 2 ∧ 1 ≤ w 4) ∨
          2 ≤ w 3 ∨ (1 ≤ w 3 ∧ 1 ≤ w 4) ∨ 2 ≤ w 4 := by omega
      rcases hcase with h | h | h | h | h | h | h | h | h | h
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w (-1) 2 (-1) 0 0 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w (-1) 1 1 (-1) 0 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w (-1) 1 0 1 (-1) 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w (-1) 1 0 0 1 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w (-1) 0 2 0 (-1) 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w₁, hr₁, a0, a1, a2, a3, a4, a5⟩ := reach_sub6 w 0 (-1) 1 1 (-1) 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨w₂, hr₂, b0, b1, b2, b3, b4, b5⟩ := reach_sub6 w₁ (-1) 1 0 0 1 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w₂ 1 + w₂ 2 + w₂ 3 + w₂ 4) (by omega) w₂ rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr₁.trans (hr₂.trans hr')⟩
      · obtain ⟨w₁, hr₁, a0, a1, a2, a3, a4, a5⟩ := reach_add6 w 0 0 (-1) 2 (-1) 0
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨w₂, hr₂, b0, b1, b2, b3, b4, b5⟩ := reach_sub6 w₁ 0 (-1) 0 2 0 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w₂ 1 + w₂ 2 + w₂ 3 + w₂ 4) (by omega) w₂ rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr₁.trans (hr₂.trans hr')⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w 0 (-1) 0 2 0 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w 0 0 (-1) 1 1 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
      · obtain ⟨w', hr, h0, h1, h2, h3, h4, h5⟩ := reach_sub6 w 0 0 0 (-1) 2 (-1)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨v, hnf, hsv, hev, hr'⟩ := ih (w' 1 + w' 2 + w' 3 + w' 4) (by omega) w' rfl
        exact ⟨v, hnf, hsv.trans (by dsimp [sumVec6]; omega), hev.trans (by dsimp [excVec6]; omega),
          hr.trans hr'⟩
    · exact ⟨w, by unfold isQuadNF51to56; omega, rfl, rfl, .refl w⟩

private lemma same_sum_exc_reach {u v : Fin 6 →₀ ℕ} (hs : sumVec6 u = sumVec6 v)
    (he : excVec6 u = excVec6 v) :
    FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) u v := by
  obtain ⟨u', hu', hsu, heu, hru⟩ := quadNF_reach u
  obtain ⟨v', hv', hsv, hev, hrv⟩ := quadNF_reach v
  have huv : u' = v' := quadNF_unique hu' hv' (hsu.trans (hs.trans hsv.symm))
    (heu.trans (he.trans hev.symm))
  subst huv
  exact hru.trans hrv.symm

private lemma normalForm_reach_matrix51to56 (u : Fin 6 →₀ ℕ) :
    ∃ v : Fin 6 →₀ ℕ, isNF51to56 v ∧
      FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) u v := by
  suffices ∀ s : ℕ, ∀ w : Fin 6 →₀ ℕ, excVec6 w = s →
      ∃ v : Fin 6 →₀ ℕ, isNF51to56 v ∧
        FiberReach matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) w v from
    this (excVec6 u) u rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro w hs
    by_cases h50 : excVec6 w ≤ 50
    · obtain ⟨v, hvq, _, hev, hr⟩ := quadNF_reach w
      exact ⟨v, ⟨hvq, hev ▸ h50⟩, hr⟩
    · have hsum_ge : 11 ≤ sumVec6 w := by
        have hle : excVec6 w ≤ 5 * sumVec6 w := by dsimp [excVec6, sumVec6]; omega
        omega
      by_cases h55 : 55 ≤ excVec6 w
      · obtain ⟨w', hwq, hsw, hew, hr₁⟩ := quadNF_reach w
        have h14 : w' 1 + w' 2 + w' 3 + w' 4 ≤ 1 := hwq
        have he55 : 55 ≤ excVec6 w' := by omega
        have hw5 : 11 ≤ w' 5 := by dsimp [excVec6] at he55; omega
        obtain ⟨w'', hr₂, a0, a1, a2, a3, a4, a5⟩ := reach_add6 w' 8 4 0 0 0 (-11)
          (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        have hex : excVec6 w'' < s := by
          rw [← hs, ← hew]; dsimp [excVec6]; omega
        obtain ⟨v, hnf, hr₃⟩ := ih (excVec6 w'') hex w'' rfl
        exact ⟨v, hnf, hr₁.trans (hr₂.trans hr₃)⟩
      · have hcase : excVec6 w = 51 ∨ excVec6 w = 52 ∨ excVec6 w = 53 ∨ excVec6 w = 54 := by omega
        rcases hcase with h51 | h52 | h53 | h54
        · let p : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![sumVec6 w - 11, 0, 1, 0, 1, 9]
          have hp0 : p 0 = sumVec6 w - 11 := rfl
          have hp1 : p 1 = 0 := rfl
          have hp2 : p 2 = 1 := rfl
          have hp3 : p 3 = 0 := rfl
          have hp4 : p 4 = 1 := rfl
          have hp5 : p 5 = 9 := rfl
          have hsp : sumVec6 p = sumVec6 w := by change p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = _; omega
          have hep : excVec6 p = excVec6 w := by
            change p 1 + 2 * p 2 + 3 * p 3 + 4 * p 4 + 5 * p 5 = _; omega
          have hr₁ := same_sum_exc_reach hsp.symm hep.symm
          obtain ⟨p', hr₂, a0, a1, a2, a3, a4, a5⟩ := reach_add6 p 12 0 (-1) 0 (-1) (-9)
            (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have hex : excVec6 p' < s := by
            dsimp [excVec6]; omega
          obtain ⟨v, hnf, hr₃⟩ := ih (excVec6 p') hex p' rfl
          exact ⟨v, hnf, hr₁.trans (hr₂.trans hr₃)⟩
        · let p : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![sumVec6 w - 11, 0, 0, 1, 1, 9]
          have hp0 : p 0 = sumVec6 w - 11 := rfl
          have hp1 : p 1 = 0 := rfl
          have hp2 : p 2 = 0 := rfl
          have hp3 : p 3 = 1 := rfl
          have hp4 : p 4 = 1 := rfl
          have hp5 : p 5 = 9 := rfl
          have hsp : sumVec6 p = sumVec6 w := by change p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = _; omega
          have hep : excVec6 p = excVec6 w := by
            change p 1 + 2 * p 2 + 3 * p 3 + 4 * p 4 + 5 * p 5 = _; omega
          have hr₁ := same_sum_exc_reach hsp.symm hep.symm
          obtain ⟨p', hr₂, a0, a1, a2, a3, a4, a5⟩ := reach_add6 p 11 1 0 (-1) (-1) (-9)
            (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have hex : excVec6 p' < s := by
            dsimp [excVec6]; omega
          obtain ⟨v, hnf, hr₃⟩ := ih (excVec6 p') hex p' rfl
          exact ⟨v, hnf, hr₁.trans (hr₂.trans hr₃)⟩
        · let p : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![sumVec6 w - 11, 0, 0, 1, 0, 10]
          have hp0 : p 0 = sumVec6 w - 11 := rfl
          have hp1 : p 1 = 0 := rfl
          have hp2 : p 2 = 0 := rfl
          have hp3 : p 3 = 1 := rfl
          have hp4 : p 4 = 0 := rfl
          have hp5 : p 5 = 10 := rfl
          have hsp : sumVec6 p = sumVec6 w := by change p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = _; omega
          have hep : excVec6 p = excVec6 w := by
            change p 1 + 2 * p 2 + 3 * p 3 + 4 * p 4 + 5 * p 5 = _; omega
          have hr₁ := same_sum_exc_reach hsp.symm hep.symm
          obtain ⟨p', hr₂, a0, a1, a2, a3, a4, a5⟩ := reach_add6 p 11 0 1 (-1) 0 (-10)
            (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have hex : excVec6 p' < s := by
            dsimp [excVec6]; omega
          obtain ⟨v, hnf, hr₃⟩ := ih (excVec6 p') hex p' rfl
          exact ⟨v, hnf, hr₁.trans (hr₂.trans hr₃)⟩
        · let p : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![sumVec6 w - 11, 0, 0, 0, 1, 10]
          have hp0 : p 0 = sumVec6 w - 11 := rfl
          have hp1 : p 1 = 0 := rfl
          have hp2 : p 2 = 0 := rfl
          have hp3 : p 3 = 0 := rfl
          have hp4 : p 4 = 1 := rfl
          have hp5 : p 5 = 10 := rfl
          have hsp : sumVec6 p = sumVec6 w := by change p 0 + p 1 + p 2 + p 3 + p 4 + p 5 = _; omega
          have hep : excVec6 p = excVec6 w := by
            change p 1 + 2 * p 2 + 3 * p 3 + 4 * p 4 + 5 * p 5 = _; omega
          have hr₁ := same_sum_exc_reach hsp.symm hep.symm
          obtain ⟨p', hr₂, a0, a1, a2, a3, a4, a5⟩ := reach_add6 p 9 3 0 0 (-1) (-10)
            (by simp [sampleMoves51to56]) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
          have hex : excVec6 p' < s := by
            dsimp [excVec6]; omega
          obtain ⟨v, hnf, hr₃⟩ := ih (excVec6 p') hex p' rfl
          exact ⟨v, hnf, hr₁.trans (hr₂.trans hr₃)⟩

private lemma conn_51to56 :
    ∀ t ∈ affineSemigroup matrix51to56,
      (moveGraph matrix51to56 (sampleMoves51to56 : Set (Fin 6 → ℤ)) t).Connected := by
  refine moveGraph_connected_of_normalForm normalForm_reach_matrix51to56 ?_
  intro u v hu hv hdeg
  have h0 : ∑ j : Fin 6, (![51, 52, 53, 54, 55, 56] : Fin 6 → ℤ) j * (u j : ℤ) =
      ∑ j : Fin 6, (![51, 52, 53, 54, 55, 56] : Fin 6 → ℤ) j * (v j : ℤ) := by
    have := congr_fun hdeg 0
    rwa [configMul_oneRow_eq (fun j ↦ matrix51to56_apply 0 j),
      configMul_oneRow_eq (fun j ↦ matrix51to56_apply 0 j)] at this
  rw [deg6_eval, deg6_eval] at h0
  rcases hu with ⟨huq, hue⟩
  rcases hv with ⟨hvq, hve⟩
  have h51 : 51 * ((sumVec6 u : ℤ) - sumVec6 v) = (excVec6 v : ℤ) - excVec6 u := by
    dsimp [sumVec6, excVec6] at hue hve ⊢
    linarith
  have hzero : (sumVec6 u : ℤ) - sumVec6 v = 0 := by
    by_contra hnz
    have hcases : (sumVec6 u : ℤ) - sumVec6 v ≤ -1 ∨ 1 ≤ (sumVec6 u : ℤ) - sumVec6 v := by omega
    rcases hcases with hle | hge <;> omega
  have hse : sumVec6 u = sumVec6 v ∧ excVec6 u = excVec6 v := ⟨by omega, by omega⟩
  exact quadNF_unique huq hvq hse.1 hse.2

private lemma deg_eq_two_of_range {u : Fin 6 →₀ ℕ} {d : ℤ} (hd0 : 104 ≤ d) (hd1 : d ≤ 110)
    (h : 51 * (u 0 : ℤ) + 52 * (u 1 : ℤ) + 53 * (u 2 : ℤ) + 54 * (u 3 : ℤ) +
      55 * (u 4 : ℤ) + 56 * (u 5 : ℤ) = d) :
    u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 2 ∧
      (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = d - 102 := by
  have hsum : 51 * ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 : ℕ) : ℤ) ≤ d ∧
      d ≤ 56 * ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 : ℕ) : ℤ) := by
    push_cast; omega
  have hs2 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 2 := by omega
  refine ⟨hs2, ?_⟩
  have h0 : (u 0 : ℤ) + u 1 + u 2 + u 3 + u 4 + u 5 = 2 := by exact_mod_cast hs2
  linarith

private lemma deg_two_sols {u : Fin 6 →₀ ℕ} {d : ℤ} (hd0 : 104 ≤ d) (hd1 : d ≤ 110)
    (h : 51 * (u 0 : ℤ) + 52 * (u 1 : ℤ) + 53 * (u 2 : ℤ) + 54 * (u 3 : ℤ) +
      55 * (u 4 : ℤ) + 56 * (u 5 : ℤ) = d) :
    (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = d - 102 ∧
      u 0 = 2 - (u 1 + u 2 + u 3 + u 4 + u 5) ∧ u 1 + u 2 + u 3 + u 4 + u 5 ≤ 2 := by
  obtain ⟨hs, he⟩ := deg_eq_two_of_range hd0 hd1 h
  exact ⟨he, by omega, by omega⟩

private lemma cov51to56_104 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 104) ↔
      (⇑u : Fin 6 → ℕ) = ![0, 2, 0, 0, 0, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![1, 0, 1, 0, 0, 0] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 := by omega
    have h4 : u 4 = 0 := by omega
    have h3 : u 3 = 0 := by omega
    have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
    rcases h2 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_105 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 105) ↔
      (⇑u : Fin 6 → ℕ) = ![0, 1, 1, 0, 0, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![1, 0, 0, 1, 0, 0] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 := by omega
    have h4 : u 4 = 0 := by omega
    have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
    rcases h3 with h3 | h3
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_106 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 106) ↔
      (⇑u : Fin 6 → ℕ) = ![1, 0, 0, 0, 1, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 1, 0, 1, 0, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 2, 0, 0, 0] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 := by omega
    have h4 : u 4 = 0 ∨ u 4 = 1 := by omega
    rcases h4 with h4 | h4
    · have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
      rcases h3 with h3 | h3
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_107 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 107) ↔
      (⇑u : Fin 6 → ℕ) = ![1, 0, 0, 0, 0, 1] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 1, 0, 0, 1, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 1, 1, 0, 0] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 ∨ u 5 = 1 := by omega
    rcases h5 with h5 | h5
    · have h4 : u 4 = 0 ∨ u 4 = 1 := by omega
      rcases h4 with h4 | h4
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_108 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 108) ↔
      (⇑u : Fin 6 → ℕ) = ![0, 1, 0, 0, 0, 1] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 1, 0, 1, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 0, 2, 0, 0] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 ∨ u 5 = 1 := by omega
    rcases h5 with h5 | h5
    · have h4 : u 4 = 0 ∨ u 4 = 1 := by omega
      rcases h4 with h4 | h4
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_109 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 109) ↔
      (⇑u : Fin 6 → ℕ) = ![0, 0, 0, 1, 1, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 1, 0, 0, 1] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨hs, he⟩ := deg_eq_two_of_range (by omega) (by omega) h
    have h5 : u 5 = 0 ∨ u 5 = 1 := by omega
    rcases h5 with h5 | h5
    · have h4 : u 4 = 1 := by omega
      have h3 : u 3 = 1 := by omega
      exact Or.inl (by omega)
    · have h4 : u 4 = 0 := by omega
      have h3 : u 3 = 0 := by omega
      have h2 : u 2 = 1 := by omega
      exact Or.inr (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_110 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 110) ↔
      (⇑u : Fin 6 → ℕ) = ![0, 0, 0, 0, 2, 0] ∨
      (⇑u : Fin 6 → ℕ) = ![0, 0, 0, 1, 0, 1] := by
  rw [mem_fiberFinset_matrix51to56_iff, vec6_eq_iff, vec6_eq_iff]
  constructor
  · intro h
    obtain ⟨he, h0, hle⟩ := deg_two_sols (by omega) (by omega) h
    have h5 : u 5 = 0 ∨ u 5 = 1 := by omega
    rcases h5 with h5 | h5
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private noncomputable def part51to56_104 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 104) 2 :=
  mkDiscrete2 isConfigMatrix_matrix51to56 (by decide) ![0, 2, 0, 0, 0, 0] ![1, 0, 1, 0, 0, 0]
    (by decide) cov51to56_104

private noncomputable def part51to56_105 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 105) 2 :=
  mkDiscrete2 isConfigMatrix_matrix51to56 (by decide) ![0, 1, 1, 0, 0, 0] ![1, 0, 0, 1, 0, 0]
    (by decide) cov51to56_105

private noncomputable def part51to56_106 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 106) 3 :=
  mkDiscrete3 isConfigMatrix_matrix51to56 (by decide)
    ![1, 0, 0, 0, 1, 0] ![0, 1, 0, 1, 0, 0] ![0, 0, 2, 0, 0, 0] (by decide) cov51to56_106

private noncomputable def part51to56_107 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 107) 3 :=
  mkDiscrete3 isConfigMatrix_matrix51to56 (by decide)
    ![1, 0, 0, 0, 0, 1] ![0, 1, 0, 0, 1, 0] ![0, 0, 1, 1, 0, 0] (by decide) cov51to56_107

private noncomputable def part51to56_108 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 108) 3 :=
  mkDiscrete3 isConfigMatrix_matrix51to56 (by decide)
    ![0, 1, 0, 0, 0, 1] ![0, 0, 1, 0, 1, 0] ![0, 0, 0, 2, 0, 0] (by decide) cov51to56_108

private noncomputable def part51to56_109 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 109) 2 :=
  mkDiscrete2 isConfigMatrix_matrix51to56 (by decide) ![0, 0, 0, 1, 1, 0] ![0, 0, 1, 0, 0, 1]
    (by decide) cov51to56_109

private noncomputable def part51to56_110 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 110) 2 :=
  mkDiscrete2 isConfigMatrix_matrix51to56 (by decide) ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 1, 0, 1]
    (by decide) cov51to56_110

private lemma sum11_12_deg {u : Fin 6 →₀ ℕ} {d : ℤ} (hd0 : 612 ≤ d) (hd1 : d ≤ 616)
    (h : 51 * (u 0 : ℤ) + 52 * (u 1 : ℤ) + 53 * (u 2 : ℤ) + 54 * (u 3 : ℤ) +
      55 * (u 4 : ℤ) + 56 * (u 5 : ℤ) = d) :
    (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12 ∧
      (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = d - 612) ∨
    (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11 ∧
      5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 616 - d) := by
  have hbnd : 51 * ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 : ℕ) : ℤ) ≤ d ∧
      d ≤ 56 * ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 : ℕ) : ℤ) := by
    push_cast; omega
  have h11_12 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11 ∨
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12 := by omega
  rcases h11_12 with hs11 | hs12
  · right
    have hsZ : (u 0 : ℤ) + u 1 + u 2 + u 3 + u 4 + u 5 = 11 := by exact_mod_cast hs11
    exact ⟨hs11, by linarith⟩
  · left
    have hsZ : (u 0 : ℤ) + u 1 + u 2 + u 3 + u 4 + u 5 = 12 := by exact_mod_cast hs12
    exact ⟨hs12, by linarith⟩

private lemma part12_eq0 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12)
    (he : (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = 0) :
    u 0 = 12 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0 := by omega

private lemma part12_eq1 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12)
    (he : (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = 1) :
    u 0 = 11 ∧ u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0 := by omega

private lemma part12_eq2 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12)
    (he : (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = 2) :
    (u 0 = 11 ∧ u 1 = 0 ∧ u 2 = 1 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 10 ∧ u 1 = 2 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) := by
  have h5 : u 5 = 0 := by omega
  have h4 : u 4 = 0 := by omega
  have h3 : u 3 = 0 := by omega
  have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
  rcases h2 with h2 | h2
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private lemma part12_eq3 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12)
    (he : (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = 3) :
    (u 0 = 11 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 10 ∧ u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 9 ∧ u 1 = 3 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) := by
  have h5 : u 5 = 0 := by omega
  have h4 : u 4 = 0 := by omega
  have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
  rcases h3 with h3 | h3
  · have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private lemma part12_eq4 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 12)
    (he : (u 1 : ℤ) + 2 * u 2 + 3 * u 3 + 4 * u 4 + 5 * u 5 = 4) :
    (u 0 = 11 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 1 ∧ u 5 = 0) ∨
    (u 0 = 10 ∧ u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 10 ∧ u 1 = 0 ∧ u 2 = 2 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 9 ∧ u 1 = 2 ∧ u 2 = 1 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) ∨
    (u 0 = 8 ∧ u 1 = 4 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 0) := by
  have h5 : u 5 = 0 := by omega
  have h4 : u 4 = 0 ∨ u 4 = 1 := by omega
  rcases h4 with h4 | h4
  · have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
    rcases h3 with h3 | h3
    · have h2 : u 2 = 0 ∨ u 2 = 1 ∨ u 2 = 2 := by omega
      rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private lemma part11_eq0 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11)
    (he : 5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 0) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 11 := by omega

private lemma part11_eq1 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11)
    (he : 5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 1) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 1 ∧ u 5 = 10 := by omega

private lemma part11_eq2 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11)
    (he : 5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 2) :
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = 0 ∧ u 5 = 10) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 2 ∧ u 5 = 9) := by
  have h0 : u 0 = 0 := by omega
  have h1 : u 1 = 0 := by omega
  have h2 : u 2 = 0 := by omega
  have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
  rcases h3 with h3 | h3
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private lemma part11_eq3 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11)
    (he : 5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 3) :
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 10) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = 1 ∧ u 5 = 9) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 3 ∧ u 5 = 8) := by
  have h0 : u 0 = 0 := by omega
  have h1 : u 1 = 0 := by omega
  have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
  rcases h2 with h2 | h2
  · have h3 : u 3 = 0 ∨ u 3 = 1 := by omega
    rcases h3 with h3 | h3
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private lemma part11_eq4 {u : Fin 6 →₀ ℕ} (hs : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 = 11)
    (he : 5 * (u 0 : ℤ) + 4 * u 1 + 3 * u 2 + 2 * u 3 + u 4 = 4) :
    (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧ u 5 = 10) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1 ∧ u 3 = 0 ∧ u 4 = 1 ∧ u 5 = 9) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 2 ∧ u 4 = 0 ∧ u 5 = 9) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = 2 ∧ u 5 = 8) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 4 ∧ u 5 = 7) := by
  have h0 : u 0 = 0 := by omega
  have h1 : u 1 = 0 ∨ u 1 = 1 := by omega
  rcases h1 with h1 | h1
  · have h2 : u 2 = 0 ∨ u 2 = 1 := by omega
    rcases h2 with h2 | h2
    · have h3 : u 3 = 0 ∨ u 3 = 1 ∨ u 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private lemma cov51to56_612 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 612) ↔
      (⇑u : Fin 6 → ℕ) ∈ ({![12, 0, 0, 0, 0, 0]} : Finset _) ∨
      (⇑u : Fin 6 → ℕ) ∈ ({![0, 1, 0, 0, 0, 10], ![0, 0, 1, 0, 1, 9], ![0, 0, 0, 2, 0, 9],
        ![0, 0, 0, 1, 2, 8], ![0, 0, 0, 0, 4, 7]} : Finset _) := by
  rw [mem_fiberFinset_matrix51to56_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec6_eq_iff]
  constructor
  · intro h
    rcases sum11_12_deg (by omega) (by omega) h with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact Or.inl (part12_eq0 hs (by omega))
    · exact Or.inr (part11_eq4 hs (by omega))
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
      ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
      ⟨h0, h1, h2, h3, h4, h5⟩) <;> · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_613 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 613) ↔
      (⇑u : Fin 6 → ℕ) ∈ ({![11, 1, 0, 0, 0, 0]} : Finset _) ∨
      (⇑u : Fin 6 → ℕ) ∈ ({![0, 0, 1, 0, 0, 10], ![0, 0, 0, 1, 1, 9],
        ![0, 0, 0, 0, 3, 8]} : Finset _) := by
  rw [mem_fiberFinset_matrix51to56_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec6_eq_iff]
  constructor
  · intro h
    rcases sum11_12_deg (by omega) (by omega) h with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact Or.inl (part12_eq1 hs (by omega))
    · exact Or.inr (part11_eq3 hs (by omega))
  · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
      ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_614 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 614) ↔
      (⇑u : Fin 6 → ℕ) ∈ ({![11, 0, 1, 0, 0, 0], ![10, 2, 0, 0, 0, 0]} : Finset _) ∨
      (⇑u : Fin 6 → ℕ) ∈ ({![0, 0, 0, 1, 0, 10], ![0, 0, 0, 0, 2, 9]} : Finset _) := by
  rw [mem_fiberFinset_matrix51to56_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec6_eq_iff]
  constructor
  · intro h
    rcases sum11_12_deg (by omega) (by omega) h with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact Or.inl (part12_eq2 hs (by omega))
    · exact Or.inr (part11_eq2 hs (by omega))
  · rintro ((⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) |
      (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩)) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_615 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 615) ↔
      (⇑u : Fin 6 → ℕ) ∈ ({![11, 0, 0, 1, 0, 0], ![10, 1, 1, 0, 0, 0],
        ![9, 3, 0, 0, 0, 0]} : Finset _) ∨
      (⇑u : Fin 6 → ℕ) ∈ ({![0, 0, 0, 0, 1, 10]} : Finset _) := by
  rw [mem_fiberFinset_matrix51to56_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec6_eq_iff]
  constructor
  · intro h
    rcases sum11_12_deg (by omega) (by omega) h with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact Or.inl (part12_eq3 hs (by omega))
    · exact Or.inr (part11_eq1 hs (by omega))
  · rintro ((⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) |
      ⟨h0, h1, h2, h3, h4, h5⟩) <;> · rw [h0, h1, h2, h3, h4, h5]; norm_num

private lemma cov51to56_616 (u : Fin 6 →₀ ℕ) :
    u ∈ fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 616) ↔
      (⇑u : Fin 6 → ℕ) ∈ ({![11, 0, 0, 0, 1, 0], ![10, 1, 0, 1, 0, 0], ![10, 0, 2, 0, 0, 0],
        ![9, 2, 1, 0, 0, 0], ![8, 4, 0, 0, 0, 0]} : Finset _) ∨
      (⇑u : Fin 6 → ℕ) ∈ ({![0, 0, 0, 0, 0, 11]} : Finset _) := by
  rw [mem_fiberFinset_matrix51to56_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, vec6_eq_iff]
  constructor
  · intro h
    rcases sum11_12_deg (by omega) (by omega) h with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact Or.inl (part12_eq4 hs (by omega))
    · exact Or.inr (part11_eq0 hs (by omega))
  · rintro ((⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
      ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩) | ⟨h0, h1, h2, h3, h4, h5⟩) <;>
      · rw [h0, h1, h2, h3, h4, h5]; norm_num

private noncomputable def part51to56_612 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 612) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix51to56 (by decide)
    {![12, 0, 0, 0, 0, 0]}
    {![0, 1, 0, 0, 0, 10], ![0, 0, 1, 0, 1, 9], ![0, 0, 0, 2, 0, 9],
     ![0, 0, 0, 1, 2, 8], ![0, 0, 0, 0, 4, 7]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_612

private noncomputable def part51to56_613 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 613) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix51to56 (by decide)
    {![11, 1, 0, 0, 0, 0]}
    {![0, 0, 1, 0, 0, 10], ![0, 0, 0, 1, 1, 9], ![0, 0, 0, 0, 3, 8]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_613

private noncomputable def part51to56_614 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 614) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 1, 0, 0, 0], ![10, 2, 0, 0, 0, 0]}
    {![0, 0, 0, 1, 0, 10], ![0, 0, 0, 0, 2, 9]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_614

private noncomputable def part51to56_615 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 615) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 0, 1, 0, 0], ![10, 1, 1, 0, 0, 0], ![9, 3, 0, 0, 0, 0]}
    {![0, 0, 0, 0, 1, 10]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_615

private noncomputable def part51to56_616 :
    FiberPartition isConfigMatrix_matrix51to56 (fun _ ↦ 616) 2 :=
  fiberPartitionTwoParts isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 0, 0, 1, 0], ![10, 1, 0, 1, 0, 0], ![10, 0, 2, 0, 0, 0],
     ![9, 2, 1, 0, 0, 0], ![8, 4, 0, 0, 0, 0]}
    {![0, 0, 0, 0, 0, 11]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_616

private def genList51to56 : List ℤ :=
  [104, 105, 106, 107, 108, 109, 110, 612, 613, 614, 615, 616]

private lemma genFibers51to56_eq_map :
    ({fun _ ↦ 104, fun _ ↦ 105, fun _ ↦ 106, fun _ ↦ 107, fun _ ↦ 108, fun _ ↦ 109,
      fun _ ↦ 110, fun _ ↦ 612, fun _ ↦ 613, fun _ ↦ 614, fun _ ↦ 615,
      fun _ ↦ 616} : Finset (Fin 1 → ℤ)) =
      genList51to56.toFinset.map constFin1Emb := by
  ext t
  simp [genList51to56, fin1_fun_eq_iff]

/-- The $12$ generating fibers of `matrix51to56` are exact $A'$-degrees
$\{104, 105, 106, 107, 108, 109, 110, 612, 613, 614, 615, 616\}$. -/
theorem generatingFiberFinset_matrix51to56 :
    generatingFiberFinset isConfigMatrix_matrix51to56 =
      {fun _ ↦ 104, fun _ ↦ 105, fun _ ↦ 106, fun _ ↦ 107, fun _ ↦ 108, fun _ ↦ 109,
       fun _ ↦ 110, fun _ ↦ 612, fun _ ↦ 613, fun _ ↦ 614, fun _ ↦ 615, fun _ ↦ 616} := by
  apply Finset.Subset.antisymm
  · refine (generatingFiberFinset_subset_image_moveDeg isConfigMatrix_matrix51to56 conn_51to56
      |>.trans ?_)
    rw [image_moveDeg_oneRow_eq (fun j ↦ matrix51to56_apply 0 j), genFibers51to56_eq_map]
    have himg : (sampleMoves51to56.image
        fun z ↦ ∑ j : Fin 6, (![51, 52, 53, 54, 55, 56] : Fin 6 → ℤ) j * ((z j).toNat : ℤ)) =
        genList51to56.toFinset := by decide
    rw [himg]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact part51to56_104.mem_generatingFiberFinset (by decide)
    · exact part51to56_105.mem_generatingFiberFinset (by decide)
    · exact part51to56_106.mem_generatingFiberFinset (by decide)
    · exact part51to56_107.mem_generatingFiberFinset (by decide)
    · exact part51to56_108.mem_generatingFiberFinset (by decide)
    · exact part51to56_109.mem_generatingFiberFinset (by decide)
    · exact part51to56_110.mem_generatingFiberFinset (by decide)
    · exact part51to56_612.mem_generatingFiberFinset (by decide)
    · exact part51to56_613.mem_generatingFiberFinset (by decide)
    · exact part51to56_614.mem_generatingFiberFinset (by decide)
    · exact part51to56_615.mem_generatingFiberFinset (by decide)
    · exact part51to56_616.mem_generatingFiberFinset (by decide)

private lemma eval_51to56_104 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 104)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 104)).card = 2 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 104) = 1 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 104)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 104),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 104) c.1).card ^ 2) / 2 =
        1 := by
  have h := mkDiscrete2_eval isConfigMatrix_matrix51to56 (by decide)
    ![0, 2, 0, 0, 0, 0] ![1, 0, 1, 0, 0, 0] (by decide) cov51to56_104
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma eval_51to56_105 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 105)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 105)).card = 2 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 105) = 1 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 105)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 105),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 105) c.1).card ^ 2) / 2 =
        1 := by
  have h := mkDiscrete2_eval isConfigMatrix_matrix51to56 (by decide)
    ![0, 1, 1, 0, 0, 0] ![1, 0, 0, 1, 0, 0] (by decide) cov51to56_105
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma eval_51to56_106 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 106)) = 3 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 106)).card = 3 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 106) = 3 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 106)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 106),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 106) c.1).card ^ 2) / 2 =
        3 :=
  mkDiscrete3_eval isConfigMatrix_matrix51to56 (by decide)
    ![1, 0, 0, 0, 1, 0] ![0, 1, 0, 1, 0, 0] ![0, 0, 2, 0, 0, 0] (by decide) cov51to56_106

private lemma eval_51to56_107 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 107)) = 3 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 107)).card = 3 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 107) = 3 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 107)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 107),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 107) c.1).card ^ 2) / 2 =
        3 :=
  mkDiscrete3_eval isConfigMatrix_matrix51to56 (by decide)
    ![1, 0, 0, 0, 0, 1] ![0, 1, 0, 0, 1, 0] ![0, 0, 1, 1, 0, 0] (by decide) cov51to56_107

private lemma eval_51to56_108 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 108)) = 3 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 108)).card = 3 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 108) = 3 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 108)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 108),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 108) c.1).card ^ 2) / 2 =
        3 :=
  mkDiscrete3_eval isConfigMatrix_matrix51to56 (by decide)
    ![0, 1, 0, 0, 0, 1] ![0, 0, 1, 0, 1, 0] ![0, 0, 0, 2, 0, 0] (by decide) cov51to56_108

private lemma eval_51to56_109 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 109)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 109)).card = 2 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 109) = 1 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 109)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 109),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 109) c.1).card ^ 2) / 2 =
        1 := by
  have h := mkDiscrete2_eval isConfigMatrix_matrix51to56 (by decide)
    ![0, 0, 0, 1, 1, 0] ![0, 0, 1, 0, 0, 1] (by decide) cov51to56_109
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma eval_51to56_110 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 110)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 110)).card = 2 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 110) = 1 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 110)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 110),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 110) c.1).card ^ 2) / 2 =
        1 := by
  have h := mkDiscrete2_eval isConfigMatrix_matrix51to56 (by decide)
    ![0, 0, 0, 0, 2, 0] ![0, 0, 0, 1, 0, 1] (by decide) cov51to56_110
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma eval_51to56_612 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 612)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 612)).card = 6 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 612) = 5 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 612)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 612),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 612) c.1).card ^ 2) / 2 =
        5 :=
  fiberPartitionTwoParts_eval isConfigMatrix_matrix51to56 (by decide)
    {![12, 0, 0, 0, 0, 0]}
    {![0, 1, 0, 0, 0, 10], ![0, 0, 1, 0, 1, 9], ![0, 0, 0, 2, 0, 9],
     ![0, 0, 0, 1, 2, 8], ![0, 0, 0, 0, 4, 7]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_612
    (c₀ := 1) (c₁ := 5) (by decide) (by decide)

private lemma eval_51to56_613 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 613)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 613)).card = 4 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 613) = 3 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 613)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 613),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 613) c.1).card ^ 2) / 2 =
        3 :=
  fiberPartitionTwoParts_eval isConfigMatrix_matrix51to56 (by decide)
    {![11, 1, 0, 0, 0, 0]}
    {![0, 0, 1, 0, 0, 10], ![0, 0, 0, 1, 1, 9], ![0, 0, 0, 0, 3, 8]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_613
    (c₀ := 1) (c₁ := 3) (by decide) (by decide)

private lemma eval_51to56_614 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 614)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 614)).card = 4 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 614) = 4 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 614)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 614),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 614) c.1).card ^ 2) / 2 =
        4 :=
  fiberPartitionTwoParts_eval isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 1, 0, 0, 0], ![10, 2, 0, 0, 0, 0]}
    {![0, 0, 0, 1, 0, 10], ![0, 0, 0, 0, 2, 9]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_614
    (c₀ := 2) (c₁ := 2) (by decide) (by decide)

private lemma eval_51to56_615 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 615)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 615)).card = 4 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 615) = 3 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 615)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 615),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 615) c.1).card ^ 2) / 2 =
        3 :=
  fiberPartitionTwoParts_eval isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 0, 1, 0, 0], ![10, 1, 1, 0, 0, 0], ![9, 3, 0, 0, 0, 0]}
    {![0, 0, 0, 0, 1, 10]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_615
    (c₀ := 3) (c₁ := 1) (by decide) (by decide)

private lemma eval_51to56_616 :
    Fintype.card (FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 616)) = 2 ∧
      (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 616)).card = 6 ∧
      fiberMarkovFactor isConfigMatrix_matrix51to56 (fun _ ↦ 616) = 5 ∧
      ((fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 616)).card ^ 2 -
          ∑ c : FiberComp isConfigMatrix_matrix51to56 (fun _ ↦ 616),
            (componentVertFinset isConfigMatrix_matrix51to56 (fun _ ↦ 616) c.1).card ^ 2) / 2 =
        5 :=
  fiberPartitionTwoParts_eval isConfigMatrix_matrix51to56 (by decide)
    {![11, 0, 0, 0, 1, 0], ![10, 1, 0, 1, 0, 0], ![10, 0, 2, 0, 0, 0],
     ![9, 2, 1, 0, 0, 0], ![8, 4, 0, 0, 0, 0]}
    {![0, 0, 0, 0, 0, 11]}
    (by simp) (by simp) 0 5 (by decide) (by decide) (by decide) cov51to56_616
    (c₀ := 5) (c₁ := 1) (by decide) (by decide)

/-- `matrix51to56` has exactly $24300$ minimal Markov bases (`countMarkov = 24300`). -/
theorem countMarkov_matrix51to56 : countMarkov isConfigMatrix_matrix51to56 = 24300 := by
  rw [countMarkov_def, generatingFiberFinset_matrix51to56, genFibers51to56_eq_map,
    prod_map_constFin1Emb (by decide)]
  simp only [genList51to56, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    eval_51to56_104.2.2.1, eval_51to56_105.2.2.1, eval_51to56_106.2.2.1,
    eval_51to56_107.2.2.1, eval_51to56_108.2.2.1, eval_51to56_109.2.2.1,
    eval_51to56_110.2.2.1, eval_51to56_612.2.2.1, eval_51to56_613.2.2.1,
    eval_51to56_614.2.2.1, eval_51to56_615.2.2.1, eval_51to56_616.2.2.1]
  norm_num

private lemma sum_degSlice_matrix51to56 :
    (∑ t ∈ generatingFiberFinset isConfigMatrix_matrix51to56,
      (Fintype.card (FiberComp isConfigMatrix_matrix51to56 t) - 1)) = 15 := by
  rw [generatingFiberFinset_matrix51to56, genFibers51to56_eq_map,
    sum_map_constFin1Emb (by decide)]
  simp only [genList51to56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    eval_51to56_104.1, eval_51to56_105.1, eval_51to56_106.1, eval_51to56_107.1,
    eval_51to56_108.1, eval_51to56_109.1, eval_51to56_110.1, eval_51to56_612.1,
    eval_51to56_613.1, eval_51to56_614.1, eval_51to56_615.1, eval_51to56_616.1]
  norm_num

/-- The $15$-move sample basis `sampleBasis51to56` is a minimal Markov basis of `matrix51to56`
over any nontrivial commutative ring `k`. -/
theorem isMinimalMarkovBasis_sampleBasis51to56 (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k matrix51to56 sampleBasis51to56 := by
  refine isMinimalMarkovBasis_of_isMarkovBasis_and_ncard isConfigMatrix_matrix51to56
    ((isMarkovBasis_image_moveToPair_iff spec_51to56.1 spec_51to56.2.1).mpr conn_51to56)
    (sampleMoves51to56.finite_toSet.image moveToPair) ?_
  rw [sum_degSlice_matrix51to56, ← spec_51to56.2.2]
  exact image_moveToPair_ncard_le sampleMoves51to56

/-- Explicit characterization of the $4$-element indispensable set of `matrix51to56`. -/
theorem indispensableSet_matrix51to56 (k : Type*) [CommRing k] [Nontrivial k] :
    indispensableSet k matrix51to56 =
      {moveToPair ![-1, 2, -1, 0, 0, 0], moveToPair ![-1, 1, 1, -1, 0, 0],
       moveToPair ![0, 0, -1, 1, 1, -1], moveToPair ![0, 0, 0, -1, 2, -1]} := by
  rw [indispensableSet_eq_toricIndispensableSet isConfigMatrix_matrix51to56]
  ext b
  simp only [mem_toricIndispensableSet_iff, generatingFiberFinset_matrix51to56, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h104 := mkDiscrete2_indisp_iff isConfigMatrix_matrix51to56 (d := 104)
    (z := ![-1, 2, -1, 0, 0, 0]) (by decide)
    (fun u ↦ (cov51to56_104 u).trans (by
      have e1 : ![0, 2, 0, 0, 0, 0] =
          (fun j : Fin 6 ↦ ((![-1, 2, -1, 0, 0, 0] : Fin 6 → ℤ) j).toNat) := by decide
      have e2 : ![1, 0, 1, 0, 0, 0] =
          (fun j : Fin 6 ↦ (-![-1, 2, -1, 0, 0, 0] j).toNat) := by decide
      rw [e1, e2])) b
  have h105 := mkDiscrete2_indisp_iff isConfigMatrix_matrix51to56 (d := 105)
    (z := ![-1, 1, 1, -1, 0, 0]) (by decide)
    (fun u ↦ (cov51to56_105 u).trans (by
      have e1 : ![0, 1, 1, 0, 0, 0] =
          (fun j : Fin 6 ↦ ((![-1, 1, 1, -1, 0, 0] : Fin 6 → ℤ) j).toNat) := by decide
      have e2 : ![1, 0, 0, 1, 0, 0] =
          (fun j : Fin 6 ↦ (-![-1, 1, 1, -1, 0, 0] j).toNat) := by decide
      rw [e1, e2])) b
  have h109 := mkDiscrete2_indisp_iff isConfigMatrix_matrix51to56 (d := 109)
    (z := ![0, 0, -1, 1, 1, -1]) (by decide)
    (fun u ↦ (cov51to56_109 u).trans (by
      have e1 : ![0, 0, 0, 1, 1, 0] =
          (fun j : Fin 6 ↦ ((![0, 0, -1, 1, 1, -1] : Fin 6 → ℤ) j).toNat) := by decide
      have e2 : ![0, 0, 1, 0, 0, 1] =
          (fun j : Fin 6 ↦ (-![0, 0, -1, 1, 1, -1] j).toNat) := by decide
      rw [e1, e2])) b
  have h110 := mkDiscrete2_indisp_iff isConfigMatrix_matrix51to56 (d := 110)
    (z := ![0, 0, 0, -1, 2, -1]) (by decide)
    (fun u ↦ (cov51to56_110 u).trans (by
      have e1 : ![0, 0, 0, 0, 2, 0] =
          (fun j : Fin 6 ↦ ((![0, 0, 0, -1, 2, -1] : Fin 6 → ℤ) j).toNat) := by decide
      have e2 : ![0, 0, 0, 1, 0, 1] =
          (fun j : Fin 6 ↦ (-![0, 0, 0, -1, 2, -1] j).toNat) := by decide
      rw [e1, e2])) b
  have hc106 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 106)).card = 3 :=
    eval_51to56_106.2.1
  have hc107 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 107)).card = 3 :=
    eval_51to56_107.2.1
  have hc108 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 108)).card = 3 :=
    eval_51to56_108.2.1
  have hc612 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 612)).card = 6 :=
    eval_51to56_612.2.1
  have hc613 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 613)).card = 4 :=
    eval_51to56_613.2.1
  have hc614 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 614)).card = 4 :=
    eval_51to56_614.2.1
  have hc615 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 615)).card = 4 :=
    eval_51to56_615.2.1
  have hc616 : (fiberFinset isConfigMatrix_matrix51to56 (fun _ ↦ 616)).card = 6 :=
    eval_51to56_616.2.1
  constructor
  · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl (h104.mp h)
    · exact Or.inr (Or.inl (h105.mp h))
    · rw [hc106] at h; exact absurd h.1 (by decide)
    · rw [hc107] at h; exact absurd h.1 (by decide)
    · rw [hc108] at h; exact absurd h.1 (by decide)
    · exact Or.inr (Or.inr (Or.inl (h109.mp h)))
    · exact Or.inr (Or.inr (Or.inr (h110.mp h)))
    · rw [hc612] at h; exact absurd h.1 (by decide)
    · rw [hc613] at h; exact absurd h.1 (by decide)
    · rw [hc614] at h; exact absurd h.1 (by decide)
    · rw [hc615] at h; exact absurd h.1 (by decide)
    · rw [hc616] at h; exact absurd h.1 (by decide)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, h104.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h105.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h109.mpr rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h110.mpr rfl⟩

/-- The indispensable set of `matrix51to56` has cardinality $4$. -/
theorem ncard_indispensableSet_matrix51to56 (k : Type*) [CommRing k] [Nontrivial k] :
    (indispensableSet k matrix51to56).ncard = 4 := by
  rw [indispensableSet_matrix51to56]
  exact ncard_four_moveToPair _ _ _ _ (by decide)

/-- The universal Markov basis finset of `matrix51to56` has cardinality $33$. -/
theorem card_universalMarkovFinset_matrix51to56 :
    (universalMarkovFinset isConfigMatrix_matrix51to56).card = 33 := by
  rw [card_universalMarkovFinset, generatingFiberFinset_matrix51to56, genFibers51to56_eq_map,
    sum_map_constFin1Emb (by decide)]
  simp only [genList51to56, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    eval_51to56_104.2.2.2, eval_51to56_105.2.2.2, eval_51to56_106.2.2.2,
    eval_51to56_107.2.2.2, eval_51to56_108.2.2.2, eval_51to56_109.2.2.2,
    eval_51to56_110.2.2.2, eval_51to56_612.2.2.2, eval_51to56_613.2.2.2,
    eval_51to56_614.2.2.2, eval_51to56_615.2.2.2, eval_51to56_616.2.2.2]
  norm_num

/-- Over any nontrivial commutative ring `k`, the universal Markov basis of `matrix51to56` has
cardinality $33$. -/
theorem ncard_universalMarkovBasis_matrix51to56 (k : Type*) [CommRing k] [Nontrivial k] :
    (universalMarkovBasis k matrix51to56).ncard = 33 := by
  rw [← coe_universalMarkovFinset_eq_universalMarkovBasis isConfigMatrix_matrix51to56,
    Set.ncard_coe_finset, card_universalMarkovFinset_matrix51to56]

private lemma moveToPair_mem_universalMarkovBasis_of_parts (k : Type*) [CommRing k] [Nontrivial k]
    {t : Fin 1 → ℤ} (P : FiberPartition isConfigMatrix_matrix51to56 t 2)
    {z : Fin 6 → ℤ} (hp : posPart z ∈ P.parts 0) (hn : negPart z ∈ P.parts 1) :
    moveToPair z ∈ universalMarkovBasis k matrix51to56 := by
  rw [universalMarkovBasis_eq_universalMarkovSet isConfigMatrix_matrix51to56,
    mem_universalMarkovSet_iff, moveToPair_def]
  exact ⟨t, P.mem_generatingFiberFinset (by decide),
    (isCrossCompPair_def isConfigMatrix_matrix51to56 _ t).mpr
      ⟨P.compEquiv 0, P.compEquiv 1, P.compEquiv.injective.ne (by decide),
       posPart z, (P.componentVertFinset_eq 0).symm ▸ hp,
       negPart z, (P.componentVertFinset_eq 1).symm ▸ hn, rfl⟩⟩

/-- Verification of the four explicitly displayed rows of `toricUniversalMarkov A'` (`o9`):
$(10,0,2,0,0,-11)$, $(8,4,0,0,0,-11)$, $(9,3,0,0,-1,-10)$, and $(11,0,0,1,-1,-10)$ all belong to
`universalMarkovBasis k matrix51to56`. -/
theorem sample_universal_moves_mem_matrix51to56 (k : Type*) [CommRing k] [Nontrivial k] :
    moveToPair ![10, 0, 2, 0, 0, -11] ∈ universalMarkovBasis k matrix51to56 ∧
      moveToPair ![8, 4, 0, 0, 0, -11] ∈ universalMarkovBasis k matrix51to56 ∧
      moveToPair ![9, 3, 0, 0, -1, -10] ∈ universalMarkovBasis k matrix51to56 ∧
      moveToPair ![11, 0, 0, 1, -1, -10] ∈ universalMarkovBasis k matrix51to56 := by
  refine ⟨moveToPair_mem_universalMarkovBasis_of_parts k part51to56_616 ?_ ?_,
    moveToPair_mem_universalMarkovBasis_of_parts k part51to56_616 ?_ ?_,
    moveToPair_mem_universalMarkovBasis_of_parts k part51to56_615 ?_ ?_,
    moveToPair_mem_universalMarkovBasis_of_parts k part51to56_615 ?_ ?_⟩ <;>
    · simp only [part51to56_615, part51to56_616, fiberPartitionTwoParts_parts_zero,
        fiberPartitionTwoParts_parts_one, mem_map_expEmb_iff, Finset.mem_insert,
        Finset.mem_singleton, vec6_eq_iff, posPart_apply, negPart_apply]
      decide

end Example51to56

end Papers.arxiv_2502_19031

end

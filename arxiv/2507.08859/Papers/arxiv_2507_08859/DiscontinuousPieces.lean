/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08859.CharacteristicReflections
public import Papers.arxiv_2507_08859.CurvilinearDomain
public import Papers.arxiv_2507_08859.PiecewiseGluing
public import Papers.arxiv_2507_08859.WaveParticular

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Recursive Discontinuous Pieces and Glued Profiles ($u_2$)

Formalization of the recursive construction of the discontinuous wave component $u_2$ in Section 4
of `arXiv:2507.08859v1` (Eqs. (34)–(42), pp. 7–8):

1. Parity predicates (`EvenNat`, `OddNat`) and the odd-index indicator (`oddIndicator`).
2. Recursive discontinuous pieces (`jumpPieceG`, `jumpPieceP`) and integration-constant-shifted
   pieces (`jumpTildePieceG`, `jumpTildePieceP`, line 411).
3. $C^2$ regularity of each piece, knot continuity, and boundary-ODE derivative jumps at interior
   knots.
4. Countably glued profiles (`jumpProfileG`, `jumpProfileP`) and discontinuous solution formulas
   (`discontinuousPart`, `discontinuousCell`, `discontinuousTildePart`).

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`, Section 4):
  Eqs. (34)–(42), pp. 7–8, lines 353–415.

## Formalization Notes

* Minor typographical notation in Section 4, Eqs. (37) and (42) (pp. 7–8, lines 369 and 394): the
  inner integrating factor exponent prints $l + a l_{i-1}$ where the outer lower limit is
  $l + a l_{j-1}$; `jumpPieceP` and `jumpTildePieceP` use `knotP a l γ (j + 1)` $= l + a l_j$
  throughout.
-/

public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Parity Predicates and Odd Indicator -/

section ParityIndicator

/-- Predicate selecting even natural numbers (`Even n`), corresponding to
$\mathrm{Even}[\mathbb{N} \cup \{0\}]$ in Section 4 (p. 7, line 354). -/
def EvenNat (n : ℕ) : Prop := Even n

/-- Predicate selecting odd natural numbers (`Odd n`), corresponding to
$\mathrm{Odd}[\mathbb{N}]$ in Section 4 (p. 7, line 356). -/
def OddNat (n : ℕ) : Prop := Odd n

/-- Indicator function $\chi_{\mathrm{Odd}}(j)$ of $\mathrm{Odd}[\mathbb{N}]$
(Section 4, Eq. (37), p. 7, line 373): equals `1` if `Odd j` and `0` otherwise. -/
noncomputable def oddIndicator (j : ℕ) : ℝ := if Odd j then 1 else 0

/-- Definitional unfolding of `EvenNat`. -/
theorem evenNat_def (n : ℕ) : EvenNat n ↔ Even n := by exact Iff.rfl

/-- Definitional unfolding of `OddNat`. -/
theorem oddNat_def (n : ℕ) : OddNat n ↔ Odd n := by exact Iff.rfl

/-- Definitional unfolding of `oddIndicator`. -/
theorem oddIndicator_def (j : ℕ) : oddIndicator j = if Odd j then 1 else 0 := by rfl

@[simp, grind =] theorem evenNat_iff (n : ℕ) : EvenNat n ↔ Even n := by exact Iff.rfl
@[simp, grind =] theorem oddNat_iff (n : ℕ) : OddNat n ↔ Odd n := by exact Iff.rfl

@[simp] theorem oddIndicator_of_odd {j : ℕ} (hj : Odd j) : oddIndicator j = 1 := by
  simp [oddIndicator_def, hj]

@[simp] theorem oddIndicator_of_even {j : ℕ} (hj : Even j) : oddIndicator j = 0 := by
  simp [oddIndicator_def, Nat.not_odd_iff_even.mpr hj]

theorem oddIndicator_zero : oddIndicator 0 = 0 := oddIndicator_of_even Even.zero
theorem oddIndicator_one : oddIndicator 1 = 1 := oddIndicator_of_odd odd_one

theorem oddIndicator_two_mul (k : ℕ) : oddIndicator (2 * k) = 0 :=
  oddIndicator_of_even (even_two_mul k)

@[simp] theorem oddIndicator_two_mul_add_one (k : ℕ) : oddIndicator (2 * k + 1) = 1 :=
  oddIndicator_of_odd ⟨k, rfl⟩

@[simp] theorem oddIndicator_two_mul_add_two (k : ℕ) : oddIndicator (2 * k + 2) = 0 :=
  oddIndicator_of_even ⟨k + 1, by ring⟩

end ParityIndicator

/-! ### 2. Recursive Discontinuous Pieces and Constant-Shift Invariance -/

section RecursivePieces

/-- Auxiliary mutual-recursion state `(g_*^{(n)}, p_*^{(n)})` for the discontinuous wave pieces
(Section 4, Eqs. (35)–(37)). -/
noncomputable def jumpPieceAux (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (0, 0)
  | n + 1 =>
    let prev := jumpPieceAux a l b γ C n; let z₀ := knotP a l γ (n + 1)
    (fun z ↦ -prev.2 (gammaPlus a γ (phiMinus a γ z)),
      boundaryOdeSol a b z₀ (prev.2 z₀)
        (derivWithin prev.2 (charIntervalP a l γ n) z₀ + a⁻¹ * C n * oddIndicator (n + 1))
        fun ξ ↦ -a ^ 2 * derivWithin (derivWithin prev.1 (charIntervalG a l γ n))
          (charIntervalG a l γ n) (2 * l - ξ) -
          b * derivWithin prev.1 (charIntervalG a l γ n) (2 * l - ξ))

/-- Backward-characteristic discontinuous piece $g_*^{(i)}$ (Section 4, Eqs. (35)–(36)). -/
noncomputable def jumpPieceG (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i : ℕ) : ℝ → ℝ :=
  (jumpPieceAux a l b γ C i).1

/-- Forward-characteristic discontinuous piece $p_*^{(j)}$ (Section 4, Eqs. (35), (37)). -/
noncomputable def jumpPieceP (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  (jumpPieceAux a l b γ C j).2

/-- Definitional unfolding of `jumpPieceG`. -/
theorem jumpPieceG_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i : ℕ) :
    jumpPieceG a l b γ C i = (jumpPieceAux a l b γ C i).1 := by rfl

/-- Definitional unfolding of `jumpPieceP`. -/
theorem jumpPieceP_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ) :
    jumpPieceP a l b γ C j = (jumpPieceAux a l b γ C j).2 := by rfl

@[simp, grind =] theorem jumpPieceG_zero (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (x : ℝ) :
    jumpPieceG a l b γ C 0 x = 0 := by rfl

@[simp, grind =] theorem jumpPieceP_zero (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (x : ℝ) :
    jumpPieceP a l b γ C 0 x = 0 := by rfl

/-- Recursive step for $g_*^{(i+1)}(z) = -p_*^{(i)}(\gamma_+(\Phi_-(z)))$ (Eq. (36)). -/
theorem jumpPieceG_succ (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    jumpPieceG a l b γ C (i + 1) z =
      -jumpPieceP a l b γ C i (gammaPlus a γ (phiMinus a γ z)) := by rfl

/-- Vanishing of the first reflected backward piece $g_*^{(1)} \equiv 0$. -/
@[simp] theorem jumpPieceG_one (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (z : ℝ) :
    jumpPieceG a l b γ C 1 z = 0 := by
  rw [jumpPieceG_succ, jumpPieceP_zero, neg_zero]

/-- Recursive step for $p_*^{(j+1)}$ via the right-boundary ODE solver (Eq. (37)). -/
theorem jumpPieceP_succ (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ) (z : ℝ) :
    jumpPieceP a l b γ C (j + 1) z = boundaryOdeSol a b (knotP a l γ (j + 1))
        (jumpPieceP a l b γ C j (knotP a l γ (j + 1)))
        (derivWithin (jumpPieceP a l b γ C j) (charIntervalP a l γ j) (knotP a l γ (j + 1)) +
          a⁻¹ * C j * oddIndicator (j + 1))
        (fun ξ ↦ -a ^ 2 * derivWithin (derivWithin (jumpPieceG a l b γ C j) (charIntervalG a l γ j))
            (charIntervalG a l γ j) (2 * l - ξ) -
          b * derivWithin (jumpPieceG a l b γ C j) (charIntervalG a l γ j) (2 * l - ξ)) z := by
  rfl

/-- Auxiliary mutual-recursion state $(\tilde{g}_*^{(n)}, \tilde{p}_*^{(n)})$ for the
integration-constant-shifted wave pieces (Section 4, Eqs. (39)–(42)). -/
noncomputable def jumpTildePieceAux (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ Ctilde, fun _ ↦ -Ctilde)
  | n + 1 =>
    let prev := jumpTildePieceAux a l b γ C Ctilde n; let z₀ := knotP a l γ (n + 1)
    (fun z ↦ -prev.2 (gammaPlus a γ (phiMinus a γ z)),
      boundaryOdeSol a b z₀ (prev.2 z₀)
        (derivWithin prev.2 (charIntervalP a l γ n) z₀ + a⁻¹ * C n * oddIndicator (n + 1))
        fun ξ ↦ -a ^ 2 * derivWithin (derivWithin prev.1 (charIntervalG a l γ n))
          (charIntervalG a l γ n) (2 * l - ξ) -
          b * derivWithin prev.1 (charIntervalG a l γ n) (2 * l - ξ))

/-- Integration-constant-shifted backward piece $\tilde{g}_*^{(i)}$ (Eqs. (39), (41)). -/
noncomputable def jumpTildePieceG (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (i : ℕ) : ℝ → ℝ := (jumpTildePieceAux a l b γ C Ctilde i).1

/-- Integration-constant-shifted forward piece $\tilde{p}_*^{(j)}$ (Eqs. (40), (42)). -/
noncomputable def jumpTildePieceP (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (j : ℕ) : ℝ → ℝ := (jumpTildePieceAux a l b γ C Ctilde j).2

/-- Definitional unfolding of `jumpTildePieceG`. -/
theorem jumpTildePieceG_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (i : ℕ) :
    jumpTildePieceG a l b γ C Ctilde i = (jumpTildePieceAux a l b γ C Ctilde i).1 := by rfl

/-- Definitional unfolding of `jumpTildePieceP`. -/
theorem jumpTildePieceP_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (j : ℕ) :
    jumpTildePieceP a l b γ C Ctilde j = (jumpTildePieceAux a l b γ C Ctilde j).2 := by rfl

@[simp, grind =] theorem jumpTildePieceG_zero (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (x : ℝ) : jumpTildePieceG a l b γ C Ctilde 0 x = Ctilde := by rfl

@[simp, grind =] theorem jumpTildePieceP_zero (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (x : ℝ) : jumpTildePieceP a l b γ C Ctilde 0 x = -Ctilde := by rfl

/-- Recursive step for $\tilde{g}_*^{(i+1)}(z) = -\tilde{p}_*^{(i)}(\gamma_+(\Phi_-(z)))$
(Eq. (41)). -/
theorem jumpTildePieceG_succ (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (i : ℕ) (z : ℝ) :
    jumpTildePieceG a l b γ C Ctilde (i + 1) z =
      -jumpTildePieceP a l b γ C Ctilde i (gammaPlus a γ (phiMinus a γ z)) := by rfl

/-- Recursive step for $\tilde{p}_*^{(j+1)}$ (Eq. (42)). -/
theorem jumpTildePieceP_succ (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (j : ℕ) (z : ℝ) :
    jumpTildePieceP a l b γ C Ctilde (j + 1) z = boundaryOdeSol a b (knotP a l γ (j + 1))
        (jumpTildePieceP a l b γ C Ctilde j (knotP a l γ (j + 1)))
        (derivWithin (jumpTildePieceP a l b γ C Ctilde j) (charIntervalP a l γ j)
          (knotP a l γ (j + 1)) + a⁻¹ * C j * oddIndicator (j + 1))
        (fun ξ ↦ -a ^ 2 * derivWithin
            (derivWithin (jumpTildePieceG a l b γ C Ctilde j) (charIntervalG a l γ j))
            (charIntervalG a l γ j) (2 * l - ξ) -
          b * derivWithin (jumpTildePieceG a l b γ C Ctilde j) (charIntervalG a l γ j)
            (2 * l - ξ)) z := by rfl

private lemma jumpTildePiece_shift_ind (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) :
    ∀ n : ℕ,
      (∀ z, jumpTildePieceG a l b γ C Ctilde n z = jumpPieceG a l b γ C n z + Ctilde) ∧
      (∀ z, jumpTildePieceP a l b γ C Ctilde n z = jumpPieceP a l b γ C n z - Ctilde)
  | 0 => ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨hg, hp⟩ := jumpTildePiece_shift_ind a l b γ C Ctilde n
    refine ⟨fun z ↦ by rw [jumpTildePieceG_succ, jumpPieceG_succ, hp]; ring, fun z ↦ ?_⟩
    rw [jumpTildePieceP_succ, jumpPieceP_succ, hp,
      show derivWithin (jumpTildePieceP a l b γ C Ctilde n) (charIntervalP a l γ n)
        (knotP a l γ (n + 1)) = derivWithin (jumpPieceP a l b γ C n) (charIntervalP a l γ n)
        (knotP a l γ (n + 1)) by rw [funext hp]; exact derivWithin_sub_const _,
      show derivWithin (jumpTildePieceG a l b γ C Ctilde n) (charIntervalG a l γ n) =
        derivWithin (jumpPieceG a l b γ C n) (charIntervalG a l γ n) by
        ext y; rw [funext hg]; exact derivWithin_add_const _]
    simpa only [sub_eq_add_neg] using boundaryOdeSol_shift_P₀ a b (knotP a l γ (n + 1))
      (jumpPieceP a l b γ C n (knotP a l γ (n + 1))) (-Ctilde) _ _ z

/-- Constant-shift identity $\tilde{g}_*^{(i)}(z) = g_*^{(i)}(z) + \tilde{C}_1$ (line 411). -/
theorem jumpTildePieceG_eq_add_const (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (i : ℕ) (z : ℝ) :
    jumpTildePieceG a l b γ C Ctilde i z = jumpPieceG a l b γ C i z + Ctilde :=
  (jumpTildePiece_shift_ind a l b γ C Ctilde i).1 z

/-- Constant-shift identity $\tilde{p}_*^{(j)}(z) = p_*^{(j)}(z) - \tilde{C}_1$ (line 411). -/
theorem jumpTildePieceP_eq_sub_const (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (j : ℕ) (z : ℝ) :
    jumpTildePieceP a l b γ C Ctilde j z = jumpPieceP a l b γ C j z - Ctilde :=
  (jumpTildePiece_shift_ind a l b γ C Ctilde j).2 z

end RecursivePieces

/-! ### 3. Piecewise $C^2$ Regularity, Knot Matching, and Derivative Jump Formulas -/

section PieceRegularityAndKnots

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- Continuity of the right-boundary ODE forcing term constructed from `g` on
`charIntervalP a l γ (j + 1)`. -/
theorem continuousOn_jumpPieceG_forcing (h : IsCurvilinearHalfStrip a l γ)
    (b : ℝ) {g : ℝ → ℝ} {j : ℕ} (hg : ContDiffOn ℝ 2 g (charIntervalG a l γ j)) :
    ContinuousOn (fun ξ ↦ -a ^ 2 * derivWithin (derivWithin g (charIntervalG a l γ j))
          (charIntervalG a l γ j) (2 * l - ξ) -
        b * derivWithin g (charIntervalG a l γ j) (2 * l - ξ))
      (charIntervalP a l γ (j + 1)) := by
  have hG1 := hg.derivWithin (uniqueDiffOn_charIntervalG h j) (m := 1) (by norm_num)
  have hG2 := (hG1.derivWithin (uniqueDiffOn_charIntervalG h j) (m := 0) le_rfl).continuousOn
  have hmap : MapsTo (fun ξ : ℝ ↦ 2 * l - ξ) (charIntervalP a l γ (j + 1))
      (charIntervalG a l γ j) := fun _ hξ ↦ two_mul_l_sub_mem_charIntervalG h hξ
  exact (continuousOn_const.mul (hG2.comp (by fun_prop) hmap)).sub
    (continuousOn_const.mul (hG1.continuousOn.comp (by fun_prop) hmap))

private lemma contDiffOn_two_jumpPiece_ind (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    ∀ n : ℕ, ContDiffOn ℝ 2 (jumpPieceG a l b γ C n) (charIntervalG a l γ n) ∧
      ContDiffOn ℝ 2 (jumpPieceP a l b γ C n) (charIntervalP a l γ n)
  | 0 => ⟨contDiffOn_const, contDiffOn_const⟩
  | n + 1 => by
    obtain ⟨hg_n, hp_n⟩ := contDiffOn_two_jumpPiece_ind h hγ2 b C n
    have hg_succ : ContDiffOn ℝ 2 (jumpPieceG a l b γ C (n + 1)) (charIntervalG a l γ (n + 1)) := by
      rw [funext (jumpPieceG_succ a l b γ C n)]
      exact (hp_n.comp ((hγ2.add (contDiffOn_const.mul contDiffOn_id)).comp
          ((contDiffOn_two_phiMinus h hγ2).mono fun _ hz ↦ nonpos_of_mem_charIntervalG_succ h hz)
          fun _ hz ↦ (rSeq_nonneg h n).trans (phiMinus_mem_Icc_rSeq h hz).1)
        fun _ hz ↦ gammaPlus_phiMinus_mem_charIntervalP h hz).neg
    have hfor := continuousOn_jumpPieceG_forcing h b hg_n
    rw [charIntervalP_def] at hfor
    have hp_succ : ContDiffOn ℝ 2 (jumpPieceP a l b γ C (n + 1)) (charIntervalP a l γ (n + 1)) := by
      rw [charIntervalP_def, funext (jumpPieceP_succ a l b γ C n)]
      exact contDiffOn_two_boundaryOdeSol (knotP_lt_succ h (n + 1)) h.a_pos.ne' hfor
    exact ⟨hg_succ, hp_succ⟩

/-- Twice continuous differentiability $g_*^{(i)} \in C^2(\mathrm{charIntervalG}_i)$ for all
$i \in \mathbb{N}$ (Section 4, p. 8, line 419). -/
theorem contDiffOn_two_jumpPieceG (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (i : ℕ) :
    ContDiffOn ℝ 2 (jumpPieceG a l b γ C i) (charIntervalG a l γ i) :=
  (contDiffOn_two_jumpPiece_ind h hγ2 b C i).1

/-- Twice continuous differentiability $p_*^{(j)} \in C^2(\mathrm{charIntervalP}_j)$ for all
$j \in \mathbb{N}$ (Section 4, p. 8, line 419). -/
theorem contDiffOn_two_jumpPieceP (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (j : ℕ) :
    ContDiffOn ℝ 2 (jumpPieceP a l b γ C j) (charIntervalP a l γ j) :=
  (contDiffOn_two_jumpPiece_ind h hγ2 b C j).2

/-- Knot continuity $p_*^{(j+1)}(l + a l_j) = p_*^{(j)}(l + a l_j)$ across every forward
characteristic knot (Section 4, Eq. (32)). -/
theorem jumpPieceP_knot_match (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ) :
    jumpPieceP a l b γ C (j + 1) (knotP a l γ (j + 1)) =
      jumpPieceP a l b γ C j (knotP a l γ (j + 1)) :=
  boundaryOdeSol_at_left a b (knotP a l γ (j + 1))
    (jumpPieceP a l b γ C j (knotP a l γ (j + 1))) _ _

/-- Knot continuity $g_*^{(i+1)}(\gamma_-(r_i)) = g_*^{(i)}(\gamma_-(r_i))$ across every
backward characteristic knot (Section 4, Eq. (31)). -/
theorem jumpPieceG_knot_match (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (C : ℕ → ℝ) :
    ∀ i : ℕ,
      jumpPieceG a l b γ C (i + 1) (knotG a l γ (i + 1)) =
        jumpPieceG a l b γ C i (knotG a l γ (i + 1))
  | 0 => by simp [jumpPieceG_one]
  | k + 1 => by
    rw [jumpPieceG_succ, jumpPieceG_succ, knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (k + 1)),
      ← knotP_eq_gammaPlus_rSeq h (k + 1), jumpPieceP_knot_match]

/-- Evaluation at the origin knot $g_*^{(1)}(0) = 0$ (Section 4, Eq. (43), p. 8, line 417). -/
theorem jumpPieceG_one_zero (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) :
    jumpPieceG a l b γ C 1 0 = 0 := by
  simp

/-- Zero derivative of $g_*^{(1)}$ on `charIntervalG a l γ 1`. -/
theorem derivWithin_jumpPieceG_one (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (z : ℝ) :
    derivWithin (jumpPieceG a l b γ C 1) (charIntervalG a l γ 1) z = 0 := by
  simp [show jumpPieceG a l b γ C 1 = fun _ ↦ (0 : ℝ) from funext (jumpPieceG_one a l b γ C)]

/-- First-derivative jump of $p_*^{(j)}$ across the knot $l + a l_j$:
$D p_*^{(j+1)}(l + a l_j) - D p_*^{(j)}(l + a l_j) = a^{-1} C^{(j)} \chi_{\mathrm{Odd}}(j + 1)$
(Section 4, p. 8, line 407). -/
theorem derivWithin_jumpPieceP_knot_sub (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (j : ℕ) :
    derivWithin (jumpPieceP a l b γ C (j + 1)) (charIntervalP a l γ (j + 1)) (knotP a l γ (j + 1)) -
      derivWithin (jumpPieceP a l b γ C j) (charIntervalP a l γ j) (knotP a l γ (j + 1)) =
      a⁻¹ * C j * oddIndicator (j + 1) := by
  have hfor := continuousOn_jumpPieceG_forcing h b (contDiffOn_two_jumpPieceG h hγ2 b C j)
  rw [charIntervalP_def] at hfor
  have hd := derivWithin_boundaryOdeSol (a := a) (b := b)
    (P₀ := jumpPieceP a l b γ C j (knotP a l γ (j + 1)))
    (P₁ := derivWithin (jumpPieceP a l b γ C j) (charIntervalP a l γ j) (knotP a l γ (j + 1)) +
      a⁻¹ * C j * oddIndicator (j + 1)) (knotP_lt_succ h (j + 1)) hfor
    ⟨le_rfl, (knotP_lt_succ h (j + 1)).le⟩
  rw [charIntervalP_def, funext (jumpPieceP_succ a l b γ C j), hd, boundaryOdeDeriv_at_left]
  ring

/-- Right-boundary ODE satisfied by $p_*^{(j+1)}$ on `charIntervalP a l γ (j + 1)`
(Section 4, Eq. (37)). -/
theorem jumpPieceP_ode (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (j : ℕ) {z : ℝ}
    (hz : z ∈ charIntervalP a l γ (j + 1)) :
    a ^ 2 * derivWithin (derivWithin (jumpPieceP a l b γ C (j + 1)) (charIntervalP a l γ (j + 1)))
        (charIntervalP a l γ (j + 1)) z +
      b * derivWithin (jumpPieceP a l b γ C (j + 1)) (charIntervalP a l γ (j + 1)) z =
      -a ^ 2 * derivWithin (derivWithin (jumpPieceG a l b γ C j) (charIntervalG a l γ j))
        (charIntervalG a l γ j) (2 * l - z) -
      b * derivWithin (jumpPieceG a l b γ C j) (charIntervalG a l γ j) (2 * l - z) := by
  have hfor := continuousOn_jumpPieceG_forcing h b (contDiffOn_two_jumpPieceG h hγ2 b C j)
  rw [charIntervalP_def] at hfor
  have hz' : z ∈ Icc (knotP a l γ (j + 1)) (knotP a l γ (j + 2)) := charIntervalP_def .. ▸ hz
  rw [charIntervalP_def, funext (jumpPieceP_succ a l b γ C j)]
  exact boundaryOdeSol_ode (knotP_lt_succ h (j + 1)) h.a_pos.ne' hfor z hz'

/-- Chain-rule derivative formula for $g_*^{(m+1)}$ on `charIntervalG a l γ (m + 1)`. -/
theorem derivWithin_jumpPieceG_succ (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (m : ℕ) {z : ℝ}
    (hz : z ∈ charIntervalG a l γ (m + 1)) :
    derivWithin (jumpPieceG a l b γ C (m + 1)) (charIntervalG a l γ (m + 1)) z =
      -derivWithin (jumpPieceP a l b γ C m) (charIntervalP a l γ m)
          (gammaPlus a γ (phiMinus a γ z)) * ((derivWithin γ (Ici 0) (phiMinus a γ z) + a) /
          (derivWithin γ (Ici 0) (phiMinus a γ z) - a)) := by
  have hd_neg := (((contDiffOn_two_jumpPieceP h hγ2 b C m).differentiableOn (by norm_num)
      (gammaPlus a γ (phiMinus a γ z))
      (gammaPlus_phiMinus_mem_charIntervalP h hz)).hasDerivWithinAt.comp z
    ((hasDerivWithinAt_gammaPlus h (phiMinus_nonneg h
      (nonpos_of_mem_charIntervalG_succ h hz))).comp z
      ((hasDerivWithinAt_phiMinus h (nonpos_of_mem_charIntervalG_succ h hz)).mono
        (s := charIntervalG a l γ (m + 1)) fun _ hw ↦ nonpos_of_mem_charIntervalG_succ h hw)
      fun _ hw ↦ phiMinus_nonneg h (nonpos_of_mem_charIntervalG_succ h hw))
    fun _ hw ↦ gammaPlus_phiMinus_mem_charIntervalP h hw).neg
  change derivWithin (-jumpPieceP a l b γ C m ∘ gammaPlus a γ ∘ phiMinus a γ)
    (charIntervalG a l γ (m + 1)) z = _
  rw [hd_neg.derivWithin (uniqueDiffOn_charIntervalG h (m + 1) z hz)]; ring

/-- First-derivative jump of $g_*^{(i)}$ across $\gamma_-(r_i)$ for $i = k + 1 \ge 1$
(Section 5, p. 8, lines 446 and 460). -/
theorem derivWithin_jumpPieceG_knot_sub (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    derivWithin (jumpPieceG a l b γ C (k + 2)) (charIntervalG a l γ (k + 2))
        (knotG a l γ (k + 2)) -
      derivWithin (jumpPieceG a l b γ C (k + 1)) (charIntervalG a l γ (k + 1))
        (knotG a l γ (k + 2)) =
      a⁻¹ * C k * oddIndicator (k + 1) * ((a + derivWithin γ (Ici 0) (rSeq a l γ (k + 1))) /
          (a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)))) := by
  rw [derivWithin_jumpPieceG_succ h hγ2 b C (k + 1) ⟨(knotG_succ_lt h (k + 2)).le, le_rfl⟩,
    derivWithin_jumpPieceG_succ h hγ2 b C k ⟨le_rfl, (knotG_succ_lt h (k + 1)).le⟩,
    knotG_succ, phiMinus_gammaMinus h (rSeq_nonneg h (k + 1)), ← knotP_eq_gammaPlus_rSeq h (k + 1)]
  have hγ_lt := h.a_sub_deriv_gamma_pos (rSeq_nonneg h (k + 1))
  have hratio : (derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) + a) /
      (derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) - a) =
      -((a + derivWithin γ (Ici 0) (rSeq a l γ (k + 1))) /
        (a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)))) := by
    field_simp [show derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) - a ≠ 0 by linarith,
      show a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)) ≠ 0 by linarith]; ring
  rw [hratio]; linear_combination ((a + derivWithin γ (Ici 0) (rSeq a l γ (k + 1))) /
      (a - derivWithin γ (Ici 0) (rSeq a l γ (k + 1)))) *
    derivWithin_jumpPieceP_knot_sub h hγ2 b C k

end PieceRegularityAndKnots

/-! ### 4. Glued Profiles and Discontinuous Solution $u_2$ -/

section GluedDiscontinuousSolution

/-- Countably glued backward-characteristic profile $g_*$ on $(-\infty, l]$ (Eqs. (34)–(36)). -/
noncomputable def jumpProfileG (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) : ℝ → ℝ :=
  glueLeftSeq (knotG a l γ) (jumpPieceG a l b γ C)

/-- Countably glued forward-characteristic profile $p_*$ on $[0, \infty)$ (Eqs. (34)–(37)). -/
noncomputable def jumpProfileP (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) : ℝ → ℝ :=
  glueRightSeq (knotP a l γ) (jumpPieceP a l b γ C)

/-- Discontinuous component $u_2(t, x) = g_*(x - a t) + p_*(x + a t)$ on $\overline{Q}$
(Eq. (34)). -/
noncomputable def discontinuousPart (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  jumpProfileG a l b γ C (p.2 - a * p.1) + jumpProfileP a l b γ C (p.2 + a * p.1)

/-- Cell d'Alembert representation $u_2^{(i, j)}(t, x) = g_*^{(i)}(x - a t) + p_*^{(j)}(x + a t)$
on cell $(i, j)$ (Eq. (34)). -/
noncomputable def discontinuousCell (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i j : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  jumpPieceG a l b γ C i (p.2 - a * p.1) + jumpPieceP a l b γ C j (p.2 + a * p.1)

/-- Integration-constant-shifted backward glued profile $\tilde{g}_*$ (Eqs. (38)–(42)). -/
noncomputable def jumpTildeProfileG (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) : ℝ → ℝ :=
  glueLeftSeq (knotG a l γ) (jumpTildePieceG a l b γ C Ctilde)

/-- Integration-constant-shifted forward glued profile $\tilde{p}_*$ (Eqs. (38)–(42)). -/
noncomputable def jumpTildeProfileP (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) : ℝ → ℝ :=
  glueRightSeq (knotP a l γ) (jumpTildePieceP a l b γ C Ctilde)

/-- Integration-constant-shifted discontinuous candidate $\tilde{u}_2(t, x) =
\tilde{g}_*(x - a t) + \tilde{p}_*(x + a t)$ (Eq. (38), p. 8, line 413). -/
noncomputable def discontinuousTildePart (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  jumpTildeProfileG a l b γ C Ctilde (p.2 - a * p.1) +
    jumpTildeProfileP a l b γ C Ctilde (p.2 + a * p.1)

/-- Definitional unfolding of `jumpProfileG`. -/
theorem jumpProfileG_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) :
    jumpProfileG a l b γ C = glueLeftSeq (knotG a l γ) (jumpPieceG a l b γ C) := by rfl

/-- Definitional unfolding of `jumpProfileP`. -/
theorem jumpProfileP_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) :
    jumpProfileP a l b γ C = glueRightSeq (knotP a l γ) (jumpPieceP a l b γ C) := by rfl

/-- Definitional unfolding of `discontinuousPart`. -/
theorem discontinuousPart_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (p : ℝ × ℝ) :
    discontinuousPart a l b γ C p =
      jumpProfileG a l b γ C (p.2 - a * p.1) + jumpProfileP a l b γ C (p.2 + a * p.1) := by rfl

/-- Definitional unfolding of `discontinuousCell`. -/
theorem discontinuousCell_def (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i j : ℕ) (p : ℝ × ℝ) :
    discontinuousCell a l b γ C i j p =
      jumpPieceG a l b γ C i (p.2 - a * p.1) + jumpPieceP a l b γ C j (p.2 + a * p.1) := by rfl

/-- Function-level unfolding of `discontinuousCell`. -/
theorem discontinuousCell_eq_fun (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (i j : ℕ) :
    discontinuousCell a l b γ C i j = fun p ↦
      jumpPieceG a l b γ C i (p.2 - a * p.1) + jumpPieceP a l b γ C j (p.2 + a * p.1) := by rfl

/-- Glued shift identity $\tilde{g}_*(x) = g_*(x) + \tilde{C}_1$ (Section 4, p. 8, line 411). -/
theorem jumpTildeProfileG_eq_add_const (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (x : ℝ) :
    jumpTildeProfileG a l b γ C Ctilde x = jumpProfileG a l b γ C x + Ctilde := by
  rw [jumpTildeProfileG, jumpProfileG_def, show jumpTildePieceG a l b γ C Ctilde = fun k y ↦
    jumpPieceG a l b γ C k y + Ctilde from funext fun k ↦ funext
      (jumpTildePieceG_eq_add_const a l b γ C Ctilde k), glueLeftSeq_add_const]

/-- Glued shift identity $\tilde{p}_*(x) = p_*(x) - \tilde{C}_1$ (Section 4, p. 8, line 411). -/
theorem jumpTildeProfileP_eq_sub_const (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ) (Ctilde : ℝ) (x : ℝ) :
    jumpTildeProfileP a l b γ C Ctilde x = jumpProfileP a l b γ C x - Ctilde := by
  rw [jumpTildeProfileP, jumpProfileP_def, show jumpTildePieceP a l b γ C Ctilde = fun k y ↦
    jumpPieceP a l b γ C k y - Ctilde from funext fun k ↦ funext
      (jumpTildePieceP_eq_sub_const a l b γ C Ctilde k), glueRightSeq_sub_const]

/-- Independence of $\tilde{u}_2$ from the integration constant $\tilde{C}_1$ (line 413). -/
theorem discontinuousTildePart_eq_discontinuousPart (a l b : ℝ) (γ : ℝ → ℝ) (C : ℕ → ℝ)
    (Ctilde : ℝ) (p : ℝ × ℝ) :
    discontinuousTildePart a l b γ C Ctilde p = discontinuousPart a l b γ C p := by
  rw [discontinuousTildePart, jumpTildeProfileG_eq_add_const, jumpTildeProfileP_eq_sub_const,
    discontinuousPart_def]; ring

variable {a l : ℝ} {γ : ℝ → ℝ}

/-- On `charIntervalG a l γ i`, `jumpProfileG` agrees with `jumpPieceG ... i`. -/
theorem jumpProfileG_eq_on_charIntervalG (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (C : ℕ → ℝ)
    (i : ℕ) {ξ : ℝ} (hξ : ξ ∈ charIntervalG a l γ i) :
    jumpProfileG a l b γ C ξ = jumpPieceG a l b γ C i ξ :=
  glueLeftSeq_eq_on_Icc (strictAnti_knotG h) (jumpPieceG_knot_match h b C) i hξ

/-- On `charIntervalP a l γ j`, `jumpProfileP` agrees with `jumpPieceP ... j`. -/
theorem jumpProfileP_eq_on_charIntervalP (h : IsCurvilinearHalfStrip a l γ) (b : ℝ) (C : ℕ → ℝ)
    (j : ℕ) {η : ℝ} (hη : η ∈ charIntervalP a l γ j) :
    jumpProfileP a l b γ C η = jumpPieceP a l b γ C j η :=
  glueRightSeq_eq_on_Icc (strictMono_knotP h) (jumpPieceP_knot_match a l b γ C) j hη

/-- Global continuity of `jumpProfileG` on $(-\infty, l]$. -/
theorem continuousOn_jumpProfileG (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    ContinuousOn (jumpProfileG a l b γ C) (Iic l) := by
  rw [jumpProfileG_def, ← knotG_zero a l γ]
  exact (continuousOn_glueLeftSeq_iff (strictAnti_knotG h) (tendsto_knotG_atBot h)
    fun i ↦ (contDiffOn_two_jumpPieceG h hγ2 b C i).continuousOn).mpr
    (jumpPieceG_knot_match h b C)

/-- Global continuity of `jumpProfileP` on $[0, \infty)$. -/
theorem continuousOn_jumpProfileP (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    ContinuousOn (jumpProfileP a l b γ C) (Ici 0) := by
  rw [jumpProfileP_def, ← knotP_zero a l γ]
  exact (continuousOn_glueRightSeq_iff (strictMono_knotP h) (tendsto_knotP_atTop h)
    fun j ↦ (contDiffOn_two_jumpPieceP h hγ2 b C j).continuousOn).mpr
    (jumpPieceP_knot_match a l b γ C)

/-- Cell representation formula $u_2(t, x) = g_*^{(i)}(x - a t) + p_*^{(j)}(x + a t)$ on
$\overline{Q^{(i, j)}}$ (Section 4, Eq. (34)). -/
theorem discontinuousPart_eq_discontinuousCell (h : IsCurvilinearHalfStrip a l γ) (b : ℝ)
    (C : ℕ → ℝ) (i j : ℕ) {p : ℝ × ℝ} (hp : p ∈ closedCell a l γ i j) :
    discontinuousPart a l b γ C p = discontinuousCell a l b γ C i j p := by
  rw [discontinuousPart_def, discontinuousCell_def, jumpProfileG_eq_on_charIntervalG h b C i hp.2.1,
    jumpProfileP_eq_on_charIntervalP h b C j hp.2.2]

/-- Global continuity of `discontinuousPart` across $\overline{Q}$. -/
theorem continuousOn_discontinuousPart (h : IsCurvilinearHalfStrip a l γ)
    (hγ2 : ContDiffOn ℝ 2 γ (Ici 0)) (b : ℝ) (C : ℕ → ℝ) :
    ContinuousOn (discontinuousPart a l b γ C) (closedStrip l γ) :=
  ((continuousOn_jumpProfileG h hγ2 b C).comp (by fun_prop)
    fun _ hp ↦ x_sub_at_le_l_of_mem_closedStrip h hp).add
    ((continuousOn_jumpProfileP h hγ2 b C).comp (by fun_prop)
      fun _ hp ↦ x_add_at_nonneg_of_mem_closedStrip h hp)

end GluedDiscontinuousSolution

end Papers.arxiv_2507_08859

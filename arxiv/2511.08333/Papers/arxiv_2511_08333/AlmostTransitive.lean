module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Almost-Transitive Tournaments: Characteristic and Walk Coefficients

Formalization of the first half of Section 6.4 of `arXiv:2511.08333v1` under standard Lean axioms:
the characteristic polynomial of the almost-transitive tournament $T_t$
(`\label{lem:characteristic_polynomial_of_Gt}`), its power-sum polynomials in $t$
(`\label{cor:pChar}`), and the polynomial structure in $t$ of the walk-polynomial coefficients
$\mathsf{c}_k(\mathrm{Walk}_{T_t, d})$ (`\label{lem:eWalk}`). Lemma 6.6 (`\label{lem:pWalk}`)
is proved downstream in `Papers.«arxiv-2511.08333».AlmostTransitivePower`.

## Main declarations

- `Papers.«arxiv-2511.08333».charpoly_almostTransitiveTournament`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_almostTransitiveTournament`: Lemma 6.3
  (`\label{lem:characteristic_polynomial_of_Gt}`).
- `Papers.«arxiv-2511.08333».binomPoly`,
  `Papers.«arxiv-2511.08333».almostTransitiveCharPowerPoly`,
  `Papers.«arxiv-2511.08333».eval_almostTransitiveCharPowerPoly`,
  `Papers.«arxiv-2511.08333».natDegree_almostTransitiveCharPowerPoly_le`,
  `Papers.«arxiv-2511.08333».natDegree_and_leadingCoeff_almostTransitiveCharPowerPoly`:
  Corollary 6.4 (`\label{cor:pChar}`).
- `Papers.«arxiv-2511.08333».almostTransitiveWalkCoeffPoly`,
  `Papers.«arxiv-2511.08333».eval_almostTransitiveWalkCoeffPoly`,
  `Papers.«arxiv-2511.08333».natDegree_almostTransitiveWalkCoeffPoly`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_almostTransitiveWalkCoeffPoly_top3`:
  Lemma 6.5 (`\label{lem:eWalk}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 6.4 (`paper.tex:1243-1330`): Lemma 6.3 (`\label{lem:characteristic_polynomial_of_Gt}`),
    Corollary 6.4 (`\label{cor:pChar}`), Lemma 6.5 (`\label{lem:eWalk}`).

## Formalization notes

None in this module (see `Papers/arxiv-2511.08333/README.md` (`## Formalization Notes`) and
`Papers.«arxiv-2511.08333».AlmostTransitivePower` for `lem:pWalk`, `paper.tex:1337`).
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Section 6.4: Almost-Transitive Tournaments (Lemmas 6.3, 6.5, 6.6 and Corollary 6.4) -/

private noncomputable def lowerStepMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) then -1 else if (i : ℕ) = (j : ℕ) + 1 then X else 0

private noncomputable def cornerStepMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = Fin.last n then 0 else lowerStepMat n i j

private theorem det_lowerStepMat (n : ℕ) :
    (lowerStepMat n).det = (-1 : ℤ[X]) ^ (n + 1) * (X + 1) ^ n := by
  induction n with
  | zero => simp [lowerStepMat]
  | succ n ih =>
    have hrow := (Matrix.det_updateRow_add_smul_self (lowerStepMat (n + 1))
      (Fin.zero_ne_one' : (0 : Fin (n + 2)) ≠ 1) (-1)).symm
    let U := (lowerStepMat (n + 1)).updateRow 0
      (lowerStepMat (n + 1) 0 + (-1 : ℤ[X]) • lowerStepMat (n + 1) 1)
    have hfirst : ∀ j : Fin (n + 2), U 0 j = if j = 0 then -(X + 1) else 0 := fun j ↦ by
      dsimp only [U]
      rw [Matrix.updateRow_self]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [lowerStepMat]
      · have hjpos : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
        have h1v : ((1 : Fin (n + 2)) : ℕ) = 1 := Fin.val_one' _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lowerStepMat, Matrix.of_apply,
          Fin.val_zero, Nat.zero_le, ↓reduceIte, h1v]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjpos h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
        ring
    have hsub : U.submatrix Fin.succ (0 : Fin (n + 2)).succAbove = lowerStepMat n := by
      ext i j
      dsimp only [U]
      rw [Matrix.submatrix_apply, Fin.succAbove_zero_apply,
        Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      simp [lowerStepMat]
    rw [hrow]; change U.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail : ∑ j : Fin (n + 1), (-1 : ℤ[X]) ^ (j.succ : ℕ) * U 0 j.succ *
        (U.submatrix Fin.succ j.succ.succAbove).det = 0 :=
      sum_eq_zero fun j _ ↦ by
        rw [hfirst j.succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero j))]
        simp
    rw [htail, add_zero, hfirst 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsub, ih]
    simp [pow_succ]; ring

private theorem det_cornerStepMat (m : ℕ) :
    (cornerStepMat (m + 1)).det = (-1 : ℤ[X]) ^ m * ((X + 1) ^ (m + 1) - X ^ (m + 1)) := by
  induction m with
  | zero => rw [Matrix.det_fin_two]; simp [cornerStepMat, lowerStepMat]
  | succ m ih =>
    rw [Matrix.det_succ_row (cornerStepMat (m + 2)) (Fin.last (m + 2))]
    have hentry : ∀ j : Fin (m + 3),
        cornerStepMat (m + 2) (Fin.last (m + 2)) j =
          if j = (Fin.last (m + 1)).castSucc then X
          else if j = Fin.last (m + 2) then -1 else 0 := fun j ↦ by
      have hne0 : Fin.last (m + 2) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
      simp only [cornerStepMat, Matrix.of_apply, hne0, false_and, ↓reduceIte, lowerStepMat]
      by_cases hj1 : j = (Fin.last (m + 1)).castSucc
      · subst hj1; simp [Fin.val_last]
      · by_cases hj2 : j = Fin.last (m + 2)
        · subst hj2; simp [hj1]
        · have hjlt : (j : ℕ) < m + 1 := by
            have := Fin.is_le j
            have : (j : ℕ) ≠ m + 1 := fun h ↦ hj1 (Fin.ext (by simpa [Fin.val_last] using h))
            have : (j : ℕ) ≠ m + 2 := fun h ↦ hj2 (Fin.ext (by simpa [Fin.val_last] using h))
            omega
          simp [hj1, hj2, show ¬ (m + 2 ≤ (j : ℕ)) by omega, show m + 2 ≠ (j : ℕ) + 1 by omega]
    have hsub_last :
        (cornerStepMat (m + 2)).submatrix (Fin.last (m + 2)).succAbove
          (Fin.last (m + 2)).succAbove = lowerStepMat (m + 1) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, Fin.succAbove_last_apply]
      have hne : j.castSucc ≠ Fin.last (m + 2) := Fin.ext_iff.not.mpr (by simp; omega)
      simp [cornerStepMat, lowerStepMat, hne]
    have hsub_pen :
        (cornerStepMat (m + 2)).submatrix (Fin.last (m + 2)).succAbove
          ((Fin.last (m + 1)).castSucc).succAbove = cornerStepMat (m + 1) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_last_apply]
      by_cases hj : j = Fin.last (m + 1)
      · subst hj; rw [Fin.succAbove_castSucc_self]
        have hl : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.ext (by simp)
        rw [hl]
        by_cases hi : i = 0
        · subst hi; simp [cornerStepMat]
        · have hi0 : i.castSucc ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
          have hle1 : (i.castSucc : ℕ) ≤ (Fin.last (m + 2) : ℕ) := Fin.is_le _
          have hle2 : (i : ℕ) ≤ (Fin.last (m + 1) : ℕ) := Fin.is_le _
          simp only [cornerStepMat, Matrix.of_apply, hi0, hi, false_and, ↓reduceIte, lowerStepMat,
            Fin.val_castSucc, Fin.val_last]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 (by simp at h)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hle2 (by simpa [Fin.val_last] using h))]
      · rw [Fin.succAbove_castSucc_of_lt _ _ (lt_of_le_of_ne (Fin.is_le j) hj)]
        have hne : j.castSucc ≠ Fin.last (m + 2) := Fin.ext_iff.not.mpr (by simp; omega)
        simp [cornerStepMat, lowerStepMat, hj, hne]
    have hne_pair : (Fin.last (m + 1)).castSucc ≠ Fin.last (m + 2) :=
      Fin.ext_iff.not.mpr (by simp)
    rw [← sum_add_sum_compl
      ({(Fin.last (m + 1)).castSucc, Fin.last (m + 2)} : Finset (Fin (m + 3)))]
    have hcompl0 :
        ∑ j ∈ ({(Fin.last (m + 1)).castSucc, Fin.last (m + 2)}ᶜ : Finset (Fin (m + 3))),
          (-1 : ℤ[X]) ^ ((Fin.last (m + 2) : ℕ) + (j : ℕ)) *
            cornerStepMat (m + 2) (Fin.last (m + 2)) j *
            ((cornerStepMat (m + 2)).submatrix (Fin.last (m + 2)).succAbove j.succAbove).det =
          0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj
      rw [hentry j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj.2)]
      simp
    rw [hcompl0, add_zero, sum_pair hne_pair, hentry, hentry,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pair.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsub_pen, hsub_last, ih, det_lowerStepMat (m + 1)]
    have hp1 : (-1 : ℤ[X]) ^ ((Fin.last (m + 2) : ℕ) + ((Fin.last (m + 1)).castSucc : ℕ)) = -1 := by
      rw [Fin.val_last, Fin.val_castSucc, Fin.val_last,
        show m + 2 + (m + 1) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]
      simp
    have hp2 : (-1 : ℤ[X]) ^ ((Fin.last (m + 2) : ℕ) + (Fin.last (m + 2) : ℕ)) = 1 := by
      rw [Fin.val_last, show m + 2 + (m + 2) = 2 * (m + 2) by omega, pow_mul]
      simp
    rw [hp1, hp2, pow_succ (-1 : ℤ[X]) (m + 1), pow_succ (-1 : ℤ[X]) m,
      pow_succ (X + 1 : ℤ[X]) (m + 1), pow_succ (X : ℤ[X]) (m + 1)]
    ring

private theorem charpoly_almostTransitiveTournament_eq_sub (t : ℕ) :
    ((almostTransitiveTournament t).adjMatrix ℤ).charpoly =
      X ^ (t + 2) - ((X + 1) ^ t - X ^ t) := by
  change (Matrix.charmatrix ((almostTransitiveTournament t).adjMatrix ℤ)).det = _
  set M := Matrix.charmatrix ((almostTransitiveTournament t).adjMatrix ℤ)
  rw [Matrix.det_succ_row M (Fin.last (t + 1))]
  have hM_ne : ∀ {a b : Fin (t + 2)}, a ≠ b →
      M a b = -C (((almostTransitiveTournament t).adjMatrix ℤ) a b) :=
    fun {a b} h ↦ Matrix.charmatrix_apply_ne (M := (almostTransitiveTournament t).adjMatrix ℤ) a b h
  have hM_eq : ∀ a : Fin (t + 2),
      M a a = X - C (((almostTransitiveTournament t).adjMatrix ℤ) a a) :=
    fun a ↦ Matrix.charmatrix_apply_eq (M := (almostTransitiveTournament t).adjMatrix ℤ) a
  have hentry : ∀ j : Fin (t + 2),
      M (Fin.last (t + 1)) j =
        if j = 0 then -1 else if j = Fin.last (t + 1) then X else 0 := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      have hne : Fin.last (t + 1) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
      have hadj : (almostTransitiveTournament t).Adj (Fin.last (t + 1)) 0 := by
        simp [almostTransitiveTournament_adj]
      simp [hM_ne hne, Digraph.adjMatrix_apply_of_adj hadj]
    · by_cases hjl : j = Fin.last (t + 1)
      · subst hjl
        have hadj := (isTournament_almostTransitiveTournament t).isLoopless (Fin.last (t + 1))
        simp [hM_eq, Digraph.adjMatrix_apply_of_not_adj hadj, hj0]
      · have hadj : ¬ (almostTransitiveTournament t).Adj (Fin.last (t + 1)) j := by
          simp only [almostTransitiveTournament_adj, Fin.val_last, not_or, not_and]
          exact ⟨fun hlt _ ↦ by have := Fin.is_le j; omega, fun _ hjv ↦ hj0 (Fin.ext hjv)⟩
        simp [hM_ne (Ne.symm hjl), Digraph.adjMatrix_apply_of_not_adj hadj, hj0, hjl]
  have hsub_last :
      (M.submatrix (Fin.last (t + 1)).succAbove (Fin.last (t + 1)).succAbove).det =
        X ^ (t + 1) := by
    have htri : (M.submatrix (Fin.last (t + 1)).succAbove
        (Fin.last (t + 1)).succAbove).IsUpperTriangular := fun i j hij ↦ by
      rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, Fin.succAbove_last_apply]
      have hadj : ¬ (almostTransitiveTournament t).Adj i.castSucc j.castSucc := by
        simp only [almostTransitiveTournament_adj, Fin.val_castSucc, not_or, not_and]
        have : (j : ℕ) < (i : ℕ) := hij
        have : (i : ℕ) ≤ t := Nat.lt_succ_iff.mp i.isLt
        omega
      rw [hM_ne (Fin.ne_of_gt hij), Digraph.adjMatrix_apply_of_not_adj hadj]
      simp
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin (t + 1),
        (M.submatrix (Fin.last (t + 1)).succAbove (Fin.last (t + 1)).succAbove) i i = X :=
      fun i ↦ by
        rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, hM_eq,
          Digraph.adjMatrix_apply_of_not_adj
            ((isTournament_almostTransitiveTournament t).isLoopless _)]
        simp
    simp_rw [hdiag]
    simp
  have hne_pair : (0 : Fin (t + 2)) ≠ Fin.last (t + 1) := Fin.ext_iff.not.mpr (by simp)
  rw [← sum_add_sum_compl ({0, Fin.last (t + 1)} : Finset (Fin (t + 2)))]
  have hcompl0 :
      ∑ j ∈ ({0, Fin.last (t + 1)}ᶜ : Finset (Fin (t + 2))),
        (-1 : ℤ[X]) ^ ((Fin.last (t + 1) : ℕ) + (j : ℕ)) * M (Fin.last (t + 1)) j *
          (M.submatrix (Fin.last (t + 1)).succAbove j.succAbove).det = 0 :=
    sum_eq_zero fun j hj ↦ by
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hj
      rw [hentry j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj.2)]
      simp
  rw [hcompl0, add_zero, sum_pair hne_pair, hentry 0, hentry (Fin.last (t + 1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne_pair.symm),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsub_last]
  rcases t with _ | m
  · have hsub0 : M.submatrix (Fin.last 1).succAbove (0 : Fin 2).succAbove = 0 := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, Fin.succAbove_zero_apply,
        Matrix.zero_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]
      have hadj : ¬ (almostTransitiveTournament 0).Adj (0 : Fin 1).castSucc (0 : Fin 1).succ := by
        simp [almostTransitiveTournament_adj]
      rw [hM_ne (by decide : (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ),
        Digraph.adjMatrix_apply_of_not_adj hadj]
      simp
    simp only [hsub0, Matrix.det_zero, mul_zero, Fin.val_last, zero_add]
    ring
  · have hsubm :
        M.submatrix (Fin.last (m + 2)).succAbove (0 : Fin (m + 3)).succAbove =
          cornerStepMat (m + 1) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_last_apply, Fin.succAbove_zero_apply]
      by_cases hlt : (i : ℕ) < (j.succ : ℕ)
      · have hij : (i : ℕ) ≤ (j : ℕ) := by simp [Fin.val_succ] at hlt; omega
        by_cases h0l : i = 0 ∧ j = Fin.last (m + 1)
        · rcases h0l with ⟨rfl, rfl⟩
          have hadj : ¬ (almostTransitiveTournament (m + 1)).Adj
              (0 : Fin (m + 2)).castSucc (Fin.last (m + 1)).succ := by
            simp [almostTransitiveTournament_adj]
          rw [hM_ne (Fin.ne_of_lt hlt), Digraph.adjMatrix_apply_of_not_adj hadj]
          simp [cornerStepMat]
        · have hadj : (almostTransitiveTournament (m + 1)).Adj i.castSucc j.succ := by
            simp only [almostTransitiveTournament_adj, Fin.val_castSucc, Fin.val_succ]
            left; refine ⟨hlt, ?_⟩
            rintro ⟨hi0, hjl⟩
            exact h0l ⟨Fin.ext hi0, Fin.ext (by simpa [Fin.val_last] using Nat.succ.inj hjl)⟩
          rw [hM_ne (Fin.ne_of_lt hlt), Digraph.adjMatrix_apply_of_adj hadj]
          simp only [cornerStepMat, Matrix.of_apply, h0l, ↓reduceIte, lowerStepMat]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
          simp
      · by_cases heq : (i : ℕ) = (j.succ : ℕ)
        · have heq' : i.castSucc = j.succ := Fin.ext heq
          have hadj := (isTournament_almostTransitiveTournament (m + 1)).isLoopless j.succ
          have hne0l : ¬ (i = 0 ∧ j = Fin.last (m + 1)) := by rintro ⟨rfl, _⟩; simp at heq
          have hnotle : ¬ ((i : ℕ) ≤ (j : ℕ)) := by simp [Fin.val_succ] at heq; omega
          have heq1 : (i : ℕ) = (j : ℕ) + 1 := by simpa [Fin.val_succ] using heq
          rw [heq', hM_eq j.succ, Digraph.adjMatrix_apply_of_not_adj hadj]
          simp only [cornerStepMat, Matrix.of_apply, hne0l, ↓reduceIte, lowerStepMat]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq1 h)]
          simp
        · have hgt : (j.succ : ℕ) < (i : ℕ) := by omega
          have hadj : ¬ (almostTransitiveTournament (m + 1)).Adj i.castSucc j.succ := by
            simp only [almostTransitiveTournament_adj, Fin.val_castSucc, Fin.val_succ, not_or,
              not_and]
            have hil : (i : ℕ) ≤ m + 1 := Nat.lt_succ_iff.mp i.isLt
            refine ⟨fun h _ ↦ absurd h (by
              have : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
              omega), fun h _ ↦ by omega⟩
          have hne0l : ¬ (i = 0 ∧ j = Fin.last (m + 1)) := by rintro ⟨rfl, _⟩; simp at hgt
          have hnotle : ¬ ((i : ℕ) ≤ (j : ℕ)) := by simp [Fin.val_succ] at hgt; omega
          have hnoteq : (i : ℕ) ≠ (j : ℕ) + 1 := by simp [Fin.val_succ] at heq; omega
          rw [hM_ne (Fin.ne_of_gt hgt), Digraph.adjMatrix_apply_of_not_adj hadj]
          simp only [cornerStepMat, Matrix.of_apply, hne0l, ↓reduceIte, lowerStepMat]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnoteq)]
          simp
    rw [hsubm, det_cornerStepMat m, Fin.val_last, Fin.val_zero, add_zero]
    have hsign : (-1 : ℤ[X]) ^ (m + 2) * (-1) * (-1 : ℤ[X]) ^ m = -1 := by
      rw [pow_add (-1 : ℤ[X]) m 2,
        show (-1 : ℤ[X]) ^ m * (-1) ^ 2 * (-1) * (-1) ^ m = (-1 : ℤ[X]) ^ (2 * m) * (-1) by ring,
        pow_mul]
      simp
    have hpow2 : (-1 : ℤ[X]) ^ (m + 2 + (m + 2)) = 1 := by
      rw [show m + 2 + (m + 2) = 2 * (m + 2) by omega, pow_mul]; simp
    calc
      (-1 : ℤ[X]) ^ (m + 2) * (-1) * ((-1 : ℤ[X]) ^ m * ((X + 1) ^ (m + 1) - X ^ (m + 1))) +
          (-1 : ℤ[X]) ^ (m + 2 + (m + 2)) * X * X ^ (m + 2)
          = ((-1 : ℤ[X]) ^ (m + 2) * (-1) * (-1 : ℤ[X]) ^ m) * ((X + 1) ^ (m + 1) - X ^ (m + 1)) +
              (-1 : ℤ[X]) ^ (m + 2 + (m + 2)) * X ^ (m + 3) := by ring
      _ = X ^ (m + 3) - ((X + 1) ^ (m + 1) - X ^ (m + 1)) := by rw [hsign, hpow2]; ring

/-- Lemma 6.3 (`\label{lem:characteristic_polynomial_of_Gt}`, `paper.tex:1243-1249`):
characteristic polynomial of the adjacency matrix of the almost-transitive tournament $T_t$. -/
theorem charpoly_almostTransitiveTournament (t : ℕ) :
    ((almostTransitiveTournament t).adjMatrix ℤ).charpoly =
      X ^ (t + 2) - ∑ i ∈ Icc 1 t, C (t.choose i : ℤ) * X ^ (t - i) := by
  rw [charpoly_almostTransitiveTournament_eq_sub t]
  congr 1
  have hpow :
      (X + 1 : ℤ[X]) ^ t = ∑ i ∈ range (t + 1), C (t.choose i : ℤ) * X ^ (t - i) := by
    rw [add_pow]
    simp only [one_pow, mul_one, C_eq_natCast]
    have href :
        ∑ i ∈ range (t + 1), X ^ i * (t.choose i : ℤ[X]) =
          ∑ i ∈ range (t + 1), (t.choose i : ℤ[X]) * X ^ (t - i) := by
      rw [← sum_range_reflect (fun i ↦ X ^ i * (t.choose i : ℤ[X])) (t + 1)]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      rw [show t + 1 - 1 - i = t - i by omega, Nat.choose_symm (by omega), mul_comm]
    exact href
  rw [hpow]
  rcases t with _ | t
  · simp
  · have hrange : range (t + 2) = insert 0 (Icc 1 (t + 1)) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp)]
    simp [add_sub_cancel_left]

/-- Descending coefficients of $\mathrm{Char}_{A(T_t)}$ (`paper.tex:1285`). -/
theorem polyTopCoeff_charpoly_almostTransitiveTournament (t k : ℕ) :
    polyTopCoeff ((almostTransitiveTournament t).adjMatrix ℤ).charpoly k =
      if k = 0 then 1 else if k ≤ 2 then 0 else -(t.choose (k - 2) : ℤ) := by
  have hdeg : ((almostTransitiveTournament t).adjMatrix ℤ).charpoly.natDegree = t + 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon := Matrix.charpoly_monic ((almostTransitiveTournament t).adjMatrix ℤ)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [polyTopCoeff_monic_zero hmon]
  · simp only [hk0, ↓reduceIte]
    by_cases hk2 : k ≤ 2
    · simp only [hk2, ↓reduceIte]
      rw [polyTopCoeff_of_le (by omega), hdeg, charpoly_almostTransitiveTournament, coeff_sub,
        coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_sub, neg_eq_zero]
      change (Polynomial.lcoeff ℤ (t + 2 - k))
        (∑ i ∈ Icc 1 t, C (t.choose i : ℤ) * X ^ (t - i)) = 0
      rw [map_sum]
      exact sum_eq_zero fun i hi ↦ by
        rw [mem_Icc] at hi
        simp [lcoeff_apply, coeff_X_pow, show t + 2 - k ≠ t - i by omega]
    · simp only [hk2, ↓reduceIte]
      by_cases hkt : k ≤ t + 2
      · rw [polyTopCoeff_of_le (by omega), hdeg, charpoly_almostTransitiveTournament, coeff_sub,
          coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_sub]
        change -(Polynomial.lcoeff ℤ (t + 2 - k))
          (∑ i ∈ Icc 1 t, C (t.choose i : ℤ) * X ^ (t - i)) = -(t.choose (k - 2) : ℤ)
        rw [map_sum, sum_eq_single (k - 2)]
        · simp [lcoeff_apply, show t + 2 - k = t - (k - 2) by omega]
        · intro i hi hne; rw [mem_Icc] at hi
          simp [lcoeff_apply, coeff_X_pow, show t + 2 - k ≠ t - i by omega]
        · exact fun h ↦ absurd (mem_Icc.mpr ⟨by omega, by omega⟩) h
      · rw [polyTopCoeff_of_gt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-! ### Corollary 6.4: Polynomial Structure of $\mathsf{p}_k(\mathrm{Char}_{A(T_t)})$ -/

/-- Rational binomial polynomial $\binom{t}{m} = \frac{t(t-1)\cdots(t-m+1)}{m!} \in \mathbb{Q}[t]$.
-/
noncomputable def binomPoly (m : ℕ) : ℚ[X] :=
  C (((m.factorial : ℕ) : ℚ)⁻¹) * descPochhammer ℚ m

lemma binomPoly_def (m : ℕ) :
    binomPoly m = C (((m.factorial : ℕ) : ℚ)⁻¹) * descPochhammer ℚ m := by
  rfl

@[simp]
theorem eval_binomPoly_natCast (m t : ℕ) :
    (binomPoly m).eval (t : ℚ) = (t.choose m : ℚ) := by
  rw [binomPoly_def, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div (K := ℚ) t m,
    div_eq_inv_mul]

@[simp] theorem binomPoly_zero : binomPoly 0 = 1 := by simp [binomPoly_def]
@[simp] theorem binomPoly_one : binomPoly 1 = X := by simp [binomPoly_def]

@[simp]
theorem natDegree_binomPoly (m : ℕ) : (binomPoly m).natDegree = m := by
  rw [binomPoly_def, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))),
    descPochhammer_natDegree]

@[simp]
theorem leadingCoeff_binomPoly (m : ℕ) :
    (binomPoly m).leadingCoeff = ((m.factorial : ℕ) : ℚ)⁻¹ := by
  rw [binomPoly_def, (monic_descPochhammer ℚ m).leadingCoeff_C_mul]

theorem binomPoly_ne_zero (m : ℕ) : binomPoly m ≠ 0 := by
  intro h
  have hl := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_binomPoly, leadingCoeff_zero] at hl
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hl

private theorem ratPoly_eq_of_natCast_eval_eq {p q : ℚ[X]}
    (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro x ⟨t, rfl⟩
  exact h t

theorem binomPoly_comp_X_add_one (m : ℕ) :
    (binomPoly (m + 1)).comp (X + 1) = binomPoly (m + 1) + binomPoly m := by
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  have hnat : (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) := by push_cast; ring
  simp only [eval_comp, eval_add, eval_X, eval_one, hnat, eval_binomPoly_natCast,
    Nat.choose_succ_succ]
  push_cast; ring

theorem binomPoly_comp_X_add_two (m : ℕ) :
    (binomPoly (m + 2)).comp (X + C 2) =
      binomPoly (m + 2) + (2 : ℚ) • binomPoly (m + 1) + binomPoly m := by
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  have hnat : ((t + 2 : ℕ) : ℚ) = (t : ℚ) + 2 := by push_cast; ring
  simp only [eval_comp, eval_add, eval_X, eval_C, eval_binomPoly_natCast, eval_smul, smul_eq_mul,
    ← hnat]
  rw [Nat.choose_succ_succ (t + 1) (m + 1), Nat.choose_succ_succ t (m + 1),
    Nat.choose_succ_succ t m]
  push_cast; ring

private theorem eval_charTopTerm (k t : ℕ) (hk : 1 ≤ k) :
    ((if k ≤ 2 then (0 : ℚ[X]) else -binomPoly (k - 2))).eval (t : ℚ) =
      ((polyTopCoeff ((almostTransitiveTournament t).adjMatrix ℤ).charpoly k : ℤ) : ℚ) := by
  rw [polyTopCoeff_charpoly_almostTransitiveTournament]
  have hk0 : k ≠ 0 := by omega
  by_cases hk2 : k ≤ 2 <;> simp [hk0, hk2]

/-- Explicit rational polynomial in $t$ giving $\mathsf{p}_k(\mathrm{Char}_{A(T_t)})$
(`paper.tex:1278-1287`, Corollary 6.4). -/
noncomputable def almostTransitiveCharPowerPoly : ℕ → ℚ[X]
  | 0 => X + C 2
  | k + 1 =>
    -(∑ i ∈ Icc 1 k,
        (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
          almostTransitiveCharPowerPoly (k + 1 - max 1 i)) -
      C ((k + 1 : ℕ) : ℚ) * (if k + 1 ≤ 2 then (0 : ℚ[X]) else -binomPoly (k + 1 - 2))
termination_by k => k
decreasing_by omega

@[simp] theorem almostTransitiveCharPowerPoly_zero :
    almostTransitiveCharPowerPoly 0 = X + C 2 := by rw [almostTransitiveCharPowerPoly]

theorem almostTransitiveCharPowerPoly_succ (k : ℕ) :
    almostTransitiveCharPowerPoly (k + 1) =
      -(∑ i ∈ Icc 1 k,
          (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
            almostTransitiveCharPowerPoly (k + 1 - i)) -
        C ((k + 1 : ℕ) : ℚ) * (if k + 1 ≤ 2 then (0 : ℚ[X]) else -binomPoly (k + 1 - 2)) := by
  conv_lhs => rw [almostTransitiveCharPowerPoly]
  congr 2
  exact sum_congr rfl fun i hi ↦ by rw [Nat.max_eq_right (mem_Icc.mp hi).1]

@[simp] theorem almostTransitiveCharPowerPoly_one : almostTransitiveCharPowerPoly 1 = 0 := by
  rw [almostTransitiveCharPowerPoly_succ]; simp

@[simp] theorem almostTransitiveCharPowerPoly_two : almostTransitiveCharPowerPoly 2 = 0 := by
  rw [almostTransitiveCharPowerPoly_succ]; simp

/-- Evaluation identity for `almostTransitiveCharPowerPoly` (`paper.tex:1278-1287`). -/
theorem eval_almostTransitiveCharPowerPoly (k t : ℕ) :
    (almostTransitiveCharPowerPoly k).eval (t : ℚ) =
      (intPolyPowerSum ((almostTransitiveTournament t).adjMatrix ℤ).charpoly k : ℚ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hmon := Matrix.charpoly_monic ((almostTransitiveTournament t).adjMatrix ℤ)
    rcases k with _ | k
    · rw [almostTransitiveCharPowerPoly_zero, cast_intPolyPowerSum_monic hmon 0,
        polyPowerSum_zero_right (hmon.map (algebraMap ℤ ℚ)).ne_zero,
        hmon.natDegree_map (algebraMap ℤ ℚ), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      simp
    · rw [almostTransitiveCharPowerPoly_succ, intPolyPowerSum_monic_newton hmon (Nat.succ_pos k)]
      simp only [eval_sub, eval_neg, eval_finsetSum, eval_mul, eval_C, Int.cast_neg, Int.cast_add,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have hsum :
          ∑ i ∈ Icc 1 k, (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)).eval (t : ℚ) *
              (almostTransitiveCharPowerPoly (k + 1 - i)).eval (t : ℚ) =
            ∑ i ∈ Icc 1 k,
              ((polyTopCoeff ((almostTransitiveTournament t).adjMatrix ℤ).charpoly i : ℤ) : ℚ) *
                (intPolyPowerSum ((almostTransitiveTournament t).adjMatrix ℤ).charpoly
                  (k + 1 - i) : ℚ) :=
        sum_congr rfl fun i hi ↦ by
          rw [mem_Icc] at hi
          rw [eval_charTopTerm i t hi.1, ih (k + 1 - i) (by omega)]
      rw [hsum, eval_charTopTerm (k + 1) t (Nat.succ_pos k)]
      have hsub1 : k.succ - 1 = k := by omega
      have hsucc : k.succ = k + 1 := rfl
      rw [hsub1, hsucc]; ring

/-- Corollary 6.4 (`\label{cor:pChar}`, `paper.tex:1278-1282`, degree bound): for $k \ge 2$,
$\deg_t(\mathsf{p}_k(\mathrm{Char}_{A(T_t)})) \le k - 2$. -/
theorem natDegree_almostTransitiveCharPowerPoly_le {k : ℕ} (hk : 2 ≤ k) :
    (almostTransitiveCharPowerPoly k).natDegree ≤ k - 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 2 with rfl | hk2
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [almostTransitiveCharPowerPoly_succ]
      have hsum_deg :
          (∑ i ∈ Icc 1 m, (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
              almostTransitiveCharPowerPoly (m + 1 - i)).natDegree ≤ m + 1 - 2 := by
        refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        rw [mem_Icc] at hi
        by_cases hi2 : i ≤ 2
        · simp [hi2]
        · by_cases hmi : m + 1 - i ≤ 2
          · rcases (by omega : m + 1 - i = 1 ∨ m + 1 - i = 2) with h1 | h1 <;> simp [h1]
          · have hct : (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)).natDegree = i - 2 := by
              simp [hi2]
            have hp := ih (m + 1 - i) (by omega) (by omega)
            exact natDegree_mul_le.trans (by omega)
      have hlast :
          (C ((m + 1 : ℕ) : ℚ) *
              (if m + 1 ≤ 2 then (0 : ℚ[X]) else -binomPoly (m + 1 - 2))).natDegree ≤
            m + 1 - 2 := by
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        exact (natDegree_C_mul_le _ _).trans (by simp)
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_neg _).trans_le hsum_deg) hlast)

/-- Corollary 6.4 (`\label{cor:pChar}`, `paper.tex:1282-1283`): for $k \ge 3$,
$\deg_t(\mathsf{p}_k(\mathrm{Char}_{A(T_t)})) = k - 2$ and its leading coefficient is
$\frac{k}{(k-2)!}$. -/
theorem natDegree_and_leadingCoeff_almostTransitiveCharPowerPoly {k : ℕ} (hk : 3 ≤ k) :
    (almostTransitiveCharPowerPoly k).natDegree = k - 2 ∧
      polyTopCoeff (almostTransitiveCharPowerPoly k) 0 = (k : ℚ) / ((k - 2).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmain :
      almostTransitiveCharPowerPoly (m + 1) =
        C ((m + 1 : ℕ) : ℚ) * binomPoly (m + 1 - 2) -
          ∑ i ∈ Icc 1 m, (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
            almostTransitiveCharPowerPoly (m + 1 - i) := by
    rw [almostTransitiveCharPowerPoly_succ, ite_eq_right_iff.mpr (fun h ↦ by omega)]; ring
  have hsum_deg :
      (∑ i ∈ Icc 1 m, (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
          almostTransitiveCharPowerPoly (m + 1 - i)).degree <
        (C ((m + 1 : ℕ) : ℚ) * binomPoly (m + 1 - 2)).degree := by
    rw [degree_C_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
      degree_eq_natDegree (binomPoly_ne_zero _), natDegree_binomPoly]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi ↦ ?_)
    rw [mem_Icc] at hi
    by_cases hi2 : i ≤ 2
    · simp [hi2]
    · by_cases hmi : m + 1 - i ≤ 2
      · rcases (by omega : m + 1 - i = 1 ∨ m + 1 - i = 2) with h1 | h1 <;> simp [h1]
      · have hct :
            (if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)).degree ≤
              ((i - 2 : ℕ) : WithBot ℕ) := by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi2), degree_neg]
          exact degree_le_natDegree.trans (by simp)
        have hp := natDegree_almostTransitiveCharPowerPoly_le (k := m + 1 - i) (by omega)
        calc
          ((if i ≤ 2 then (0 : ℚ[X]) else -binomPoly (i - 2)) *
              almostTransitiveCharPowerPoly (m + 1 - i)).degree
              ≤ _ := degree_mul_le _ _
          _ ≤ ((i - 2 : ℕ) : WithBot ℕ) + ((m + 1 - i - 2 : ℕ) : WithBot ℕ) :=
                add_le_add hct (degree_le_natDegree.trans (Nat.cast_le.mpr hp))
          _ < ((m + 1 - 2 : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add, Nat.cast_lt]; omega
  refine ⟨by
    rw [hmain, sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hsum_deg),
      natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), natDegree_binomPoly], ?_⟩
  rw [hmain, polyTopCoeff_zero_right, sub_eq_add_neg,
    leadingCoeff_add_of_degree_lt' (by simpa using hsum_deg),
    show C ((m + 1 : ℕ) : ℚ) * binomPoly (m + 1 - 2) =
      C (((m + 1 : ℕ) : ℚ) * (((m + 1 - 2).factorial : ℕ) : ℚ)⁻¹) *
        descPochhammer ℚ (m + 1 - 2) by rw [binomPoly_def, ← mul_assoc, ← C_mul],
    (monic_descPochhammer ℚ (m + 1 - 2)).leadingCoeff_C_mul, div_eq_mul_inv]

/-! ### Lemma 6.5: Walk Polynomial Coefficients of Almost-Transitive Tournaments -/

private noncomputable def atZeroWalkPoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | 2 => X
  | k + 3 =>
    (binomPoly (k + 2)).comp (X + 1) +
      ∑ i ∈ Icc 3 (k + 2), binomPoly (i - 2) * atZeroWalkPoly (k + 3 - max 3 i)
termination_by m => m
decreasing_by omega

private lemma atZeroWalkPoly_one : atZeroWalkPoly 1 = 1 := by rw [atZeroWalkPoly]
private lemma atZeroWalkPoly_two : atZeroWalkPoly 2 = X := by rw [atZeroWalkPoly]

private lemma atZeroWalkPoly_succ3 {m : ℕ} (hm : 3 ≤ m) :
    atZeroWalkPoly m =
      (binomPoly (m - 1)).comp (X + 1) +
        ∑ i ∈ Icc 3 (m - 1), binomPoly (i - 2) * atZeroWalkPoly (m - i) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  conv_lhs => rw [atZeroWalkPoly]
  rw [show k + 3 - 1 = k + 2 by omega]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [Nat.max_eq_right (mem_Icc.mp hi).1]

/-- Rational polynomial in $t$ giving $\mathsf{c}_k(\mathrm{Walk}_{T_t, d}) =
\mathbf{1}^\top A(T_t)^{k-1} \mathbf{1}$ for $1 \le k \le d$ (`paper.tex:1291-1300`,
Lemma 6.5). -/
noncomputable def almostTransitiveWalkCoeffPoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => X + C 2
  | 2 => (binomPoly 2).comp (X + C 2)
  | k + 3 =>
    (binomPoly (k + 3)).comp (X + C 2) + atZeroWalkPoly (k + 2) + X * atZeroWalkPoly (k + 1) +
      ∑ i ∈ Icc 3 (k + 2), (binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k + 3 - i)

@[simp] theorem almostTransitiveWalkCoeffPoly_zero :
    almostTransitiveWalkCoeffPoly 0 = 0 := by rw [almostTransitiveWalkCoeffPoly]

@[simp] theorem almostTransitiveWalkCoeffPoly_one :
    almostTransitiveWalkCoeffPoly 1 = X + C 2 := by rw [almostTransitiveWalkCoeffPoly]

@[simp] theorem almostTransitiveWalkCoeffPoly_two :
    almostTransitiveWalkCoeffPoly 2 = (binomPoly 2).comp (X + C 2) := by
  rw [almostTransitiveWalkCoeffPoly]

private lemma almostTransitiveWalkCoeffPoly_ge3 {k : ℕ} (hk : 3 ≤ k) :
    almostTransitiveWalkCoeffPoly k =
      (binomPoly k).comp (X + C 2) + atZeroWalkPoly (k - 1) + X * atZeroWalkPoly (k - 2) +
        ∑ i ∈ Icc 3 (k - 1), (binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [almostTransitiveWalkCoeffPoly]
  simp

private lemma binomPoly_comp_X_add_one_deg_lead (n : ℕ) (hn : 1 ≤ n) :
    ((binomPoly n).comp (X + 1)).natDegree = n ∧
      ((binomPoly n).comp (X + 1)).leadingCoeff = ((n.factorial : ℕ) : ℚ)⁻¹ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [binomPoly_comp_X_add_one]
  have hlt : (binomPoly r).degree < (binomPoly (r + 1)).degree := by
    rw [degree_eq_natDegree (binomPoly_ne_zero _), degree_eq_natDegree (binomPoly_ne_zero _),
      natDegree_binomPoly, natDegree_binomPoly, Nat.cast_lt]
    omega
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans (natDegree_binomPoly _),
    (leadingCoeff_add_of_degree_lt' hlt).trans (leadingCoeff_binomPoly _)⟩

private theorem atZeroWalkPoly_deg_lead :
    ∀ m : ℕ, 1 ≤ m →
      (atZeroWalkPoly m).natDegree = m - 1 ∧
        (atZeroWalkPoly m).leadingCoeff = (((m - 1).factorial : ℕ) : ℚ)⁻¹ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · simp [atZeroWalkPoly_one]
    · simp [atZeroWalkPoly_two]
    · have hbin := binomPoly_comp_X_add_one_deg_lead (m - 1) (by omega)
      have hbin_ne : (binomPoly (m - 1)).comp (X + 1) ≠ 0 := fun h ↦ by
        have hl := congrArg Polynomial.leadingCoeff h
        rw [hbin.2, leadingCoeff_zero] at hl
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hl
      have hsum :
          (∑ i ∈ Icc 3 (m - 1), binomPoly (i - 2) * atZeroWalkPoly (m - i)).degree <
            ((binomPoly (m - 1)).comp (X + 1)).degree := by
        rw [degree_eq_natDegree hbin_ne, hbin.1]
        refine (degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi ↦ ?_)
        rw [mem_Icc] at hi
        have hmi : (atZeroWalkPoly (m - i)).natDegree ≤ m - i - 1 :=
          (ih (m - i) (by omega) (by omega)).1.le
        calc
          (binomPoly (i - 2) * atZeroWalkPoly (m - i)).degree
              ≤ (binomPoly (i - 2)).degree + (atZeroWalkPoly (m - i)).degree := degree_mul_le _ _
          _ ≤ ((i - 2 : ℕ) : WithBot ℕ) + ((m - i - 1 : ℕ) : WithBot ℕ) :=
                add_le_add (degree_le_natDegree.trans (by simp))
                  (degree_le_natDegree.trans (Nat.cast_le.mpr hmi))
          _ < ((m - 1 : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add, Nat.cast_lt]; omega
      rw [atZeroWalkPoly_succ3 hm3]
      exact ⟨(natDegree_add_eq_left_of_degree_lt hsum).trans hbin.1,
        (leadingCoeff_add_of_degree_lt' hsum).trans hbin.2⟩

private theorem sum_Icc3_walkTerm_coeff {k : ℕ} (hk : 3 ≤ k) :
    (∑ i ∈ Icc 3 (k - 1), (binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)).natDegree ≤
        k - 2 ∧
      (∑ i ∈ Icc 3 (k - 1), (binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)).coeff
          (k - 2) =
        ∑ i ∈ Icc 3 (k - 1),
          (((i - 1).factorial : ℕ) : ℚ)⁻¹ * (((k - i - 1).factorial : ℕ) : ℚ)⁻¹ := by
  have hterm : ∀ i ∈ Icc 3 (k - 1),
      ((binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)).natDegree ≤ k - 2 ∧
        ((binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)).coeff (k - 2) =
          (((i - 1).factorial : ℕ) : ℚ)⁻¹ * (((k - i - 1).factorial : ℕ) : ℚ)⁻¹ := by
    intro i hi
    rw [mem_Icc] at hi
    have ⟨hd1, hl1⟩ := binomPoly_comp_X_add_one_deg_lead (i - 1) (by omega)
    have ⟨hd2, hl2⟩ := atZeroWalkPoly_deg_lead (k - i) (by omega)
    have hmul_deg : ((binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)).natDegree ≤
        k - 2 := natDegree_mul_le.trans (by omega)
    have hadd_eq : i - 1 + (k - i - 1) = k - 2 := by omega
    rw [leadingCoeff, hd1] at hl1
    rw [leadingCoeff, hd2] at hl2
    refine ⟨hmul_deg, ?_⟩
    rw [← hadd_eq, coeff_mul_add_eq_of_natDegree_le hd1.le hd2.le, hl1, hl2]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (hterm i hi).1, ?_⟩
  rw [← lcoeff_apply, map_sum]
  exact sum_congr rfl fun i hi ↦ by simpa [lcoeff_apply] using (hterm i hi).2

private theorem sum_inv_factorial_two_pow (n : ℕ) :
    (((n.factorial : ℕ) : ℚ)⁻¹ + (if 1 ≤ n then (((n - 1).factorial : ℕ) : ℚ)⁻¹ else 0) +
      ∑ i ∈ Icc 3 (n + 1), (((i - 1).factorial : ℕ) : ℚ)⁻¹ *
        (((n + 1 - i).factorial : ℕ) : ℚ)⁻¹) =
      (2 : ℚ) ^ n / ((n.factorial : ℕ) : ℚ) := by
  rcases n with _ | m
  · simp
  · have hIcc : ∑ i ∈ Icc 3 (m + 2), (((i - 1).factorial : ℕ) : ℚ)⁻¹ *
        (((m + 2 - i).factorial : ℕ) : ℚ)⁻¹ =
        ∑ j ∈ Icc 2 (m + 1),
          ((j.factorial : ℕ) : ℚ)⁻¹ * (((m + 1 - j).factorial : ℕ) : ℚ)⁻¹ := by
      refine sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; simp only [mem_Icc] at hi; rw [show m + 2 - i = m + 1 - (i - 1) by omega]
    have hbin : (2 : ℚ) ^ (m + 1) =
        1 + ((m + 1 : ℕ) : ℚ) + ∑ j ∈ Icc 2 (m + 1), ((m + 1).choose j : ℚ) := by
      have hr : range (m + 2) = insert 0 (insert 1 (Icc 2 (m + 1))) := by
        ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
      have hs : (∑ j ∈ range (m + 2), ((m + 1).choose j : ℚ)) = (2 : ℚ) ^ (m + 1) := by
        exact_mod_cast Nat.sum_range_choose (m + 1)
      rw [hr, sum_insert (by simp), sum_insert (by simp)] at hs
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.cast_add] at hs
      push_cast; linarith
    have hterm : ∀ j ∈ Icc 2 (m + 1),
        ((j.factorial : ℕ) : ℚ)⁻¹ * (((m + 1 - j).factorial : ℕ) : ℚ)⁻¹ =
          ((m + 1).choose j : ℚ) / (((m + 1).factorial : ℕ) : ℚ) := fun j hj ↦ by
      rw [mem_Icc] at hj
      have hq : ((m + 1).choose j : ℚ) * (j.factorial : ℚ) * ((m + 1 - j).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj.2
      have hf1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((m + 1 - j).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2, hf3]; linarith
    have hm_sub : ((m.factorial : ℕ) : ℚ)⁻¹ =
        ((m + 1 : ℕ) : ℚ) / (((m + 1).factorial : ℕ) : ℚ) := by
      have hf : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmp : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hf]; field_simp [hf0, hmp]
    have hsum_eq : ∑ j ∈ Icc 2 (m + 1), ((j.factorial : ℕ) : ℚ)⁻¹ *
        (((m + 1 - j).factorial : ℕ) : ℚ)⁻¹ =
        (∑ j ∈ Icc 2 (m + 1), ((m + 1).choose j : ℚ)) / (((m + 1).factorial : ℕ) : ℚ) := by
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun j hj ↦ by rw [hterm j hj, div_eq_mul_inv]
    have h1m : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1m h), Nat.add_sub_cancel, hIcc, hsum_eq,
      hm_sub, hbin]
    have hf3 : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf3]

private theorem walkCoeff_deg_and_top3 {k : ℕ} (hk : 3 ≤ k) :
    (almostTransitiveWalkCoeffPoly k).natDegree = k ∧
      ∀ i ∈ ({0, 1, 2} : Finset ℕ),
        polyTopCoeff (almostTransitiveWalkCoeffPoly k) i =
          polyTopCoeff (binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2) +
            C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)) i := by
  obtain ⟨r, hr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hcomp : (binomPoly k).comp (X + C 2) =
      binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2) := by
    have hs := binomPoly_comp_X_add_two r
    rw [show (2 : ℚ) • binomPoly (r + 1) = (2 : ℚ[X]) * binomPoly (r + 1) by
      rw [smul_eq_C_mul, map_ofNat]] at hs
    rw [hr]; exact hs
  set P := binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2)
  set R := atZeroWalkPoly (k - 1) + X * atZeroWalkPoly (k - 2) +
    ∑ i ∈ Icc 3 (k - 1), (binomPoly (i - 1)).comp (X + 1) * atZeroWalkPoly (k - i)
  have hmain : almostTransitiveWalkCoeffPoly k = P + R := by
    rw [almostTransitiveWalkCoeffPoly_ge3 hk, hcomp]; ring
  have hP_deg : P.natDegree = k := by
    have h2 : (2 * binomPoly (k - 1) + binomPoly (k - 2)).degree < (binomPoly k).degree := by
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (degree_mul_le _ _).trans_lt ?_
        rw [← map_ofNat C 2, degree_C two_ne_zero, zero_add,
          degree_eq_natDegree (binomPoly_ne_zero _), degree_eq_natDegree (binomPoly_ne_zero _)]
        simp; omega
      · rw [degree_eq_natDegree (binomPoly_ne_zero _), degree_eq_natDegree (binomPoly_ne_zero _)]
        simp; omega
    rw [show P = binomPoly k + (2 * binomPoly (k - 1) + binomPoly (k - 2)) by ring,
      natDegree_add_eq_left_of_degree_lt h2, natDegree_binomPoly]
  have hP_ne : P ≠ 0 := fun h ↦ by have := congrArg natDegree h; simp [hP_deg] at this; omega
  have hR_deg : R.natDegree ≤ k - 2 := by
    have h1 := (atZeroWalkPoly_deg_lead (k - 1) (by omega)).1
    have h2 : (X * atZeroWalkPoly (k - 2)).natDegree ≤ k - 2 :=
      natDegree_mul_le.trans
        (by rw [natDegree_X, (atZeroWalkPoly_deg_lead (k - 2) (by omega)).1]; omega)
    exact (natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le (by omega) h2))
        (sum_Icc3_walkTerm_coeff hk).1)
  have hR_lt : R.degree < P.degree := by
    refine (degree_le_natDegree.trans (Nat.cast_le.mpr hR_deg)).trans_lt ?_
    rw [degree_eq_natDegree hP_ne, hP_deg, Nat.cast_lt]; omega
  have hdeg_eq : (almostTransitiveWalkCoeffPoly k).natDegree = k := by
    rw [hmain, natDegree_add_eq_left_of_degree_lt hR_lt, hP_deg]
  have hR_coeff : R.coeff (k - 2) = (2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ) := by
    have h1 : (atZeroWalkPoly (k - 1)).coeff (k - 2) = (((k - 2).factorial : ℕ) : ℚ)⁻¹ := by
      have ⟨hd, hl⟩ := atZeroWalkPoly_deg_lead (k - 1) (by omega)
      rw [leadingCoeff, hd, show k - 1 - 1 = k - 2 by omega] at hl
      exact hl
    have h2 : (X * atZeroWalkPoly (k - 2)).coeff (k - 2) =
        if 1 ≤ k - 2 then (((k - 3).factorial : ℕ) : ℚ)⁻¹ else 0 := by
      rcases eq_or_ne k 3 with rfl | hk4
      · simp [atZeroWalkPoly_one]
      · have ⟨hd, hl⟩ := atZeroWalkPoly_deg_lead (k - 2) (by omega)
        have hk32 : 1 ≤ k - 2 := by omega
        rw [leadingCoeff, hd, show k - 2 - 1 = k - 3 by omega] at hl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk32 h), mul_comm X]
        conv_lhs => arg 2; rw [show k - 2 = (k - 3) + 1 by omega]
        rw [coeff_mul_X, hl]
    have h3 := (sum_Icc3_walkTerm_coeff hk).2
    simp only [R, coeff_add, h1, h2, h3]
    have hsum_id := sum_inv_factorial_two_pow (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 - 1 = k - 3 by omega] at hsum_id
    have hsum_eq :
        ∑ i ∈ Icc 3 (k - 1), (((i - 1).factorial : ℕ) : ℚ)⁻¹ *
            (((k - i - 1).factorial : ℕ) : ℚ)⁻¹ =
          ∑ i ∈ Icc 3 (k - 1), (((i - 1).factorial : ℕ) : ℚ)⁻¹ *
            (((k - 1 - i).factorial : ℕ) : ℚ)⁻¹ :=
      sum_congr rfl fun i hi ↦ by rw [mem_Icc] at hi; rw [show k - i - 1 = k - 1 - i by omega]
    rw [hsum_eq]; exact hsum_id
  have hQ_deg : (P + C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).natDegree =
      k := by
    have hlt : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).degree <
        P.degree := by
      have hle : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).natDegree ≤
          k - 2 := (natDegree_C_mul_le _ _).trans (by simp)
      refine (degree_le_natDegree.trans (Nat.cast_le.mpr hle)).trans_lt ?_
      rw [degree_eq_natDegree hP_ne, hP_deg, Nat.cast_lt]; omega
    rw [natDegree_add_eq_left_of_degree_lt hlt, hP_deg]
  refine ⟨hdeg_eq, fun i hi ↦ ?_⟩
  have hid : i ≤ k := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  rw [polyTopCoeff_of_le (by rw [hdeg_eq]; exact hid),
    polyTopCoeff_of_le (by rw [hQ_deg]; exact hid), hdeg_eq, hQ_deg, hmain]
  rw [coeff_add P R (k - i), coeff_add P _ (k - i), coeff_C_mul_X_pow]
  congr 1
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right_iff.mpr (by omega)]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right_iff.mpr (by omega)]
  · rw [ite_eq_left_iff.mpr (by omega), hR_coeff]

private theorem almostTransitiveWalkCoeffPoly_eq_sum_atZeroWalkPoly {k : ℕ} (hk : 3 ≤ k) :
    almostTransitiveWalkCoeffPoly k =
      atZeroWalkPoly (k + 1) + atZeroWalkPoly k + atZeroWalkPoly (k - 1) := by
  rw [almostTransitiveWalkCoeffPoly_ge3 hk, atZeroWalkPoly_succ3 (by omega : 3 ≤ k + 1),
    atZeroWalkPoly_succ3 hk]
  have hk_sub : k + 1 - 1 = k := by omega
  rw [hk_sub]
  have hrange : Icc 3 k = insert 3 (Icc 4 k) := by ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hrange, sum_insert (by simp), show (3 - 2 : ℕ) = 1 from rfl,
    show k + 1 - 3 = k - 2 by omega, binomPoly_one]
  have hshift :
      ∑ i ∈ Icc 4 k, binomPoly (i - 2) * atZeroWalkPoly (k + 1 - i) =
        ∑ r ∈ Icc 3 (k - 1), binomPoly (r - 1) * atZeroWalkPoly (k - r) :=
    sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun r hr ↦ by
        rw [mem_Icc] at hr
        exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by
        rw [mem_Icc] at hi
        rw [show i - 1 - 1 = i - 2 by omega, show k - (i - 1) = k + 1 - i by omega])
  have hcompk : (binomPoly k).comp (X + C 2) =
      (binomPoly k).comp (X + 1) + (binomPoly (k - 1)).comp (X + 1) := by
    have h1 := congrArg (fun p : ℚ[X] ↦ p.comp (X + 1)) (binomPoly_comp_X_add_one (k - 1))
    rw [show k - 1 + 1 = k by omega, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp, Polynomial.add_comp] at h1
    rw [show (X + 1 + 1 : ℚ[X]) = X + C 2 by rw [add_assoc, map_ofNat C 2]; norm_num] at h1
    exact h1
  have hsum_comb :
      ∑ r ∈ Icc 3 (k - 1), (binomPoly (r - 1)).comp (X + 1) * atZeroWalkPoly (k - r) =
        ∑ r ∈ Icc 3 (k - 1), binomPoly (r - 1) * atZeroWalkPoly (k - r) +
          ∑ r ∈ Icc 3 (k - 1), binomPoly (r - 2) * atZeroWalkPoly (k - r) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_Icc] at hr
    have hb := binomPoly_comp_X_add_one (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega] at hb
    rw [hb, add_mul]
  rw [hshift, hcompk, hsum_comb]; ring

private noncomputable def atWalkVec (t m : ℕ) (i : Fin (t + 2)) : ℤ :=
  (((almostTransitiveTournament t).adjMatrix ℤ ^ m) *ᵥ onesVec (Fin (t + 2))) i

private theorem atWalkVec_zero (t : ℕ) (i : Fin (t + 2)) : atWalkVec t 0 i = 1 := by
  simp [atWalkVec]

private theorem atWalkVec_succ (t m : ℕ) (i : Fin (t + 2)) :
    atWalkVec t (m + 1) i =
      ∑ j : Fin (t + 2), (almostTransitiveTournament t).adjMatrix ℤ i j * atWalkVec t m j := by
  dsimp [atWalkVec]
  rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]

private theorem atWalkVec_last (t m : ℕ) :
    atWalkVec t (m + 1) (Fin.last (t + 1)) = atWalkVec t m 0 := by
  classical
  rw [atWalkVec_succ, sum_eq_single (0 : Fin (t + 2))]
  · have hadj : (almostTransitiveTournament t).Adj (Fin.last (t + 1)) 0 := by
      simp [almostTransitiveTournament_adj]
    rw [Digraph.adjMatrix_apply_of_adj hadj, one_mul]
  · intro j _ hj
    have hadj : ¬ (almostTransitiveTournament t).Adj (Fin.last (t + 1)) j := by
      simp only [almostTransitiveTournament_adj, Fin.val_last, not_or, not_and]
      have := j.isLt
      exact ⟨fun h _ ↦ by omega, fun _ hj0 ↦ hj (Fin.ext hj0)⟩
    rw [Digraph.adjMatrix_apply_of_not_adj hadj, zero_mul]
  · intro hnot; exact absurd (mem_univ _) hnot

private noncomputable def midVerts (t : ℕ) : Finset (Fin (t + 2)) :=
  Finset.univ.filter fun j : Fin (t + 2) ↦ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ t

private theorem atWalkVec_zero_eq_sum (t m : ℕ) :
    atWalkVec t (m + 1) 0 = ∑ j ∈ midVerts t, atWalkVec t m j := by
  classical
  rw [atWalkVec_succ, midVerts, Finset.sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  have hadj : (almostTransitiveTournament t).Adj 0 j ↔ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ t := by
    have hj : (j : ℕ) < t + 2 := j.isLt
    rw [almostTransitiveTournament_adj, Fin.val_zero]
    constructor
    · rintro (⟨hpos, hne⟩ | ⟨h0, _⟩)
      · have hne' : (j : ℕ) ≠ t + 1 := fun h ↦ hne ⟨rfl, h⟩
        exact ⟨hpos, Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne')⟩
      · exact absurd h0 (Nat.zero_ne_add_one t)
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, fun ⟨_, hj'⟩ ↦ by omega⟩
  by_cases h : (almostTransitiveTournament t).Adj 0 j
  · rw [Digraph.adjMatrix_apply_of_adj h, one_mul,
      ite_eq_left_iff.mpr fun h1 ↦ absurd (hadj.mp h) h1]
  · rw [Digraph.adjMatrix_apply_of_not_adj h, zero_mul,
      ite_eq_right_iff.mpr fun h1 ↦ absurd (hadj.mpr h1) h]

private theorem atWalkVec_mid_top {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    atWalkVec t (m + 1) ⟨t, by omega⟩ = atWalkVec t m (Fin.last (t + 1)) := by
  classical
  rw [atWalkVec_succ, sum_eq_single (Fin.last (t + 1))]
  · have hadj : (almostTransitiveTournament t).Adj ⟨t, by omega⟩ (Fin.last (t + 1)) := by
      simp [almostTransitiveTournament_adj]; omega
    rw [Digraph.adjMatrix_apply_of_adj hadj, one_mul]
  · intro j _ hj
    have hadj : ¬ (almostTransitiveTournament t).Adj ⟨t, by omega⟩ j := by
      simp only [almostTransitiveTournament_adj, not_or, not_and]
      have hle : (j : ℕ) < t + 2 := j.isLt
      have hjne : (j : ℕ) ≠ t + 1 := fun h ↦ hj (Fin.ext (by simpa [Fin.val_last] using h))
      exact ⟨fun h _ ↦ by omega, fun h _ ↦ by omega⟩
    rw [Digraph.adjMatrix_apply_of_not_adj hadj, zero_mul]
  · intro hnot; exact absurd (mem_univ _) hnot

private theorem atWalkVec_mid_step {t i : ℕ} (hi1 : 1 ≤ i) (hit : i < t) (m : ℕ) :
    atWalkVec t (m + 1) ⟨i, by omega⟩ =
      atWalkVec t m ⟨i + 1, by omega⟩ + atWalkVec t (m + 1) ⟨i + 1, by omega⟩ := by
  classical
  rw [atWalkVec_succ, atWalkVec_succ]
  have his : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ t),
      (∑ j : Fin (t + 2), (almostTransitiveTournament t).adjMatrix ℤ ⟨r, by omega⟩ j *
        atWalkVec t m j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (t + 2) ↦ r + 1 ≤ (j : ℕ)), atWalkVec t m j := by
    intro r hr1 hr
    rw [Finset.sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    have hadj : (almostTransitiveTournament t).Adj ⟨r, by omega⟩ j ↔ r + 1 ≤ (j : ℕ) := by
      simp only [almostTransitiveTournament_adj]; omega
    by_cases h : (almostTransitiveTournament t).Adj ⟨r, by omega⟩ j
    · rw [Digraph.adjMatrix_apply_of_adj h, one_mul,
        ite_eq_left_iff.mpr fun h1 ↦ absurd (hadj.mp h) h1]
    · rw [Digraph.adjMatrix_apply_of_not_adj h, zero_mul,
        ite_eq_right_iff.mpr fun h1 ↦ absurd (hadj.mpr h1) h]
  rw [his i hi1 (by omega), his (i + 1) (by omega) hit]
  have hsplit :
      Finset.univ.filter (fun j : Fin (t + 2) ↦ i + 1 ≤ (j : ℕ)) =
        insert ⟨i + 1, by omega⟩
          (Finset.univ.filter (fun j : Fin (t + 2) ↦ i + 1 + 1 ≤ (j : ℕ))) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hsplit, sum_insert (by simp)]

private noncomputable def atBaseWalk (t : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | m + 2 => atWalkVec t m 0

private theorem atWalkVec_mid_top_base {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    atWalkVec t m ⟨t, by omega⟩ = atBaseWalk t m := by
  rcases m with _ | _ | m
  · simp [atWalkVec_zero, atBaseWalk]
  · rw [atWalkVec_mid_top ht, atWalkVec_zero]; rfl
  · rw [atWalkVec_mid_top ht, atWalkVec_last]; rfl

private theorem atWalkVec_mid_eq {t : ℕ} (ht : 1 ≤ t) :
    ∀ d : ℕ, d ≤ t - 1 → ∀ m : ℕ,
      atWalkVec t m ⟨t - d, by omega⟩ =
        ∑ j ∈ range (m + 1), ((d.choose j : ℕ) : ℤ) * atBaseWalk t (m - j) := by
  intro d
  induction d with
  | zero =>
    intro _ m
    rw [show (⟨t - 0, by omega⟩ : Fin (t + 2)) = ⟨t, by omega⟩ from Fin.ext (Nat.sub_zero t),
      atWalkVec_mid_top_base ht m, sum_range_succ,
      show ∑ j ∈ range m, ((Nat.choose 0 j : ℕ) : ℤ) * atBaseWalk t (m - j) =
        if m = 0 then 0 else ((Nat.choose 0 0 : ℕ) : ℤ) * atBaseWalk t m by
        rcases m with _ | m
        · simp
        · rw [ite_eq_right_iff.mpr (by omega), sum_eq_single 0]
          · simp
          · intro j hj hne; rw [mem_range] at hj
            simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
          · intro hnot; exact absurd (mem_range.mpr (Nat.succ_pos m)) hnot]
    rcases m with _ | m <;> simp
  | succ d ih =>
    intro hd m
    have hd_le : d ≤ t - 1 := by omega
    rcases m with _ | m
    · simp [atWalkVec_zero, atBaseWalk]
    · have hstep := atWalkVec_mid_step (by omega : 1 ≤ t - (d + 1)) (by omega : t - (d + 1) < t) m
      have hfi : (⟨t - (d + 1) + 1, by omega⟩ : Fin (t + 2)) = ⟨t - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfi] at hstep
      rw [hstep, ih hd_le m, ih hd_le (m + 1)]
      have h1 : ∑ j ∈ range (m + 1), ((d.choose j : ℕ) : ℤ) * atBaseWalk t (m - j) =
          ∑ j ∈ Icc 1 (m + 1), ((d.choose (j - 1) : ℕ) : ℤ) * atBaseWalk t (m + 1 - j) :=
        sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ by rw [mem_range] at hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun j₁ _ j₂ _ heq ↦ by omega)
          (fun r hr ↦ by rw [mem_Icc] at hr; exact ⟨r - 1, mem_range.mpr (by omega), by omega⟩)
          (fun j _ ↦ by simp)
      have hr1 : range (m + 2) = insert 0 (Icc 1 (m + 1)) := by
        ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h1, hr1, sum_insert (by simp), sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [← add_assoc, add_comm _ (atBaseWalk t (m + 1)), add_assoc]; congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_Icc] at hj
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [Nat.succ_sub_one, Nat.choose_succ_succ]
      push_cast; ring

private theorem sum_range_choose_right (t j : ℕ) :
    ∑ d ∈ range t, d.choose j = t.choose (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

private theorem sum_mid_atWalkVec {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    ∑ i ∈ midVerts t, atWalkVec t m i =
      ∑ j ∈ range (m + 1), ((t.choose (j + 1) : ℕ) : ℤ) * atBaseWalk t (m - j) := by
  have hbij : ∑ i ∈ midVerts t, atWalkVec t m i =
      ∑ d ∈ range t, atWalkVec t m ⟨t - d, by omega⟩ :=
    sum_bij (fun i _ ↦ t - (i : ℕ))
      (fun i hi ↦ by
        rw [midVerts, mem_filter] at hi
        exact mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        rw [midVerts, mem_filter] at hi₁ hi₂
        exact Fin.ext (by omega))
      (fun d hd ↦ by
        rw [mem_range] at hd
        refine ⟨⟨t - d, by omega⟩, ?_, by dsimp; omega⟩
        rw [midVerts, mem_filter]; exact ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun i hi ↦ by
        rw [midVerts, mem_filter] at hi
        exact congrArg (atWalkVec t m) (Fin.ext (by dsimp; omega)))
  rw [hbij]
  calc
    ∑ d ∈ range t, atWalkVec t m ⟨t - d, by omega⟩
        = ∑ d ∈ range t, ∑ j ∈ range (m + 1), ((d.choose j : ℕ) : ℤ) * atBaseWalk t (m - j) :=
          sum_congr rfl fun d hd ↦ atWalkVec_mid_eq ht d (by rw [mem_range] at hd; omega) m
    _ = ∑ j ∈ range (m + 1), (∑ d ∈ range t, ((d.choose j : ℕ) : ℤ)) * atBaseWalk t (m - j) := by
          rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by rw [← sum_mul]
    _ = ∑ j ∈ range (m + 1), ((t.choose (j + 1) : ℕ) : ℤ) * atBaseWalk t (m - j) :=
          sum_congr rfl fun j _ ↦ by rw [← Nat.cast_sum, sum_range_choose_right]

private theorem atWalkVec_zero_one (t : ℕ) : atWalkVec t 1 0 = (t : ℤ) := by
  rw [atWalkVec_zero_eq_sum]
  have he : ↥(midVerts t) ≃ Fin t :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨(j : ℕ) - 1, by rw [midVerts, mem_filter] at hj; omega⟩
      invFun := fun i ↦
        ⟨⟨i.1 + 1, by have hi : (i : ℕ) < t := i.isLt; omega⟩,
          by
            rw [midVerts, mem_filter]
            refine ⟨mem_univ _, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; have hi : (i : ℕ) < t := i.isLt; omega⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        rw [midVerts, mem_filter] at hj
        exact Subtype.ext (Fin.ext (by dsimp only; omega))
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  have hcard : (midVerts t).card = t := by
    rw [← Fintype.card_coe, Fintype.card_congr he, Fintype.card_fin]
  simp [atWalkVec_zero, hcard]

private theorem atWalkVec_zero_succ2 (t k : ℕ) :
    atWalkVec t (k + 2) 0 =
      ((t + 1).choose (k + 2) : ℤ) +
        ∑ r ∈ Icc 1 k, (t.choose r : ℤ) * atWalkVec t (k - r) 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [atWalkVec_zero_eq_sum]
    have hemp : midVerts 0 = ∅ := by
      ext j; rw [midVerts, mem_filter]; simp only [mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty, Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2), Nat.cast_zero, zero_add]
    symm
    exact sum_eq_zero fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt (mem_Icc.mp hr).1, Nat.cast_zero, zero_mul]
  · have ht : 1 ≤ t := Nat.pos_of_ne_zero ht0
    rw [atWalkVec_zero_eq_sum, sum_mid_atWalkVec ht (k + 1)]
    have hsplit : range (k + 2) = insert (k + 1) (insert k (range k)) := by
      ext j; simp only [mem_range, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
    have hbase0 : atBaseWalk t (k + 1 - (k + 1)) = 1 := by simp [atBaseWalk]
    have hbase1 : atBaseWalk t (k + 1 - k) = 1 := by
      rw [show k + 1 - k = 1 by omega]; rfl
    rw [hbase0, hbase1, mul_one, mul_one, ← add_assoc, ← Nat.cast_add, add_comm (t.choose (k + 2)),
      Nat.choose_succ_succ' t (k + 1), show k + 1 + 1 = k + 2 by omega]
    have hsub : ∑ j ∈ range k, ((t.choose (j + 1) : ℕ) : ℤ) * atBaseWalk t (k + 1 - j) =
        ∑ r ∈ Icc 1 k, (t.choose r : ℤ) * atWalkVec t (k - r) 0 :=
      sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by rw [mem_range] at hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ heq ↦ by omega)
        (fun r hr ↦ by rw [mem_Icc] at hr; exact ⟨r - 1, mem_range.mpr (by omega), by omega⟩)
        (fun j hj ↦ by
          rw [mem_range] at hj
          rw [show k + 1 - j = (k - (j + 1)) + 2 by omega]; rfl)
    rw [hsub]

private theorem eval_atZeroWalkPoly (t : ℕ) :
    ∀ m : ℕ, (atZeroWalkPoly (m + 1)).eval (t : ℚ) = (atWalkVec t m 0 : ℚ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
    · simp [atZeroWalkPoly_one, atWalkVec_zero]
    · simp [atZeroWalkPoly_two, atWalkVec_zero_one]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [atZeroWalkPoly_succ3 (by omega : 3 ≤ k + 3), atWalkVec_zero_succ2]
      simp only [eval_add, eval_comp, eval_X, eval_one, eval_finsetSum, eval_mul,
        show k + 3 - 1 = k + 2 by omega, show (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) by push_cast; ring,
        eval_binomPoly_natCast, Int.cast_add, Int.cast_natCast, Int.cast_sum, Int.cast_mul]
      congr 1
      refine sum_bij (fun i _ ↦ i - 2)
        (fun i hi ↦ by rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
        (fun r hr ↦ by
          rw [mem_Icc] at hr
          exact ⟨r + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by
          rw [mem_Icc] at hi
          rw [show k + 3 - i = (k - (i - 2)) + 1 by omega, ih (k - (i - 2)) (by omega)])

private theorem walkSum_almostTransitive_eq_sum_atWalkVec (t m : ℕ) :
    walkSum ((almostTransitiveTournament t).adjMatrix ℤ) m =
      ∑ i : Fin (t + 2), atWalkVec t m i := by
  rw [walkSum_eq_sum]
  exact sum_congr rfl fun i _ ↦ by
    simp [atWalkVec, Matrix.mulVec, dotProduct]

private lemma univ_eq_insert_midVerts (t : ℕ) :
    (Finset.univ : Finset (Fin (t + 2))) =
      insert 0 (insert (Fin.last (t + 1)) (midVerts t)) := by
  ext i
  simp only [mem_univ, true_iff, mem_insert, midVerts, mem_filter, true_and]
  have hi : (i : ℕ) ≤ t + 1 := Nat.lt_succ_iff.mp i.isLt
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · exact Or.inl (Fin.ext hi0)
  · rcases eq_or_ne (i : ℕ) (t + 1) with hil | hil
    · exact Or.inr (Or.inl (Fin.ext (by simpa [Fin.val_last] using hil)))
    · exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hi0,
        Nat.le_of_lt_succ (lt_of_le_of_ne hi hil)⟩)

/-- Evaluation identity in Lemma 6.5 (`\label{lem:eWalk}`, `paper.tex:1291-1300`): for
$1 \le k \le d$, $\mathsf{c}_k(\mathrm{Walk}_{T_t, d})$ equals `almostTransitiveWalkCoeffPoly k`
evaluated at $t$. -/
theorem eval_almostTransitiveWalkCoeffPoly {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (t : ℕ) :
    (almostTransitiveWalkCoeffPoly k).eval (t : ℚ) =
      ((polyTopCoeff (walkPoly (almostTransitiveTournament t) d) k : ℤ) : ℚ) := by
  rw [polyTopCoeff_walkPoly _ hk1 hkd, walkSum_almostTransitive_eq_sum_atWalkVec]
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · simp [almostTransitiveWalkCoeffPoly_one, atWalkVec_zero]
  · rw [almostTransitiveWalkCoeffPoly_two]
    simp only [eval_comp, eval_add, eval_X, eval_C,
      show (t : ℚ) + 2 = ((t + 2 : ℕ) : ℚ) by push_cast; ring, eval_binomPoly_natCast]
    have h0n : (0 : Fin (t + 2)) ≠ Fin.last (t + 1) := Fin.ext_iff.not.mpr (by simp)
    have h0m : (0 : Fin (t + 2)) ∉ insert (Fin.last (t + 1)) (midVerts t) := by
      simp [midVerts, h0n]
    have hlm : Fin.last (t + 1) ∉ midVerts t := by simp [midVerts]
    rw [univ_eq_insert_midVerts t, sum_insert h0m, sum_insert hlm, atWalkVec_zero_one,
      atWalkVec_last, atWalkVec_zero, ← atWalkVec_zero_eq_sum t 1, atWalkVec_zero_succ2 t 0]
    simp only [Icc_eq_empty_of_lt (by omega : 1 > 0), sum_empty, add_zero]
    have hch : (t + 2).choose 2 = t + 1 + (t + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right, add_comm]
    rw [hch]; push_cast; ring
  · rw [almostTransitiveWalkCoeffPoly_eq_sum_atZeroWalkPoly hk3, eval_add, eval_add]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 + 1 = (m + 2) + 1 by rfl, show m + 2 = (m + 1) + 1 by rfl,
      show (m + 1) + 1 - 1 = m + 1 by omega,
      eval_atZeroWalkPoly, eval_atZeroWalkPoly, eval_atZeroWalkPoly]
    have h0n : (0 : Fin (t + 2)) ≠ Fin.last (t + 1) := Fin.ext_iff.not.mpr (by simp)
    have h0m : (0 : Fin (t + 2)) ∉ insert (Fin.last (t + 1)) (midVerts t) := by
      simp [midVerts, h0n]
    have hlm : Fin.last (t + 1) ∉ midVerts t := by simp [midVerts]
    rw [univ_eq_insert_midVerts t, sum_insert h0m, sum_insert hlm, atWalkVec_last,
      ← atWalkVec_zero_eq_sum t (m + 1)]
    push_cast; ring

/-- Lemma 6.5 (`\label{lem:eWalk}`, degree statement, `paper.tex:1298`): for all $k \ge 1$,
$\deg_t(\mathsf{c}_k(\mathrm{Walk}_{T_t, d})) = k$. -/
theorem natDegree_almostTransitiveWalkCoeffPoly {k : ℕ} (hk : 1 ≤ k) :
    (almostTransitiveWalkCoeffPoly k).natDegree = k := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · rw [almostTransitiveWalkCoeffPoly_one, natDegree_X_add_C]
  · rw [almostTransitiveWalkCoeffPoly_two, natDegree_comp, natDegree_binomPoly, natDegree_X_add_C,
      mul_one]
  · exact (walkCoeff_deg_and_top3 hk3).1

/-- Lemma 6.5 (`\label{lem:eWalk}`, top-3 coefficients, `paper.tex:1299`): for $k \ge 3$ and
$i \in \{0, 1, 2\}$, the $i$-th descending coefficient of `almostTransitiveWalkCoeffPoly k` matches
that of $\binom{t}{k} + 2\binom{t}{k-1} + \binom{t}{k-2} + \frac{2^{k-2}}{(k-2)!} t^{k-2}$. -/
theorem polyTopCoeff_almostTransitiveWalkCoeffPoly_top3 {k : ℕ} (hk : 3 ≤ k)
    {i : ℕ} (hi : i ∈ ({0, 1, 2} : Finset ℕ)) :
    polyTopCoeff (almostTransitiveWalkCoeffPoly k) i =
      polyTopCoeff (binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2) +
        C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)) i :=
  (walkCoeff_deg_and_top3 hk).2 i hi

end Papers.arxiv_2511_08333

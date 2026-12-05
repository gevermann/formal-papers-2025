module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333,
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.Defs

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2511_08333.CoefficientLink
import Papers.arxiv_2511_08333.LiftTournaments
import Papers.arxiv_2511_08333.PowerSums
import Papers.arxiv_2511_08333.SkewUpperBound
import Papers.arxiv_2511_08333.TournamentJoins

/-!
# Skew-Symmetric $\{\pm 1\}$-Matrices: Lower Bounds and Exact Asymptotic Count

Formalization of the lower-bound lifting steps (`\label{lem:Tournament_lower_bound}`,
`\label{lem:2em3belowT1}`), the odd- and even-order exact asymptotic formulas
(`\label{thm:m3odd}`, `\label{thm:m3even}`), and the combined asymptotic theorem (`\label{thm:m3}`)
for $\mathcal{C}_e(\mathsf{T}_n)$ in `arXiv:2511.08333v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».card_charpolyModSet_skew_step`: inductive $2^{\lceil e/2 \rceil - 2}$
  lower-bound lifting step using type-I lift tournaments (`\label{lem:Tournament_lower_bound}`).
- `Papers.«arxiv-2511.08333».card_charpolyModSet_skew_odd_eq`: exact cardinality
  $|\mathcal{C}_e(\mathsf{T}_n)| = 2^{\lfloor (e-2)/2 \rfloor \lfloor (e-3)/2 \rfloor}$ for all
  sufficiently large odd $n$ and $e \ge 2$ (`\label{thm:m3odd}`).
- `Papers.«arxiv-2511.08333».card_charpolyModSet_skew_step_even`: inductive $2^{e/2 - 1}$
  lower-bound lifting step for even $n$ and even $e \ge 6$ using type-I and type-II lift
  tournaments (`\label{lem:2em3belowT1}`).
- `Papers.«arxiv-2511.08333».card_charpolyModSet_skew_even_eq`: exact cardinality
  $|\mathcal{C}_e(\mathsf{T}_n)| = 2^{\lfloor (e-1)/2 \rfloor \lfloor (e-2)/2 \rfloor}$ for all
  sufficiently large even $n$ and $e \ge 3$ (`\label{thm:m3even}`).
- `Papers.«arxiv-2511.08333».charpolyModSet_skew_card_eq`,
  `Papers.«arxiv-2511.08333».charpoly_zmod_skew_card_eq`: combined asymptotic cardinality of
  $\mathcal{C}_e(\mathsf{T}_n)$ and congruence classes of $\det(xI - T) \bmod 2^e$ for all
  $e \ge 3$ and all sufficiently large $n$ (`\label{thm:m3}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L1723-1752` (`\label{lem:Tournament_lower_bound}`): `card_charpolyModSet_skew_step`.
  - `L1756-1774` (`\label{thm:m3odd}`): `card_charpolyModSet_skew_odd_eq`.
  - `L1828-1860` (`\label{lem:2em3belowT1}`): `card_charpolyModSet_skew_step_even`.
  - `L1864-1907` (`\label{thm:m3even}`): `card_charpolyModSet_skew_even_eq`.
  - `L64-68`, `L153-164` (`\label{thm:m3}`): `charpolyModSet_skew_card_eq`,
    `charpoly_zmod_skew_card_eq`.

## Formalization notes

- In the proof prose of `thm:m3odd` (`paper.tex:1764`), $e \geqslant 4$ is a typographical slip for
  $e \leqslant 4$; the theorem statement holds as written for all $e \ge 2$.
- The statement of `thm:m3even` (`paper.tex:1866`) writes $e \geqslant 4$, while `thm:m3`
  (`paper.tex:155`) requires the $e = 3$ even-order case as well; `card_charpolyModSet_skew_even_eq`
  is proved for all $e \ge 3$. In `paper.tex:1879-1880`, the vertex range $\{1, \dots, n-4\}$
  for $4$-walks in $\Gamma_2$ is a $1$-based typo for $\{0, \dots, n-4\}$; the walk-sum identity
  $\mathbf{1}^\top A(\Gamma_2)^3 \mathbf{1} - \mathbf{1}^\top A(\Gamma_1)^3 \mathbf{1} = 2n - 3$
  holds verbatim.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Private tournament-join, lifting, and modular helpers -/

private lemma charpoly_pmOneMatrixOfDigraph_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {D₁ : Digraph U} {D₂ : Digraph V} (φ : D₁.Iso D₂) :
    (pmOneMatrixOfDigraph D₁).charpoly = (pmOneMatrixOfDigraph D₂).charpoly := by
  have hre : Matrix.reindex φ.toEquiv φ.toEquiv (pmOneMatrixOfDigraph D₁) =
      pmOneMatrixOfDigraph D₂ := by
    classical
    ext u v
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, pmOneMatrixOfDigraph_apply,
      pmOneMatrixOfDigraph_apply]
    have hadj : D₁.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔ D₂.Adj u v := by
      have h := (φ.map_rel_iff (a := φ.toEquiv.symm u) (b := φ.toEquiv.symm v)).symm
      change D₁.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔
        D₂.Adj (φ.toEquiv (φ.toEquiv.symm u)) (φ.toEquiv (φ.toEquiv.symm v)) at h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    simp only [hadj]
  rw [← hre, Matrix.charpoly_reindex]

private def isoTournamentJoinEmpty {U V : Type*} [IsEmpty V] (D : Digraph U) (E : Digraph V) :
    (tournamentJoin D E).Iso D where
  toEquiv := Equiv.sumEmpty U V
  map_rel_iff' := by
    rintro (u₁ | v₁) (u₂ | v₂)
    · simp [Equiv.sumEmpty]
    · exact isEmptyElim v₂
    · exact isEmptyElim v₁
    · exact isEmptyElim v₁

private def isoTournamentCopiesOfEqOne {r : ℕ} (hr : r = 1) {V : Type*} (D : Digraph V) :
    (tournamentCopies r D).Iso D where
  toEquiv :=
    { toFun := fun p ↦ p.2
      invFun := fun v ↦ ⟨⟨0, by omega⟩, v⟩
      left_inv := fun ⟨i, u⟩ ↦ Prod.ext (Fin.ext (by have := i.isLt; omega)) rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
    simp [hi0, hj0]

private lemma isEmpty_fin_prod_of_eq_zero {r : ℕ} (hr : r = 0) (V : Type*) :
    IsEmpty (Fin r × V) :=
  ⟨fun ⟨i, _⟩ ↦ by have := i.isLt; omega⟩

private def liftTournVert (n : ℕ) (n_f : ℕ → ℕ) (m : ℕ → ℕ) : ℕ → Type
  | 0 => Fin n
  | len + 1 => liftTournVert n n_f m len ⊕ (Fin (m (2 + len)) × Fin (n_f (2 * (2 + len))))

private instance instFintypeLiftTournVert (n : ℕ) (n_f m : ℕ → ℕ) :
    ∀ len : ℕ, Fintype (liftTournVert n n_f m len)
  | 0 => inferInstanceAs (Fintype (Fin n))
  | len + 1 =>
    let _ := instFintypeLiftTournVert n n_f m len
    inferInstanceAs (Fintype (liftTournVert n n_f m len ⊕ _))

private instance instDecidableEqLiftTournVert (n : ℕ) (n_f m : ℕ → ℕ) :
    ∀ len : ℕ, DecidableEq (liftTournVert n n_f m len)
  | 0 => inferInstanceAs (DecidableEq (Fin n))
  | len + 1 =>
    let _ := instDecidableEqLiftTournVert n n_f m len
    inferInstanceAs (DecidableEq (liftTournVert n n_f m len ⊕ _))

private lemma card_liftTournVert (n : ℕ) (n_f m : ℕ → ℕ) (len : ℕ) :
    Fintype.card (liftTournVert n n_f m len) =
      n + ∑ j ∈ range len, m (2 + j) * n_f (2 * (2 + j)) := by
  induction len with
  | zero =>
    have hc : Fintype.card (liftTournVert n n_f m 0) = Fintype.card (Fin n) :=
      Fintype.card_congr (Equiv.refl (Fin n))
    rw [hc, Fintype.card_fin]
    simp
  | succ len ih =>
    let _ := instFintypeLiftTournVert n n_f m len
    change Fintype.card (liftTournVert n n_f m len ⊕
      (Fin (m (2 + len)) × Fin (n_f (2 * (2 + len))))) = _
    rw [Fintype.card_sum, ih, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      sum_range_succ, add_assoc]

private def liftTourn {n : ℕ} (D : Digraph (Fin n)) (n_f : ℕ → ℕ)
    (Λ : ∀ f, Digraph (Fin (n_f f))) (m : ℕ → ℕ) :
    (len : ℕ) → Digraph (liftTournVert n n_f m len)
  | 0 => D
  | len + 1 =>
    tournamentJoin (liftTourn D n_f Λ m len)
      (tournamentCopies (m (2 + len)) (Λ (2 * (2 + len))))

private lemma isTournament_liftTourn {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsTournament)
    (n_f : ℕ → ℕ) (Λ : ∀ f, Digraph (Fin (n_f f))) (m : ℕ → ℕ) (len : ℕ)
    (hΛ : ∀ j ∈ range len, (Λ (2 * (2 + j))).IsTournament) :
    (liftTourn D n_f Λ m len).IsTournament := by
  induction len with
  | zero => exact hD
  | succ len ih =>
    refine isTournament_tournamentJoin
      (ih fun j hj ↦ hΛ j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self len))))
      (isTournament_tournamentCopies _ (hΛ len (mem_range.mpr (Nat.lt_succ_self len))))

private lemma two_pow_dvd_n_of_liftTypeI {e f m : ℕ} {Λ : Digraph (Fin m)}
    (hΛ : IsLiftTournamentTypeI Λ e f) : (2 : ℤ) ^ e ∣ (m : ℤ) := by
  have hL := (isLiftTournamentTypeI_def Λ e f).mp hΛ
  have h1a := hL.2.2.2.1 0 (mem_Icc.mpr ⟨le_rfl, by have := hL.2.1; have := hL.2.2.1; omega⟩)
  simpa [walkSum_zero, Fintype.card_fin] using h1a

private lemma two_pow_dvd_m_of_liftTypeII {e m : ℕ} {Λ : Digraph (Fin m)} (he : 3 ≤ e)
    (hΛ : IsLiftTournamentTypeII Λ e) : (2 : ℤ) ^ e ∣ (m : ℤ) := by
  have h2a := (isLiftTournamentTypeII_def Λ e).mp hΛ |>.2.2.1 0 (by omega)
  simpa [walkSum_zero, Fintype.card_fin] using h2a

private lemma polyTopCoeff_pmOneMatrixOfDigraph_liftTourn_modEq {n e : ℕ}
    {D : Digraph (Fin n)} (hD : D.IsTournament) (n_f : ℕ → ℕ)
    (Λ : ∀ f, Digraph (Fin (n_f f))) (m : ℕ → ℕ) (len : ℕ) (hlen : 2 + len ≤ (e + 1) / 2)
    (hΛ : ∀ j ∈ range len, IsLiftTournamentTypeI (Λ (2 * (2 + j))) e (2 * (2 + j)))
    (hm : ∀ j ∈ range len, m (2 + j) = 0 ∨ m (2 + j) = 1)
    {k : ℕ} (hk : k ∈ Icc 2 (e - 1)) (hkeven : Even k) :
    polyTopCoeff (pmOneMatrixOfDigraph (liftTourn D n_f Λ m len)).charpoly k ≡
      polyTopCoeff (pmOneMatrixOfDigraph D).charpoly k +
        (if 4 ≤ k ∧ k / 2 < 2 + len then (m (k / 2) : ℤ) * (2 : ℤ) ^ (e - 1) else 0)
        [ZMOD (2 : ℤ) ^ e] := by
  induction len with
  | zero =>
    have hcond : ¬ (4 ≤ k ∧ k / 2 < 2 + 0) := by omega
    rw [ite_eq_right hcond, add_zero]
    rfl
  | succ len ih =>
    have hpre : ∀ j ∈ range len, IsLiftTournamentTypeI (Λ (2 * (2 + j))) e (2 * (2 + j)) :=
      fun j hj ↦ hΛ j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self len)))
    have hm_pre : ∀ j ∈ range len, m (2 + j) = 0 ∨ m (2 + j) = 1 :=
      fun j hj ↦ hm j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self len)))
    have hI := ih (by omega) hpre hm_pre
    have hΛ_last := hΛ len (mem_range.mpr (Nat.lt_succ_self len))
    have hT_pre : (liftTourn D n_f Λ m len).IsTournament :=
      isTournament_liftTourn hD n_f Λ m len fun j hj ↦
        (isLiftTournamentTypeI_def _ _ _).mp (hpre j hj) |>.1
    have hlt_e : 2 * (2 + len) < e := by omega
    rcases hm len (mem_range.mpr (Nat.lt_succ_self len)) with hm0 | hm1
    · let _ := isEmpty_fin_prod_of_eq_zero hm0 (Fin (n_f (2 * (2 + len))))
      have heq := charpoly_pmOneMatrixOfDigraph_of_iso
        (isoTournamentJoinEmpty (liftTourn D n_f Λ m len)
          (tournamentCopies (m (2 + len)) (Λ (2 * (2 + len)))))
      change polyTopCoeff (pmOneMatrixOfDigraph (tournamentJoin (liftTourn D n_f Λ m len)
        (tournamentCopies (m (2 + len)) (Λ (2 * (2 + len)))))).charpoly k ≡ _ [ZMOD (2 : ℤ) ^ e]
      rw [heq]
      refine hI.trans ?_
      by_cases hcond : 4 ≤ k ∧ k / 2 < 2 + len
      · have hcond' : 4 ≤ k ∧ k / 2 < 2 + (len + 1) := ⟨hcond.1, by omega⟩
        rw [ite_eq_left hcond, ite_eq_left hcond']
      · by_cases hkeq : k / 2 = 2 + len
        · have hk4 : 4 ≤ k := by omega
          have hcond' : 4 ≤ k ∧ k / 2 < 2 + (len + 1) := ⟨hk4, by omega⟩
          rw [ite_eq_right hcond, ite_eq_left hcond', hkeq, hm0]
          norm_num
        · have hcond' : ¬ (4 ≤ k ∧ k / 2 < 2 + (len + 1)) := by omega
          rw [ite_eq_right hcond, ite_eq_right hcond']
    · have hΛ_cop : IsLiftTournamentTypeI (tournamentCopies (m (2 + len)) (Λ (2 * (2 + len))))
          e (2 * (2 + len)) :=
        isLiftTournamentTypeI_of_iso
          (isoTournamentCopiesOfEqOne hm1 (Λ (2 * (2 + len)))).symm hΛ_last
      have hstep := polyTopCoeff_charpoly_tournamentJoin_typeI_modEq hT_pre
        (by omega : 4 ≤ 2 * (2 + len)) ⟨2 + len, by omega⟩ hlt_e hΛ_cop hk hkeven
      refine (hstep.trans (hI.add_right _)).trans ?_
      rw [add_assoc]
      refine Int.ModEq.add_left _ ?_
      rcases hkeven with ⟨q, rfl⟩
      have hq_div : (q + q) / 2 = q := by omega
      by_cases hcond : 4 ≤ q + q ∧ q < 2 + len
      · have hne : q + q ≠ 2 * (2 + len) := by omega
        have hcond0 : 4 ≤ q + q ∧ (q + q) / 2 < 2 + len := by rwa [hq_div]
        have hcond' : 4 ≤ q + q ∧ (q + q) / 2 < 2 + (len + 1) := ⟨hcond.1, by omega⟩
        rw [ite_eq_left hcond0, ite_eq_right hne, ite_eq_left hcond', add_zero]
      · by_cases hqeq : q = 2 + len
        · have hk4 : 4 ≤ q + q := by omega
          have heq : q + q = 2 * (2 + len) := by omega
          have hcond0 : ¬ (4 ≤ q + q ∧ (q + q) / 2 < 2 + len) := by rwa [hq_div]
          have hcond' : 4 ≤ q + q ∧ (q + q) / 2 < 2 + (len + 1) := ⟨hk4, by omega⟩
          rw [ite_eq_right hcond0, ite_eq_left heq, ite_eq_left hcond', hq_div, hqeq, hm1]
          norm_num
        · have hne : q + q ≠ 2 * (2 + len) := by omega
          have hcond0 : ¬ (4 ≤ q + q ∧ (q + q) / 2 < 2 + len) := by rwa [hq_div]
          have hcond' : ¬ (4 ≤ q + q ∧ (q + q) / 2 < 2 + (len + 1)) := by omega
          rw [ite_eq_right hcond0, ite_eq_right hne, ite_eq_right hcond', add_zero]

private noncomputable def chooseTournament (n e : ℕ) (c : Icc 2 e → ZMod (2 ^ e)) :
    Digraph (Fin n) :=
  if h : c ∈ charpolyModFinset e (skewUnitDiagPmOneFinset n) then
    (exists_tournament_of_mem_skewUnitDiagPmOneMatrices (mem_skewUnitDiagPmOneFinset.mp
      (mem_charpolyModFinset.mp h).choose_spec.1)).choose
  else transitiveDigraph n

private lemma isTournament_chooseTournament (n e : ℕ) (c : Icc 2 e → ZMod (2 ^ e)) :
    (chooseTournament n e c).IsTournament := by
  dsimp [chooseTournament]
  split_ifs with h
  · exact (exists_tournament_of_mem_skewUnitDiagPmOneMatrices (mem_skewUnitDiagPmOneFinset.mp
      (mem_charpolyModFinset.mp h).choose_spec.1)).choose_spec.1
  · exact isTournament_transitiveDigraph n

private lemma chooseTournament_spec {n e : ℕ} {c : Icc 2 e → ZMod (2 ^ e)}
    (hc : c ∈ charpolyModFinset e (skewUnitDiagPmOneFinset n)) :
    charpolyResidueTuple e (pmOneMatrixOfDigraph (chooseTournament n e c)) = c := by
  dsimp [chooseTournament]
  split_ifs
  have hM := (mem_charpolyModFinset.mp hc).choose_spec
  have hD := (exists_tournament_of_mem_skewUnitDiagPmOneMatrices
    (mem_skewUnitDiagPmOneFinset.mp hM.1)).choose_spec
  rw [hD.2, hM.2]

private def dExt {lo hi : ℕ} (d : Icc lo hi → ℕ) (f : ℕ) : ℕ :=
  if h : f ∈ Icc lo hi then d ⟨f, h⟩ else 0

private lemma sum_range_add_two_eq_sum_Icc (g : ℕ → ℕ) (hi : ℕ) (hhi : 1 ≤ hi) :
    ∑ j ∈ range (hi - 1), g (2 + j) = ∑ f ∈ Icc 2 hi, g f := by
  rcases eq_or_lt_of_le hhi with rfl | hhi2
  · simp
  · refine sum_bij (fun j _ ↦ 2 + j)
      (fun j hj ↦ by rw [mem_range] at hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ heq ↦ by omega)
      (fun f hf ↦ by
        rw [mem_Icc] at hf; exact ⟨f - 2, mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)

private lemma d_eq_of_two_pow_pred_mul_modEq {e a b : ℕ} (he : 1 ≤ e)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : (a : ℤ) * (2 : ℤ) ^ (e - 1) ≡ (b : ℤ) * (2 : ℤ) ^ (e - 1) [ZMOD (2 : ℤ) ^ e]) :
    a = b := by
  have hpow : (2 : ℤ) ^ e = (2 : ℤ) ^ (e - 1) * 2 := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  have hdvd : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e - 1) * ((b : ℤ) - (a : ℤ)) := by
    rw [mul_sub, mul_comm ((2 : ℤ) ^ (e - 1)), mul_comm ((2 : ℤ) ^ (e - 1))]
    exact Int.ModEq.dvd h
  rw [hpow] at hdvd
  have h2 : (2 : ℤ) ∣ (b : ℤ) - (a : ℤ) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (e - 1) (by norm_num : (2 : ℤ) ≠ 0))).mp hdvd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

private lemma liftTourn_eq_c_and_d {n e : ℕ} (he : 3 ≤ e)
    (n_f : ℕ → ℕ) (Λ : ∀ f, Digraph (Fin (n_f f)))
    (hΛ : ∀ f ∈ Icc 2 ((e + 1) / 2 - 1), IsLiftTournamentTypeI (Λ (2 * f)) e (2 * f))
    {c₁ c₂ : Icc 2 (e - 1) → ZMod (2 ^ (e - 1))}
    (hc₁ : c₁ ∈ charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n))
    (hc₂ : c₂ ∈ charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n))
    {d₁ d₂ : Icc 2 ((e + 1) / 2 - 1) → ℕ}
    (hd₁ : d₁ ∈ Fintype.piFinset fun _ : Icc 2 ((e + 1) / 2 - 1) ↦ ({0, 1} : Finset ℕ))
    (hd₂ : d₂ ∈ Fintype.piFinset fun _ : Icc 2 ((e + 1) / 2 - 1) ↦ ({0, 1} : Finset ℕ))
    (heq : ∀ k ∈ Icc 2 (e - 1), 4 ≤ k → Even k →
      ((polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₁)
          n_f Λ (dExt d₁) ((e + 1) / 2 - 2))).charpoly k : ℤ) : ZMod (2 ^ e)) =
        ((polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₂)
          n_f Λ (dExt d₂) ((e + 1) / 2 - 2))).charpoly k : ℤ) : ZMod (2 ^ e))) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  let hi : ℕ := (e + 1) / 2 - 1
  let len : ℕ := (e + 1) / 2 - 2
  have hlen : 2 + len ≤ (e + 1) / 2 := by omega
  have hΛ_range : ∀ j ∈ range len, IsLiftTournamentTypeI (Λ (2 * (2 + j))) e (2 * (2 + j)) :=
    fun j hj ↦ hΛ (2 + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  have hm_fun : ∀ d ∈ Fintype.piFinset (fun _ : Icc 2 hi ↦ ({0, 1} : Finset ℕ)),
      ∀ j ∈ range len, dExt d (2 + j) = 0 ∨ dExt d (2 + j) = 1 := fun d hd j hj ↦ by
    rw [mem_range] at hj
    have hmem : 2 + j ∈ Icc 2 hi := mem_Icc.mpr ⟨by omega, by omega⟩
    have hpi := Fintype.mem_piFinset.mp hd ⟨2 + j, hmem⟩
    simp only [dExt, hmem, ↓reduceDIte, mem_insert, mem_singleton] at hpi ⊢
    exact hpi
  have hc : c₁ = c₂ := by
    refine skew_tuple_eq_of_even_eq hc₁ hc₂ fun i hi4 hieven ↦ ?_
    have hi_mem := mem_Icc.mp i.2
    have h1 := polyTopCoeff_pmOneMatrixOfDigraph_liftTourn_modEq
      (isTournament_chooseTournament n (e - 1) c₁) n_f Λ (dExt d₁) len hlen hΛ_range
      (hm_fun d₁ hd₁) i.2 hieven
    have h2 := polyTopCoeff_pmOneMatrixOfDigraph_liftTourn_modEq
      (isTournament_chooseTournament n (e - 1) c₂) n_f Λ (dExt d₂) len hlen hΛ_range
      (hm_fun d₂ hd₂) i.2 hieven
    have heq_mod :
        polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₁)
          n_f Λ (dExt d₁) len)).charpoly (i : ℕ) ≡
          polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₂)
            n_f Λ (dExt d₂) len)).charpoly (i : ℕ) [ZMOD (2 : ℤ) ^ e] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (heq (i : ℕ) i.2 hi4 hieven)
    have hcomb := ((h1.symm.trans heq_mod).trans h2).of_dvd
      (pow_dvd_pow (2 : ℤ) (by omega : e - 1 ≤ e))
    have hzero : ∀ (m : ℕ → ℕ),
        (if 4 ≤ (i : ℕ) ∧ (i : ℕ) / 2 < 2 + len then (m ((i : ℕ) / 2) : ℤ) * (2 : ℤ) ^ (e - 1)
        else 0) ≡ 0 [ZMOD (2 : ℤ) ^ (e - 1)] := fun m ↦ by
      split_ifs with h
      · exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      · rfl
    have hbase := ((hzero (dExt d₁)).symm.add_left _).trans
      (hcomb.trans ((hzero (dExt d₂)).add_left _))
    simp only [add_zero] at hbase
    have hcast1 := congrFun (chooseTournament_spec hc₁) i
    have hcast2 := congrFun (chooseTournament_spec hc₂) i
    rw [charpolyResidueTuple_apply] at hcast1 hcast2
    rw [← hcast1, ← hcast2]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hbase
  refine ⟨hc, ?_⟩
  subst hc
  ext f
  have hf := mem_Icc.mp f.2
  have he5 : 5 ≤ e := by omega
  have hk_mem : 2 * (f : ℕ) ∈ Icc 2 (e - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hk4 : 4 ≤ 2 * (f : ℕ) := by omega
  have hkeven : Even (2 * (f : ℕ)) := ⟨(f : ℕ), by omega⟩
  have hcond : 4 ≤ 2 * (f : ℕ) ∧ (2 * (f : ℕ)) / 2 < 2 + len := ⟨hk4, by omega⟩
  have h1 := polyTopCoeff_pmOneMatrixOfDigraph_liftTourn_modEq
    (isTournament_chooseTournament n (e - 1) c₁) n_f Λ (dExt d₁) len hlen hΛ_range
    (hm_fun d₁ hd₁) hk_mem hkeven
  have h2 := polyTopCoeff_pmOneMatrixOfDigraph_liftTourn_modEq
    (isTournament_chooseTournament n (e - 1) c₁) n_f Λ (dExt d₂) len hlen hΛ_range
    (hm_fun d₂ hd₂) hk_mem hkeven
  have heq_mod :
      polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₁)
        n_f Λ (dExt d₁) len)).charpoly (2 * (f : ℕ)) ≡
        polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c₁)
          n_f Λ (dExt d₂) len)).charpoly (2 * (f : ℕ)) [ZMOD (2 : ℤ) ^ e] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (heq (2 * (f : ℕ)) hk_mem hk4 hkeven)
  have hcomb := (h1.symm.trans heq_mod).trans h2
  rw [ite_eq_left hcond, ite_eq_left hcond] at hcomb
  simp only [show 2 * (f : ℕ) / 2 = (f : ℕ) by omega, dExt, f.2, ↓reduceDIte] at hcomb
  have hdiff : ((d₁ f : ℤ) * (2 : ℤ) ^ (e - 1)) ≡
      ((d₂ f : ℤ) * (2 : ℤ) ^ (e - 1)) [ZMOD (2 : ℤ) ^ e] := by
    simpa [add_assoc, add_left_comm, add_comm] using
      hcomb.add_left (-polyTopCoeff (pmOneMatrixOfDigraph (chooseTournament n (e - 1) c₁)).charpoly
        (2 * (f : ℕ)))
  exact d_eq_of_two_pow_pred_mul_modEq (by omega : 1 ≤ e)
    (by simpa using Fintype.mem_piFinset.mp hd₁ f)
    (by simpa using Fintype.mem_piFinset.mp hd₂ f) hdiff

/-! ### Lower-Bound Step (`\label{lem:Tournament_lower_bound}`) & Odd (`\label{thm:m3odd}`) -/

/-- Inductive lower-bound step (`\label{lem:Tournament_lower_bound}`): adjoining $(e, 2f)$-lift
tournaments of type I for $2 \le f \le \lceil e/2 \rceil - 1$ yields
$|\mathcal{C}_e(\mathsf{T}_N)| \ge 2^{\lceil e/2 \rceil - 2} |\mathcal{C}_{e-1}(\mathsf{T}_n)|$. -/
theorem card_charpolyModSet_skew_step {n e : ℕ} (he : 3 ≤ e)
    (n_f : ℕ → ℕ) (Λ : ∀ f, Digraph (Fin (n_f f)))
    (hΛ : ∀ f ∈ Icc 2 ((e + 1) / 2 - 1), IsLiftTournamentTypeI (Λ (2 * f)) e (2 * f)) :
    2 ^ ((e + 1) / 2 - 2) * (charpolyModSet (e - 1) (skewUnitDiagPmOneMatrices n)).ncard ≤
      (charpolyModSet e (skewUnitDiagPmOneMatrices
        (n + ∑ f ∈ Icc 2 ((e + 1) / 2 - 1), n_f (2 * f)))).ncard := by
  classical
  rw [ncard_charpolyModSet_skew, ncard_charpolyModSet_skew]
  let hi : ℕ := (e + 1) / 2 - 1
  let len : ℕ := (e + 1) / 2 - 2
  let N : ℕ := n + ∑ f ∈ Icc 2 hi, n_f (2 * f)
  let D_set : Finset (Icc 2 hi → ℕ) :=
    Fintype.piFinset fun _ : Icc 2 hi ↦ ({0, 1} : Finset ℕ)
  let S := charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n) ×ˢ D_set
  let build : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (Icc 2 hi → ℕ) →
      Icc 2 e → ZMod (2 ^ e) := fun c d i ↦
    ((polyTopCoeff (pmOneMatrixOfDigraph (liftTourn (chooseTournament n (e - 1) c)
      n_f Λ (dExt d) len)).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))
  have hD_card : D_set.card = 2 ^ len := by
    dsimp [D_set]
    rw [Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show hi + 1 - 2 = len by omega, show ({0, 1} : Finset ℕ).card = 2 by decide]
  rw [← show S.card = 2 ^ len * (charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n)).card by
    rw [Finset.card_product, hD_card, mul_comm]]
  have hΛ_range : ∀ j ∈ range len, IsLiftTournamentTypeI (Λ (2 * (2 + j))) e (2 * (2 + j)) :=
    fun j hj ↦ hΛ (2 + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  refine Finset.card_le_card_of_injOn (fun p ↦ build p.1 p.2) ?_ ?_
  · rintro ⟨c, d⟩ hp
    rw [mem_coe, mem_product] at hp
    have hdExt_le : ∀ f : ℕ, dExt d f ≤ 1 := fun f ↦ by
      dsimp [dExt]
      split_ifs with hf
      · have hpi := Fintype.mem_piFinset.mp hp.2 ⟨f, hf⟩
        simp only [mem_insert, mem_singleton] at hpi
        omega
      · exact Nat.zero_le 1
    have hcard_eq : Fintype.card (liftTournVert n n_f (dExt d) len) =
        n + ∑ f ∈ Icc 2 hi, dExt d f * n_f (2 * f) := by
      rw [card_liftTournVert]
      congr 1
      rw [show len = hi - 1 by omega]
      exact sum_range_add_two_eq_sum_Icc (fun f ↦ dExt d f * n_f (2 * f)) hi (by omega)
    have hle : Fintype.card (liftTournVert n n_f (dExt d) len) ≤ N := by
      rw [hcard_eq]
      exact Nat.add_le_add_left
        (sum_le_sum fun f _ ↦ by simpa using Nat.mul_le_mul_right (n_f (2 * f)) (hdExt_le f)) n
    have hdiff_eq : N - Fintype.card (liftTournVert n n_f (dExt d) len) =
        ∑ f ∈ Icc 2 hi, (1 - dExt d f) * n_f (2 * f) := by
      have hsum : (∑ f ∈ Icc 2 hi, (1 - dExt d f) * n_f (2 * f)) +
            ∑ f ∈ Icc 2 hi, dExt d f * n_f (2 * f) = ∑ f ∈ Icc 2 hi, n_f (2 * f) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun f _ ↦ by rw [← add_mul, Nat.sub_add_cancel (hdExt_le f), one_mul]
      omega
    have hdvd_diff : 2 ^ e ∣ N - Fintype.card (liftTournVert n n_f (dExt d) len) := by
      rw [hdiff_eq]
      refine Finset.dvd_sum fun f hf ↦ dvd_mul_of_dvd_right ?_ _
      exact_mod_cast two_pow_dvd_n_of_liftTypeI (hΛ f hf)
    rcases hdvd_diff with ⟨q, hq⟩
    have hN_eq : N = Fintype.card (liftTournVert n n_f (dExt d) len) + q * 2 ^ e := by
      rw [mul_comm q]; omega
    have hT := isTournament_liftTourn (isTournament_chooseTournament n (e - 1) c)
      n_f Λ (dExt d) len fun j hj ↦ ((isLiftTournamentTypeI_def _ _ _).mp (hΛ_range j hj)).1
    have hmem := charpolyModSet_skew_subset_add_mul_two_pow
      (Fintype.card (liftTournVert n n_f (dExt d) len)) e q
      (charpolyResidue_of_tournament_mem_charpolyModSet hT rfl e)
    rwa [← hN_eq, ← coe_skewUnitDiagPmOneFinset, ← coe_charpolyModFinset] at hmem
  · rintro ⟨c₁, d₁⟩ hp₁ ⟨c₂, d₂⟩ hp₂ heq
    rw [mem_coe, mem_product] at hp₁ hp₂
    have hcd := liftTourn_eq_c_and_d he n_f Λ hΛ hp₁.1 hp₂.1 hp₁.2 hp₂.2
      fun k hk _ _ ↦ congrFun heq ⟨k, mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
        by have := (mem_Icc.mp hk).2; omega⟩⟩
    exact Prod.ext hcd.1 hcd.2

private lemma exists_liftTournamentTypeI_family (lo hi e : ℕ) (hlo : 2 ≤ lo)
    (hhi : 2 * hi + 1 ≤ e) :
    ∃ (n_f : ℕ → ℕ) (Λ : ∀ f, Digraph (Fin (n_f f))),
      (∀ f ∈ Icc lo hi, IsLiftTournamentTypeI (Λ (2 * f)) e (2 * f)) ∧
        (∀ f ∈ Icc lo hi, 2 ∣ n_f (2 * f)) := by
  have hex : ∀ g : ℕ, ∃ (m : ℕ) (D : Digraph (Fin m)),
      (4 ≤ g ∧ Even g ∧ g + 1 ≤ e) → IsLiftTournamentTypeI D e g := fun g ↦ by
    by_cases hg : 4 ≤ g ∧ Even g ∧ g + 1 ≤ e
    · rcases exists_liftTournamentTypeI hg.1 hg.2.1 hg.2.2 with ⟨m, D, hD⟩
      exact ⟨m, D, fun _ ↦ hD⟩
    · exact ⟨0, transitiveDigraph 0, fun h ↦ False.elim (hg h)⟩
  refine ⟨fun g ↦ (hex g).choose, fun g ↦ (hex g).choose_spec.choose,
    fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have := (mem_Icc.mp hf)
    exact (hex (2 * f)).choose_spec.choose_spec ⟨by omega, ⟨f, by omega⟩, by omega⟩
  · have := (mem_Icc.mp hf)
    have hΛ := (hex (2 * f)).choose_spec.choose_spec ⟨by omega, ⟨f, by omega⟩, by omega⟩
    exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e))
      (two_pow_dvd_n_of_liftTypeI hΛ)

/-- Exact asymptotic cardinality for odd orders (`\label{thm:m3odd}`): for every $e \ge 2$,
there exists $N_e$ such that $|\mathcal{C}_e(\mathsf{T}_n)| = 2^{\lfloor (e-2)/2 \rfloor
\lfloor (e-3)/2 \rfloor}$ for every odd $n \ge N_e$. -/
theorem card_charpolyModSet_skew_odd_eq {e : ℕ} (he : 2 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Odd n →
      (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard =
        2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases he4 : e ≤ 4
    · refine ⟨1, fun n _ hn_odd ↦ ?_⟩
      have hexp : (e - 2) / 2 * ((e - 3) / 2) = 0 := by interval_cases e <;> decide
      rw [hexp, pow_zero]
      have hub := card_charpolyModSet_skew_le he n
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn_odd), hexp, pow_zero] at hub
      have hlb : 1 ≤ (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard := by
        rw [ncard_charpolyModSet_skew, Finset.one_le_card]
        refine ⟨_, mem_charpolyModFinset.mpr
          ⟨pmOneMatrixOfDigraph (transitiveDigraph n), mem_skewUnitDiagPmOneFinset.mpr
            (pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices (isTournament_transitiveDigraph n)),
            rfl⟩⟩
      omega
    · have he5 : 5 ≤ e := by omega
      rcases ih (e - 1) (by omega) (by omega) with ⟨N_prev, hN_prev⟩
      rcases exists_liftTournamentTypeI_family 2 ((e + 1) / 2 - 1) e le_rfl (by omega) with
        ⟨n_f, Λ, hΛ, hnf_even⟩
      let S_off : ℕ := ∑ f ∈ Icc 2 ((e + 1) / 2 - 1), n_f (2 * f)
      have hS_dvd : 2 ∣ S_off := Finset.dvd_sum fun f hf ↦ hnf_even f hf
      refine ⟨N_prev + S_off, fun n hn hn_odd ↦ ?_⟩
      have hn_sub_odd : Odd (n - S_off) := by
        rcases hS_dvd with ⟨a, ha⟩
        rcases hn_odd with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      have hIH := hN_prev (n - S_off) (by omega) hn_sub_odd
      have hstep := card_charpolyModSet_skew_step (n := n - S_off) (by omega : 3 ≤ e) n_f Λ hΛ
      rw [show (n - S_off) + ∑ f ∈ Icc 2 ((e + 1) / 2 - 1), n_f (2 * f) = n by omega, hIH] at hstep
      have hexp : (e + 1) / 2 - 2 + (e - 1 - 2) / 2 * ((e - 1 - 3) / 2) =
          (e - 2) / 2 * ((e - 3) / 2) := by
        rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
        · have hm : 3 ≤ m := by omega
          rw [show (2 * m + 1) / 2 - 2 = m - 2 by omega,
            show (2 * m - 1 - 2) / 2 = m - 2 by omega,
            show (2 * m - 1 - 3) / 2 = m - 2 by omega,
            show (2 * m - 2) / 2 = m - 1 by omega,
            show (2 * m - 3) / 2 = m - 2 by omega]
          have h1 : m - 1 = (m - 2) + 1 := by omega
          rw [h1]; ring
        · have hm : 2 ≤ m := by omega
          rw [show (2 * m + 1 + 1) / 2 - 2 = m - 1 by omega,
            show (2 * m + 1 - 1 - 2) / 2 = m - 1 by omega,
            show (2 * m + 1 - 1 - 3) / 2 = m - 2 by omega,
            show (2 * m + 1 - 2) / 2 = m - 1 by omega,
            show (2 * m + 1 - 3) / 2 = m - 1 by omega]
          have h1 : m - 1 = (m - 2) + 1 := by omega
          nth_rw 4 [h1]; ring
      rw [← pow_add, hexp] at hstep
      have hub := card_charpolyModSet_skew_le (by omega : 2 ≤ e) n
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn_odd)] at hub
      omega

/-! ### Even-Order Lower-Bound Step (`\label{lem:2em3belowT1}`) & Even/Main Theorems -/

/-- Inductive lower-bound step for even orders (`\label{lem:2em3belowT1}`): for even $n$ and
even $e \ge 6$, adjoining $(e, 2f)$-lift tournaments of type I ($2 \le f \le e/2 - 1$) and an
$e$-lift tournament of type II yields
$|\mathcal{C}_e(\mathsf{T}_N)| \ge 2^{e/2 - 1} |\mathcal{C}_{e-1}(\mathsf{T}_n)|$. -/
theorem card_charpolyModSet_skew_step_even {n e : ℕ} (hn : Even n) (he : 6 ≤ e)
    (heven : Even e) (n_f : ℕ → ℕ) (Λ : ∀ f, Digraph (Fin (n_f f)))
    (hΛ : ∀ f ∈ Icc 2 (e / 2 - 1), IsLiftTournamentTypeI (Λ (2 * f)) e (2 * f))
    {m : ℕ} (Λ_last : Digraph (Fin m)) (hΛ_last : IsLiftTournamentTypeII Λ_last e) :
    2 ^ (e / 2 - 1) * (charpolyModSet (e - 1) (skewUnitDiagPmOneMatrices n)).ncard ≤
      (charpolyModSet e (skewUnitDiagPmOneMatrices
        (n + ∑ f ∈ Icc 2 (e / 2 - 1), n_f (2 * f) + m))).ncard := by
  classical
  rw [ncard_charpolyModSet_skew, ncard_charpolyModSet_skew]
  have hceil : (e + 1) / 2 = e / 2 := by rcases heven with ⟨r, rfl⟩; omega
  let hi : ℕ := (e + 1) / 2 - 1
  let len : ℕ := (e + 1) / 2 - 2
  have hhi_eq : hi = e / 2 - 1 := by omega
  have hlen_eq : len = e / 2 - 2 := by omega
  let N : ℕ := n + ∑ f ∈ Icc 2 (e / 2 - 1), n_f (2 * f) + m
  let D_pre : Finset (Icc 2 hi → ℕ) :=
    Fintype.piFinset fun _ : Icc 2 hi ↦ ({0, 1} : Finset ℕ)
  let D_last : Finset ℕ := ({0, 1} : Finset ℕ)
  let S := (charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n) ×ˢ D_pre) ×ˢ D_last
  let mid : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (d : Icc 2 hi → ℕ) →
      Digraph (liftTournVert n n_f (dExt d) len) := fun c d ↦
    liftTourn (chooseTournament n (e - 1) c) n_f Λ (dExt d) len
  let full : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (d : Icc 2 hi → ℕ) → (dL : ℕ) →
      Digraph (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) := fun c d dL ↦
    tournamentJoin (mid c d) (tournamentCopies dL Λ_last)
  let build : (Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) → (Icc 2 hi → ℕ) → ℕ →
      Icc 2 e → ZMod (2 ^ e) := fun c d dL i ↦
    ((polyTopCoeff (pmOneMatrixOfDigraph (full c d dL)).charpoly (i : ℕ) : ℤ) : ZMod (2 ^ e))
  have hD_pre_card : D_pre.card = 2 ^ len := by
    dsimp [D_pre]
    rw [Fintype.card_piFinset, prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show hi + 1 - 2 = len by omega, show ({0, 1} : Finset ℕ).card = 2 by decide]
  rw [← show S.card = 2 ^ (e / 2 - 1) *
      (charpolyModFinset (e - 1) (skewUnitDiagPmOneFinset n)).card by
    rw [Finset.card_product, Finset.card_product, hD_pre_card, show D_last.card = 2 by decide,
      mul_assoc, mul_comm (2 ^ len), ← pow_succ', show len + 1 = e / 2 - 1 by omega, mul_comm]]
  have hΛ_Icc : ∀ f ∈ Icc 2 hi, IsLiftTournamentTypeI (Λ (2 * f)) e (2 * f) := fun f hf ↦
    hΛ f (by rwa [← hhi_eq])
  have hΛ_range : ∀ j ∈ range len, IsLiftTournamentTypeI (Λ (2 * (2 + j))) e (2 * (2 + j)) :=
    fun j hj ↦ hΛ_Icc (2 + j) (mem_Icc.mpr ⟨by omega, by rw [mem_range] at hj; omega⟩)
  have hmid_T : ∀ c d, (mid c d).IsTournament := fun c d ↦
    isTournament_liftTourn (isTournament_chooseTournament n (e - 1) c) n_f Λ (dExt d) len
      fun j hj ↦ ((isLiftTournamentTypeI_def _ _ _).mp (hΛ_range j hj)).1
  have hmid_even : ∀ d : Icc 2 hi → ℕ,
      Even (Fintype.card (liftTournVert n n_f (dExt d) len)) := fun d ↦ by
    rw [card_liftTournVert]
    refine hn.add (even_iff_two_dvd.mpr (Finset.dvd_sum fun j hj ↦ ?_))
    have h2e := two_pow_dvd_n_of_liftTypeI (hΛ_range j hj)
    have h2 : 2 ∣ n_f (2 * (2 + j)) := by
      exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)) h2e
    exact dvd_mul_of_dvd_right h2 _
  refine Finset.card_le_card_of_injOn (fun p ↦ build p.1.1 p.1.2 p.2) ?_ ?_
  · rintro ⟨⟨c, d⟩, dL⟩ hp
    rw [mem_coe, mem_product, mem_product] at hp
    have hdExt_le : ∀ f : ℕ, dExt d f ≤ 1 := fun f ↦ by
      dsimp [dExt]
      split_ifs with hf
      · have hpi := Fintype.mem_piFinset.mp hp.1.2 ⟨f, hf⟩
        simp only [mem_insert, mem_singleton] at hpi
        omega
      · exact Nat.zero_le 1
    have hdL_le : dL ≤ 1 := by
      have hp2 := hp.2
      simp only [D_last, mem_insert, mem_singleton] at hp2
      omega
    have hcard_mid : Fintype.card (liftTournVert n n_f (dExt d) len) =
        n + ∑ f ∈ Icc 2 hi, dExt d f * n_f (2 * f) := by
      rw [card_liftTournVert]
      congr 1
      rw [show len = hi - 1 by omega]
      exact sum_range_add_two_eq_sum_Icc (fun f ↦ dExt d f * n_f (2 * f)) hi (by omega)
    have hcard_full : Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) =
        n + ∑ f ∈ Icc 2 hi, dExt d f * n_f (2 * f) + dL * m := by
      rw [Fintype.card_sum, hcard_mid, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hle : Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) ≤ N := by
      rw [hcard_full, show N = n + ∑ f ∈ Icc 2 hi, n_f (2 * f) + m by simp [N, hhi_eq]]
      exact Nat.add_le_add
        (Nat.add_le_add_left (sum_le_sum fun f _ ↦
          by simpa using Nat.mul_le_mul_right (n_f (2 * f)) (hdExt_le f)) n)
        (by simpa using Nat.mul_le_mul_right m hdL_le)
    have hdiff_eq : N - Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) =
        (∑ f ∈ Icc 2 hi, (1 - dExt d f) * n_f (2 * f)) + (1 - dL) * m := by
      have hsum : (∑ f ∈ Icc 2 hi, (1 - dExt d f) * n_f (2 * f)) +
            ∑ f ∈ Icc 2 hi, dExt d f * n_f (2 * f) = ∑ f ∈ Icc 2 hi, n_f (2 * f) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun f _ ↦ by rw [← add_mul, Nat.sub_add_cancel (hdExt_le f), one_mul]
      have hm_eq : (1 - dL) * m + dL * m = m := by
        rw [← add_mul, Nat.sub_add_cancel hdL_le, one_mul]
      rw [hcard_full, show N = n + ∑ f ∈ Icc 2 hi, n_f (2 * f) + m by simp [N, hhi_eq]]
      omega
    have hdvd_diff : 2 ^ e ∣
        N - Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) := by
      rw [hdiff_eq]
      refine dvd_add (Finset.dvd_sum fun f hf ↦ dvd_mul_of_dvd_right ?_ _)
        (dvd_mul_of_dvd_right ?_ _)
      · exact_mod_cast two_pow_dvd_n_of_liftTypeI (hΛ_Icc f hf)
      · exact_mod_cast two_pow_dvd_m_of_liftTypeII (by omega) hΛ_last
    rcases hdvd_diff with ⟨q, hq⟩
    have hN_eq : N =
        Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m)) + q * 2 ^ e := by
      rw [mul_comm q]; omega
    have hT_full : (full c d dL).IsTournament :=
      isTournament_tournamentJoin (hmid_T c d)
        (isTournament_tournamentCopies dL ((isLiftTournamentTypeII_def Λ_last e).mp hΛ_last).1)
    have hmem := charpolyModSet_skew_subset_add_mul_two_pow
      (Fintype.card (liftTournVert n n_f (dExt d) len ⊕ (Fin dL × Fin m))) e q
      (charpolyResidue_of_tournament_mem_charpolyModSet hT_full rfl e)
    rwa [← hN_eq, ← coe_skewUnitDiagPmOneFinset, ← coe_charpolyModFinset] at hmem
  · rintro ⟨⟨c₁, d₁⟩, dL₁⟩ hp₁ ⟨⟨c₂, d₂⟩, dL₂⟩ hp₂ heq
    rw [mem_coe, mem_product, mem_product] at hp₁ hp₂
    have hshift_last : ∀ (c : Icc 2 (e - 1) → ZMod (2 ^ (e - 1))) (d : Icc 2 hi → ℕ) (dL : ℕ),
        dL ∈ D_last → ∀ k ∈ Icc 2 e, Even k →
          polyTopCoeff (pmOneMatrixOfDigraph (full c d dL)).charpoly k ≡
            polyTopCoeff (pmOneMatrixOfDigraph (mid c d)).charpoly k +
              (if k = e then (dL : ℤ) * (2 : ℤ) ^ (e - 1) else 0) [ZMOD (2 : ℤ) ^ e] := by
      intro c d dL hdL k hk hkeven
      simp only [D_last, mem_insert, mem_singleton] at hdL
      rcases hdL with rfl | rfl
      · let _ := isEmpty_fin_prod_of_eq_zero rfl (Fin m)
        have hch := charpoly_pmOneMatrixOfDigraph_of_iso
          (isoTournamentJoinEmpty (mid c d) (tournamentCopies 0 Λ_last))
        change polyTopCoeff (pmOneMatrixOfDigraph (tournamentJoin (mid c d)
          (tournamentCopies 0 Λ_last))).charpoly k ≡ _ [ZMOD (2 : ℤ) ^ e]
        rw [hch]
        simp
      · have hΛ_cop : IsLiftTournamentTypeII (tournamentCopies 1 Λ_last) e :=
          isLiftTournamentTypeII_of_iso (isoTournamentCopiesOfEqOne rfl Λ_last).symm hΛ_last
        simpa [full, one_mul] using polyTopCoeff_charpoly_tournamentJoin_typeII_modEq
          (hmid_T c d) (hmid_even d) heven hΛ_cop hk hkeven
    have hmid_eq : ∀ k ∈ Icc 2 (e - 1), 4 ≤ k → Even k →
        ((polyTopCoeff (pmOneMatrixOfDigraph (mid c₁ d₁)).charpoly k : ℤ) : ZMod (2 ^ e)) =
          ((polyTopCoeff (pmOneMatrixOfDigraph (mid c₂ d₂)).charpoly k : ℤ) : ZMod (2 ^ e)) := by
      intro k hk _ hkeven
      have hk_mem := mem_Icc.mp hk
      have hk_le : k ≤ e := by omega
      have hne : k ≠ e := by omega
      have h1 := hshift_last c₁ d₁ dL₁ hp₁.2 k (mem_Icc.mpr ⟨hk_mem.1, hk_le⟩) hkeven
      have h2 := hshift_last c₂ d₂ dL₂ hp₂.2 k (mem_Icc.mpr ⟨hk_mem.1, hk_le⟩) hkeven
      rw [ite_eq_right hne, add_zero] at h1 h2
      have hfull_mod :
          polyTopCoeff (pmOneMatrixOfDigraph (full c₁ d₁ dL₁)).charpoly k ≡
            polyTopCoeff (pmOneMatrixOfDigraph (full c₂ d₂ dL₂)).charpoly k
            [ZMOD (2 : ℤ) ^ e] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp
          (congrFun heq ⟨k, mem_Icc.mpr ⟨hk_mem.1, hk_le⟩⟩)
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr ((h1.symm.trans hfull_mod).trans h2)
    have hcd := liftTourn_eq_c_and_d (by omega : 3 ≤ e) n_f Λ hΛ_Icc hp₁.1.1 hp₂.1.1
      hp₁.1.2 hp₂.1.2 hmid_eq
    rcases hcd with ⟨rfl, rfl⟩
    have hfull_e :
        polyTopCoeff (pmOneMatrixOfDigraph (full c₁ d₁ dL₁)).charpoly e ≡
          polyTopCoeff (pmOneMatrixOfDigraph (full c₁ d₁ dL₂)).charpoly e [ZMOD (2 : ℤ) ^ e] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp
        (congrFun heq ⟨e, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)
    have h1 := hshift_last c₁ d₁ dL₁ hp₁.2 e (mem_Icc.mpr ⟨by omega, le_rfl⟩) heven
    have h2 := hshift_last c₁ d₁ dL₂ hp₂.2 e (mem_Icc.mpr ⟨by omega, le_rfl⟩) heven
    rw [ite_eq_left rfl] at h1 h2
    have hcomb := (h1.symm.trans hfull_e).trans h2
    have hdiff : ((dL₁ : ℤ) * (2 : ℤ) ^ (e - 1)) ≡
        ((dL₂ : ℤ) * (2 : ℤ) ^ (e - 1)) [ZMOD (2 : ℤ) ^ e] := by
      simpa [add_assoc, add_left_comm, add_comm] using
        hcomb.add_left (-polyTopCoeff (pmOneMatrixOfDigraph (mid c₁ d₁)).charpoly e)
    have hdL_eq := d_eq_of_two_pow_pred_mul_modEq (by omega : 1 ≤ e)
      (by simpa [D_last] using hp₁.2) (by simpa [D_last] using hp₂.2) hdiff
    subst hdL_eq
    rfl

private def almostLastTransitiveDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j :=
    ((i : ℕ) < (j : ℕ) ∧ ¬ ((i : ℕ) = n - 3 ∧ (j : ℕ) = n - 1)) ∨
      ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 3)

private lemma almostLastTransitiveDigraph_adj (n : ℕ) (i j : Fin n) :
    (almostLastTransitiveDigraph n).Adj i j ↔
      ((i : ℕ) < (j : ℕ) ∧ ¬ ((i : ℕ) = n - 3 ∧ (j : ℕ) = n - 1)) ∨
        ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 3) := by
  rfl

private lemma isTournament_almostLastTransitiveDigraph {n : ℕ} (hn : 3 ≤ n) :
    (almostLastTransitiveDigraph n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [almostLastTransitiveDigraph_adj]
    rintro (⟨hlt, _⟩ | ⟨h1, h2⟩) <;> omega
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [almostLastTransitiveDigraph_adj]
    omega

private lemma walkSum_almostLastTransitive_sub_transitive_three {n : ℕ} (hn : 4 ≤ n) :
    walkSum ((almostLastTransitiveDigraph n).adjMatrix ℤ) 3 -
        walkSum ((transitiveDigraph n).adjMatrix ℤ) 3 =
      2 * (n : ℤ) - 3 := by
  classical
  let A₁ := (transitiveDigraph n).adjMatrix ℤ
  let A₂ := (almostLastTransitiveDigraph n).adjMatrix ℤ
  let a : Fin n := ⟨n - 3, by omega⟩
  let c : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hcb : c ≠ b := by intro h; have := congrArg Fin.val h; dsimp [c, b] at this; omega
  let Δ : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ if i = b ∧ j = a then 1 else if i = a ∧ j = b then -1 else 0
  have hA₂_eq : A₂ = A₁ + Δ := by
    ext i j
    dsimp [A₁, A₂, Δ]
    rw [Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
    simp only [transitiveDigraph_adj, almostLastTransitiveDigraph_adj]
    have hia : i = a ↔ (i : ℕ) = n - 3 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
    have hib : i = b ↔ (i : ℕ) = n - 1 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
    have hja : j = a ↔ (j : ℕ) = n - 3 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
    have hjb : j = b ↔ (j : ℕ) = n - 1 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
    simp only [hia, hib, hja, hjb]
    split_ifs <;> omega
  have hΔ_mulVec : ∀ (v : Fin n → ℤ) (i : Fin n),
      (Δ *ᵥ v) i = if i = b then v a else if i = a then -v b else 0 := fun v i ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hib : i = b
    · subst hib
      rw [ite_eq_left rfl, sum_eq_single a]
      · simp [Δ]
      · intro j _ hja
        simp [Δ, hja, hab.symm]
      · intro hnot; exact absurd (mem_univ a) hnot
    · by_cases hia : i = a
      · subst hia
        rw [ite_eq_right hib, ite_eq_left rfl, sum_eq_single b]
        · simp [Δ, hab]
        · intro j _ hjb
          simp [Δ, hjb, hab]
        · intro hnot; exact absurd (mem_univ b) hnot
      · rw [ite_eq_right hib, ite_eq_right hia]
        refine sum_eq_zero fun j _ ↦ ?_
        simp [Δ, hib, hia]
  let v1 := onesVec (Fin n)
  have h1_dot_Δ : ∀ v : Fin n → ℤ, v1 ⬝ᵥ (Δ *ᵥ v) = v a - v b := fun v ↦ by
    rw [dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert b (insert a ((Finset.univ.erase b).erase a)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hab.symm]), sum_insert (by simp),
      sum_eq_zero (fun i hi ↦ ?_)]
    · simp only [v1, onesVec_apply, one_mul, hΔ_mulVec, ite_true, ite_eq_right hab, add_zero]
      ring
    · simp only [mem_erase, mem_univ, and_true] at hi
      simp [v1, hΔ_mulVec, hi.1, hi.2]
  let l₁ : Fin n → ℤ := v1 ᵥ* A₁
  have hl₁_val : ∀ j : Fin n, l₁ j = (j : ℤ) := fun j ↦ by
    dsimp [l₁, v1]
    rw [Matrix.vecMul, dotProduct]
    have hsum : ∑ i : Fin n, onesVec (Fin n) i * A₁ i j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ)), (1 : ℤ) := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj]
    rw [hsum, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ))).card = (j : ℕ) := by
      have hbij : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ))).card =
          (Finset.range (j : ℕ)).card := by
        refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
        · intro i hi; rw [mem_filter] at hi; exact mem_range.mpr hi.2
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk; rw [mem_range] at hk
          exact ⟨⟨k, hk.trans j.isLt⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard]
  have hl₁_dot_Δ : ∀ v : Fin n → ℤ, l₁ ⬝ᵥ (Δ *ᵥ v) = l₁ b * v a - l₁ a * v b := fun v ↦ by
    rw [dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert b (insert a ((Finset.univ.erase b).erase a)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hab.symm]), sum_insert (by simp),
      sum_eq_zero (fun i hi ↦ ?_)]
    · simp only [hΔ_mulVec, ite_true, ite_eq_right hab, add_zero]
      ring
    · simp only [mem_erase, mem_univ, and_true] at hi
      simp [hΔ_mulVec, hi.1, hi.2]
  let r₁ : Fin n → ℤ := A₁ *ᵥ v1
  have hr₁_a : r₁ a = 2 := by
    dsimp [r₁, v1]
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert c (insert b ((Finset.univ.erase c).erase b)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hcb]), sum_insert (by simp), sum_eq_zero (fun i hi ↦ ?_)]
    · have hac' : (a : ℕ) < (c : ℕ) := by dsimp [a, c]; omega
      have hab' : (a : ℕ) < (b : ℕ) := by dsimp [a, b]; omega
      simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj, hac', hab']
    · simp only [mem_erase, mem_univ, and_true] at hi
      have hnot : ¬ (a : ℕ) < (i : ℕ) := by
        intro hlt
        have hi_ne_c : (i : ℕ) ≠ n - 2 := fun h ↦ hi.2 (Fin.ext h)
        have hi_ne_b : (i : ℕ) ≠ n - 1 := fun h ↦ hi.1 (Fin.ext h)
        dsimp [a] at hlt
        omega
      simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj, hnot]
  have hr₁_c : r₁ c = 1 := by
    dsimp [r₁, v1]
    rw [Matrix.mulVec, dotProduct, sum_eq_single b]
    · have hcb' : (c : ℕ) < (b : ℕ) := by dsimp [c, b]; omega
      simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj, hcb']
    · intro i _ hib
      have hnot : ¬ (c : ℕ) < (i : ℕ) := by
        intro hlt
        have hi_ne_b : (i : ℕ) ≠ n - 1 := fun h ↦ hib (Fin.ext h)
        dsimp [c] at hlt
        omega
      simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj, hnot]
    · intro hnot; exact absurd (mem_univ b) hnot
  have hr₁_b : r₁ b = 0 := by
    dsimp [r₁, v1]
    rw [Matrix.mulVec, dotProduct]
    refine sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (b : ℕ) < (i : ℕ) := by dsimp [b]; omega
    simp [A₁, onesVec_apply, Digraph.adjMatrix_apply, transitiveDigraph_adj, hnot]
  have hA₁r₁_a : (A₁ *ᵥ r₁) a = 1 := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert c (insert b ((Finset.univ.erase c).erase b)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hcb]), sum_insert (by simp), sum_eq_zero (fun i hi ↦ ?_)]
    · have hac' : (a : ℕ) < (c : ℕ) := by dsimp [a, c]; omega
      have hab' : (a : ℕ) < (b : ℕ) := by dsimp [a, b]; omega
      simp [A₁, Digraph.adjMatrix_apply, transitiveDigraph_adj, hac', hab', hr₁_c, hr₁_b]
    · simp only [mem_erase, mem_univ, and_true] at hi
      have hnot : ¬ (a : ℕ) < (i : ℕ) := by
        intro hlt
        have hi_ne_c : (i : ℕ) ≠ n - 2 := fun h ↦ hi.2 (Fin.ext h)
        have hi_ne_b : (i : ℕ) ≠ n - 1 := fun h ↦ hi.1 (Fin.ext h)
        dsimp [a] at hlt
        omega
      simp [A₁, Digraph.adjMatrix_apply, transitiveDigraph_adj, hnot]
  have hA₁r₁_b : (A₁ *ᵥ r₁) b = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (b : ℕ) < (i : ℕ) := by dsimp [b]; omega
    simp [A₁, Digraph.adjMatrix_apply, transitiveDigraph_adj, hnot]
  have hA₁Δ_val : ∀ j : Fin n, (A₁ *ᵥ (Δ *ᵥ v1)) j = if j = a ∨ j = c then 1 else 0 := by
    intro j
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert b (insert a ((Finset.univ.erase b).erase a)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hab.symm]), sum_insert (by simp),
      sum_eq_zero (fun i hi ↦ ?_)]
    · simp only [v1, onesVec_apply, hΔ_mulVec, ite_true, ite_eq_right hab, add_zero, mul_one,
        mul_neg, A₁, Digraph.adjMatrix_apply, transitiveDigraph_adj]
      have hja : j = a ↔ (j : ℕ) = n - 3 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
      have hjc : j = c ↔ (j : ℕ) = n - 2 := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h⟩
      simp only [hja, hjc]
      dsimp [a, b]
      split_ifs <;> omega
    · simp only [mem_erase, mem_univ, and_true] at hi
      simp [hΔ_mulVec, hi.1, hi.2]
  have hl₁_a : l₁ a = (n : ℤ) - 3 := by rw [hl₁_val]; dsimp [a]; omega
  have hl₁_c : l₁ c = (n : ℤ) - 2 := by rw [hl₁_val]; dsimp [c]; omega
  have hl₁_b : l₁ b = (n : ℤ) - 1 := by rw [hl₁_val]; dsimp [b]; omega
  have ht1 : v1 ⬝ᵥ (A₁ *ᵥ (A₁ *ᵥ (Δ *ᵥ v1))) = 2 * (n : ℤ) - 5 := by
    rw [Matrix.dotProduct_mulVec]
    change l₁ ⬝ᵥ (A₁ *ᵥ (Δ *ᵥ v1)) = _
    rw [dotProduct]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert a (insert c ((Finset.univ.erase a).erase c)) := by
      ext i; simp only [mem_univ, mem_insert, mem_erase, ne_eq, true_iff]; tauto
    rw [hsplit, sum_insert (by simp [hac]), sum_insert (by simp), sum_eq_zero (fun i hi ↦ ?_)]
    · simp only [hA₁Δ_val, ite_true, or_true, true_or, mul_one, add_zero, hl₁_a, hl₁_c]
      ring
    · simp only [mem_erase, mem_univ, and_true] at hi
      simp [hA₁Δ_val, hi.1, hi.2]
  have ht2 : v1 ⬝ᵥ (A₁ *ᵥ (Δ *ᵥ (A₁ *ᵥ v1))) = 2 * (n : ℤ) - 2 := by
    rw [Matrix.dotProduct_mulVec]
    change l₁ ⬝ᵥ (Δ *ᵥ r₁) = _
    rw [hl₁_dot_Δ, hl₁_b, hl₁_a, hr₁_a, hr₁_b]; ring
  have ht3 : v1 ⬝ᵥ (Δ *ᵥ (A₁ *ᵥ (A₁ *ᵥ v1))) = 1 := by
    change v1 ⬝ᵥ (Δ *ᵥ (A₁ *ᵥ r₁)) = _
    rw [h1_dot_Δ, hA₁r₁_a, hA₁r₁_b]; norm_num
  have ht4 : v1 ⬝ᵥ (A₁ *ᵥ (Δ *ᵥ (Δ *ᵥ v1))) = -2 * (n : ℤ) + 4 := by
    rw [Matrix.dotProduct_mulVec]
    change l₁ ⬝ᵥ (Δ *ᵥ (Δ *ᵥ v1)) = _
    rw [hl₁_dot_Δ, hΔ_mulVec, hΔ_mulVec, ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
    simp only [v1, onesVec_apply, hl₁_b, hl₁_a]
    ring
  have ht5 : v1 ⬝ᵥ (Δ *ᵥ (A₁ *ᵥ (Δ *ᵥ v1))) = 1 := by
    rw [h1_dot_Δ, hA₁Δ_val, hA₁Δ_val, ite_eq_left (Or.inl rfl),
      ite_eq_right (fun h ↦ h.elim hab.symm hcb.symm)]
    norm_num
  have ht6 : v1 ⬝ᵥ (Δ *ᵥ (Δ *ᵥ (A₁ *ᵥ v1))) = -2 := by
    change v1 ⬝ᵥ (Δ *ᵥ (Δ *ᵥ r₁)) = _
    rw [h1_dot_Δ, hΔ_mulVec, hΔ_mulVec, ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl,
      hr₁_a, hr₁_b]
    norm_num
  have ht7 : v1 ⬝ᵥ (Δ *ᵥ (Δ *ᵥ (Δ *ᵥ v1))) = 0 := by
    rw [h1_dot_Δ]
    simp only [hΔ_mulVec, v1, onesVec_apply, hab, ↓reduceIte]
    norm_num
  have hpow : A₂ ^ 3 =
      A₁ ^ 3 + A₁ * A₁ * Δ + A₁ * Δ * A₁ + Δ * A₁ * A₁ +
        A₁ * Δ * Δ + Δ * A₁ * Δ + Δ * Δ * A₁ + Δ * Δ * Δ := by
    rw [hA₂_eq, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [mul_add, add_mul, Matrix.mul_assoc]
    abel
  rw [walkSum_def, walkSum_def]
  change v1 ⬝ᵥ (A₂ ^ 3 *ᵥ v1) - v1 ⬝ᵥ (A₁ ^ 3 *ᵥ v1) = _
  rw [hpow]
  simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  ring

private lemma polyTopCoeff_charpoly_adjMatrix_two_of_tournament {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hD : D.IsTournament) :
    polyTopCoeff (D.adjMatrix ℤ).charpoly 2 = 0 := by
  let A := D.adjMatrix ℤ
  have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic A) (by decide : 1 ≤ 2)
  have hc1 : polyTopCoeff A.charpoly 1 = 0 :=
    polyTopCoeff_charpoly_adjMatrix_one_of_loopless hD.isLoopless
  have htr2 : intPolyPowerSum A.charpoly 2 = 0 := by
    rw [intPolyPowerSum_charpoly_eq_trace_pow, sq]
    change ∑ i : V, (A * A) i i = 0
    simp_rw [Matrix.mul_apply]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [show A i i = 0 from Digraph.adjMatrix_apply_of_not_adj (hD.isLoopless i), mul_zero]
    · have hadj := (Digraph.isTournament_iff_isLoopless_and_forall_ne.mp hD).2 hij
      by_cases h1 : D.Adj i j
      · have h2 : ¬ D.Adj j i := fun h ↦ hadj.mp h1 h
        rw [show A j i = 0 from Digraph.adjMatrix_apply_of_not_adj h2, mul_zero]
      · rw [show A i j = 0 from Digraph.adjMatrix_apply_of_not_adj h1, zero_mul]
  rw [htr2, show Icc 1 (2 - 1) = {1} by decide, sum_singleton, hc1, zero_mul, zero_add] at hnew
  dsimp [A] at hnew
  linarith

private lemma polyTopCoeff_charpoly_pmOneMatrixOfDigraph_four_modEq {n : ℕ} (hn : Even n)
    {D : Digraph (Fin n)} (hD : D.IsTournament) :
    polyTopCoeff (pmOneMatrixOfDigraph D).charpoly 4 ≡
      8 * walkSum (D.adjMatrix ℤ) 3 [ZMOD 16] := by
  let A := D.adjMatrix ℤ
  rw [polyTopCoeff_charpoly_pmOneMatrixOfDigraph D (by decide : 1 ≤ 4),
    show Icc 1 4 = {1, 2, 3, 4} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl, show (4 - 3 : ℕ) = 1 by rfl,
    show (4 - 4 : ℕ) = 0 by rfl,
    polyTopCoeff_charpoly_adjMatrix_two_of_tournament hD,
    polyTopCoeff_charpoly_adjMatrix_one_of_loopless hD.isLoopless,
    polyTopCoeff_monic_zero (Matrix.charpoly_monic A),
    walkSum_zero, Fintype.card_fin]
  rcases hn with ⟨m, rfl⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(polyTopCoeff A.charpoly 4 + polyTopCoeff A.charpoly 3 * (m : ℤ)), ?_⟩
  push_cast
  ring

private lemma card_charpolyModSet_skew_even_four_eq {n : ℕ} (hn4 : 4 ≤ n) (hn : Even n) :
    (charpolyModSet 4 (skewUnitDiagPmOneMatrices n)).ncard = 2 := by
  have hub := card_charpolyModSet_skew_le (by decide : 2 ≤ 4) n
  rw [ite_eq_left hn] at hub
  norm_num at hub
  have hT1 := isTournament_transitiveDigraph n
  have hT2 := isTournament_almostLastTransitiveDigraph (by omega : 3 ≤ n)
  let t₁ := charpolyResidueTuple 4 (pmOneMatrixOfDigraph (transitiveDigraph n))
  let t₂ := charpolyResidueTuple 4 (pmOneMatrixOfDigraph (almostLastTransitiveDigraph n))
  have ht₁ : t₁ ∈ charpolyModFinset 4 (skewUnitDiagPmOneFinset n) :=
    mem_charpolyModFinset.mpr ⟨_, mem_skewUnitDiagPmOneFinset.mpr
      (pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices hT1), rfl⟩
  have ht₂ : t₂ ∈ charpolyModFinset 4 (skewUnitDiagPmOneFinset n) :=
    mem_charpolyModFinset.mpr ⟨_, mem_skewUnitDiagPmOneFinset.mpr
      (pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices hT2), rfl⟩
  have hdiff_mod :
      polyTopCoeff (pmOneMatrixOfDigraph (almostLastTransitiveDigraph n)).charpoly 4 -
        polyTopCoeff (pmOneMatrixOfDigraph (transitiveDigraph n)).charpoly 4 ≡
        8 * (2 * (n : ℤ) - 3) [ZMOD 16] := by
    have hm1 := polyTopCoeff_charpoly_pmOneMatrixOfDigraph_four_modEq hn hT1
    have hm2 := polyTopCoeff_charpoly_pmOneMatrixOfDigraph_four_modEq hn hT2
    rw [← walkSum_almostLastTransitive_sub_transitive_three hn4, mul_sub]
    exact hm2.sub hm1
  have hne : t₁ ≠ t₂ := by
    intro heq
    have heq4 := congrFun heq ⟨4, by decide⟩
    dsimp [t₁, t₂] at heq4
    rw [charpolyResidueTuple_apply, charpolyResidueTuple_apply,
      ZMod.intCast_eq_intCast_iff] at heq4
    have hdvd : (16 : ℤ) ∣ 8 * (2 * (n : ℤ) - 3) := by
      have h0 : (0 : ℤ) ≡ 8 * (2 * (n : ℤ) - 3) [ZMOD 16] :=
        (Int.modEq_zero_iff_dvd.mpr (Int.ModEq.dvd heq4)).symm.trans hdiff_mod
      exact Int.modEq_zero_iff_dvd.mp h0.symm
    rcases hdvd with ⟨q, hq⟩
    omega
  have hsub : ({t₁, t₂} : Finset (Icc 2 4 → ZMod (2 ^ 4))) ⊆
      charpolyModFinset 4 (skewUnitDiagPmOneFinset n) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hlb : 2 ≤ (charpolyModSet 4 (skewUnitDiagPmOneMatrices n)).ncard := by
    rw [ncard_charpolyModSet_skew]
    simpa [hne] using Finset.card_le_card hsub
  omega

/-- Exact asymptotic cardinality for even orders (`\label{thm:m3even}`): for every $e \ge 3$,
there exists $N_e$ such that $|\mathcal{C}_e(\mathsf{T}_n)| = 2^{\lfloor (e-1)/2 \rfloor
\lfloor (e-2)/2 \rfloor}$ for every even $n \ge N_e$. -/
theorem card_charpolyModSet_skew_even_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N_e : ℕ, ∀ n : ℕ, N_e ≤ n → Even n →
      (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard =
        2 ^ ((e - 1) / 2 * ((e - 2) / 2)) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases eq_or_lt_of_le he with rfl | he4
    · refine ⟨0, fun n _ hn_even ↦ ?_⟩
      have hub := card_charpolyModSet_skew_le (by decide : 2 ≤ 3) n
      rw [ite_eq_left hn_even, show (3 - 1) / 2 * ((3 - 2) / 2) = 0 by decide, pow_zero] at hub
      rw [show (3 - 1) / 2 * ((3 - 2) / 2) = 0 by decide, pow_zero]
      have hlb : 1 ≤ (charpolyModSet 3 (skewUnitDiagPmOneMatrices n)).ncard := by
        rw [ncard_charpolyModSet_skew, Finset.one_le_card]
        refine ⟨_, mem_charpolyModFinset.mpr
          ⟨pmOneMatrixOfDigraph (transitiveDigraph n), mem_skewUnitDiagPmOneFinset.mpr
            (pmOneMatrixOfDigraph_mem_skewUnitDiagPmOneMatrices (isTournament_transitiveDigraph n)),
            rfl⟩⟩
      omega
    · rcases eq_or_lt_of_le (by omega : 4 ≤ e) with rfl | he5
      · exact ⟨4, fun n hn4 hn_even ↦ by
          simpa using card_charpolyModSet_skew_even_four_eq hn4 hn_even⟩
      · rcases ih (e - 1) (by omega) (by omega) with ⟨N_prev, hN_prev⟩
        rcases Nat.even_or_odd e with heven | hodd
        · have he6 : 6 ≤ e := by rcases heven with ⟨r, rfl⟩; omega
          rcases exists_liftTournamentTypeI_family 2 (e / 2 - 1) e le_rfl (by omega) with
            ⟨n_f, Λ, hΛ, hnf_even⟩
          rcases exists_liftTournamentTypeII he6 heven with ⟨m, Λ_last, hΛ_last⟩
          let S_off : ℕ := ∑ f ∈ Icc 2 (e / 2 - 1), n_f (2 * f) + m
          have hS_dvd : 2 ∣ S_off := by
            refine dvd_add (Finset.dvd_sum fun f hf ↦ hnf_even f hf) ?_
            exact_mod_cast dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e))
              (two_pow_dvd_m_of_liftTypeII (by omega) hΛ_last)
          refine ⟨N_prev + S_off, fun n hn hn_even ↦ ?_⟩
          have hn_sub_even : Even (n - S_off) := by
            rcases hS_dvd with ⟨a, ha⟩
            rcases hn_even with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          have hIH := hN_prev (n - S_off) (by omega) hn_sub_even
          have hstep := card_charpolyModSet_skew_step_even hn_sub_even he6 heven n_f Λ hΛ
            Λ_last hΛ_last
          rw [show (n - S_off) + ∑ f ∈ Icc 2 (e / 2 - 1), n_f (2 * f) + m = n by omega,
            hIH] at hstep
          have hexp : e / 2 - 1 + (e - 1 - 1) / 2 * ((e - 1 - 2) / 2) =
              (e - 1) / 2 * ((e - 2) / 2) := by
            rcases heven with ⟨r, rfl⟩
            have hr : 3 ≤ r := by omega
            rw [show (r + r) / 2 - 1 = r - 1 by omega,
              show (r + r - 1 - 1) / 2 = r - 1 by omega,
              show (r + r - 1 - 2) / 2 = r - 2 by omega,
              show (r + r - 1) / 2 = r - 1 by omega,
              show (r + r - 2) / 2 = r - 1 by omega]
            have h1 : r - 1 = (r - 2) + 1 := by omega
            nth_rw 3 [h1]; ring
          rw [← pow_add, hexp] at hstep
          have hub := card_charpolyModSet_skew_le (by omega : 2 ≤ e) n
          rw [ite_eq_left hn_even] at hub
          omega
        · rcases exists_liftTournamentTypeI_family 2 ((e + 1) / 2 - 1) e le_rfl (by omega) with
            ⟨n_f, Λ, hΛ, hnf_even⟩
          let S_off : ℕ := ∑ f ∈ Icc 2 ((e + 1) / 2 - 1), n_f (2 * f)
          have hS_dvd : 2 ∣ S_off := Finset.dvd_sum fun f hf ↦ hnf_even f hf
          refine ⟨N_prev + S_off, fun n hn hn_even ↦ ?_⟩
          have hn_sub_even : Even (n - S_off) := by
            rcases hS_dvd with ⟨a, ha⟩
            rcases hn_even with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          have hIH := hN_prev (n - S_off) (by omega) hn_sub_even
          have hstep := card_charpolyModSet_skew_step (n := n - S_off) (by omega : 3 ≤ e) n_f Λ hΛ
          rw [show (n - S_off) + ∑ f ∈ Icc 2 ((e + 1) / 2 - 1), n_f (2 * f) = n by omega,
            hIH] at hstep
          have hexp : (e + 1) / 2 - 2 + (e - 1 - 1) / 2 * ((e - 1 - 2) / 2) =
              (e - 1) / 2 * ((e - 2) / 2) := by
            rcases hodd with ⟨r, rfl⟩
            have hr : 2 ≤ r := by omega
            rw [show (2 * r + 1 + 1) / 2 - 2 = r - 1 by omega,
              show (2 * r + 1 - 1 - 1) / 2 = r - 1 by omega,
              show (2 * r + 1 - 1 - 2) / 2 = r - 1 by omega,
              show (2 * r + 1 - 1) / 2 = r by omega,
              show (2 * r + 1 - 2) / 2 = r - 1 by omega]
            have h1 : r = (r - 1) + 1 := by omega
            nth_rw 4 [h1]; ring
          rw [← pow_add, hexp] at hstep
          have hub := card_charpolyModSet_skew_le (by omega : 2 ≤ e) n
          rw [ite_eq_left hn_even] at hub
          omega

/-- Combined asymptotic cardinality (`\label{thm:m3}`): for every $e \ge 3$, there exists
$N \in \mathbb{N}$ such that for all $n > N$,
$|\mathcal{C}_e(\mathsf{T}_n)| = 2^{\lfloor (e-1)/2 \rfloor \lfloor (e-2)/2 \rfloor}$ if $n$ is
even and $2^{\lfloor (e-2)/2 \rfloor \lfloor (e-3)/2 \rfloor}$ if $n$ is odd. -/
theorem charpolyModSet_skew_card_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      (charpolyModSet e (skewUnitDiagPmOneMatrices n)).ncard =
        if Even n then 2 ^ ((e - 1) / 2 * ((e - 2) / 2))
        else 2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
  rcases card_charpolyModSet_skew_even_eq he with ⟨N_even, hN_even⟩
  rcases card_charpolyModSet_skew_odd_eq (by omega : 2 ≤ e) with ⟨N_odd, hN_odd⟩
  refine ⟨max N_even N_odd, fun n hn ↦ ?_⟩
  by_cases hn_even : Even n
  · rw [ite_eq_left hn_even]
    exact hN_even n ((le_max_left _ _).trans hn.le) hn_even
  · rw [ite_eq_right hn_even]
    exact hN_odd n ((le_max_right _ _).trans hn.le) (Nat.not_even_iff_odd.mp hn_even)

/-- Characteristic-polynomial congruence-class version of Theorem 1.4 (`\label{thm:m3}`): for
every $e \ge 3$, there exists $N \in \mathbb{N}$ such that for all $n > N$, the number of distinct
residues $\det(xI - T) \bmod 2^e$ for $T \in \mathsf{T}_n$ equals
$2^{\lfloor (e-1)/2 \rfloor \lfloor (e-2)/2 \rfloor}$ if $n$ is even and
$2^{\lfloor (e-2)/2 \rfloor \lfloor (e-3)/2 \rfloor}$ if $n$ is odd. -/
theorem charpoly_zmod_skew_card_eq {e : ℕ} (he : 3 ≤ e) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦
          M.charpoly.map (Int.castRingHom (ZMod (2 ^ e)))) ''
        skewUnitDiagPmOneMatrices n).ncard =
        if Even n then 2 ^ ((e - 1) / 2 * ((e - 2) / 2))
        else 2 ^ ((e - 2) / 2 * ((e - 3) / 2)) := by
  obtain ⟨N, hN⟩ := charpolyModSet_skew_card_eq he
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [← hN n hn]
  have : Fact (1 < 2 ^ e) := ⟨lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) he)⟩
  let φ : ℤ →+* ZMod (2 ^ e) := Int.castRingHom (ZMod (2 ^ e))
  let ψ : (ZMod (2 ^ e))[X] → (Icc 2 e → ZMod (2 ^ e)) :=
    fun p i ↦ polyTopCoeff p (i : ℕ)
  have hdeg : ∀ M : Matrix (Fin n) (Fin n) ℤ, (M.charpoly.map φ).natDegree = n := fun M ↦ by
    rw [(Matrix.charpoly_monic M).natDegree_map φ, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hpm : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (j : ℕ),
      polyTopCoeff (M.charpoly.map φ) j = φ (polyTopCoeff M.charpoly j) := fun M j ↦
    polyTopCoeff_map_of_natDegree_eq φ M.charpoly ((Matrix.charpoly_monic M).natDegree_map φ) j
  have hmaps : Set.MapsTo ψ
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) '' skewUnitDiagPmOneMatrices n)
      (charpolyModSet e (skewUnitDiagPmOneMatrices n)) := by
    rintro p ⟨M, hM, rfl⟩
    rw [mem_charpolyModSet]
    refine ⟨M, hM, ?_⟩
    ext i
    dsimp [ψ]
    rw [hpm M, charpolyResidueTuple_apply]
    rfl
  have hinj : Set.InjOn ψ
      ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) '' skewUnitDiagPmOneMatrices n) := by
    rintro p₁ ⟨M₁, hM₁, rfl⟩ p₂ ⟨M₂, hM₂, rfl⟩ hψ
    have hU₁ : M₁ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₁).1
    have hU₂ : M₂ ∈ unitDiagPmOneMatrices n :=
      mem_unitDiagPmOneMatrices.mpr (mem_skewUnitDiagPmOneMatrices.mp hM₂).1
    ext d
    rcases lt_or_ge n d with hnd | hdn
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg M₁).symm ▸ hnd),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg M₂).symm ▸ hnd)]
    · set k := n - d
      have hdk : d = n - k := by omega
      have hk1 : k ≤ (M₁.charpoly.map φ).natDegree := by rw [hdeg M₁]; omega
      have hk2 : k ≤ (M₂.charpoly.map φ).natDegree := by rw [hdeg M₂]; omega
      have hcoeff : ∀ M : Matrix (Fin n) (Fin n) ℤ,
          k ≤ (M.charpoly.map φ).natDegree →
          (M.charpoly.map φ).coeff (n - k) = polyTopCoeff (M.charpoly.map φ) k :=
        fun M hk ↦ by rw [polyTopCoeff_of_le hk, hdeg M]
      rw [hdk, hcoeff M₁ hk1, hcoeff M₂ hk2]
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, hpm M₁, hpm M₂, polyTopCoeff_charpoly_unitDiag_zero hU₁,
          polyTopCoeff_charpoly_unitDiag_zero hU₂]
      · rcases eq_or_ne k 1 with hk1' | hk1'
        · rw [hk1', hpm M₁, hpm M₂, polyTopCoeff_charpoly_unitDiag_one hU₁,
            polyTopCoeff_charpoly_unitDiag_one hU₂]
        · rcases le_or_gt k e with hke | hke
          · exact congrFun hψ ⟨k, mem_Icc.mpr ⟨by omega, hke⟩⟩
          · have hd : ∀ M ∈ unitDiagPmOneMatrices n, (2 : ℤ) ^ e ∣ polyTopCoeff M.charpoly k :=
              fun M hU ↦ dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e ≤ k - 1))
                (two_pow_dvd_polyTopCoeff_charpoly_unitDiag hU (by omega))
            rw [hpm M₁, hpm M₂]
            change ((polyTopCoeff M₁.charpoly k : ℤ) : ZMod (2 ^ e)) =
              ((polyTopCoeff M₂.charpoly k : ℤ) : ZMod (2 ^ e))
            rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd M₁ hU₁),
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd M₂ hU₂)]
  have hsurj : charpolyModSet e (skewUnitDiagPmOneMatrices n) ⊆
      ψ '' ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) ''
        skewUnitDiagPmOneMatrices n) := by
    rintro t ht
    rw [mem_charpolyModSet] at ht
    rcases ht with ⟨M, hM, rfl⟩
    refine ⟨M.charpoly.map φ, ⟨M, hM, rfl⟩, ?_⟩
    ext i
    dsimp [ψ]
    rw [hpm M, charpolyResidueTuple_apply]
    rfl
  have hfin_set : (charpolyModSet e (skewUnitDiagPmOneMatrices n)).Finite := by
    rw [← coe_skewUnitDiagPmOneFinset, ← coe_charpolyModFinset]
    exact Finset.finite_toSet _
  have hfin_poly : ((fun M : Matrix (Fin n) (Fin n) ℤ ↦ M.charpoly.map φ) ''
      skewUnitDiagPmOneMatrices n).Finite := by
    rw [← coe_skewUnitDiagPmOneFinset]
    exact Set.Finite.image _ (Finset.finite_toSet _)
  exact le_antisymm
    (Set.ncard_le_ncard_of_injOn ψ hmaps hinj hfin_set)
    ((Set.ncard_le_ncard hsurj (hfin_poly.image ψ)).trans (Set.ncard_image_le hfin_poly))

end Papers.arxiv_2511_08333

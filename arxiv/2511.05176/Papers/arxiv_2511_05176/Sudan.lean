module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Papers.arxiv_2511_05176.SudanHelpers
public import Papers.arxiv_2511_05176.WordListProg

/-!
# Derandomizing Sudan's Reed--Solomon List Decoder

Formalizes Algorithm 1 (`\textsc{Deterministic-Sudan}`), Theorem 4.1
(`\label{thm:sudan-technical}`, deterministic bivariate factorization for Sudan list decoding), and
Theorem 1.2 (`\label{thm:intro-sudan}`, unconditional deterministic polynomial-time Sudan list
decoding of `TauCeti.reedSolomonCode` over every finite field `F`) in `FieldProg F` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.detSudanFactorProg`,
  `Papers.arxiv_2511_05176.detSudanFactorProg_spec`,
  `Papers.arxiv_2511_05176.cost_detSudanFactorProg`,
  `bitCost_detSudanFactorProg`: Algorithm 1 and Theorem 4.1, deterministic Sudan bivariate root
  extraction and complexity.
* `Papers.arxiv_2511_05176.detSudanDecodeProg`,
  `Papers.arxiv_2511_05176.detSudanDecodeProg_spec`,
  `Papers.arxiv_2511_05176.detSudanDecodeProg_codewords`,
  `Papers.arxiv_2511_05176.cost_detSudanDecodeProg`,
  `Papers.arxiv_2511_05176.bitCost_detSudanDecodeProg`: Theorem 1.2,
  full deterministic Sudan list decoder for Reed--Solomon codes over finite fields.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 1 and Section 4 (`\label{sec:sudan}`, Algorithm 1).
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Recursive Sudan Factorization (`sudanRecProg`) -/

private noncomputable def sudanRecProg {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (w : Fin n → F × F) (k D : ℕ) :
    ℕ → List (Fin n) → F[X][Y] → FieldProg F (List F[X])
  | 0, _, _ => .pure []
  | fuel + 1, remIdx, Q =>
      (bivarFindDegYProg Q D D).bind fun optDegY ↦
        match optDegY with
        | none => .pure []
        | some dY =>
            if dY = 0 then .pure []
            else if dY = 1 then degOneCandProg Q k D
            else
              (bivarHasseDerivProg 0 1 Q D D).bind fun P ↦
                (bivarIsZeroProg P D D).bind fun pZero ↦
                  if pZero then
                    (insepReduceProg Q dY D).bind fun Q_sep ↦
                      (partitionZeroPointsProg w Q_sep D remIdx).bind fun pr ↦
                        sudanRecProg w k D fuel pr.1 Q_sep
                  else
                    (partitionZeroPointsProg w P D remIdx).bind fun pr ↦
                      (FieldProg.listMapProg (fun j ↦
                        newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).bind fun lifted ↦
                          (sudanRecProg w k D fuel pr.1 P).map (lifted ++ ·)

private lemma sudanRec_insep_step_cost_le {D len L N : ℕ} (hDN : D < N) (hN1 : 1 ≤ N)
    (hL1 : 1 ≤ L) (hlen : len ≤ N) :
    (D + 1) * (D + 1) + ((D + 1) * (D + 1) + ((D + 1) * (D + 1) +
      (6 * (D + 1) ^ 2 * L + len * (4 * (D + 1) ^ 2 + 1)))) ≤ 2900 * N ^ 10 * L := by
  have hD2 : (D + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hDN 2
  have hD10 : (D + 1) ^ 2 ≤ N ^ 10 :=
    hD2.trans (Nat.pow_le_pow_right hN1 (by decide))
  have hD10L : (D + 1) * (D + 1) ≤ N ^ 10 * L := by
    rw [← sq (D + 1)]
    exact hD10.trans (Nat.le_mul_of_pos_right _ hL1)
  have h4D : 4 * (D + 1) ^ 2 + 1 ≤ 5 * N ^ 2 := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    calc 4 * (D + 1) ^ 2 + 1 ≤ 4 * N ^ 2 + N ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hD2) h1
      _ = 5 * N ^ 2 := (Nat.succ_mul 4 (N ^ 2)).symm
  have hp1 : len * (4 * (D + 1) ^ 2 + 1) ≤ 5 * N ^ 3 := by
    calc len * (4 * (D + 1) ^ 2 + 1) ≤ N * (5 * N ^ 2) := Nat.mul_le_mul hlen h4D
      _ = 5 * N ^ 3 := by rw [Nat.mul_left_comm, ← pow_succ']
  have hlen10 : len * (4 * (D + 1) ^ 2 + 1) ≤ 5 * N ^ 10 :=
    hp1.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hN1 (by decide)))
  have h6d : 6 * (D + 1) ^ 2 * L ≤ 6 * (N ^ 10 * L) :=
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 6 hD10)).trans_eq (Nat.mul_assoc _ _ _)
  have hld : len * (4 * (D + 1) ^ 2 + 1) ≤ 5 * (N ^ 10 * L) :=
    hlen10.trans ((Nat.le_mul_of_pos_right _ hL1).trans_eq (Nat.mul_assoc 5 (N ^ 10) L))
  have hsum := Nat.add_le_add hD10L (Nat.add_le_add hD10L
    (Nat.add_le_add hD10L (Nat.add_le_add h6d hld)))
  rw [Nat.mul_assoc 2900 (N ^ 10) L]
  omega

private lemma sudanRec_sep_step_cost_le {D len L N : ℕ} (hDN : D < N) (hN1 : 1 ≤ N)
    (hL1 : 1 ≤ L) (hlen : len ≤ N) :
    (D + 1) * (D + 1) + ((D + 1) * (D + 1) + ((D + 1) * (D + 1) +
      (len * (4 * (D + 1) ^ 2 + 1) + 2700 * N ^ 10))) ≤ 2900 * N ^ 10 * L := by
  have hD2 : (D + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hDN 2
  have hD10 : (D + 1) ^ 2 ≤ N ^ 10 :=
    hD2.trans (Nat.pow_le_pow_right hN1 (by decide))
  have hD2_10 : (D + 1) * (D + 1) ≤ N ^ 10 := by
    rw [← sq (D + 1)]; exact hD10
  have h4D : 4 * (D + 1) ^ 2 + 1 ≤ 5 * N ^ 2 := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    calc 4 * (D + 1) ^ 2 + 1 ≤ 4 * N ^ 2 + N ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hD2) h1
      _ = 5 * N ^ 2 := (Nat.succ_mul 4 (N ^ 2)).symm
  have hp1 : len * (4 * (D + 1) ^ 2 + 1) ≤ 5 * N ^ 3 := by
    calc len * (4 * (D + 1) ^ 2 + 1) ≤ N * (5 * N ^ 2) := Nat.mul_le_mul hlen h4D
      _ = 5 * N ^ 3 := by rw [Nat.mul_left_comm, ← pow_succ']
  have hlen10 : len * (4 * (D + 1) ^ 2 + 1) ≤ 5 * N ^ 10 :=
    hp1.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hN1 (by decide)))
  have hsum := Nat.add_le_add hD2_10 (Nat.add_le_add hD2_10
    (Nat.add_le_add hD2_10 (Nat.add_le_add hlen10 (le_refl (2700 * N ^ 10)))))
  have hmul : 2900 * N ^ 10 ≤ 2900 * N ^ 10 * L := Nat.le_mul_of_pos_right _ hL1
  omega

private lemma sudanRec_sep_lifted_cost_le {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (Q : F[X][Y]) {k D N : ℕ} (hk : 2 ≤ k) (hDN : D < N) (hkN : k ≤ N)
    {js : List (Fin n)} (hjs : js.length ≤ N) (x : Fin n → F) (y : Fin n → F) :
    (FieldProg.listMapProg (fun j ↦ newtonIterPolyProg Q (x j) (y j) D D (k - 1)) js).cost ≤
      2700 * N ^ 10 := by
  have hk_sub : k - 1 + 1 = k := by omega
  have hN1 : 1 ≤ N := by omega
  have hB_le : D + (D + 1) * k + 1 ≤ 3 * N ^ 2 := by
    have hDN2 : D + 1 ≤ N ^ 2 :=
      (Nat.succ_le_of_lt hDN).trans ((Nat.le_mul_of_pos_right N hN1).trans_eq (sq N).symm)
    have hDkN2 : (D + 1) * k ≤ N ^ 2 := (Nat.mul_le_mul hDN hkN).trans_eq (sq N).symm
    omega
  have hone : ∀ j ∈ js, (newtonIterPolyProg Q (x j) (y j) D D (k - 1)).cost ≤ 2700 * N ^ 9 := by
    intro j _
    have hc := cost_newtonIterPolyProg Q (x j) (y j) D D (k - 1)
    rw [hk_sub] at hc
    have h1 : 100 * k * (D + 1) ^ 2 ≤ 100 * N * N ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 100 hkN) (Nat.pow_le_pow_left hDN 2)
    have h2 : (D + (D + 1) * k + 1) ^ 3 ≤ 27 * N ^ 6 := by
      calc (D + (D + 1) * k + 1) ^ 3 ≤ (3 * N ^ 2) ^ 3 := Nat.pow_le_pow_left hB_le 3
        _ = 3 ^ 3 * (N ^ 2) ^ 3 := Nat.mul_pow 3 (N ^ 2) 3
        _ = 27 * N ^ 6 := by rw [← pow_mul]
    calc (newtonIterPolyProg Q (x j) (y j) D D (k - 1)).cost
        ≤ 100 * k * (D + 1) ^ 2 * (D + (D + 1) * k + 1) ^ 3 := hc
      _ ≤ (100 * N * N ^ 2) * (27 * N ^ 6) := Nat.mul_le_mul h1 h2
      _ = 2700 * N ^ 9 := by
        rw [Nat.mul_assoc 100 N (N ^ 2), ← pow_succ' N 2,
          Nat.mul_mul_mul_comm 100 (N ^ 3) 27 (N ^ 6), ← pow_add N 3 6]
  calc (FieldProg.listMapProg _ js).cost
      ≤ js.length * (2700 * N ^ 9) := FieldProg.cost_listMapProg_le _ js (2700 * N ^ 9) hone
    _ ≤ N * (2700 * N ^ 9) := Nat.mul_le_mul_right _ hjs
    _ = 2700 * N ^ 10 := by rw [Nat.mul_left_comm, ← pow_succ']

private lemma step_add_fuel_mul_le (C : ℕ) (fuel : ℕ) :
    C + fuel * C ≤ (fuel + 1) * C := by
  rw [Nat.add_mul, one_mul, Nat.add_comm]

private lemma sudanRecProg_eval_insep {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (w : Fin n → F × F) {k D fuel : ℕ} (remIdx : List (Fin n)) {Q : F[X][Y]}
    (hQ_ne : Q ≠ 0) (hdY0 : Q.natDegree ≠ 0) (hdY1 : Q.natDegree ≠ 1)
    (hfdeg : (bivarFindDegYProg Q D D).eval = if Q = 0 then none else some Q.natDegree)
    (hhd : (bivarHasseDerivProg 0 1 Q D D).eval = bivarHasseDeriv 0 1 Q)
    (hiz : (bivarIsZeroProg (bivarHasseDeriv 0 1 Q) D D).eval =
      decide (bivarHasseDeriv 0 1 Q = 0))
    (hP0 : bivarHasseDeriv 0 1 Q = 0) :
    let Q_sep := (insepReduceProg Q Q.natDegree D).eval
    let pr := (partitionZeroPointsProg w Q_sep D remIdx).eval
    (sudanRecProg w k D (fuel + 1) remIdx Q).eval = (sudanRecProg w k D fuel pr.1 Q_sep).eval := by
  rw [sudanRecProg, FieldProg.eval_bind, hfdeg]
  simp only [hQ_ne, ↓reduceIte, hdY0, hdY1]
  rw [FieldProg.eval_bind, hhd, FieldProg.eval_bind, hiz, decide_eq_true hP0]
  simp only [↓reduceIte, FieldProg.eval_bind]

private lemma sudanRecProg_eval_sep {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (w : Fin n → F × F) {k D fuel : ℕ} (remIdx : List (Fin n)) {Q : F[X][Y]}
    (hQ_ne : Q ≠ 0) (hdY0 : Q.natDegree ≠ 0) (hdY1 : Q.natDegree ≠ 1)
    (hfdeg : (bivarFindDegYProg Q D D).eval = if Q = 0 then none else some Q.natDegree)
    (hhd : (bivarHasseDerivProg 0 1 Q D D).eval = bivarHasseDeriv 0 1 Q)
    (hiz : (bivarIsZeroProg (bivarHasseDeriv 0 1 Q) D D).eval =
      decide (bivarHasseDeriv 0 1 Q = 0))
    (hP0 : bivarHasseDeriv 0 1 Q ≠ 0) :
    let P := bivarHasseDeriv 0 1 Q
    let pr := (partitionZeroPointsProg w P D remIdx).eval
    (sudanRecProg w k D (fuel + 1) remIdx Q).eval =
      (FieldProg.listMapProg (fun j ↦ newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1))
        pr.2).eval ++ (sudanRecProg w k D fuel pr.1 P).eval := by
  rw [sudanRecProg, FieldProg.eval_bind, hfdeg]
  simp only [hQ_ne, ↓reduceIte, hdY0, hdY1]
  rw [FieldProg.eval_bind, hhd, FieldProg.eval_bind, hiz, decide_eq_false hP0]
  simp only [Bool.false_eq_true, ↓reduceIte, FieldProg.eval_bind, FieldProg.eval_map]

private lemma sudanRecProg_deg_len_cost {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (w : Fin n → F × F) {k D : ℕ} (hk : 2 ≤ k) :
    ∀ (fuel : ℕ) (remIdx : List (Fin n)) (Q : F[X][Y]),
      remIdx.length ≤ n →
      Q ≠ 0 → Q.natDegree ≤ fuel → weightedDeg 1 (k - 1) Q ≤ D →
      let cands := (sudanRecProg w k D fuel remIdx Q).eval
      (∀ g ∈ cands, g ∈ Polynomial.degreeLT F k) ∧
        cands.length ≤ fuel * n + 1 ∧
        (D < n + k + 1 →
          (sudanRecProg w k D fuel remIdx Q).cost ≤
            fuel * (2900 * (n + k + 1) ^ 10 * fieldBitLen F)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro remIdx Q _ _ _ _
    exact ⟨by simp [sudanRecProg], by simp [sudanRecProg], fun _ ↦ by simp [sudanRecProg]⟩
  | succ fuel ih =>
    intro remIdx Q hrem hQ_ne hQ_fuel hQ_deg
    obtain ⟨hdXQ, hdYQ⟩ := deg_bounds_of_weightedDeg_le hk hQ_deg
    have hfdeg_ev := eval_bivarFindDegYProg Q D D hdXQ hdYQ
    have hfdeg_cost := cost_bivarFindDegYProg Q D D
    set N := n + k + 1
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hL1 : 1 ≤ fieldBitLen F := fieldBitLen_pos F
    by_cases hdY0 : Q.natDegree = 0
    · refine ⟨by simp [sudanRecProg, hfdeg_ev, hQ_ne, hdY0],
        by simp [sudanRecProg, hfdeg_ev, hQ_ne, hdY0], fun hDN ↦ ?_⟩
      rw [sudanRecProg, FieldProg.cost_bind, hfdeg_ev]
      simp only [hQ_ne, ↓reduceIte, hdY0, FieldProg.cost_pure, add_zero]
      have h1 : (D + 1) * (D + 1) ≤ N ^ 10 :=
        (Nat.mul_le_mul hDN hDN).trans ((sq N).symm.le.trans (Nat.pow_le_pow_right hN1 (by decide)))
      have h2 : N ^ 10 ≤ 2900 * N ^ 10 * fieldBitLen F := by
        calc N ^ 10 ≤ 2900 * N ^ 10 := Nat.le_mul_of_pos_left _ (by decide)
          _ = (2900 * N ^ 10) * 1 := (mul_one _).symm
          _ ≤ 2900 * N ^ 10 * fieldBitLen F := Nat.mul_le_mul_left _ hL1
      exact (hfdeg_cost.trans h1).trans (h2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    · by_cases hdY1 : Q.natDegree = 1
      · obtain ⟨hd1_deg, hd1_len, _, hd1_cost⟩ := degOneCandProg_spec Q hk hQ_deg hdY1
        have hev1 : (sudanRecProg w k D (fuel + 1) remIdx Q).eval =
            (degOneCandProg Q k D).eval := by
          simp [sudanRecProg, hfdeg_ev, hQ_ne, hdY1]
        refine ⟨hev1 ▸ hd1_deg, hev1 ▸ hd1_len.trans (by omega), fun hDN ↦ ?_⟩
        rw [sudanRecProg, FieldProg.cost_bind, hfdeg_ev]
        simp only [hQ_ne, ↓reduceIte, hdY1]
        have h1 : (D + 1) * (D + 1) + 10 * (D + 1) ^ 2 ≤ 11 * N ^ 10 := by
          have h2 : (D + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hDN 2
          have h3 : N ^ 2 ≤ N ^ 10 := Nat.pow_le_pow_right hN1 (by decide)
          nlinarith
        have h4 : 11 * N ^ 10 ≤ 2900 * N ^ 10 * fieldBitLen F := by
          calc 11 * N ^ 10 ≤ 2900 * N ^ 10 := Nat.mul_le_mul_right _ (by decide)
            _ = (2900 * N ^ 10) * 1 := (mul_one _).symm
            _ ≤ 2900 * N ^ 10 * fieldBitLen F := Nat.mul_le_mul_left _ hL1
        exact ((Nat.add_le_add hfdeg_cost hd1_cost).trans h1).trans
          (h4.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      · have hQ_deg2 : 2 ≤ Q.natDegree := by omega
        set P := bivarHasseDeriv 0 1 Q
        have hP_wdeg : weightedDeg 1 (k - 1) P ≤ D :=
          (bivarHasseDeriv_weightedDeg_le 1 (k - 1) 0 1 Q).trans hQ_deg
        obtain ⟨hdXP, hdYP⟩ := deg_bounds_of_weightedDeg_le hk hP_wdeg
        have hhd_ev : (bivarHasseDerivProg 0 1 Q D D).eval = P :=
          eval_bivarHasseDerivProg 0 1 Q D D hdXQ hdYQ
        have hhd_cost := cost_bivarHasseDerivProg 0 1 Q D D
        have hiz_ev := eval_bivarIsZeroProg P D D hdXP hdYP
        have hiz_cost := cost_bivarIsZeroProg P D D
        by_cases hP0 : P = 0
        · have hderiv0 : Polynomial.derivative Q = 0 := by
            rwa [← bivarHasseDeriv_zero_one_eq_derivative]
          obtain ⟨hS_pos, hS_lt, hS_wdeg, _, hS_cost⟩ :=
            insepReduceProg_spec hk hQ_deg hQ_deg2 hderiv0
          set Q_sep := (insepReduceProg Q Q.natDegree D).eval
          obtain ⟨hdXS, hdYS⟩ := deg_bounds_of_weightedDeg_le hk hS_wdeg
          obtain ⟨_, _, hpr1_len, _, hpr_cost⟩ :=
            partitionZeroPointsProg_spec w Q_sep D hdXS hdYS remIdx
          set pr := (partitionZeroPointsProg w Q_sep D remIdx).eval
          have hS_ne : Q_sep ≠ 0 := fun h0 ↦ by simp [h0] at hS_pos
          obtain ⟨hih_deg, hih_len, hih_cost⟩ :=
            ih pr.1 Q_sep (hpr1_len.trans hrem) hS_ne (by omega) hS_wdeg
          have hev_insep := sudanRecProg_eval_insep w (k := k) (fuel := fuel) remIdx
            hQ_ne hdY0 hdY1 hfdeg_ev hhd_ev hiz_ev hP0
          refine ⟨hev_insep ▸ hih_deg, hev_insep ▸ hih_len.trans (by nlinarith), fun hDN ↦ ?_⟩
          have hih_c := hih_cost hDN
          rw [sudanRecProg, FieldProg.cost_bind, hfdeg_ev]
          simp only [hQ_ne, ↓reduceIte, hdY0, hdY1]
          rw [FieldProg.cost_bind, hhd_ev, FieldProg.cost_bind, hiz_ev, decide_eq_true hP0]
          simp only [↓reduceIte, FieldProg.cost_bind]
          have hstep := sudanRec_insep_step_cost_le hDN hN1 hL1 (hrem.trans (by dsimp [N]; omega))
          have hc_sum :
              (bivarFindDegYProg Q D D).cost + ((bivarHasseDerivProg 0 1 Q D D).cost +
                ((bivarIsZeroProg P D D).cost + ((insepReduceProg Q Q.natDegree D).cost +
                  (partitionZeroPointsProg w Q_sep D remIdx).cost))) ≤
              2900 * N ^ 10 * fieldBitLen F := by
            calc _ ≤ (D + 1) * (D + 1) + ((D + 1) * (D + 1) + ((D + 1) * (D + 1) +
                  (6 * (D + 1) ^ 2 * fieldBitLen F + remIdx.length * (4 * (D + 1) ^ 2 + 1)))) :=
                    by linarith
              _ ≤ 2900 * N ^ 10 * fieldBitLen F := hstep
          calc _ = ((bivarFindDegYProg Q D D).cost + ((bivarHasseDerivProg 0 1 Q D D).cost +
                  ((bivarIsZeroProg P D D).cost + ((insepReduceProg Q Q.natDegree D).cost +
                    (partitionZeroPointsProg w Q_sep D remIdx).cost)))) +
                  (sudanRecProg w k D fuel pr.1 Q_sep).cost := by ring
            _ ≤ 2900 * N ^ 10 * fieldBitLen F + fuel * (2900 * N ^ 10 * fieldBitLen F) :=
                Nat.add_le_add hc_sum hih_c
            _ ≤ (fuel + 1) * (2900 * N ^ 10 * fieldBitLen F) := step_add_fuel_mul_le _ fuel
        · have hP_deg_lt : P.natDegree < Q.natDegree := by
            have hle := natDegree_bivarHasseDeriv_le 0 1 Q
            dsimp only [P] at *; omega
          obtain ⟨_, _, hpr1_len, hpr2_len, hpr_cost⟩ :=
            partitionZeroPointsProg_spec w P D hdXP hdYP remIdx
          set pr := (partitionZeroPointsProg w P D remIdx).eval
          obtain ⟨hih_deg, hih_len, hih_cost⟩ :=
            ih pr.1 P (hpr1_len.trans hrem) hP0 (by omega) hP_wdeg
          set lifted := pr.2.map fun j ↦ newtonIterPoly Q (w j).1 (w j).2 (k - 1)
          have hlift_ev : (FieldProg.listMapProg (fun j ↦
              newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).eval = lifted := by
            simp [lifted, eval_newtonIterPolyProg Q _ _ D D (k - 1) hdXQ hdYQ]
          have hev_sep : (sudanRecProg w k D (fuel + 1) remIdx Q).eval =
              lifted ++ (sudanRecProg w k D fuel pr.1 P).eval := by
            rw [sudanRecProg_eval_sep w remIdx hQ_ne hdY0 hdY1 hfdeg_ev hhd_ev hiz_ev hP0,
              hlift_ev]
          refine ⟨?_, ?_, fun hDN ↦ ?_⟩
          · intro g hg; rw [hev_sep, List.mem_append] at hg
            rcases hg with hgl | hgr
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hgl
              by_cases h0 : newtonIterPoly Q (w j).1 (w j).2 (k - 1) = 0
              · rw [h0]; exact (Polynomial.degreeLT F k).zero_mem
              · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
                have hlt := natDegree_newtonIterPoly_lt Q (w j).1 (w j).2 (k - 1)
                omega
            · exact hih_deg g hgr
          · rw [hev_sep, List.length_append]
            have hllen : lifted.length ≤ n := by
              dsimp only [lifted]; rw [List.length_map]; exact hpr2_len.trans hrem
            nlinarith
          · have hih_c := hih_cost hDN
            rw [sudanRecProg, FieldProg.cost_bind, hfdeg_ev]
            simp only [hQ_ne, ↓reduceIte, hdY0, hdY1]
            rw [FieldProg.cost_bind, hhd_ev, FieldProg.cost_bind, hiz_ev, decide_eq_false hP0]
            simp only [Bool.false_eq_true, ↓reduceIte, FieldProg.cost_bind, FieldProg.cost_map]
            have hmap_cost : (FieldProg.listMapProg (fun j ↦
                newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).cost ≤ 2700 * N ^ 10 :=
              sudanRec_sep_lifted_cost_le Q hk hDN (show k ≤ N by dsimp [N]; omega)
                ((hpr2_len.trans hrem).trans (show n ≤ N by dsimp [N]; omega))
                (fun j ↦ (w j).1) (fun j ↦ (w j).2)
            have hstep := sudanRec_sep_step_cost_le hDN hN1 hL1 (hrem.trans (by dsimp [N]; omega))
            have hc_sum :
                (bivarFindDegYProg Q D D).cost + ((bivarHasseDerivProg 0 1 Q D D).cost +
                  ((bivarIsZeroProg P D D).cost + ((partitionZeroPointsProg w P D remIdx).cost +
                    (FieldProg.listMapProg (fun j ↦
                      newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).cost))) ≤
                2900 * N ^ 10 * fieldBitLen F := by
              calc _ ≤ (D + 1) * (D + 1) + ((D + 1) * (D + 1) + ((D + 1) * (D + 1) +
                    (remIdx.length * (4 * (D + 1) ^ 2 + 1) + 2700 * N ^ 10))) := by linarith
                _ ≤ 2900 * N ^ 10 * fieldBitLen F := hstep
            calc _ = ((bivarFindDegYProg Q D D).cost + ((bivarHasseDerivProg 0 1 Q D D).cost +
                    ((bivarIsZeroProg P D D).cost + ((partitionZeroPointsProg w P D remIdx).cost +
                      (FieldProg.listMapProg (fun j ↦
                        newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).cost)))) +
                    (sudanRecProg w k D fuel pr.1 P).cost := by ring
              _ ≤ 2900 * N ^ 10 * fieldBitLen F + fuel * (2900 * N ^ 10 * fieldBitLen F) :=
                  Nat.add_le_add hc_sum hih_c
              _ ≤ (fuel + 1) * (2900 * N ^ 10 * fieldBitLen F) := step_add_fuel_mul_le _ fuel

private lemma eval_eval_eq_evalEval {F : Type*} [Field F] (P : F[X][Y]) (f : F[X]) (α : F) :
    (P.eval f).eval α = P.evalEval α (f.eval α) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => simp [hA, hB]
  | monomial m g =>
    rw [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul,
      Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X]

private theorem sudanRecProg_complete {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (hα : Function.Injective fun j ↦ (w j).1) {k D : ℕ}
    (hk : 2 ≤ k) (hD_eq : D = Nat.sqrt (2 * (k - 1) * n)) :
    ∀ (fuel : ℕ) (remIdx : List (Fin n)) (Q : F[X][Y]),
      Q ≠ 0 → Q.natDegree ≤ fuel → weightedDeg 1 (k - 1) Q ≤ D →
      (∀ j ∈ remIdx, Q.evalEval (w j).1 (w j).2 = 0) →
      ∀ f ∈ Polynomial.degreeLT F k,
        (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ) →
        Q.eval f = 0 → (∀ j ∈ wordAgreeSet w f, j ∈ remIdx) →
        f ∈ (sudanRecProg w k D fuel remIdx Q).eval := by
  intro fuel
  induction fuel with
  | zero =>
    intro remIdx Q hQ_ne hQ_fuel _ _ f _ _ hf_ev _
    exfalso
    have hQ0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQ_fuel
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.eval_C] at hf_ev
    exact hQ_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, hf_ev, map_zero])
  | succ fuel ih =>
    intro remIdx Q hQ_ne hQ_fuel hQ_deg hQ_rem f hf hag hf_ev hf_rem
    obtain ⟨hdXQ, hdYQ⟩ := deg_bounds_of_weightedDeg_le hk hQ_deg
    have hfdeg_ev := eval_bivarFindDegYProg Q D D hdXQ hdYQ
    by_cases hdY0 : Q.natDegree = 0
    · exfalso
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdY0, Polynomial.eval_C] at hf_ev
      exact hQ_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdY0, hf_ev, map_zero])
    · by_cases hdY1 : Q.natDegree = 1
      · obtain ⟨_, _, hd1_comp, _⟩ := degOneCandProg_spec Q hk hQ_deg hdY1
        have hev1 : (sudanRecProg w k D (fuel + 1) remIdx Q).eval =
            (degOneCandProg Q k D).eval := by
          simp [sudanRecProg, hfdeg_ev, hQ_ne, hdY1]
        exact hev1 ▸ hd1_comp f hf hf_ev
      · have hQ_deg2 : 2 ≤ Q.natDegree := by omega
        set P := bivarHasseDeriv 0 1 Q
        have hP_wdeg : weightedDeg 1 (k - 1) P ≤ D :=
          (bivarHasseDeriv_weightedDeg_le 1 (k - 1) 0 1 Q).trans hQ_deg
        obtain ⟨hdXP, hdYP⟩ := deg_bounds_of_weightedDeg_le hk hP_wdeg
        have hhd_ev : (bivarHasseDerivProg 0 1 Q D D).eval = P :=
          eval_bivarHasseDerivProg 0 1 Q D D hdXQ hdYQ
        have hiz_ev := eval_bivarIsZeroProg P D D hdXP hdYP
        by_cases hP0 : P = 0
        · have hderiv0 : Polynomial.derivative Q = 0 := by
            rwa [← bivarHasseDeriv_zero_one_eq_derivative]
          obtain ⟨hS_pos, hS_lt, hS_wdeg, hS_f, _⟩ :=
            insepReduceProg_spec hk hQ_deg hQ_deg2 hderiv0
          set Q_sep := (insepReduceProg Q Q.natDegree D).eval
          obtain ⟨hdXS, hdYS⟩ := deg_bounds_of_weightedDeg_le hk hS_wdeg
          obtain ⟨hpr1, _, _, _, _⟩ := partitionZeroPointsProg_spec w Q_sep D hdXS hdYS remIdx
          set pr := (partitionZeroPointsProg w Q_sep D remIdx).eval
          have hS_ne : Q_sep ≠ 0 := fun h0 ↦ by simp [h0] at hS_pos
          have hev_insep := sudanRecProg_eval_insep w (k := k) (fuel := fuel) remIdx
            hQ_ne hdY0 hdY1 hfdeg_ev hhd_ev hiz_ev hP0
          rw [hev_insep]
          have hSf : Q_sep.eval f = 0 := hS_f f hf_ev
          refine ih pr.1 Q_sep hS_ne (by omega) hS_wdeg (fun j hj ↦ ((hpr1 j).mp hj).2)
            f hf hag hSf fun j hj ↦ (hpr1 j).mpr ⟨hf_rem j hj, ?_⟩
          rw [← mem_wordAgreeSet.mp hj, ← eval_eval_eq_evalEval, hSf, Polynomial.eval_zero]
        · have hP_deg_lt : P.natDegree < Q.natDegree := by
            have hle := natDegree_bivarHasseDeriv_le 0 1 Q
            dsimp only [P] at *; omega
          obtain ⟨hpr1, hpr2, _, _, _⟩ := partitionZeroPointsProg_spec w P D hdXP hdYP remIdx
          set pr := (partitionZeroPointsProg w P D remIdx).eval
          set lifted := pr.2.map fun j ↦ newtonIterPoly Q (w j).1 (w j).2 (k - 1)
          have hlift_ev : (FieldProg.listMapProg (fun j ↦
              newtonIterPolyProg Q (w j).1 (w j).2 D D (k - 1)) pr.2).eval = lifted := by
            simp [lifted, eval_newtonIterPolyProg Q _ _ D D (k - 1) hdXQ hdYQ]
          have hev_sep : (sudanRecProg w k D (fuel + 1) remIdx Q).eval =
              lifted ++ (sudanRecProg w k D fuel pr.1 P).eval := by
            rw [sudanRecProg_eval_sep w remIdx hQ_ne hdY0 hdY1 hfdeg_ev hhd_ev hiz_ev hP0,
              hlift_ev]
          rw [hev_sep, List.mem_append]
          by_cases hall0 : ∀ j ∈ wordAgreeSet w f, P.evalEval (w j).1 (w j).2 = 0
          · refine Or.inr (ih pr.1 P hP0 (by omega) hP_wdeg (fun j hj ↦ ((hpr1 j).mp hj).2)
              f hf hag (eval_eq_zero_of_agree_gt_sudan hα hf hag (hD_eq ▸ hP_wdeg) hall0)
              fun j hj ↦ (hpr1 j).mpr ⟨hf_rem j hj, hall0 j hj⟩)
          · push Not at hall0
            obtain ⟨j, hj_ag, hj_nz⟩ := hall0
            left
            have hj_pr2 : j ∈ pr.2 := (hpr2 j).mpr ⟨hf_rem j hj_ag, hj_nz⟩
            have hj_rem : Q.evalEval (w j).1 (w j).2 = 0 := hQ_rem j (hf_rem j hj_ag)
            have hj_der : (Polynomial.derivative Q).evalEval (w j).1 (w j).2 ≠ 0 := by
              rwa [← bivarHasseDeriv_zero_one_eq_derivative]
            have hf_deg_or : f = 0 ∨ f.natDegree < k := by
              by_cases hf0 : f = 0
              · exact Or.inl hf0
              · right; have hd := Polynomial.mem_degreeLT.mp hf
                rwa [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hd
            have heq_f := newtonIterPoly_eq_of_eval_eq_zero hj_rem hj_der hf_ev
              (mem_wordAgreeSet.mp hj_ag) hf_deg_or
            exact heq_f ▸ List.mem_map_of_mem hj_pr2

/-! ### 2. Algorithm 1 (`detSudanFactorProg`) and Theorem 4.1 -/

/-- Deterministic bivariate factorization step (`\textsc{Deterministic-Sudan}`) for Sudan's
Reed--Solomon list decoder over any finite field `F`. -/
noncomputable def detSudanFactorProg {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) (Q : F[X][Y]) : FieldProg F (List F[X]) :=
  if n = 0 then .pure []
  else if k = 0 then filterValidCandidatesProg w 0 [0]
  else if k = 1 then filterValidCandidatesProg w 1 ((List.finRange n).map fun j ↦ C (w j).2)
  else
    let D := Nat.sqrt (2 * (k - 1) * n)
    (bivarIsZeroProg Q D D).bind fun qZero ↦
      (if qZero then sudanInterpolateProg w k else .pure Q).bind fun Q' ↦
        (sudanRecProg w k D D (List.finRange n) Q').bind (filterValidCandidatesProg w k)

private lemma cands_deg1_mem {F : Type*} [Field F] {n : ℕ} (w : Fin n → F × F)
    {f : F[X]} (hf : f ∈ (List.finRange n).map fun j : Fin n ↦ C (w j).2) :
    f ∈ Polynomial.degreeLT F 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
  by_cases hc0 : (w j).2 = 0
  · simp [hc0]
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_C hc0]
    exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one

/-- Correctness of `detSudanFactorProg`: given `w : Fin n → F × F`
with distinct abscissae and `Q ∈ F[X][Y]` of `(1, k - 1)`-weighted degree
`≤ Nat.sqrt (2 * (k - 1) * n)` vanishing on `w`, `detSudanFactorProg w k Q` returns a duplicate-free
list containing exactly all `f ∈ Polynomial.degreeLT F k` agreeing with `w` on strictly more than
`√(2(k - 1)n)` coordinates. -/
theorem detSudanFactorProg_spec {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1)
    {Q : F[X][Y]} (hQ_deg : weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n))
    (hQ_van : ∀ j : Fin n, Q.evalEval (w j).1 (w j).2 = 0) :
    ((detSudanFactorProg w k Q).eval).Nodup ∧
      (∀ f : F[X], f ∈ (detSudanFactorProg w k Q).eval ↔
        f ∈ Polynomial.degreeLT F k ∧
          (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [detSudanFactorProg, ↓reduceIte, FieldProg.eval_pure, List.nodup_nil,
      List.not_mem_nil, false_iff, not_and, true_and]
    intro f _ hag
    have h0 : wordAgreement w f = 0 := Nat.eq_zero_of_le_zero (wordAgreement_le w f)
    have hge := agree_gt_sudan_sqrt_iff.mp hag; omega
  · by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨hnd, hmem, _⟩ := filterValidCandidatesProg_spec w 0 [0]
        (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact (Polynomial.degreeLT F 0).zero_mem)
      simp only [detSudanFactorProg, hn0, ↓reduceIte]
      refine ⟨hnd, fun f ↦ (hmem f).trans ⟨fun ⟨hf0, hag⟩ ↦ ⟨?_, hag⟩, fun ⟨hf, hag⟩ ↦ ⟨?_, hag⟩⟩⟩
      · rw [List.mem_singleton.mp hf0]; exact (Polynomial.degreeLT F 0).zero_mem
      · simp only [List.mem_singleton]
        by_contra hne
        have hlt := Polynomial.mem_degreeLT.mp hf
        rw [Polynomial.degree_eq_natDegree hne] at hlt; simp at hlt
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨hnd, hmem, _⟩ := filterValidCandidatesProg_spec w 1 _ fun f hf ↦ cands_deg1_mem w hf
        simp only [detSudanFactorProg, hn0, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        refine ⟨hnd, fun f ↦ (hmem f).trans
          ⟨fun ⟨hfc, hag⟩ ↦ ⟨cands_deg1_mem w hfc, hag⟩, fun ⟨hf, hag⟩ ↦ ⟨?_, hag⟩⟩⟩
        have hag1 : 1 ≤ wordAgreement w f := by simpa using agree_gt_sudan_sqrt_iff.mp hag
        rw [wordAgreement_def] at hag1
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (wordAgreeSet w f).card)
        have hf_deg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero (by
          by_cases hf0 : f = 0
          · simp [hf0]
          · have hlt := Polynomial.mem_degreeLT.mp hf
            rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hlt; omega)
        have hf_eq : f = C (w j).2 := by
          have hev := mem_wordAgreeSet.mp hj
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg0, Polynomial.eval_C] at hev
          rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg0, hev]
        rw [hf_eq]
        exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      · have hk2 : 2 ≤ k := by omega
        set D := Nat.sqrt (2 * (k - 1) * n)
        obtain ⟨hdXQ, hdYQ⟩ := deg_bounds_of_weightedDeg_le hk2 hQ_deg
        have hiz_ev := eval_bivarIsZeroProg Q D D hdXQ hdYQ
        set Q' : F[X][Y] := (if (bivarIsZeroProg Q D D).eval then sudanInterpolateProg w k
          else .pure Q).eval
        have hQ'_props : Q' ≠ 0 ∧ weightedDeg 1 (k - 1) Q' ≤ D ∧
            (∀ j : Fin n, Q'.evalEval (w j).1 (w j).2 = 0) := by
          by_cases hQ0 : Q = 0
          · have hspec := sudanInterpolateProg_spec w k
            dsimp only [Q']; rw [hiz_ev, decide_eq_true_eq.mpr hQ0]; simp only [↓reduceIte]
            exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2⟩
          · dsimp only [Q']; rw [hiz_ev]
            simp only [hQ0, decide_false, Bool.false_eq_true, ↓reduceIte, FieldProg.eval_pure]
            exact ⟨hQ0, hQ_deg, hQ_van⟩
        obtain ⟨_, hdYQ'⟩ := deg_bounds_of_weightedDeg_le hk2 hQ'_props.2.1
        have hrec_deg := (sudanRecProg_deg_len_cost w hk2 D (List.finRange n) Q'
          (by simp) hQ'_props.1 hdYQ' hQ'_props.2.1).1
        have hrec_comp := sudanRecProg_complete w hα hk2 rfl D (List.finRange n) Q'
          hQ'_props.1 hdYQ' hQ'_props.2.1 (fun j _ ↦ hQ'_props.2.2 j)
        set raw := (sudanRecProg w k D D (List.finRange n) Q').eval
        obtain ⟨hnd, hmem, _⟩ := filterValidCandidatesProg_spec w k raw hrec_deg
        have hev_all : (detSudanFactorProg w k Q).eval =
            (filterValidCandidatesProg w k raw).eval := by
          simp [detSudanFactorProg, hn0, hk0, hk1, D, Q', raw]
        rw [hev_all]
        refine ⟨hnd, fun f ↦ (hmem f).trans
          ⟨fun ⟨hfr, hag⟩ ↦ ⟨hrec_deg f hfr, hag⟩, fun ⟨hf, hag⟩ ↦ ⟨?_, hag⟩⟩⟩
        have hQ'f : Q'.eval f = 0 :=
          eval_eq_zero_of_agree_gt_sudan hα hf hag hQ'_props.2.1
            (fun j _ ↦ hQ'_props.2.2 j)
        exact hrec_comp f hf hag hQ'f fun j _ ↦ List.mem_finRange j

private lemma sudanInterp_cost_le_1160 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (w : Fin n → F × F) (k : ℕ) :
    (sudanInterpolateProg w k).cost ≤ 1160 * (n + k + 1) ^ 11 * fieldBitLen F := by
  set N := n + k + 1
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hL1 : 1 ≤ fieldBitLen F := fieldBitLen_pos F
  have h7_11 : N ^ 7 ≤ N ^ 11 := Nat.pow_le_pow_right hN1 (by decide)
  calc (sudanInterpolateProg w k).cost ≤ 1160 * N ^ 7 := cost_sudanInterpolateProg w k
    _ ≤ 1160 * N ^ 11 := Nat.mul_le_mul_left 1160 h7_11
    _ = (1160 * N ^ 11) * 1 := (mul_one _).symm
    _ ≤ (1160 * N ^ 11) * fieldBitLen F := Nat.mul_le_mul_left _ hL1
    _ = 1160 * N ^ 11 * fieldBitLen F := by ring

/-- Explicit polynomial field-operation cost bound for `detSudanFactorProg` under
`weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n)`. -/
theorem cost_detSudanFactorProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) {Q : F[X][Y]}
    (hQ_deg : weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n)) :
    (detSudanFactorProg w k Q).cost ≤ 4100 * (n + k + 1) ^ 11 * fieldBitLen F := by
  set N := n + k + 1
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hL1 : 1 ≤ fieldBitLen F := fieldBitLen_pos F
  by_cases hn0 : n = 0
  · simp [detSudanFactorProg, hn0]
  · by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨_, _, hfc⟩ := filterValidCandidatesProg_spec w 0 [0]
        (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact (Polynomial.degreeLT F 0).zero_mem)
      simp only [detSudanFactorProg, hn0, ↓reduceIte]; simp only [List.length_singleton] at hfc
      have h1 : 1 * (n * 4) + 1 ^ 2 * 2 ≤ 6 * N ^ 11 := by
        have hp : N ≤ N ^ 11 := by simpa using Nat.pow_le_pow_right hN1 (by decide : 1 ≤ 11)
        have hnN : n + 1 ≤ N := by dsimp [N]; omega
        linarith
      calc _ ≤ 6 * N ^ 11 := hfc.trans h1
        _ ≤ (4100 * N ^ 11) * 1 := by linarith
        _ ≤ (4100 * N ^ 11) * fieldBitLen F := Nat.mul_le_mul_left _ hL1
        _ = 4100 * N ^ 11 * fieldBitLen F := by ring
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨_, _, hfc⟩ := filterValidCandidatesProg_spec w 1 _ fun f hf ↦ cands_deg1_mem w hf
        simp only [detSudanFactorProg, hn0, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        simp only [List.length_map, List.length_finRange] at hfc
        have h1 : n * (n * 6) + n ^ 2 * 4 ≤ 10 * N ^ 11 := by
          have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by dsimp [N]; omega) 2
          have hp : N ^ 2 ≤ N ^ 11 := Nat.pow_le_pow_right hN1 (by decide)
          nlinarith
        calc _ ≤ 10 * N ^ 11 := hfc.trans h1
          _ ≤ (4100 * N ^ 11) * 1 := by linarith
          _ ≤ (4100 * N ^ 11) * fieldBitLen F := Nat.mul_le_mul_left _ hL1
          _ = 4100 * N ^ 11 * fieldBitLen F := by ring
      · have hk2 : 2 ≤ k := by omega
        set D := Nat.sqrt (2 * (k - 1) * n)
        have hD_le : D ≤ n + k :=
          (Nat.sqrt_le_sqrt
            (show 2 * (k - 1) * n ≤ (n + k) ^ 2 by nlinarith [Nat.sub_le k 1])).trans_eq
            (Nat.sqrt_eq' (n + k))
        have hDN : D < N := by dsimp [N]; omega
        obtain ⟨hdXQ, hdYQ⟩ := deg_bounds_of_weightedDeg_le hk2 hQ_deg
        have hiz_ev := eval_bivarIsZeroProg Q D D hdXQ hdYQ
        have hiz_cost := cost_bivarIsZeroProg Q D D
        set Q' : F[X][Y] := (if (bivarIsZeroProg Q D D).eval then sudanInterpolateProg w k
          else .pure Q).eval
        have hQ'_props : Q' ≠ 0 ∧ weightedDeg 1 (k - 1) Q' ≤ D := by
          by_cases hQ0 : Q = 0
          · have hspec := sudanInterpolateProg_spec w k
            dsimp only [Q']; rw [hiz_ev, decide_eq_true_eq.mpr hQ0]; simp only [↓reduceIte]
            exact ⟨hspec.1, hspec.2.1⟩
          · dsimp only [Q']; rw [hiz_ev]
            simp only [hQ0, decide_false, Bool.false_eq_true, ↓reduceIte, FieldProg.eval_pure]
            exact ⟨hQ0, hQ_deg⟩
        obtain ⟨_, hdYQ'⟩ := deg_bounds_of_weightedDeg_le hk2 hQ'_props.2
        obtain ⟨hrec_deg, hrec_len, hrec_cost⟩ :=
          sudanRecProg_deg_len_cost w hk2 D (List.finRange n) Q' (by simp) hQ'_props.1 hdYQ'
            hQ'_props.2
        set raw := (sudanRecProg w k D D (List.finRange n) Q').eval
        have hfilt_cost := (filterValidCandidatesProg_spec w k raw hrec_deg).2.2
        have hc_iz : (bivarIsZeroProg Q D D).cost ≤ N ^ 11 * fieldBitLen F := by
          have h1 : (D + 1) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hDN 2
          have h2 : N ^ 2 ≤ N ^ 11 := Nat.pow_le_pow_right hN1 (by decide)
          have h3 : N ^ 11 ≤ N ^ 11 * fieldBitLen F := by
            calc N ^ 11 = N ^ 11 * 1 := (mul_one _).symm
              _ ≤ N ^ 11 * fieldBitLen F := Nat.mul_le_mul_left _ hL1
          have hsq : (D + 1) * (D + 1) = (D + 1) ^ 2 := (sq (D + 1)).symm
          linarith
        have hc_interp : (if (bivarIsZeroProg Q D D).eval then sudanInterpolateProg w k
            else .pure Q).cost ≤ 1160 * N ^ 11 * fieldBitLen F := by
          by_cases hb : (bivarIsZeroProg Q D D).eval
          · simp only [hb, ↓reduceIte]; exact sudanInterp_cost_le_1160 w k
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, FieldProg.cost_pure]; exact Nat.zero_le _
        have hc_rec : (sudanRecProg w k D D (List.finRange n) Q').cost ≤
            2900 * N ^ 11 * fieldBitLen F := by
          have h1 := hrec_cost hDN
          calc _ ≤ D * (2900 * N ^ 10 * fieldBitLen F) := h1
            _ ≤ N * (2900 * N ^ 10 * fieldBitLen F) := Nat.mul_le_mul_right _ hDN.le
            _ = 2900 * N ^ 11 * fieldBitLen F := by ring
        have hc_filt : (filterValidCandidatesProg w k raw).cost ≤ 4 * N ^ 11 * fieldBitLen F := by
          have hraw_N2 : raw.length ≤ N ^ 2 := by
            have hnN : n ≤ N := by dsimp [N]; omega
            have hDn : D * n + 1 ≤ N * N := by nlinarith
            exact hrec_len.trans (hDn.trans_eq (sq N).symm)
          have hkN : 2 * k + 4 ≤ 2 * N := by dsimp [N]; omega
          have hkN1 : 2 * (k + 1) ≤ 2 * N := by dsimp [N]; omega
          have hnN : n ≤ N := by dsimp [N]; omega
          have h5_11 : N ^ 5 ≤ N ^ 11 := Nat.pow_le_pow_right hN1 (by decide)
          have hp1 : raw.length * (n * (2 * k + 4)) ≤ 2 * N ^ 5 := by
            calc raw.length * (n * (2 * k + 4)) ≤ N ^ 2 * (N * (2 * N)) :=
                  Nat.mul_le_mul hraw_N2 (Nat.mul_le_mul hnN hkN)
              _ = 2 * N ^ 4 := by ring
              _ ≤ 2 * N ^ 5 := by
                have h45 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by decide)
                omega
          have hp2 : raw.length ^ 2 * (2 * (k + 1)) ≤ 2 * N ^ 5 := by
            calc raw.length ^ 2 * (2 * (k + 1)) ≤ (N ^ 2) ^ 2 * (2 * N) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left hraw_N2 2) hkN1
              _ = 2 * N ^ 5 := by ring
          calc (filterValidCandidatesProg w k raw).cost
              ≤ 4 * N ^ 5 := by linarith
            _ ≤ 4 * N ^ 11 := Nat.mul_le_mul_left 4 h5_11
            _ = (4 * N ^ 11) * 1 := (mul_one _).symm
            _ ≤ (4 * N ^ 11) * fieldBitLen F := Nat.mul_le_mul_left _ hL1
            _ = 4 * N ^ 11 * fieldBitLen F := by ring
        rw [detSudanFactorProg]
        simp only [hn0, hk0, hk1, ↓reduceIte, FieldProg.cost_bind]
        change (bivarIsZeroProg Q D D).cost + ((if (bivarIsZeroProg Q D D).eval then
            sudanInterpolateProg w k else .pure Q).cost +
          ((sudanRecProg w k D D (List.finRange n) Q').cost +
            (filterValidCandidatesProg w k raw).cost)) ≤ _
        linarith

/-- Finite-field bit-complexity bound for `detSudanFactorProg` under
`weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n)`. -/
theorem bitCost_detSudanFactorProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) {Q : F[X][Y]}
    (hQ_deg : weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n)) :
    (detSudanFactorProg w k Q).bitCost ≤ 4101 * (n + k + 1) ^ 11 * (fieldBitLen F) ^ 3 := by
  have hN_pos : 1 ≤ (n + k + 1) ^ 11 := Nat.one_le_pow 11 (n + k + 1) (Nat.succ_pos _)
  have h1 : 1 ≤ (n + k + 1) ^ 11 * fieldBitLen F := Nat.mul_pos hN_pos (fieldBitLen_pos F)
  calc (detSudanFactorProg w k Q).bitCost
      ≤ (4100 * (n + k + 1) ^ 11 * fieldBitLen F + 1) * (fieldBitLen F) ^ 2 :=
        FieldProg.bitCost_le_of_cost_le _ (cost_detSudanFactorProg w hQ_deg)
    _ ≤ (4101 * (n + k + 1) ^ 11 * fieldBitLen F) * (fieldBitLen F) ^ 2 :=
        Nat.mul_le_mul_right _ (by linarith)
    _ = 4101 * (n + k + 1) ^ 11 * (fieldBitLen F) ^ 3 := by ring

/-! ### 3. Theorem 1.2: Full Deterministic Sudan Decoder -/

/-- Full deterministic Sudan list decoder for
`TauCeti.reedSolomonCode α k` over a finite field `F`, combining deterministic bivariate
interpolation `sudanInterpolateProg` and deterministic factorization `detSudanFactorProg`. -/
noncomputable def detSudanDecodeProg {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (α r : Fin n → F) (k : ℕ) : FieldProg F (List F[X]) :=
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  (sudanInterpolateProg w k).bind fun Q ↦ detSudanFactorProg w k Q

/-- Correctness and duplicate-freeness of `detSudanDecodeProg`: when
`α : Fin n → F` is injective, `(detSudanDecodeProg α r k).eval` is duplicate-free and contains
exactly those polynomials `f ∈ Polynomial.degreeLT F k` agreeing with `r` at strictly more than
`√(2(k - 1)n)` coordinates of `α`. -/
theorem detSudanDecodeProg_spec {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (r : Fin n → F) (k : ℕ) :
    ((detSudanDecodeProg α r k).eval).Nodup ∧
      ∀ f : F[X], f ∈ (detSudanDecodeProg α r k).eval ↔
        f ∈ Polynomial.degreeLT F k ∧
          (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt <
            ((Finset.univ.filter fun j : Fin n ↦ f.eval (α j) = r j).card : ℝ) := by
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  have hw_inj : Function.Injective fun j ↦ (w j).1 := hα
  have hspec := sudanInterpolateProg_spec w k
  have hfact := detSudanFactorProg_spec hw_inj hspec.2.1 hspec.2.2.2.2
  rw [detSudanDecodeProg, FieldProg.eval_bind]
  refine ⟨hfact.1, fun f ↦ (hfact.2 f).trans ?_⟩
  simp only [wordAgreement_def, wordAgreeSet_def, w]

/-- Codeword formulation of `detSudanDecodeProg_spec` against
`TauCeti.reedSolomonCode α k`. -/
theorem detSudanDecodeProg_codewords {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (r : Fin n → F) (k : ℕ) :
    ∀ c : Fin n → F,
      (∃ f ∈ (detSudanDecodeProg α r k).eval, c = fun j ↦ f.eval (α j)) ↔
        c ∈ (TauCeti.reedSolomonCode α k : Set (Fin n → F)) ∧
          (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt <
            ((Finset.univ.filter fun j : Fin n ↦ c j = r j).card : ℝ) := by
  intro c
  have hspec := detSudanDecodeProg_spec hα r k
  constructor
  · rintro ⟨f, hf_mem, rfl⟩
    obtain ⟨hf_lt, hag⟩ := (hspec.2 f).mp hf_mem
    exact ⟨TauCeti.mem_reedSolomonCode.mpr ⟨f, hf_lt, fun _ ↦ rfl⟩, hag⟩
  · rintro ⟨hc_mem, hag⟩
    obtain ⟨f, hf_lt, hfc⟩ := TauCeti.mem_reedSolomonCode.mp hc_mem
    have hc_eq : c = fun j ↦ f.eval (α j) := funext fun j ↦ (hfc j).symm
    have hag_f : (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt <
        ((Finset.univ.filter fun j : Fin n ↦ f.eval (α j) = r j).card : ℝ) := by
      simpa only [hc_eq] using hag
    exact ⟨f, (hspec.2 f).mpr ⟨hf_lt, hag_f⟩, hc_eq⟩

private lemma detSudanDecodeProg_cost_le_5260 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (α r : Fin n → F) (k : ℕ) :
    (detSudanDecodeProg α r k).cost ≤ 5260 * (n + k + 1) ^ 11 * fieldBitLen F := by
  let w : Fin n → F × F := fun j ↦ (α j, r j)
  have hint_cost := sudanInterp_cost_le_1160 w k
  have hfact_cost : (detSudanFactorProg w k (sudanInterpolateProg w k).eval).cost ≤
      4100 * (n + k + 1) ^ 11 * fieldBitLen F :=
    cost_detSudanFactorProg w (sudanInterpolateProg_spec w k).2.1
  calc (detSudanDecodeProg α r k).cost
      = (sudanInterpolateProg w k).cost +
          (detSudanFactorProg w k (sudanInterpolateProg w k).eval).cost := by
        rw [detSudanDecodeProg, FieldProg.cost_bind]
    _ ≤ 1160 * (n + k + 1) ^ 11 * fieldBitLen F + 4100 * (n + k + 1) ^ 11 * fieldBitLen F :=
        Nat.add_le_add hint_cost hfact_cost
    _ = 5260 * (n + k + 1) ^ 11 * fieldBitLen F := by ring

/-- Polynomial field-operation cost bound for `detSudanDecodeProg`. -/
theorem cost_detSudanDecodeProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (α r : Fin n → F) (k : ℕ) :
    (detSudanDecodeProg α r k).cost ≤ 5300 * (n + k + 1) ^ 11 * fieldBitLen F := by
  have hcost := detSudanDecodeProg_cost_le_5260 α r k
  have hle : 5260 * (n + k + 1) ^ 11 * fieldBitLen F ≤
      5300 * (n + k + 1) ^ 11 * fieldBitLen F :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  exact hcost.trans hle

/-- Finite-field bit-complexity bound for `detSudanDecodeProg`. -/
theorem bitCost_detSudanDecodeProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (α r : Fin n → F) (k : ℕ) :
    (detSudanDecodeProg α r k).bitCost ≤ 5300 * (n + k + 1) ^ 11 * (fieldBitLen F) ^ 3 := by
  have h1 : 1 ≤ (n + k + 1) ^ 11 * fieldBitLen F :=
    Nat.mul_pos (Nat.one_le_pow 11 (n + k + 1) (Nat.succ_pos _)) (fieldBitLen_pos F)
  calc (detSudanDecodeProg α r k).bitCost
      ≤ (5260 * (n + k + 1) ^ 11 * fieldBitLen F + 1) * (fieldBitLen F) ^ 2 :=
        FieldProg.bitCost_le_of_cost_le _ (detSudanDecodeProg_cost_le_5260 α r k)
    _ ≤ (5300 * (n + k + 1) ^ 11 * fieldBitLen F) * (fieldBitLen F) ^ 2 :=
        Nat.mul_le_mul_right _ (by linarith)
    _ = 5300 * (n + k + 1) ^ 11 * (fieldBitLen F) ^ 3 := by ring

end Papers.arxiv_2511_05176

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPHardness2Emit

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.2 (Part 1): Degree-2 `maxCSP_k` and `minCSP_k` Fine-Grained Hardness

Formalizes **Theorem 4.2 (Part 1)** (`article.tex:467–468, 484–489`, `d = 2`) under standard Lean
axioms:

- `regularPartiteHypercliqueAtRate_two_of_maxCSPSetAtRate`: if `familyDegree F = 2`, `2 < k`,
  `2 ≤ γ`, and `MaxCSPSetAtRate F k γ`, then `RegularPartiteHypercliqueAtRate 2 k γ`.
- `not_maxCSPSetAtRate_deg2`, `not_maxCSPAtRate_deg2`, `not_minCSPSetAtRate_deg2`,
  `not_minCSPAtRate_deg2`: assuming the `$2$-Uniform $k$-Hyperclique Hypothesis`
  (`PartiteHypercliqueConjecture 2 k`, equivalently `GeneralHypercliqueConjecture 2 k`), neither
  `maxCSP_k(F)` nor `minCSP_k(F)` can be solved in `O(n^{\omega k / 3 - \varepsilon})` Word-RAM
  time for any `ε > 0`, even on duplicate-free set instances.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev exec_load' := @reg_exec_load
private abbrev exec_bin' := @reg_exec_bin

private def deg2CalcAuxCode {r : ℕ} (ψ : (Fin 2 → Bool) → Bool) (k : ℕ) :
    Code .standard (r + 8) :=
  let posAlpha : Bool := decide (0 < symAlpha2 ψ)
  let aTerm : ℕ := if 0 < symAlpha2 ψ then k.choose 2 * (symAlpha2 ψ).natAbs else 0
  let bPos : ℕ := if 0 ≤ symBeta2 ψ then (symBeta2 ψ).natAbs * k else 0
  let bNeg : ℕ := if 0 ≤ symBeta2 ψ then 0 else (symBeta2 ψ).natAbs * k
  let gPos : ℕ := if 0 ≤ symGamma2 ψ then (symGamma2 ψ).natAbs else 0
  let gNeg : ℕ := if 0 ≤ symGamma2 ψ then 0 else (symGamma2 ψ).natAbs
  let rFlag : Fin (r + 8) := ⟨r, by omega⟩
  let rAux1 : Fin (r + 8) := ⟨r + 1, by omega⟩
  let rAux2 : Fin (r + 8) := ⟨r + 2, by omega⟩
  let sA : Fin (r + 8) := ⟨r + 3, by omega⟩
  let sB : Fin (r + 8) := ⟨r + 4, by omega⟩
  let sC : Fin (r + 8) := ⟨r + 5, by omega⟩
  let sD : Fin (r + 8) := ⟨r + 6, by omega⟩
  let sE : Fin (r + 8) := ⟨r + 7, by omega⟩
  let adjCode : Code .standard (r + 8) :=
    if posAlpha then .op (.copy sC sC)
    else
      .seq (.op (.const sD 1)) <|
      .seq (.op (.bin .sub sE sA sD)) <|
      .seq (.op (.bin .sub sC sE sC)) <|
      .seq (.op (.bin .mul sE sA sE)) <|
      .seq (.op (.const sD 2)) <|
      .seq (.op (.bin .div sE sE sD)) <|
      .op (.bin .sub sB sE sB)
  .seq (.op (.const sA 1)) <|
  .seq (.op (.load sA sA)) <|
  .seq (.op (.const sB 0)) <|
  .branch (.eq sA sB)
    (.seq (.op (.const rFlag 1)) <|
     .seq (.op (.const rAux1 0)) <|
     .op (.const rAux2 0))
    (.seq (.op (.const sB 2)) <|
     .seq (.op (.load sB sB)) <|
     .seq (.op (.const sD 2)) <|
     .seq (.op (.bin .mul sC sD sB)) <|
     .seq (.op (.bin .div sC sC sA)) <|
     .seq adjCode <|
     .seq (.op (.const sD bPos)) <|
     .seq (.op (.bin .mul sD sD sC)) <|
     .seq (.op (.const sE gPos)) <|
     .seq (.op (.bin .mul sE sE sB)) <|
     .seq (.op (.const rAux1 aTerm)) <|
     .seq (.op (.bin .add rAux1 rAux1 sD)) <|
     .seq (.op (.bin .add rAux1 rAux1 sE)) <|
     .seq (.op (.const sD bNeg)) <|
     .seq (.op (.bin .mul sD sD sC)) <|
     .seq (.op (.const sE gNeg)) <|
     .seq (.op (.bin .mul sE sE sB)) <|
     .seq (.op (.bin .add rAux2 sD sE)) <|
     .op (.const rFlag 0))

private lemma exec_deg2CalcAuxCode {r w k : ℕ} (ψ : (Fin 2 → Bool) → Bool)
    (hk : 2 < k) (x : RegularPartiteHypercliqueInstance 2 k)
    (hfit : Fits w ((k.choose 2 * (symAlpha2 ψ).natAbs +
      (symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs + 10) * (k * x.n + 3) ^ 2)) :
    let posAlpha : Bool := decide (0 < symAlpha2 ψ)
    let aTerm : ℕ := if 0 < symAlpha2 ψ then k.choose 2 * (symAlpha2 ψ).natAbs else 0
    let bPos : ℕ := if 0 ≤ symBeta2 ψ then (symBeta2 ψ).natAbs * k else 0
    let bNeg : ℕ := if 0 ≤ symBeta2 ψ then 0 else (symBeta2 ψ).natAbs * k
    let gPos : ℕ := if 0 ≤ symGamma2 ψ then (symGamma2 ψ).natAbs else 0
    let gNeg : ℕ := if 0 ≤ symGamma2 ψ then 0 else (symGamma2 ψ).natAbs
    let N := k * x.n
    let H := toFinUniform x.graph
    let r_deg := if posAlpha then x.lam else (N - 1) - x.lam
    let m_pairs := if posAlpha then H.edges.card else (N * (N - 1)) / 2 - H.edges.card
    let posPart := aTerm + bPos * r_deg + gPos * m_pairs
    let negPart := bNeg * r_deg + gNeg * m_pairs
    let inp := encodePartiteHypergraph x.n x.graph
    if x.n = 0 then
      ∃ y : Data (r + 8), ExecWithin w (deg2CalcAuxCode (r := r) ψ k) (.init inp) y 35 ∧
        y.regs ⟨r, by omega⟩ = 1 ∧ y.regs ⟨r + 1, by omega⟩ = 0
    else
      ∃ y : Data (r + 8), ExecWithin w (deg2CalcAuxCode (r := r) ψ k) (.init inp) y 35 ∧
        y.mem = (Data.init inp : Data (r + 8)).mem ∧
        y.regs ⟨r, by omega⟩ = 0 ∧
        y.regs ⟨r + 1, by omega⟩ = posPart ∧
        y.regs ⟨r + 2, by omega⟩ = negPart := by
  extract_lets posAlpha aTerm bPos bNeg gPos gNeg N H r_deg m_pairs posPart negPart inp
  let C_c := k.choose 2 * (symAlpha2 ψ).natAbs + (symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs + 10
  have hbd : ∀ v ≤ C_c * (N + 3) ^ 2, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hCc10 : 10 ≤ C_c := by dsimp only [C_c]; omega
  have hN2_le_N3 : N ^ 2 ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h9_le_N3 : 9 ≤ (N + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hpow9 : 9 ≤ C_c * (N + 3) ^ 2 :=
    h9_le_N3.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h2N2_le : 2 * N ^ 2 ≤ C_c * (N + 3) ^ 2 :=
    (Nat.mul_le_mul hCc10 hN2_le_N3).trans' (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10))
  have hN2_le : N ^ 2 ≤ C_c * (N + 3) ^ 2 :=
    (Nat.le_mul_of_pos_left (N ^ 2) (by decide : 0 < 2)).trans h2N2_le
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  let x0 : Data (r + 8) := .init inp
  have hx0_m1 : x0.mem 1 = N := init_mem_encodePartiteHypergraph_one x.n x.graph
  have hx0_m2 : x0.mem 2 = H.edges.card :=
    (init_mem_encodePartiteHypergraph_two x.n x.graph).trans (card_edges_toFinUniform x.graph).symm
  let d1 := x0.set ⟨r + 3, by omega⟩ 1
  let d2 := d1.set ⟨r + 3, by omega⟩ N
  let d3 := d2.set ⟨r + 4, by omega⟩ 0
  have ed1 : ExecWithin (B := .standard) w (.op (.const ⟨r + 3, by omega⟩ 1)) x0 d1 1 :=
    ExecWithin.const hf1
  have ed2 : ExecWithin (B := .standard) w (.op (.load ⟨r + 3, by omega⟩ ⟨r + 3, by omega⟩))
      d1 d2 1 :=
    exec_load' _ _ d1 N (by simp [d1, hx0_m1])
  have ed3 : ExecWithin (B := .standard) w (.op (.const ⟨r + 4, by omega⟩ 0)) d2 d3 1 :=
    ExecWithin.const (fits_zero w)
  by_cases hn0 : x.n = 0
  · rw [ite_eq_left hn0]
    have hN0 : N = 0 := by simp [N, hn0]
    have hc : Cond.Holds (.eq ⟨r + 3, by omega⟩ ⟨r + 4, by omega⟩) d3 := by
      simp [Cond.holds_eq, d3, d2, hN0]
    let z1 := d3.set ⟨r, by omega⟩ 1
    let z2 := z1.set ⟨r + 1, by omega⟩ 0
    let y := z2.set ⟨r + 2, by omega⟩ 0
    have eFast : Exec (B := .standard) w
        (.seq (.op (.const ⟨r, by omega⟩ 1))
          (.seq (.op (.const ⟨r + 1, by omega⟩ 0)) (.op (.const ⟨r + 2, by omega⟩ 0)))) d3 y
        (1 + (1 + 1)) :=
      (Exec.const hf1).seq ((Exec.const (fits_zero w)).seq (Exec.const (fits_zero w)))
    refine ⟨y, by
      unfold deg2CalcAuxCode
      exact ExecWithin.mono
        (ExecWithin.seq ed1 (ExecWithin.seq ed2 (ExecWithin.seq ed3
          ⟨1 + 3, le_rfl, .branch_pos hc eFast⟩)))
        (by decide),
      by simp [y, z2, z1],
      by simp [y, z2]⟩
  · rw [ite_eq_right hn0]
    have hn : 1 ≤ x.n := Nat.pos_of_ne_zero hn0
    have hN_pos : 0 < N := Nat.mul_pos (by omega) hn
    have hc_neg : ¬Cond.Holds (.eq ⟨r + 3, by omega⟩ ⟨r + 4, by omega⟩) d3 := by
      simp [Cond.holds_eq, d3, d2, hN_pos.ne']
    obtain ⟨_, hlam_le, hhand⟩ := deg_toFinUniform_regular hk x hn
    have hdiv_lam : (2 * H.edges.card) / N = x.lam := by
      rw [hhand, Nat.mul_div_cancel_left _ hN_pos]
    have hm_le_choose : H.edges.card ≤ (N * (N - 1)) / 2 := by
      have hsub : H.edges ⊆ (Finset.univ : Finset (Fin N)).powersetCard 2 := fun e he ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, H.edge_card e he⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.choose_two_right, N])
    let m_in := H.edges.card
    -- `d3 → e5`: load `m_in` and compute `lam` in `sC = r + 5`:
    let e1 := d3.set ⟨r + 4, by omega⟩ 2
    let e2 := e1.set ⟨r + 4, by omega⟩ m_in
    let e3 := e2.set ⟨r + 6, by omega⟩ 2
    let e4 := e3.set ⟨r + 5, by omega⟩ (2 * m_in)
    let e5 := e4.set ⟨r + 5, by omega⟩ x.lam
    have hm_le_N2 : m_in ≤ N ^ 2 := card_edges_le_pow H
    have hNN1_le_N2 : N * (N - 1) ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have hN_le_N2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    have ee1 : ExecWithin (B := .standard) w (.op (.const ⟨r + 4, by omega⟩ 2)) d3 e1 1 :=
      ExecWithin.const hf2
    have ee2 : ExecWithin (B := .standard) w (.op (.load ⟨r + 4, by omega⟩ ⟨r + 4, by omega⟩))
        e1 e2 1 :=
      exec_load' _ _ e1 m_in (by simp [e1, d3, d2, d1, hx0_m2, m_in])
    have ee3 : ExecWithin (B := .standard) w (.op (.const ⟨r + 6, by omega⟩ 2)) e2 e3 1 :=
      ExecWithin.const hf2
    have ee4 : ExecWithin w (.op (.bin .mul ⟨r + 5, by omega⟩ ⟨r + 6, by omega⟩ ⟨r + 4, by omega⟩))
        e3 e4 1 :=
      exec_bin' .mul _ _ _ e3 (2 * m_in)
        (by simp [e3, e2, BinOp.eval])
        (hbd (2 * m_in) ((Nat.mul_le_mul_left 2 hm_le_N2).trans h2N2_le))
    have ee5 : ExecWithin w (.op (.bin .div ⟨r + 5, by omega⟩ ⟨r + 5, by omega⟩ ⟨r + 3, by omega⟩))
        e4 e5 1 :=
      exec_bin' .div _ _ _ e4 x.lam
        (by simp [e4, e3, e2, e1, d3, d2, BinOp.eval, m_in, hdiv_lam])
        (hbd x.lam (((hlam_le.trans (Nat.sub_le N 1)).trans hN_le_N2).trans hN2_le))
    -- `e5 → e6`: `adjCode` puts `r_deg` in `r + 5` and `m_pairs` in `r + 4`:
    have he6 : ∃ e6 : Data (r + 8),
        ExecWithin w
          (if posAlpha then .op (.copy ⟨r + 5, by omega⟩ ⟨r + 5, by omega⟩)
           else
             .seq (.op (.const ⟨r + 6, by omega⟩ 1)) <|
             .seq (.op (.bin .sub ⟨r + 7, by omega⟩ ⟨r + 3, by omega⟩ ⟨r + 6, by omega⟩)) <|
             .seq (.op (.bin .sub ⟨r + 5, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 5, by omega⟩)) <|
             .seq (.op (.bin .mul ⟨r + 7, by omega⟩ ⟨r + 3, by omega⟩ ⟨r + 7, by omega⟩)) <|
             .seq (.op (.const ⟨r + 6, by omega⟩ 2)) <|
             .seq (.op (.bin .div ⟨r + 7, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 6, by omega⟩)) <|
             .op (.bin .sub ⟨r + 4, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 4, by omega⟩)) e5 e6 8 ∧
        e6.mem = x0.mem ∧
        e6.regs ⟨r + 4, by omega⟩ = m_pairs ∧
        e6.regs ⟨r + 5, by omega⟩ = r_deg := by
      cases hpa : posAlpha
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let a1 := e5.set ⟨r + 6, by omega⟩ 1
        let a2 := a1.set ⟨r + 7, by omega⟩ (N - 1)
        let a3 := a2.set ⟨r + 5, by omega⟩ ((N - 1) - x.lam)
        let a4 := a3.set ⟨r + 7, by omega⟩ (N * (N - 1))
        let a5 := a4.set ⟨r + 6, by omega⟩ 2
        let a6 := a5.set ⟨r + 7, by omega⟩ ((N * (N - 1)) / 2)
        let e6 := a6.set ⟨r + 4, by omega⟩ ((N * (N - 1)) / 2 - m_in)
        have he5_3 : e5.regs ⟨r + 3, by omega⟩ = N := by simp [e5, e4, e3, e2, e1, d3, d2]
        have he5_4 : e5.regs ⟨r + 4, by omega⟩ = m_in := by simp [e5, e4, e3, e2]
        have he5_5 : e5.regs ⟨r + 5, by omega⟩ = x.lam := by simp [e5]
        have ea1 : ExecWithin (B := .standard) w (.op (.const ⟨r + 6, by omega⟩ 1)) e5 a1 1 :=
          ExecWithin.const hf1
        have ea2 : ExecWithin w
            (.op (.bin .sub ⟨r + 7, by omega⟩ ⟨r + 3, by omega⟩ ⟨r + 6, by omega⟩)) a1 a2 1 :=
          exec_bin' .sub _ _ _ a1 (N - 1)
            (by simp [a1, he5_3, BinOp.eval])
            (hbd (N - 1) (((Nat.sub_le N 1).trans hN_le_N2).trans hN2_le))
        have ea3 : ExecWithin w
            (.op (.bin .sub ⟨r + 5, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 5, by omega⟩)) a2 a3 1 :=
          exec_bin' .sub _ _ _ a2 ((N - 1) - x.lam)
            (by simp [a2, a1, he5_5, BinOp.eval])
            (hbd _ ((((Nat.sub_le _ _).trans (Nat.sub_le N 1)).trans hN_le_N2).trans hN2_le))
        have ea4 : ExecWithin w
            (.op (.bin .mul ⟨r + 7, by omega⟩ ⟨r + 3, by omega⟩ ⟨r + 7, by omega⟩)) a3 a4 1 :=
          exec_bin' .mul _ _ _ a3 (N * (N - 1))
            (by simp [a3, a2, a1, he5_3, BinOp.eval])
            (hbd _ (hNN1_le_N2.trans hN2_le))
        have ea5 : ExecWithin (B := .standard) w (.op (.const ⟨r + 6, by omega⟩ 2)) a4 a5 1 :=
          ExecWithin.const hf2
        have ea6 : ExecWithin w
            (.op (.bin .div ⟨r + 7, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 6, by omega⟩)) a5 a6 1 :=
          exec_bin' .div _ _ _ a5 ((N * (N - 1)) / 2)
            (by simp [a5, a4, BinOp.eval])
            (hbd _ (((Nat.div_le_self _ 2).trans hNN1_le_N2).trans hN2_le))
        have ea7 : ExecWithin w
            (.op (.bin .sub ⟨r + 4, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 4, by omega⟩)) a6 e6 1 :=
          exec_bin' .sub _ _ _ a6 ((N * (N - 1)) / 2 - m_in)
            (by simp [a6, a5, a4, a3, a2, a1, he5_4, BinOp.eval])
            (hbd _ ((((Nat.sub_le _ _).trans (Nat.div_le_self _ 2)).trans hNN1_le_N2).trans hN2_le))
        refine ⟨e6, (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq ea7)))))).mono (by omega),
          rfl, by simp [e6, m_pairs, hpa, m_in],
          by simp [e6, a6, a5, a4, a3, r_deg, hpa]⟩
      · simp only [↓reduceIte]
        refine ⟨e5.set ⟨r + 5, by omega⟩ (e5.regs ⟨r + 5, by omega⟩),
          ExecWithin.copy.mono (by omega), rfl, ?_, ?_⟩
        · simp [e5, e4, e3, e2, m_pairs, hpa, m_in]
        · simp [e5, r_deg, hpa]
    obtain ⟨e6, ee6, he6_mem, he6_4, he6_5⟩ := he6
    -- `e6 → y`: compute `posPart`, `negPart`, and `rFlag = 0`:
    have hrd_le : r_deg ≤ (N + 3) ^ 2 := by
      have h1 : r_deg ≤ N ^ 2 := by
        dsimp only [r_deg]; split_ifs
        · exact (hlam_le.trans (Nat.sub_le N 1)).trans hN_le_N2
        · exact ((Nat.sub_le _ _).trans (Nat.sub_le N 1)).trans hN_le_N2
      exact h1.trans hN2_le_N3
    have hmp_le : m_pairs ≤ (N + 3) ^ 2 := by
      have h1 : m_pairs ≤ N ^ 2 := by
        dsimp only [m_pairs]; split_ifs
        · exact hm_le_N2
        · exact ((Nat.sub_le _ _).trans (Nat.div_le_self _ 2)).trans hNN1_le_N2
      exact h1.trans hN2_le_N3
    have h1_N3 : 1 ≤ (N + 3) ^ 2 := Nat.one_le_pow 2 (N + 3) (by omega)
    have hpos_le : posPart ≤ C_c * (N + 3) ^ 2 := by
      have hb_le : bPos ≤ (symBeta2 ψ).natAbs * k := by dsimp [bPos]; split_ifs <;> omega
      have hg_le : gPos ≤ (symGamma2 ψ).natAbs := by dsimp [gPos]; split_ifs <;> omega
      have ha_le : aTerm ≤ k.choose 2 * (symAlpha2 ψ).natAbs * (N + 3) ^ 2 :=
        (show aTerm ≤ k.choose 2 * (symAlpha2 ψ).natAbs by dsimp [aTerm]; split_ifs <;> omega).trans
          (Nat.le_mul_of_pos_right _ h1_N3)
      have hb_m := Nat.mul_le_mul hb_le hrd_le
      have hg_m := Nat.mul_le_mul hg_le hmp_le
      calc posPart
          ≤ k.choose 2 * (symAlpha2 ψ).natAbs * (N + 3) ^ 2 +
              (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
              (symGamma2 ψ).natAbs * (N + 3) ^ 2 := by dsimp only [posPart]; omega
        _ ≤ C_c * (N + 3) ^ 2 := by
            have hsum : (k.choose 2 * (symAlpha2 ψ).natAbs + (symBeta2 ψ).natAbs * k +
                (symGamma2 ψ).natAbs) * (N + 3) ^ 2 ≤ C_c * (N + 3) ^ 2 :=
              Nat.mul_le_mul_right _ (by dsimp only [C_c]; omega)
            have heq : k.choose 2 * (symAlpha2 ψ).natAbs * (N + 3) ^ 2 +
                (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
                (symGamma2 ψ).natAbs * (N + 3) ^ 2 =
                (k.choose 2 * (symAlpha2 ψ).natAbs + (symBeta2 ψ).natAbs * k +
                  (symGamma2 ψ).natAbs) * (N + 3) ^ 2 := by ring
            rwa [heq]
    have hneg_le : negPart ≤ C_c * (N + 3) ^ 2 := by
      have hb_le : bNeg ≤ (symBeta2 ψ).natAbs * k := by dsimp [bNeg]; split_ifs <;> omega
      have hg_le : gNeg ≤ (symGamma2 ψ).natAbs := by dsimp [gNeg]; split_ifs <;> omega
      have hb_m := Nat.mul_le_mul hb_le hrd_le
      have hg_m := Nat.mul_le_mul hg_le hmp_le
      calc negPart
          ≤ (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
              (symGamma2 ψ).natAbs * (N + 3) ^ 2 := by dsimp only [negPart]; omega
        _ ≤ C_c * (N + 3) ^ 2 := by
            have hsum : ((symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs) * (N + 3) ^ 2 ≤
                C_c * (N + 3) ^ 2 :=
              Nat.mul_le_mul_right _ (by dsimp only [C_c]; omega)
            have heq : (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
                (symGamma2 ψ).natAbs * (N + 3) ^ 2 =
                ((symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs) * (N + 3) ^ 2 := by ring
            rwa [heq]
    let f1 := e6.set ⟨r + 6, by omega⟩ bPos
    let f2 := f1.set ⟨r + 6, by omega⟩ (bPos * r_deg)
    let f3 := f2.set ⟨r + 7, by omega⟩ gPos
    let f4 := f3.set ⟨r + 7, by omega⟩ (gPos * m_pairs)
    let f5 := f4.set ⟨r + 1, by omega⟩ aTerm
    let f6 := f5.set ⟨r + 1, by omega⟩ (aTerm + bPos * r_deg)
    let f7 := f6.set ⟨r + 1, by omega⟩ posPart
    let f8 := f7.set ⟨r + 6, by omega⟩ bNeg
    let f9 := f8.set ⟨r + 6, by omega⟩ (bNeg * r_deg)
    let f10 := f9.set ⟨r + 7, by omega⟩ gNeg
    let f11 := f10.set ⟨r + 7, by omega⟩ (gNeg * m_pairs)
    let f12 := f11.set ⟨r + 2, by omega⟩ negPart
    let y := f12.set ⟨r, by omega⟩ 0
    have hbPos_le : bPos ≤ C_c * (N + 3) ^ 2 :=
      (show bPos ≤ C_c by dsimp [bPos, C_c]; split_ifs <;> omega).trans
        (Nat.le_mul_of_pos_right _ h1_N3)
    have hgPos_le : gPos ≤ C_c * (N + 3) ^ 2 :=
      (show gPos ≤ C_c by dsimp [gPos, C_c]; split_ifs <;> omega).trans
        (Nat.le_mul_of_pos_right _ h1_N3)
    have hbNeg_le : bNeg ≤ C_c * (N + 3) ^ 2 :=
      (show bNeg ≤ C_c by dsimp [bNeg, C_c]; split_ifs <;> omega).trans
        (Nat.le_mul_of_pos_right _ h1_N3)
    have hgNeg_le : gNeg ≤ C_c * (N + 3) ^ 2 :=
      (show gNeg ≤ C_c by dsimp [gNeg, C_c]; split_ifs <;> omega).trans
        (Nat.le_mul_of_pos_right _ h1_N3)
    have ef1 : ExecWithin (B := .standard) w (.op (.const ⟨r + 6, by omega⟩ bPos)) e6 f1 1 :=
      ExecWithin.const (hbd bPos hbPos_le)
    have ef2 : ExecWithin w
        (.op (.bin .mul ⟨r + 6, by omega⟩ ⟨r + 6, by omega⟩ ⟨r + 5, by omega⟩)) f1 f2 1 :=
      exec_bin' .mul _ _ _ f1 (bPos * r_deg)
        (by simp [f1, he6_5, BinOp.eval])
        (hbd _ (by dsimp only [posPart] at hpos_le; omega))
    have ef3 : ExecWithin (B := .standard) w (.op (.const ⟨r + 7, by omega⟩ gPos)) f2 f3 1 :=
      ExecWithin.const (hbd gPos hgPos_le)
    have ef4 : ExecWithin w
        (.op (.bin .mul ⟨r + 7, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 4, by omega⟩)) f3 f4 1 :=
      exec_bin' .mul _ _ _ f3 (gPos * m_pairs)
        (by simp [f3, f2, f1, he6_4, BinOp.eval])
        (hbd _ (by dsimp only [posPart] at hpos_le; omega))
    have ef5 : ExecWithin (B := .standard) w (.op (.const ⟨r + 1, by omega⟩ aTerm)) f4 f5 1 :=
      ExecWithin.const (hbd aTerm (by dsimp only [posPart] at hpos_le; omega))
    have ef6 : ExecWithin w
        (.op (.bin .add ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ ⟨r + 6, by omega⟩)) f5 f6 1 :=
      exec_bin' .add _ _ _ f5 (aTerm + bPos * r_deg)
        (by simp [f5, f4, f3, f2, BinOp.eval])
        (hbd _ (by dsimp only [posPart] at hpos_le; omega))
    have ef7 : ExecWithin w
        (.op (.bin .add ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ ⟨r + 7, by omega⟩)) f6 f7 1 :=
      exec_bin' .add _ _ _ f6 posPart
        (by simp [f6, f5, f4, BinOp.eval, posPart])
        (hbd posPart hpos_le)
    have ef8 : ExecWithin (B := .standard) w (.op (.const ⟨r + 6, by omega⟩ bNeg)) f7 f8 1 :=
      ExecWithin.const (hbd bNeg hbNeg_le)
    have ef9 : ExecWithin w
        (.op (.bin .mul ⟨r + 6, by omega⟩ ⟨r + 6, by omega⟩ ⟨r + 5, by omega⟩)) f8 f9 1 :=
      exec_bin' .mul _ _ _ f8 (bNeg * r_deg)
        (by simp [f8, f7, f6, f5, f4, f3, f2, f1, he6_5, BinOp.eval])
        (hbd _ (by dsimp only [negPart] at hneg_le; omega))
    have ef10 : ExecWithin (B := .standard) w (.op (.const ⟨r + 7, by omega⟩ gNeg)) f9 f10 1 :=
      ExecWithin.const (hbd gNeg hgNeg_le)
    have ef11 : ExecWithin w
        (.op (.bin .mul ⟨r + 7, by omega⟩ ⟨r + 7, by omega⟩ ⟨r + 4, by omega⟩)) f10 f11 1 :=
      exec_bin' .mul _ _ _ f10 (gNeg * m_pairs)
        (by simp [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, he6_4, BinOp.eval])
        (hbd _ (by dsimp only [negPart] at hneg_le; omega))
    have ef12 : ExecWithin w
        (.op (.bin .add ⟨r + 2, by omega⟩ ⟨r + 6, by omega⟩ ⟨r + 7, by omega⟩)) f11 f12 1 :=
      exec_bin' .add _ _ _ f11 negPart
        (by simp [f11, f10, f9, BinOp.eval, negPart])
        (hbd negPart hneg_le)
    have ef13 : ExecWithin (B := .standard) w (.op (.const ⟨r, by omega⟩ 0)) f12 y 1 :=
      ExecWithin.const (fits_zero w)
    obtain ⟨nMain, hnMain, eMain⟩ := ee1.seq (ee2.seq (ee3.seq (ee4.seq (ee5.seq (ee6.seq
      (ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq (ef6.seq (ef7.seq (ef8.seq (ef9.seq
        (ef10.seq (ef11.seq (ef12.seq ef13)))))))))))))))))
    refine ⟨y, by
      unfold deg2CalcAuxCode
      exact ExecWithin.mono
        (ExecWithin.seq ed1 (ExecWithin.seq ed2 (ExecWithin.seq ed3
          ⟨nMain + 2, le_rfl, .branch_neg hc_neg eMain⟩)))
        (by omega), he6_mem,
      by simp [y],
      by simp [y, f12, f11, f10, f9, f8, f7],
      by simp [y, f12]⟩

/-- If `familyDegree F = 2`, `2 < k`, `2 ≤ γ`, and `MaxCSPSetAtRate F k γ`, then regular `k`-partite
`k`-clique detection is solvable in `O(n^γ)` Word-RAM time (`RegularPartiteHypercliqueAtRate 2 k
γ`). -/
theorem regularPartiteHypercliqueAtRate_two_of_maxCSPSetAtRate {F : ConstraintFamily} {k : ℕ}
    {γ : ℝ} (hdeg : familyDegree F = 2) (hk : 2 < k) (hγ : (2 : ℝ) ≤ γ)
    (hsolv : MaxCSPSetAtRate F k γ) :
    RegularPartiteHypercliqueAtRate 2 k γ := by
  classical
  obtain ⟨kW_s, r_s, p_s, time_s, K_s, hkW_s, hK_s, hp_s, hb_s⟩ := hsolv
  obtain ⟨idx₀, hidx₀⟩ := exists_charDeg_eq_familyDegree (by omega : 0 < familyDegree F)
  rw [hdeg] at hidx₀
  obtain ⟨σ, hσ_deg⟩ := exists_twoVarId_of_charDeg_eq_two hidx₀
  let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
  let posAlpha : Bool := decide (0 < symAlpha2 ψ)
  let r₀ := (F[idx₀]).arity
  let W := 2 * (r₀ + 1)
  let R_pipe := max 24 r_s
  have hR7 : 7 ≤ R_pipe := by dsimp [R_pipe]; omega
  have hr_le : r_s ≤ R_pipe := le_max_right 24 r_s
  have h24_le : 24 ≤ R_pipe := le_max_left 24 r_s
  let preEmit : Code .standard R_pipe := (deg2EmitCode idx₀ σ posAlpha).rename (Fin.castLE h24_le)
  let p_pipe : Program .standard R_pipe :=
    composeCleanScalarPipe hR7 hr_le preEmit ⟨6, by omega⟩ ⟨19, by omega⟩ p_s ⟨0, by omega⟩
      (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)) ⟨0, by omega⟩
  let postCode : Code .standard (R_pipe + 8) :=
    .seq (.op (.bin .add ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 3, by omega⟩ ⟨R_pipe + 2, by omega⟩)) <|
    .branch (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩)
      (.op (.const ⟨R_pipe + 4, by omega⟩ 0))
      (.op (.const ⟨R_pipe + 4, by omega⟩ 1))
  let fullProg : Program .standard (R_pipe + 8) :=
    wrapGuardAuxProg p_pipe (deg2CalcAuxCode (r := R_pipe) ψ k) postCode
  let aTerm : ℕ := if 0 < symAlpha2 ψ then k.choose 2 * (symAlpha2 ψ).natAbs else 0
  let bPos : ℕ := if 0 ≤ symBeta2 ψ then (symBeta2 ψ).natAbs * k else 0
  let bNeg : ℕ := if 0 ≤ symBeta2 ψ then 0 else (symBeta2 ψ).natAbs * k
  let gPos : ℕ := if 0 ≤ symGamma2 ψ then (symGamma2 ψ).natAbs else 0
  let gNeg : ℕ := if 0 ≤ symGamma2 ψ then 0 else (symGamma2 ψ).natAbs
  let C_emit := 20 * (r₀ + 4) + idx₀.val
  let C_calc := k.choose 2 * (symAlpha2 ψ).natAbs + (symBeta2 ψ).natAbs * k +
    (symGamma2 ψ).natAbs + 10
  let C_scale := F.length + familyMaxArity F + 6
  let C_mult := C_emit + 4 * C_calc + 10
  let kW_red := Nat.log 2 (C_mult + 1) + 1 + 2
  let kW_sub := (max kW_s 3 * (Nat.log 2 C_scale + 2)) * 2
  let kW := max kW_red kW_sub
  let C_bnd := 4 + W
  let timeFn (x : RegularPartiteHypercliqueInstance 2 k) (w : ℕ) : ℕ :=
    if x.n = 0 then 40
    else
      35 + R_pipe + 8 +
        ((60 + 2 * W) * ((k * x.n) ^ 2 + 1) + 6 * (C_bnd * ((k * x.n) ^ 2 + 15)) +
          R_pipe + 16 + time_s (deg2CSPSetInstance idx₀ σ hσ_deg x) w) + 5
  obtain ⟨C_kγ, hCkγ⟩ := exists_nat_gt ((k : ℝ) ^ γ)
  let C_ovh := 70 + 2 * R_pipe + (60 + 2 * W) * (k ^ 2 + 1) + 6 * C_bnd * (k ^ 2 + 15)
  let K_tot := C_ovh + K_s * max C_kγ 1
  have hscale_le : ∀ x : RegularPartiteHypercliqueInstance 2 k, 1 ≤ x.n →
      (deg2CSPSetInstance idx₀ σ hσ_deg x).inst.scale ≤ C_scale * (k * x.n + 3) ^ 2 :=
    fun x hn ↦ by
      have ⟨_, hlen⟩ := regular_and_length_deg2GraphPairs posAlpha hk x hn
      have hm_c : (deg2CSPSetInstance idx₀ σ hσ_deg x).inst.constraints.length =
          2 * (deg2GraphPairs posAlpha (toFinUniform x.graph)).length := by
        dsimp only [posAlpha, ψ]
        rw [deg2CSPSetInstance_inst, binSymConstraints_eq, List.length_flatMap]
        simp [Nat.mul_comm]
      have hlen_le : (deg2GraphPairs posAlpha (toFinUniform x.graph)).length ≤ (k * x.n) ^ 2 := by
        rw [hlen]
        split_ifs
        · exact card_edges_le_pow _
        · rw [sq]
          exact ((Nat.sub_le _ _).trans (Nat.div_le_self _ 2)).trans
            (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      rw [CSPInstance.scale_eq, hm_c, deg2CSPSetInstance_inst]
      dsimp only
      have h1_sq : 1 ≤ (k * x.n + 3) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have hsq_exp : (k * x.n) ^ 2 + 6 * (k * x.n) + 9 = (k * x.n + 3) ^ 2 := by ring
      have hpart1 : F.length + familyMaxArity F ≤
          (F.length + familyMaxArity F) * (k * x.n + 3) ^ 2 :=
        Nat.le_mul_of_pos_right _ h1_sq
      have hpart2 : k * x.n + 2 * (deg2GraphPairs posAlpha (toFinUniform x.graph)).length + 3 ≤
          6 * (k * x.n + 3) ^ 2 := by omega
      have hsum_eq : (F.length + familyMaxArity F) * (k * x.n + 3) ^ 2 +
          6 * (k * x.n + 3) ^ 2 = C_scale * (k * x.n + 3) ^ 2 := by
        dsimp only [C_scale]; ring
      omega
  refine ⟨kW, R_pipe + 8, fullProg, timeFn, K_tot,
    by dsimp [kW, kW_red]; omega, by dsimp [K_tot, C_ovh]; omega,
    fun x w hw _ ↦ ?_, fun x w hn hw ↦ ?_⟩
  · have hw_red : logWidth kW_red (k * x.n + 3) ≤ w :=
      (logWidth_mono (le_max_left _ _) le_rfl).trans hw
    have hfit_mult : Fits w (C_mult * (k * x.n + 3) ^ 2) :=
      fits_const_mul_pow_of_logWidth (by omega : 2 ≤ k * x.n + 3) hw_red
    have h1_sq : 1 ≤ (k * x.n + 3) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hf1 : Fits w 1 :=
      hfit_mult.of_le (Nat.mul_pos (by dsimp only [C_mult]; omega) h1_sq)
    have hcalc := exec_deg2CalcAuxCode (r := R_pipe) (w := w) ψ hk x
      (hfit_mult.of_le (Nat.mul_le_mul_right _ (by dsimp only [C_mult, C_calc]; omega)))
    dsimp only at hcalc
    by_cases hn0 : x.n = 0
    · rw [ite_eq_left hn0] at hcalc
      have hno_clq : ¬ x.graph.HasPartiteClique := by
        rintro ⟨S, _, hScard, _⟩
        have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦
          Fin.elim0 (hn0 ▸ p.2)
        rw [hS0, Finset.card_empty] at hScard
        omega
      obtain ⟨nTot, hexec, hnt⟩ := executes_wrapGuardAuxProg_fast p_pipe _ postCode
        (encodePartiteHypergraph x.n x.graph) hf1 hcalc
      exact ⟨0, nTot, hexec, hnt.trans (by simp [timeFn, hn0]), by decide,
        by simp [hno_clq]⟩
    · rw [ite_eq_right hn0] at hcalc
      have hn : 1 ≤ x.n := Nat.pos_of_ne_zero hn0
      let cInst := deg2CSPSetInstance idx₀ σ hσ_deg x
      have hw_sub : logWidth (max kW_s 3) cInst.inst.scale ≤ w := by
        calc logWidth (max kW_s 3) cInst.inst.scale
            ≤ logWidth (max kW_s 3) (C_scale * (k * x.n + 3) ^ 2) :=
              logWidth_mono le_rfl (hscale_le x hn)
          _ ≤ logWidth (max kW_s 3 * (Nat.log 2 C_scale + 2)) ((k * x.n + 3) ^ 2) :=
              logWidth_const_mul_le _ _ _
          _ ≤ logWidth kW_sub (k * x.n + 3) := logWidth_pow_le _ _ 2 (by decide)
          _ ≤ logWidth kW (k * x.n + 3) := logWidth_mono (le_max_right _ _) le_rfl
          _ ≤ w := hw
      have hw_s1 : logWidth kW_s cInst.inst.scale ≤ w :=
        (logWidth_mono (le_max_left _ _) le_rfl).trans hw_sub
      have hw_s3 : logWidth 3 cInst.inst.scale ≤ w :=
        (logWidth_mono (le_max_right _ _) le_rfl).trans hw_sub
      obtain ⟨n_s, hexec_s, hns_le⟩ :=
        hp_s cInst w hw_s1 ((inputFits_encodeCSPInstance cInst.inst).mono hw_s3)
      obtain ⟨y0, ⟨n0, hn0_le, ey0⟩, hy0_out, hy0_len, hy0_bnd1, hy0_bnd2, hy0_zero⟩ :=
        exec_deg2EmitCode idx₀ σ hσ_deg hk x hn
          (hfit_mult.of_le (Nat.mul_le_mul_right _ (by dsimp only [C_mult, C_emit, r₀]; omega)))
      have hinj := Fin.castLE_injective h24_le
      let inp := encodePartiteHypergraph x.n x.graph
      let yR := y0.extend (Fin.castLE h24_le) (.init inp)
      have eyR : Exec w preEmit (.init inp) yR n0 :=
        (ey0 : Exec w (deg2EmitCode idx₀ σ posAlpha)
          ((Data.init inp : Data R_pipe).comap (Fin.castLE h24_le)) y0 n0).rename hinj
      have hyR_6 : yR.regs ⟨6, by omega⟩ = y0.regs ⟨6, by decide⟩ :=
        congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨6, by decide⟩
      have hyR_19 : yR.regs ⟨19, by omega⟩ = y0.regs ⟨19, by decide⟩ :=
        congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨19, by decide⟩
      let bnd := min (C_bnd * ((k * x.n) ^ 2 + 15)) (C_emit * (k * x.n + 3) ^ 2)
      obtain ⟨nPipe, hexec_pipe, hpipe_le⟩ :=
        executes_cleanScalarPipe (T_post := 1) (ans := maxCSPVal k cInst.inst)
          hR7 hr_le preEmit ⟨6, by omega⟩ ⟨19, by omega⟩ p_s ⟨0, by omega⟩
          (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)) ⟨0, by omega⟩
          inp (encodeCSPInstance cInst.inst)
          ⟨yR, ⟨n0, hn0_le, eyR⟩, by rwa [show yR.mem = y0.mem from rfl, hyR_6],
           by rwa [hyR_6, hyR_19],
           by rw [hyR_19]; exact le_min hy0_bnd1 hy0_bnd2,
           by intro a ha; rw [hyR_19] at ha; exact hy0_zero a ha⟩
          (hfit_mult.of_le ((min_le_right _ _).trans
            (Nat.mul_le_mul_right _ (by dsimp only [C_mult, C_emit]; omega))))
          hexec_s
          (fun z hz ↦ ⟨z.set ⟨0, by omega⟩ (z.regs ⟨0, by omega⟩), ExecWithin.copy,
            by simp [hz]⟩)
      -- Post-processing threshold comparison `posPart ≤ maxCSPVal + negPart`:
      let N := k * x.n
      let H := toFinUniform x.graph
      let r_deg := if posAlpha then x.lam else (N - 1) - x.lam
      let m_pairs := if posAlpha then H.edges.card else (N * (N - 1)) / 2 - H.edges.card
      let posPart := aTerm + bPos * r_deg + gPos * m_pairs
      let negPart := bNeg * r_deg + gNeg * m_pairs
      have hτ_diff : (posPart : ℤ) - (negPart : ℤ) =
          (if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
            symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) + symGamma2 ψ * (m_pairs : ℤ) := by
        have ha_eq : (aTerm : ℤ) =
            if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0 := by
          dsimp only [aTerm]
          split_ifs with hp
          · rw [Nat.cast_mul, Int.natAbs_of_nonneg hp.le]
          · rfl
        have hb_eq : ((bPos * r_deg : ℕ) : ℤ) - ((bNeg * r_deg : ℕ) : ℤ) =
            symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) := by
          dsimp only [bPos, bNeg]
          split_ifs with hb0
          · simp [Int.natAbs_of_nonneg hb0, mul_assoc]
          · have hneg : symBeta2 ψ ≤ 0 := le_of_not_ge hb0
            push_cast; rw [abs_of_nonpos hneg]; ring
        have hg_eq : ((gPos * m_pairs : ℕ) : ℤ) - ((gNeg * m_pairs : ℕ) : ℤ) =
            symGamma2 ψ * (m_pairs : ℤ) := by
          dsimp only [gPos, gNeg]
          split_ifs with hg0
          · simp [Int.natAbs_of_nonneg hg0]
          · have hneg : symGamma2 ψ ≤ 0 := le_of_not_ge hg0
            push_cast; rw [abs_of_nonpos hneg]; ring
        dsimp only [posPart, negPart]
        push_cast at hb_eq hg_eq ⊢
        linarith
      have hclq_iff := maxCSPVal_deg2CSPSetInstance_iff idx₀ σ hσ_deg hk x hn
      dsimp only at hclq_iff
      have hpos_iff : posPart ≤ maxCSPVal k cInst.inst + negPart ↔ x.graph.HasPartiteClique := by
        dsimp only [cInst, r_deg, m_pairs, N, H, posAlpha, ψ] at hτ_diff ⊢
        rw [← hclq_iff, ← hτ_diff]
        omega
      have hN2_le_N3 : N ^ 2 ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hNN1_le_N2 : N * (N - 1) ≤ N ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
      have hval_le : maxCSPVal k cInst.inst ≤ 2 * (N + 3) ^ 2 := by
        have h1 : maxCSPVal k cInst.inst ≤ cInst.inst.constraints.length := by
          by_cases hkn : k ≤ cInst.inst.n
          · obtain ⟨⟨aM, _, hM⟩, _⟩ := exists_attains_maxCSPVal_and_minCSPVal cInst.inst hkn
            rw [← hM]; exact List.length_filter_le _ _
          · rw [(maxCSPVal_and_minCSPVal_eq_zero_of_lt cInst.inst (Nat.lt_of_not_ge hkn)).1]
            exact Nat.zero_le _
        have ⟨_, hlen⟩ := regular_and_length_deg2GraphPairs posAlpha hk x hn
        have hm_c : cInst.inst.constraints.length = 2 * (deg2GraphPairs posAlpha H).length := by
          dsimp only [cInst, posAlpha, ψ, H]
          rw [deg2CSPSetInstance_inst, binSymConstraints_eq, List.length_flatMap]
          simp [Nat.mul_comm]
        have hlen_le : (deg2GraphPairs posAlpha H).length ≤ N ^ 2 := by
          rw [hlen]; split_ifs
          · exact card_edges_le_pow _
          · exact ((Nat.sub_le _ _).trans (Nat.div_le_self _ 2)).trans hNN1_le_N2
        exact (h1.trans (hm_c ▸ Nat.mul_le_mul_left 2 hlen_le)).trans
          (Nat.mul_le_mul_left 2 hN2_le_N3)
      have hneg_le : negPart ≤ C_calc * (N + 3) ^ 2 := by
        have hrd_le : r_deg ≤ (N + 3) ^ 2 := by
          obtain ⟨_, hlam_le, _⟩ := deg_toFinUniform_regular hk x hn
          have hN_pow : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
          have hrd_N : r_deg ≤ N := by
            dsimp only [r_deg, N]
            split_ifs
            · exact hlam_le.trans (Nat.sub_le _ 1)
            · exact (Nat.sub_le _ _).trans (Nat.sub_le _ 1)
          exact (hrd_N.trans hN_pow).trans hN2_le_N3
        have hmp_le : m_pairs ≤ (N + 3) ^ 2 := by
          have hmpN2 : m_pairs ≤ N ^ 2 := by
            dsimp only [m_pairs]; split_ifs
            · exact card_edges_le_pow _
            · exact ((Nat.sub_le _ _).trans (Nat.div_le_self _ 2)).trans hNN1_le_N2
          exact hmpN2.trans hN2_le_N3
        have hb_le : bNeg ≤ (symBeta2 ψ).natAbs * k := by dsimp [bNeg]; split_ifs <;> omega
        have hg_le : gNeg ≤ (symGamma2 ψ).natAbs := by dsimp [gNeg]; split_ifs <;> omega
        have hb_m := Nat.mul_le_mul hb_le hrd_le
        have hg_m := Nat.mul_le_mul hg_le hmp_le
        calc negPart
            ≤ (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
                (symGamma2 ψ).natAbs * (N + 3) ^ 2 := by dsimp only [negPart]; omega
          _ ≤ C_calc * (N + 3) ^ 2 := by
              have hsum : ((symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs) * (N + 3) ^ 2 ≤
                  C_calc * (N + 3) ^ 2 :=
                Nat.mul_le_mul_right _ (by dsimp only [C_calc]; omega)
              have heq : (symBeta2 ψ).natAbs * k * (N + 3) ^ 2 +
                  (symGamma2 ψ).natAbs * (N + 3) ^ 2 =
                  ((symBeta2 ψ).natAbs * k + (symGamma2 ψ).natAbs) * (N + 3) ^ 2 := by ring
              rwa [heq]
      have hsum_fit : maxCSPVal k cInst.inst + negPart ≤ C_mult * (k * x.n + 3) ^ 2 := by
        calc maxCSPVal k cInst.inst + negPart
            ≤ 2 * (N + 3) ^ 2 + C_calc * (N + 3) ^ 2 := Nat.add_le_add hval_le hneg_le
          _ = (2 + C_calc) * (k * x.n + 3) ^ 2 := by dsimp only [N]; ring
          _ ≤ C_mult * (k * x.n + 3) ^ 2 :=
              Nat.mul_le_mul_right _ (by dsimp only [C_mult]; omega)
      let ans := if x ∈ {x : RegularPartiteHypercliqueInstance 2 k |
          x.graph.HasPartiteClique} then 1 else 0
      have hcalc' : ∃ y : Data (R_pipe + 8),
          ExecWithin w (deg2CalcAuxCode ψ k) (.init inp) y 35 ∧
          y.mem = (Data.init inp : Data (R_pipe + 8)).mem ∧
          y.regs ⟨R_pipe, by omega⟩ = 0 ∧
          y.regs ⟨R_pipe + 1, by omega⟩ = posPart ∧
          y.regs ⟨R_pipe + 2, by omega⟩ = negPart := hcalc
      obtain ⟨nTot, hexec_tot, htot_le⟩ :=
        executes_wrapGuardAuxProg_sub (T_post := 5) (ans := ans) p_pipe _ postCode inp hf1
          hcalc' hexec_pipe
          (fun z hz_res hz_a1 hz_a2 ↦ by
            let sumV := maxCSPVal k cInst.inst + negPart
            let z1 := z.set ⟨R_pipe + 7, by omega⟩ sumV
            have e1 : ExecWithin w
                (.op (.bin .add ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 3, by omega⟩
                  ⟨R_pipe + 2, by omega⟩)) z z1 1 :=
              exec_bin' .add _ _ _ z sumV (by simp [BinOp.eval, hz_res, hz_a2, sumV])
                (hfit_mult.of_le hsum_fit)
            have hz1_7 : z1.regs ⟨R_pipe + 7, by omega⟩ = sumV := by simp [z1]
            have hz1_1 : z1.regs ⟨R_pipe + 1, by omega⟩ = posPart := by
              rw [Data.set_regs, Function.update_of_ne (fun e ↦ by
                have := congrArg Fin.val e; dsimp at this; omega)]
              exact hz_a1
            by_cases hlt_p : sumV < posPart
            · have hc : Cond.Holds (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩) z1 := by
                rw [Cond.holds_lt, hz1_7, hz1_1]; exact hlt_p
              let u := z1.set ⟨R_pipe + 4, by omega⟩ 0
              have hans0 : ans = 0 :=
                ite_eq_right (fun hclq ↦ Nat.not_le_of_gt hlt_p (hpos_iff.mpr hclq))
              exact ⟨u,
                ExecWithin.mono
                  (ExecWithin.seq e1 ⟨1 + 1, le_rfl, .branch_pos hc (Exec.const (fits_zero w))⟩)
                  (by decide),
                by simp [u, hans0]⟩
            · have hc : ¬Cond.Holds (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩) z1 := by
                rw [Cond.holds_lt, hz1_7, hz1_1]; exact hlt_p
              let u := z1.set ⟨R_pipe + 4, by omega⟩ 1
              have hans1 : ans = 1 :=
                ite_eq_left (hpos_iff.mp (Nat.le_of_not_lt hlt_p))
              exact ⟨u,
                ExecWithin.mono
                  (ExecWithin.seq e1 ⟨1 + 2, le_rfl, .branch_neg hc (Exec.const hf1)⟩)
                  (by decide),
                by simp [u, hans1]⟩)
      have hbnd1 : bnd ≤ C_bnd * ((k * x.n) ^ 2 + 15) := min_le_left _ _
      refine ⟨ans, nTot, hexec_tot, ?_, by dsimp [ans]; split_ifs <;> decide,
        by dsimp [ans]; split_ifs with h <;> simp [h]⟩
      dsimp only [timeFn, bnd, cInst, C_bnd, W, r₀] at htot_le hpipe_le hbnd1 hns_le ⊢
      rw [ite_eq_right hn0]
      omega
  · -- Asymptotic `O(n^γ)` bound (`1 ≤ x.n`, `2 ≤ γ`):
    have hn0 : x.n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    dsimp only [timeFn]; rw [ite_eq_right hn0]
    let cInst := deg2CSPSetInstance idx₀ σ hσ_deg x
    have hw_sub : logWidth kW_s cInst.inst.scale ≤ w := by
      calc logWidth kW_s cInst.inst.scale
          ≤ logWidth (max kW_s 3) cInst.inst.scale := logWidth_mono (le_max_left _ _) le_rfl
        _ ≤ logWidth (max kW_s 3) (C_scale * (k * x.n + 3) ^ 2) :=
            logWidth_mono le_rfl (hscale_le x hn)
        _ ≤ logWidth (max kW_s 3 * (Nat.log 2 C_scale + 2)) ((k * x.n + 3) ^ 2) :=
            logWidth_const_mul_le _ _ _
        _ ≤ logWidth kW_sub (k * x.n + 3) := logWidth_pow_le _ _ 2 (by decide)
        _ ≤ logWidth kW (k * x.n + 3) := logWidth_mono (le_max_right _ _) le_rfl
        _ ≤ w := hw
    have hb0 := hb_s cInst w (Nat.mul_pos (by omega) hn) hw_sub
    have hxn1 : (1 : ℝ) ≤ (x.n : ℝ) := by exact_mod_cast hn
    have hxn2_le_γ : ((x.n ^ 2 : ℕ) : ℝ) ≤ (x.n : ℝ) ^ γ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hxn1 hγ
    have hsub_scale : (time_s cInst w : ℝ) ≤
        ((K_s * max C_kγ 1 : ℕ) : ℝ) * (x.n : ℝ) ^ γ := by
      refine hb0.trans ?_
      change (K_s : ℝ) * ((k * x.n : ℕ) : ℝ) ^ γ ≤ _
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg x.n)]
      have hk_le : (k : ℝ) ^ γ ≤ ((max C_kγ 1 : ℕ) : ℝ) :=
        hCkγ.le.trans (by exact_mod_cast le_max_left C_kγ 1)
      have hxn_nn : 0 ≤ (x.n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg x.n) γ
      push_cast
      calc (K_s : ℝ) * ((k : ℝ) ^ γ * (x.n : ℝ) ^ γ)
          = (K_s : ℝ) * (k : ℝ) ^ γ * (x.n : ℝ) ^ γ := by ring
        _ ≤ (K_s : ℝ) * max (C_kγ : ℝ) 1 * (x.n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by simpa using hk_le) (Nat.cast_nonneg K_s)) hxn_nn
    have hovh_nat : 35 + R_pipe + 8 + ((60 + 2 * W) * ((k * x.n) ^ 2 + 1) +
        6 * (C_bnd * ((k * x.n) ^ 2 + 15)) + R_pipe + 16) + 5 ≤ C_ovh * x.n ^ 2 := by
      have h1 : 1 ≤ x.n ^ 2 := Nat.one_le_pow 2 x.n hn
      have hkn2 : (k * x.n) ^ 2 = k ^ 2 * x.n ^ 2 := Nat.mul_pow k x.n 2
      rw [hkn2]
      have hdist : ((60 + 2 * W) * k ^ 2 + 6 * C_bnd * k ^ 2 +
          (70 + 2 * R_pipe + (60 + 2 * W) + 6 * C_bnd * 15)) * x.n ^ 2 ≤ C_ovh * x.n ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [C_ovh]; ring_nf; omega)
      have h1_c : 70 + 2 * R_pipe + (60 + 2 * W) + 6 * C_bnd * 15 ≤
          (70 + 2 * R_pipe + (60 + 2 * W) + 6 * C_bnd * 15) * x.n ^ 2 :=
        Nat.le_mul_of_pos_right _ h1
      have hexp : (60 + 2 * W) * (k ^ 2 * x.n ^ 2 + 1) + 6 * (C_bnd * (k ^ 2 * x.n ^ 2 + 15)) =
          ((60 + 2 * W) * k ^ 2 + 6 * C_bnd * k ^ 2) * x.n ^ 2 +
            ((60 + 2 * W) + 6 * C_bnd * 15) := by ring
      have hcomb : ((60 + 2 * W) * k ^ 2 + 6 * C_bnd * k ^ 2) * x.n ^ 2 +
          (70 + 2 * R_pipe + (60 + 2 * W) + 6 * C_bnd * 15) * x.n ^ 2 =
          ((60 + 2 * W) * k ^ 2 + 6 * C_bnd * k ^ 2 +
            (70 + 2 * R_pipe + (60 + 2 * W) + 6 * C_bnd * 15)) * x.n ^ 2 := by ring
      omega
    have hovh_real : ((35 + R_pipe + 8 + ((60 + 2 * W) * ((k * x.n) ^ 2 + 1) +
        6 * (C_bnd * ((k * x.n) ^ 2 + 15)) + R_pipe + 16) + 5 : ℕ) : ℝ) ≤
        (C_ovh : ℝ) * (x.n : ℝ) ^ γ := by
      have hcast : ((35 + R_pipe + 8 + ((60 + 2 * W) * ((k * x.n) ^ 2 + 1) +
          6 * (C_bnd * ((k * x.n) ^ 2 + 15)) + R_pipe + 16) + 5 : ℕ) : ℝ) ≤
          (C_ovh : ℝ) * ((x.n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hovh_nat
      exact hcast.trans (mul_le_mul_of_nonneg_left hxn2_le_γ (Nat.cast_nonneg C_ovh))
    dsimp only [K_tot]
    push_cast at hovh_real hsub_scale ⊢
    linarith

/-- Theorem 4.2 Part 1 (`article.tex:467–468, 487–489`, set-instance `maxCSP_k(F)`): if
`familyDegree F = 2`, `2 < k`, and `PartiteHypercliqueConjecture 2 k` holds, then for every `ε > 0`,
`maxCSP_k(F)` cannot be solved in `O(n^{\omega k / 3 - \varepsilon})` Word-RAM time even on
duplicate-free set instances. -/
theorem not_maxCSPSetAtRate_deg2 {F : ConstraintFamily} {k : ℕ}
    (hdeg : familyDegree F = 2) (hk : 2 < k)
    (hHyp : PartiteHypercliqueConjecture 2 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MaxCSPSetAtRate F k (matMulOmega * (k : ℝ) / 3 - ε) := by
  intro ε hε hsolv
  by_cases hlt2 : matMulOmega * (k : ℝ) / 3 - ε < 2
  · exact not_maxCSPSetAtRate_deg2_of_lt_two hdeg hk hlt2 hsolv
  · have hge2 : (2 : ℝ) ≤ matMulOmega * (k : ℝ) / 3 - ε := le_of_not_gt hlt2
    have hReg := regularPartiteHypercliqueAtRate_two_of_maxCSPSetAtRate hdeg hk hge2 hsolv
    have hRegHyp := (partiteHypercliqueConjecture_iff_regular (by decide) hk).mp hHyp
    exact hRegHyp ε hε (by simpa using hReg)

/-- Theorem 4.2 Part 1 (`article.tex:467–468`, general `maxCSP_k(F)`): under
`PartiteHypercliqueConjecture 2 k`, `maxCSP_k(F)` (`familyDegree F = 2`, `2 < k`) cannot be solved
in `O(n^{\omega k / 3 - \varepsilon})` Word-RAM time. -/
theorem not_maxCSPAtRate_deg2 {F : ConstraintFamily} {k : ℕ}
    (hdeg : familyDegree F = 2) (hk : 2 < k)
    (hHyp : PartiteHypercliqueConjecture 2 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MaxCSPAtRate F k (matMulOmega * (k : ℝ) / 3 - ε) :=
  fun ε hε h ↦ not_maxCSPSetAtRate_deg2 hdeg hk hHyp ε hε h.toSetAtRate

/-- Theorem 4.2 Part 1 (`article.tex:467–468, 484–489`, set-instance `minCSP_k(F)`): under
`PartiteHypercliqueConjecture 2 k`, `minCSP_k(F)` (`familyDegree F = 2`, `2 < k`) cannot be solved
in `O(n^{\omega k / 3 - \varepsilon})` Word-RAM time even on duplicate-free set instances. -/
theorem not_minCSPSetAtRate_deg2 {F : ConstraintFamily} {k : ℕ}
    (hdeg : familyDegree F = 2) (hk : 2 < k)
    (hHyp : PartiteHypercliqueConjecture 2 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MinCSPSetAtRate F k (matMulOmega * (k : ℝ) / 3 - ε) := by
  intro ε hε hsolv
  have hdeg_neg : familyDegree (negConstraintFamily F) = 2 := by
    rw [familyDegree_negConstraintFamily, hdeg]
  by_cases hlt1 : matMulOmega * (k : ℝ) / 3 - ε < 1
  · have hmin1 : MinCSPSetAtRate F k 1 := hsolv.mono hlt1.le
    have hmax1 : MaxCSPSetAtRate (negConstraintFamily F) k 1 :=
      (maxCSPSetAtRate_neg_iff_minCSPSetAtRate (by norm_num)).mpr hmin1
    exact not_maxCSPSetAtRate_deg2_of_lt_two hdeg_neg hk (by norm_num : (1 : ℝ) < 2) hmax1
  · have hnn : 0 ≤ matMulOmega * (k : ℝ) / 3 - ε := by linarith
    have hmax := (maxCSPSetAtRate_neg_iff_minCSPSetAtRate hnn).mpr hsolv
    exact not_maxCSPSetAtRate_deg2 hdeg_neg hk hHyp ε hε hmax

/-- Theorem 4.2 Part 1 (`article.tex:467–468`, general `minCSP_k(F)`): under
`PartiteHypercliqueConjecture 2 k`, `minCSP_k(F)` (`familyDegree F = 2`, `2 < k`) cannot be solved
in `O(n^{\omega k / 3 - \varepsilon})` Word-RAM time. -/
theorem not_minCSPAtRate_deg2 {F : ConstraintFamily} {k : ℕ}
    (hdeg : familyDegree F = 2) (hk : 2 < k)
    (hHyp : PartiteHypercliqueConjecture 2 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MinCSPAtRate F k (matMulOmega * (k : ℝ) / 3 - ε) :=
  fun ε hε h ↦ not_minCSPSetAtRate_deg2 hdeg hk hHyp ε hε h.toSetAtRate

end Papers.arxiv_2505_17314

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.CircuitPrimitives

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Multi-Controlled Gate Synthesis and Theorem `thm:gstwo`

This module builds on `Papers.arxiv_2508_14674.CircuitPrimitives` to prove Barenco et al.
Lemmas 7.2–7.3, ancilla-free multi-controlled `SU_2(ℛ_8)` gates, ancilla-free `{X, CX}`
basis-state permutations, ancilla-free two-level `G_T, G_H, G_X` operators on `m ≥ 2` qubits,
and Section 3, Theorem `thm:gstwo` (Giles & Selinger) for `arXiv:2508.14674`.

## Main definitions

* `Papers.arxiv_2508_14674.permMat`: permutation matrix `|x⟩ ↦ |σ x⟩` on `N`-qubit bitstrings.

## Main results

* `hasCircuitOver_ctrlOp_X_oneDirty`: Barenco Lemma 7.3 (`C^S(X)` with one dirty ancilla).
* `hasCircuitOver_ctrlOp_GT`, `hasCircuitOver_ctrlOp_GH`, `hasCircuitOver_ctrlOp_GX`:
  ancilla-free multi-controlled `SU_2(ℛ_8)` operators.
* `hasExactRepWithAncillas_zero_twoLevel_GT`, `hasExactRepWithAncillas_zero_twoLevel_GH`,
  `hasExactRepWithAncillas_zero_twoLevel_GX`: ancilla-free two-level `SU_2(ℛ_8)` operators on
  `m ≥ 2` qubits over `𝒢_8`.
* `thm_gstwo_oneLevel_zeta`, `thm_gstwo_twoLevel_X`, `thm_gstwo_twoLevel_H`: Section 3,
  Theorem `thm:gstwo` (Giles & Selinger).
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix Cslib.Quantum

/-! ### Barenco Lemmas 7.2 & 7.3 (`C^j(X)` with dirty ancillas) -/

/-- Barenco Lemma 7.2: `C^S(X; t)` with `|S| ≥ 2` and `|D| ≥ |S| - 2` dirty ancillas has a
circuit over `𝒢_8`. -/
theorem hasCircuitOver_ctrlOp_X_manyDirty {N : ℕ} :
    ∀ (k : ℕ) (S D : Finset (Fin N)) (t : Fin N),
      S.card = k → 2 ≤ k → t ∉ S → Disjoint S D → t ∉ D → k - 2 ≤ D.card →
      HasCircuitOver 8 N (ctrlOp S t matBoolX)
  | 0, _, _, _, _, hk, _, _, _, _ => by omega
  | 1, _, _, _, _, hk, _, _, _, _ => by omega
  | 2, S, _, t, hcard, _, htS, _, _, _ => by
    obtain ⟨c₁, c₂, h12, rfl⟩ := Finset.card_eq_two.mp hcard
    have h1t : c₁ ≠ t := fun h => htS (by simp [h])
    have h2t : c₂ ≠ t := fun h => htS (by simp [h])
    exact hasCircuitOver_toffoli h12 h1t h2t
  | k + 3, S, D, t, hcard, _, htS, hdisj, htD, hDcard => by
    have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
    have hDpos : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hcS⟩ := hSpos
    obtain ⟨d, hdD⟩ := hDpos
    let S' := S.erase c
    let D' := D.erase d
    have hS'card : S'.card = k + 2 := by rw [Finset.card_erase_of_mem hcS, hcard]; omega
    have hD'card : k ≤ D'.card := by rw [Finset.card_erase_of_mem hdD]; omega
    have hdS : d ∉ S := Finset.disjoint_right.mp hdisj hdD
    have hdS' : d ∉ S' := fun h => hdS (Finset.mem_of_mem_erase h)
    have hdisj' : Disjoint S' D' := hdisj.mono (Finset.erase_subset c S) (Finset.erase_subset d D)
    have hdD' : d ∉ D' := Finset.notMem_erase d D
    have hQ1 : HasCircuitOver 8 N (ctrlOp S' d matBoolX) :=
      hasCircuitOver_ctrlOp_X_manyDirty (k + 2) S' D' d hS'card (by omega) hdS' hdisj' hdD' hD'card
    have hdc : d ≠ c := fun h => hdS (h ▸ hcS)
    have hdt : d ≠ t := fun h => htD (h ▸ hdD)
    have hct : c ≠ t := fun h => htS (h ▸ hcS)
    have hQ2 : HasCircuitOver 8 N (ctrlOp (insert d {c}) t matBoolX) :=
      hasCircuitOver_toffoli hdc hdt hct
    have hstep := barenco_four_step (S₁ := S') (S₂ := {c}) (t := t) (d := d)
      (fun h => htS (Finset.mem_of_mem_erase h)) (by simpa using hct.symm) hdt hdS'
      (by simpa using hdc) matBoolX_mul_self
    have hunion : S' ∪ {c} = S := by
      ext x; simp [S', hcS]
    rw [hunion] at hstep
    rw [← hstep]
    exact ((hQ2.mul hQ1).mul hQ2).mul hQ1

/-- Barenco Lemma 7.3: `C^S(X; t)` with `1` dirty ancilla `d ∉ insert t S` has a circuit over
`𝒢_8` for every control set `S` (any cardinality `|S| ≥ 0`). -/
theorem hasCircuitOver_ctrlOp_X_oneDirty {N : ℕ} {S : Finset (Fin N)} {t d : Fin N}
    (htS : t ∉ S) (hdt : d ≠ t) (hdS : d ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolX) := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; exact hasCircuitOver_X 8 t
  · by_cases h1 : S.card = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      exact hasCircuitOver_CX 8 (by simpa [eq_comm] using htS)
    · by_cases h2 : S.card = 2
      · obtain ⟨c₁, c₂, h12, rfl⟩ := Finset.card_eq_two.mp h2
        exact hasCircuitOver_toffoli h12 (fun h => htS (by simp [h])) (fun h => htS (by simp [h]))
      · -- `|S| ≥ 3`: split `S = S₁ ∪ S₂` with `|S₁| = |S| / 2 + 1 ≥ 2` and `|S₂| ≥ 1`.
        have h3 : 3 ≤ S.card := by omega
        let j₁ : ℕ := S.card / 2 + 1
        have hj₁_le : j₁ ≤ S.card := by omega
        obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hj₁_le
        let S₂ := S \ S₁
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
        have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
        have hS₂_card : S₂.card = S.card - j₁ := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub, hS₁_card]
        -- `Q₁ = ctrlOp S₁ d X` uses `D₁ = insert t S₂` (`|D₁| = |S₂| + 1 ≥ j₁ - 2`).
        let D₁ := insert t S₂
        have htS₂ : t ∉ S₂ := fun h => htS (Finset.mem_sdiff.mp h).1
        have htS₁ : t ∉ S₁ := fun h => htS (hS₁_sub h)
        have hdS₁ : d ∉ S₁ := fun h => hdS (hS₁_sub h)
        have hdS₂ : d ∉ S₂ := fun h => hdS (Finset.mem_sdiff.mp h).1
        have hD₁_card : D₁.card = S₂.card + 1 := Finset.card_insert_of_notMem htS₂
        have hdisj1 : Disjoint S₁ D₁ := Finset.disjoint_insert_right.mpr ⟨htS₁, hdisj⟩
        have hdD₁ : d ∉ D₁ := by simp [D₁, hdt, hdS₂]
        have hQ1 : HasCircuitOver 8 N (ctrlOp S₁ d matBoolX) :=
          hasCircuitOver_ctrlOp_X_manyDirty j₁ S₁ D₁ d hS₁_card (by omega) hdS₁ hdisj1 hdD₁
            (by omega)
        -- `Q₂ = ctrlOp (insert d S₂) t X` uses `D₂ = S₁` (`|D₂| = j₁ ≥ |insert d S₂| - 2`).
        have hS₂'_card : (insert d S₂).card = S₂.card + 1 := Finset.card_insert_of_notMem hdS₂
        have htS₂' : t ∉ insert d S₂ := by simp [hdt.symm, htS₂]
        have hdisj2 : Disjoint (insert d S₂) S₁ :=
          Finset.disjoint_insert_left.mpr ⟨hdS₁, hdisj.symm⟩
        have hQ2 : HasCircuitOver 8 N (ctrlOp (insert d S₂) t matBoolX) :=
          hasCircuitOver_ctrlOp_X_manyDirty (S₂.card + 1) (insert d S₂) S₁ t hS₂'_card (by omega)
            htS₂' hdisj2 htS₁ (by omega)
        have hstep := barenco_four_step htS₁ htS₂ hdt hdS₁ hdS₂ matBoolX_mul_self
        rw [hunion] at hstep
        rw [← hstep]
        exact ((hQ2.mul hQ1).mul hQ2).mul hQ1

/-! ### Ancilla-free multi-controlled `SU_2(ℛ_8)` gates (`C^k(iZ), C^k(iX), C^k(iH), C^k(G_T, G_H,
  G_X)`) -/

/-- Commutator identity: `[C^{c₁}(G_T; t), C^{S'}(X; t)] = C^{insert c₁ S'}(iZ; t)`. -/
private theorem ctrlOp_comm_GT_X {N : ℕ} {S' : Finset (Fin N)} {c₁ t : Fin N}
    (ht1 : c₁ ≠ t) (htS' : t ∉ S') :
    ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX *
      (ctrlOp {c₁} t matBoolGT)ᴴ * ctrlOp S' t matBoolX =
      ctrlOp (insert c₁ S') t matBoolIZ := by
  have ht_c1 : t ∉ ({c₁} : Finset (Fin N)) := by simpa using ht1.symm
  rw [ctrlOp_conjTranspose ht_c1]
  have hGT_unit : matBoolGT * matBoolGTᴴ = 1 := by
    have hzz : zeta 8 * (starRingEnd ℂ) (zeta 8) = 1 := by
      rw [← RCLike.star_def, mul_comm]; exact star_zeta_eight_mul
    have hzz' : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
      rw [← RCLike.star_def]; exact star_zeta_eight_mul
    ext a b; cases a <;> cases b <;>
      simp [matBoolGT_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz, hzz']
  ext y x
  rw [show ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX * ctrlOp {c₁} t matBoolGTᴴ *
      ctrlOp S' t matBoolX =
      (ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX) *
      (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) by simp only [mul_assoc]]
  rw [Matrix.mul_apply, ctrlOp_apply]
  by_cases hoff : ∀ i, i ≠ t → y i = x i
  · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    have hsum : ∑ z : Fin N → Bool,
        (ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX) y z *
        (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) z x =
        ∑ b : Bool,
        (ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX) y (Function.update x t b) *
        (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) (Function.update x t b) x := by
      have hne_upd : Function.update x t false ≠ Function.update x t true := fun h => by
        have := congrFun h t; simp at this
      rw [← Finset.sum_subset (Finset.subset_univ
          ({Function.update x t false, Function.update x t true} : Finset _))]
      · rw [Finset.sum_pair hne_upd, Fintype.sum_bool, add_comm]
      · intro z _ hz
        have hnot : ¬ ∀ i, i ≠ t → z i = x i := by
          intro hall
          have hzeq : z = Function.update x t (z t) := by
            funext i; by_cases hit : i = t
            · rw [hit, Function.update_self]
            · rw [Function.update_of_ne hit]; exact hall i hit
          cases hb : z t <;> rw [hb] at hzeq <;> exact hz (by simp [hzeq])
        have hzr : (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) z x = 0 := by
          rw [ctrlOp_mul_gen ht_c1 htS', ite_eq_right_iff.mpr fun h => absurd h hnot]
        rw [hzr, mul_zero]
    rw [hsum]
    have hterm : ∀ b : Bool,
        (ctrlOp {c₁} t matBoolGT * ctrlOp S' t matBoolX) y (Function.update x t b) *
        (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) (Function.update x t b) x =
        ((if x c₁ = true then matBoolGT else 1) * (if ∀ c ∈ S', x c = true then matBoolX else 1))
          (y t) b *
        ((if x c₁ = true then matBoolGTᴴ else 1) * (if ∀ c ∈ S', x c = true then matBoolX else 1))
          b (x t) := fun b => by
      rw [ctrlOp_mul_gen ht_c1 htS', ctrlOp_mul_gen ht_c1 htS']
      have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
        rw [Function.update_of_ne hi]; exact hoff i hi
      have hx : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
        Function.update_of_ne hi b x
      have hS' : (∀ c ∈ S', Function.update x t b c = true) ↔ (∀ c ∈ S', x c = true) :=
        forall₂_congr fun c hc => by
          rw [Function.update_of_ne (show c ≠ t from fun h => htS' (h ▸ hc))]
      rw [ite_eq_left_iff.mpr fun h => absurd hy h, ite_eq_left_iff.mpr fun h => absurd hx h]
      simp only [hS', Finset.mem_singleton, forall_eq, Function.update_of_ne ht1,
        Function.update_self]
    simp_rw [hterm, ← Matrix.mul_apply]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    by_cases hc1 : x c₁ = true
    · by_cases hS' : ∀ c ∈ S', x c = true
      · simp only [hc1, true_and, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hS' h,
          ite_eq_left_iff.mpr fun h => absurd hS' h]
        rw [show matBoolGT * matBoolX * (matBoolGTᴴ * matBoolX) = matBoolIZ by
          rw [← mul_assoc, matBoolGT_comm_X]]
      · simp only [hc1, true_and, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h => absurd h hS',
          ite_eq_right_iff.mpr fun h => absurd h hS']
        simp only [mul_one, hGT_unit, Matrix.one_apply]
    · by_cases hS' : ∀ c ∈ S', x c = true
      · simp only [hc1, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hS' h]
        simp only [one_mul, matBoolX_mul_self, Matrix.one_apply]
      · simp only [hc1, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h => absurd h hS']
        simp only [mul_one, Matrix.one_apply]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i, i ≠ t → y i = z i
    · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
      have hzr : (ctrlOp {c₁} t matBoolGTᴴ * ctrlOp S' t matBoolX) z x = 0 := by
        rw [ctrlOp_mul_gen ht_c1 htS', ite_eq_right_iff.mpr fun h => absurd h h2]
      rw [hzr, mul_zero]
    · rw [ctrlOp_mul_gen ht_c1 htS', ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]

/-- Ancilla-free multi-controlled `C^S(iZ; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_iZ {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolIZ) := by
  by_cases h1 : S.card = 1
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
    have hct : c ≠ t := fun h => htS (by simp [h])
    rw [← matBoolGT_sq, ← ctrlOp_mul htS]
    exact (hasCircuitOver_C1_GT hct).mul (hasCircuitOver_C1_GT hct)
  · obtain ⟨c₁, hc₁S⟩ := hSne
    let S' := S.erase c₁
    have h1t : c₁ ≠ t := fun h => htS (h ▸ hc₁S)
    have htS' : t ∉ S' := fun h => htS (Finset.mem_of_mem_erase h)
    have hc₁S' : c₁ ∉ S' := Finset.notMem_erase c₁ S
    have hX : HasCircuitOver 8 N (ctrlOp S' t matBoolX) :=
      hasCircuitOver_ctrlOp_X_oneDirty htS' h1t hc₁S'
    have hGT : HasCircuitOver 8 N (ctrlOp {c₁} t matBoolGT) := hasCircuitOver_C1_GT h1t
    have heq := ctrlOp_comm_GT_X h1t htS'
    rw [Finset.insert_erase hc₁S] at heq
    rw [← heq]
    exact ((hGT.mul hX).mul (hGT.conjTranspose (by norm_num))).mul hX

/-- Ancilla-free multi-controlled `C^S(iX; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_iX {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolIX) := by
  have heq : ctrlOp ∅ t matBoolH * ctrlOp S t matBoolIZ * (ctrlOp ∅ t matBoolH)ᴴ =
      ctrlOp S t matBoolIX := by
    rw [ctrlOp_conjTranspose (Finset.notMem_empty t),
      ctrlOp_conj_empty htS (by rw [matBoolH_conjTranspose]; exact matBoolH_mul_self),
      matBoolH_conjTranspose, matBoolH_IZ_H]
  rw [← heq]
  exact (hasCircuitOver_H 8 t).conj (by norm_num) (hasCircuitOver_ctrlOp_iZ hSne htS)

/-- Ancilla-free multi-controlled `C^S(iH; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_iH {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolIH) := by
  have heq : ctrlOp ∅ t matBoolA * ctrlOp S t matBoolIZ * (ctrlOp ∅ t matBoolA)ᴴ =
      ctrlOp S t matBoolIH := by
    rw [ctrlOp_conjTranspose (Finset.notMem_empty t), ctrlOp_conj_empty htS matBoolA_unitary,
      matBoolA_IZ_A]
  rw [← heq]
  exact (hasCircuitOver_A t).conj (by norm_num) (hasCircuitOver_ctrlOp_iZ hSne htS)

/-- Ancilla-free multi-controlled `C^S(G_T; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_GT {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolGT) := by
  have hT_unit : (matBoolT 8)ᴴ * matBoolT 8 = 1 := by
    have hzz' : (starRingEnd ℂ) (zeta 8) * zeta 8 = 1 := by
      rw [← RCLike.star_def]; exact star_zeta_eight_mul
    ext a b; cases a <;> cases b <;>
      simp [matBoolT_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hzz']
  have hIX_unit : matBoolIX * matBoolIXᴴ = 1 := by
    ext a b; cases a <;> cases b <;>
      simp [matBoolIX_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have heq : (ctrlOp ∅ t (matBoolT 8))ᴴ * ctrlOp S t matBoolIX *
      ctrlOp ∅ t (matBoolT 8) * (ctrlOp S t matBoolIX)ᴴ = ctrlOp S t matBoolGT := by
    rw [ctrlOp_conjTranspose (Finset.notMem_empty t), ctrlOp_conjTranspose htS]
    ext y x
    rw [show ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp S t matBoolIX * ctrlOp ∅ t (matBoolT 8) *
        ctrlOp S t matBoolIXᴴ =
        (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp S t matBoolIX) *
        (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) by simp only [mul_assoc]]
    rw [Matrix.mul_apply, ctrlOp_apply]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      have hsum : ∑ z : Fin N → Bool,
          (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp S t matBoolIX) y z *
          (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) z x =
          ∑ b : Bool,
          (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp S t matBoolIX) y (Function.update x t b) *
          (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) (Function.update x t b) x := by
        have hne_upd : Function.update x t false ≠ Function.update x t true := fun h => by
          have := congrFun h t; simp at this
        rw [← Finset.sum_subset (Finset.subset_univ
            ({Function.update x t false, Function.update x t true} : Finset _))]
        · rw [Finset.sum_pair hne_upd, Fintype.sum_bool, add_comm]
        · intro z _ hz
          have hnot : ¬ ∀ i, i ≠ t → z i = x i := by
            intro hall
            have hzeq : z = Function.update x t (z t) := by
              funext i; by_cases hit : i = t
              · rw [hit, Function.update_self]
              · rw [Function.update_of_ne hit]; exact hall i hit
            cases hb : z t <;> rw [hb] at hzeq <;> exact hz (by simp [hzeq])
          have hzr : (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) z x = 0 := by
            rw [ctrlOp_mul_gen (Finset.notMem_empty t) htS,
              ite_eq_right_iff.mpr fun h => absurd h hnot]
          rw [hzr, mul_zero]
      rw [hsum]
      have hterm : ∀ b : Bool,
          (ctrlOp ∅ t (matBoolT 8)ᴴ * ctrlOp S t matBoolIX) y (Function.update x t b) *
          (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) (Function.update x t b) x =
          ((matBoolT 8)ᴴ * (if ∀ c ∈ S, x c = true then matBoolIX else 1)) (y t) b *
          (matBoolT 8 * (if ∀ c ∈ S, x c = true then matBoolIXᴴ else 1)) b (x t) := fun b => by
        rw [ctrlOp_mul_gen (Finset.notMem_empty t) htS,
          ctrlOp_mul_gen (Finset.notMem_empty t) htS]
        have hy : ∀ i, i ≠ t → y i = Function.update x t b i := fun i hi => by
          rw [Function.update_of_ne hi]; exact hoff i hi
        have hx : ∀ i, i ≠ t → Function.update x t b i = x i := fun i hi =>
          Function.update_of_ne hi b x
        have hS : (∀ c ∈ S, Function.update x t b c = true) ↔ (∀ c ∈ S, x c = true) :=
          forall₂_congr fun c hc => by
            rw [Function.update_of_ne (show c ≠ t from fun h => htS (h ▸ hc))]
        rw [ite_eq_left_iff.mpr fun h => absurd hy h,
          ite_eq_left_iff.mpr fun h => absurd hx h]
        simp [hS, Function.update_self]
      simp_rw [hterm, ← Matrix.mul_apply]
      by_cases hctrl : ∀ c ∈ S, x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hctrl h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h]
        rw [show (matBoolT 8)ᴴ * matBoolIX * (matBoolT 8 * matBoolIXᴴ) = matBoolGT by
          rw [← mul_assoc, matBoolT8_comm_IX]]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hctrl,
          ite_eq_right_iff.mpr fun h => absurd h hctrl,
          ite_eq_right_iff.mpr fun h => absurd h hctrl]
        simp only [mul_one, hT_unit, Matrix.one_apply]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ t → y i = z i
      · have h2 : ¬ ∀ i, i ≠ t → z i = x i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
        have hzr : (ctrlOp ∅ t (matBoolT 8) * ctrlOp S t matBoolIXᴴ) z x = 0 := by
          rw [ctrlOp_mul_gen (Finset.notMem_empty t) htS,
            ite_eq_right_iff.mpr fun h => absurd h h2]
        rw [hzr, mul_zero]
      · rw [ctrlOp_mul_gen (Finset.notMem_empty t) htS,
          ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
  rw [← heq]
  have hT := hasCircuitOver_T (n := 8) (by norm_num) t
  have hIX := hasCircuitOver_ctrlOp_iX hSne htS
  exact (((hT.conjTranspose (by norm_num)).mul hIX).mul hT).mul (hIX.conjTranspose (by norm_num))

/-- Ancilla-free multi-controlled `C^S(G_H; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_GH {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolGH) := by
  rw [← matBoolIZ_cube_mul_IH, ← ctrlOp_mul htS, ← ctrlOp_pow htS]
  exact ((hasCircuitOver_ctrlOp_iZ hSne htS).pow 3).mul (hasCircuitOver_ctrlOp_iH hSne htS)

/-- Ancilla-free multi-controlled `C^S(G_X; t)` over `𝒢_8` for any nonempty `S` with `t ∉ S`. -/
theorem hasCircuitOver_ctrlOp_GX {N : ℕ} {S : Finset (Fin N)} {t : Fin N}
    (hSne : S.Nonempty) (htS : t ∉ S) :
    HasCircuitOver 8 N (ctrlOp S t matBoolGX) := by
  rw [← matBoolIZ_cube_mul_IX, ← ctrlOp_mul htS, ← ctrlOp_pow htS]
  exact ((hasCircuitOver_ctrlOp_iZ hSne htS).pow 3).mul (hasCircuitOver_ctrlOp_iX hSne htS)

/-! ### Ancilla-free `{X, CX}` basis-state permutation circuits -/

/-- Permutation matrix `|x⟩ ↦ |σ x⟩` on `N`-qubit bitstrings. -/
def permMat {N : ℕ} (σ : Equiv.Perm (Fin N → Bool)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x => if y = σ x then 1 else 0

private theorem permMat_apply {N : ℕ} (σ : Equiv.Perm (Fin N → Bool)) (y x : Fin N → Bool) :
    permMat σ y x = if y = σ x then 1 else 0 := rfl

private theorem permMat_refl {N : ℕ} :
    permMat (Equiv.refl (Fin N → Bool)) = 1 := by
  ext y x; rw [permMat_apply, Matrix.one_apply, Equiv.refl_apply]

private theorem permMat_mul {N : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin N → Bool)) :
    permMat σ₁ * permMat σ₂ = permMat (σ₂.trans σ₁) := by
  ext y x
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ₂ x)]
  · simp only [permMat_apply, Equiv.trans_apply, ↓reduceIte, mul_one]; congr 1
  · intro z _ hz; simp [permMat_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMat_conjTranspose {N : ℕ} (σ : Equiv.Perm (Fin N → Bool)) :
    (permMat σ)ᴴ = permMat σ.symm := by
  ext y x
  rw [Matrix.conjTranspose_apply, permMat_apply, permMat_apply]
  have hiff : (x = σ y) ↔ y = σ.symm x := by
    constructor
    · intro h; rw [h, σ.symm_apply_apply]
    · intro h; rw [h, σ.apply_symm_apply]
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

private theorem permMat_conj_apply {N : ℕ} (σ : Equiv.Perm (Fin N → Bool))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (y x : Fin N → Bool) :
    ((permMat σ)ᴴ * A * permMat σ) y x = A (σ y) (σ x) := by
  rw [permMat_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [permMat_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ y)]
    · simp
    · intro z _ hz
      have hne : y ≠ σ.symm z := fun h => hz (by rw [h, σ.apply_symm_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; simp [permMat_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-qubit `X` on wire `t` is the permutation flipping bit `t`. -/
private def flipBitPerm {N : ℕ} (t : Fin N) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun x => Function.update x t (!x t)) fun x => by
    funext i; by_cases hi : i = t <;> simp [hi]

private theorem flipBitPerm_apply {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    flipBitPerm t x = Function.update x t (!x t) := rfl

private theorem ctrlOp_X_eq_permMat {N : ℕ} (t : Fin N) :
    ctrlOp ∅ t matBoolX = permMat (flipBitPerm t) := by
  ext y x
  rw [ctrlOp_apply, permMat_apply]
  by_cases hy : y = flipBitPerm t x
  · subst hy
    have hoff : ∀ i, i ≠ t → flipBitPerm t x i = x i := fun i hi => by
      rw [flipBitPerm_apply, Function.update_of_ne hi]
    rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    simp [flipBitPerm_apply, matBoolX_apply]
  · simp only [hy, ↓reduceIte]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      have hne : y t ≠ !x t := fun h => hy (funext fun i => by
        rw [flipBitPerm_apply]
        by_cases hi : i = t
        · rw [hi, h, Function.update_self]
        · rw [Function.update_of_ne hi, hoff i hi])
      simp [matBoolX_apply, hne]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]

/-- `CX(c, t)` is the permutation flipping bit `t` iff `x c = true`. -/
private def cnotPerm {N : ℕ} {c t : Fin N} (hne : c ≠ t) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun x => if x c then Function.update x t (!x t) else x) fun x => by
    by_cases hc : x c = true
    · simp only [hc, ↓reduceIte, Function.update_of_ne hne]
      funext i; by_cases hi : i = t <;> simp [hi]
    · simp [hc]

private theorem cnotPerm_apply {N : ℕ} {c t : Fin N} (hne : c ≠ t) (x : Fin N → Bool) :
    cnotPerm hne x = if x c then Function.update x t (!x t) else x := rfl

private theorem ctrlOp_CX_eq_permMat {N : ℕ} {c t : Fin N} (hne : c ≠ t) :
    ctrlOp {c} t matBoolX = permMat (cnotPerm hne) := by
  ext y x
  rw [ctrlOp_apply, permMat_apply]
  by_cases hy : y = cnotPerm hne x
  · subst hy
    have hoff : ∀ i, i ≠ t → cnotPerm hne x i = x i := fun i hi => by
      rw [cnotPerm_apply]; split_ifs <;> simp [Function.update_of_ne hi]
    rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
    simp only [Finset.mem_singleton, forall_eq, ↓reduceIte]
    by_cases hc : x c = true <;> simp [cnotPerm_apply, hc, matBoolX_apply]
  · simp only [hy, ↓reduceIte]
    by_cases hoff : ∀ i, i ≠ t → y i = x i
    · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      simp only [Finset.mem_singleton, forall_eq]
      by_cases hc : x c = true
      · have hne' : y t ≠ !x t := fun h => hy (funext fun i => by
          rw [cnotPerm_apply]; simp only [hc, ↓reduceIte]
          by_cases hi : i = t
          · rw [hi, h, Function.update_self]
          · rw [Function.update_of_ne hi, hoff i hi])
        simp [hc, matBoolX_apply, hne']
      · have hne' : y t ≠ x t := fun h => hy (funext fun i => by
          rw [cnotPerm_apply]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
          by_cases hi : i = t
          · rw [hi, h]
          · exact hoff i hi)
        simp [hc, hne']
    · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]

/-- Ancilla-free `{X}` circuit mapping any bitstring `x : Fin m → Bool` to `1^m`. -/
theorem hasCircuitOver_perm_single (n : ℕ) {m : ℕ} (x : Fin m → Bool) :
    ∃ σ : Equiv.Perm (Fin m → Bool),
      HasCircuitOver n m (permMat σ) ∧ σ x = fun _ => true := by
  -- Apply `flipBitPerm i` for every `i` in `S = {i | x i = false}`!
  have hgen : ∀ (S : Finset (Fin m)),
      ∃ σ : Equiv.Perm (Fin m → Bool),
        HasCircuitOver n m (permMat σ) ∧
        ∀ i : Fin m, σ x i = if i ∈ S then !x i else x i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨Equiv.refl _, permMat_refl ▸ HasCircuitOver.one n m, fun i => by simp⟩
    | @insert a S ha ih =>
      rcases ih with ⟨σ, hσ, hval⟩
      refine ⟨σ.trans (flipBitPerm a), ?_, fun i => ?_⟩
      · rw [← permMat_mul, ← ctrlOp_X_eq_permMat a]
        exact (hasCircuitOver_X n a).mul hσ
      · simp only [Equiv.trans_apply, flipBitPerm_apply, Finset.mem_insert]
        by_cases hia : i = a
        · subst hia; simp [Function.update_self, hval i, ha]
        · simp [hval i, hia]
  obtain ⟨σ, hσ, hval⟩ := hgen (Finset.univ.filter fun i => x i = false)
  refine ⟨σ, hσ, funext fun i => ?_⟩
  rw [hval i]
  cases hx : x i <;> simp [hx]

/-- Ancilla-free `{X, CX}` circuit mapping any two distinct bitstrings `x ≠ y : Fin m → Bool` to
`(1..1 0_t 1..1, 1^m)` for a chosen coordinate `t : Fin m`. -/
theorem hasCircuitOver_perm_pair (n : ℕ) {m : ℕ} {x y : Fin m → Bool} (hxy : x ≠ y) :
    ∃ (t : Fin m) (σ : Equiv.Perm (Fin m → Bool)),
      HasCircuitOver n m (permMat σ) ∧
      σ x = Function.update (fun _ => true) t false ∧
      σ y = fun _ => true := by
  have hex : ∃ t : Fin m, x t ≠ y t := by
    by_contra hall; push Not at hall; exact hxy (funext hall)
  obtain ⟨t, hxt⟩ := hex
  -- Step 1: ensure `x₁ t = false` and `y₁ t = true` via optional `X(t)`.
  have hstep1 : ∃ σ₁ : Equiv.Perm (Fin m → Bool),
      HasCircuitOver n m (permMat σ₁) ∧ σ₁ x t = false ∧ σ₁ y t = true := by
    cases hx : x t
    · have hy : y t = true := by cases hy' : y t <;> simp_all
      exact ⟨Equiv.refl _, permMat_refl ▸ HasCircuitOver.one n m, hx, hy⟩
    · have hy : y t = false := by cases hy' : y t <;> simp_all
      refine ⟨flipBitPerm t, ?_, by simp [flipBitPerm_apply, hx], by simp [flipBitPerm_apply, hy]⟩
      rw [← ctrlOp_X_eq_permMat t]; exact hasCircuitOver_X n t
  obtain ⟨σ₁, hσ₁, hx₁, hy₁⟩ := hstep1
  -- Step 2: apply `CX(t, j)` for every `j ≠ t` where `σ₁ x j ≠ σ₁ y j`.
  have hstep2 : ∀ (S : Finset (Fin m)), t ∉ S →
      ∃ σ₂ : Equiv.Perm (Fin m → Bool),
        HasCircuitOver n m (permMat σ₂) ∧
        σ₂ (σ₁ x) = σ₁ x ∧
        (∀ i : Fin m, σ₂ (σ₁ y) i = if i ∈ S then !σ₁ y i else σ₁ y i) := by
    intro S htS
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Equiv.refl _, permMat_refl ▸ HasCircuitOver.one n m, rfl, fun i => by simp⟩
    | @insert a S ha ih =>
      have hta : t ≠ a := fun h => htS (by simp [h])
      have htS' : t ∉ S := fun h => htS (Finset.mem_insert_of_mem h)
      rcases ih htS' with ⟨σ₂, hσ₂, hfix, hval⟩
      refine ⟨σ₂.trans (cnotPerm hta), ?_, ?_, fun i => ?_⟩
      · rw [← permMat_mul, ← ctrlOp_CX_eq_permMat hta]
        exact (hasCircuitOver_CX n hta).mul hσ₂
      · simp [Equiv.trans_apply, hfix, cnotPerm_apply, hx₁]
      · simp only [Equiv.trans_apply, cnotPerm_apply, Finset.mem_insert]
        have hyt : σ₂ (σ₁ y) t = true := by rw [hval t]; simp [htS', hy₁]
        simp only [hyt, ↓reduceIte]
        by_cases hia : i = a
        · subst hia; simp [Function.update_self, hval i, ha]
        · simp [hval i, hia]
  let Sdiff := (Finset.univ.erase t).filter fun j => σ₁ x j ≠ σ₁ y j
  obtain ⟨σ₂, hσ₂, hfix2, hval2⟩ := hstep2 Sdiff (by simp [Sdiff])
  -- Now `x₂ := σ₂ (σ₁ x)` and `y₂ := σ₂ (σ₁ y)` agree off `t`, with `x₂ t = false, y₂ t = true`!
  let x₂ := σ₂ (σ₁ x)
  let y₂ := σ₂ (σ₁ y)
  have hx₂t : x₂ t = false := by simp [x₂, hfix2, hx₁]
  have hy₂t : y₂ t = true := by simp [y₂, hval2 t, Sdiff, hy₁]
  have hagree2 : ∀ i, i ≠ t → x₂ i = y₂ i := fun i hi => by
    have hmem : i ∈ Sdiff ↔ σ₁ x i ≠ σ₁ y i := by simp [Sdiff, hi]
    simp only [x₂, y₂, hfix2, hval2 i]
    rw [if_congr hmem rfl rfl]
    cases h1 : σ₁ x i <;> cases h2 : σ₁ y i <;> simp
  -- Step 3: apply `X(j)` for every `j ≠ t` with `x₂ j = false`.
  have hstep3 : ∀ (S : Finset (Fin m)), t ∉ S →
      ∃ σ₃ : Equiv.Perm (Fin m → Bool),
        HasCircuitOver n m (permMat σ₃) ∧
        ∀ u : Fin m → Bool, ∀ i : Fin m, σ₃ u i = if i ∈ S then !u i else u i := by
    intro S htS
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Equiv.refl _, permMat_refl ▸ HasCircuitOver.one n m, fun u i => by simp⟩
    | @insert a S ha ih =>
      rcases ih (fun h => htS (Finset.mem_insert_of_mem h)) with ⟨σ₃, hσ₃, hval⟩
      refine ⟨σ₃.trans (flipBitPerm a), ?_, fun u i => ?_⟩
      · rw [← permMat_mul, ← ctrlOp_X_eq_permMat a]
        exact (hasCircuitOver_X n a).mul hσ₃
      · simp only [Equiv.trans_apply, flipBitPerm_apply, Finset.mem_insert]
        by_cases hia : i = a
        · subst hia; simp [Function.update_self, hval u i, ha]
        · simp [hval u i, hia]
  let Sflip := (Finset.univ.erase t).filter fun j => x₂ j = false
  obtain ⟨σ₃, hσ₃, hval3⟩ := hstep3 Sflip (by simp [Sflip])
  refine ⟨t, (σ₁.trans σ₂).trans σ₃, ?_, ?_, ?_⟩
  · rw [← permMat_mul, ← permMat_mul]
    exact hσ₃.mul (hσ₂.mul hσ₁)
  · funext i
    simp only [Equiv.trans_apply]
    change σ₃ x₂ i = _
    rw [hval3 x₂ i]
    by_cases hit : i = t
    · subst hit; simp [Sflip, hx₂t]
    · have hmem : i ∈ Sflip ↔ x₂ i = false := by simp [Sflip, hit]
      rw [Function.update_of_ne hit, if_congr hmem rfl rfl]
      cases h : x₂ i <;> simp
  · funext i
    simp only [Equiv.trans_apply]
    change σ₃ y₂ i = _
    rw [hval3 y₂ i]
    by_cases hit : i = t
    · subst hit; simp [Sflip, hy₂t]
    · have hmem : i ∈ Sflip ↔ x₂ i = false := by simp [Sflip, hit]
      rw [if_congr hmem rfl rfl, ← hagree2 i hit]
      cases h : x₂ i <;> simp

/-! ### Conjugating `ctrlOp (univ.erase t) t M` to `twoLevelOp` -/

/-- Helper converting a `Bool`-indexed `2 × 2` matrix to a `Fin 2`-indexed matrix. -/
private def boolToFin2Mat (M : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => M (decide (i = 1)) (decide (j = 1))

private theorem twoLevelOp_of_perm_ctrlOp {m : ℕ} {x y : Fin m → Bool} (hxy : x ≠ y)
    {t : Fin m} {σ : Equiv.Perm (Fin m → Bool)}
    (hσx : σ x = Function.update (fun _ => true) t false)
    (hσy : σ y = fun _ => true)
    (M : Matrix Bool Bool ℂ) :
    Matrix.reindex (bitsEquivFin m) (bitsEquivFin m)
      ((permMat σ)ᴴ * ctrlOp (Finset.univ.erase t) t M * permMat σ) =
      twoLevelOp (boolToFin2Mat M) (bitsEquivFin m x) (bitsEquivFin m y)
        (fun h => hxy ((bitsEquivFin m).injective h)) := by
  ext r s
  set u := (bitsEquivFin m).symm r
  set v := (bitsEquivFin m).symm s
  have hr : r = bitsEquivFin m u := ((bitsEquivFin m).apply_symm_apply r).symm
  have hs : s = bitsEquivFin m v := ((bitsEquivFin m).apply_symm_apply s).symm
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((permMat σ)ᴴ * ctrlOp (Finset.univ.erase t) t M * permMat σ) u v = _
  rw [permMat_conj_apply, ctrlOp_apply, hr, hs, twoLevelOp_apply]
  have hu_x : bitsEquivFin m u = bitsEquivFin m x ↔ u = x := (bitsEquivFin m).injective.eq_iff
  have hu_y : bitsEquivFin m u = bitsEquivFin m y ↔ u = y := (bitsEquivFin m).injective.eq_iff
  have hv_x : bitsEquivFin m v = bitsEquivFin m x ↔ v = x := (bitsEquivFin m).injective.eq_iff
  have hv_y : bitsEquivFin m v = bitsEquivFin m y ↔ v = y := (bitsEquivFin m).injective.eq_iff
  have huv : bitsEquivFin m u = bitsEquivFin m v ↔ u = v := (bitsEquivFin m).injective.eq_iff
  have hctrl_iff : (∀ c ∈ Finset.univ.erase t, σ v c = true) ↔ v = x ∨ v = y := by
    constructor
    · intro hall
      cases hvt : σ v t
      · left; apply σ.injective; rw [hσx]; funext i
        by_cases hit : i = t
        · rw [hit, hvt, Function.update_self]
        · rw [Function.update_of_ne hit]; exact hall i (Finset.mem_erase.mpr ⟨hit,
          Finset.mem_univ _⟩)
      · right; apply σ.injective; rw [hσy]; funext i
        by_cases hit : i = t
        · rw [hit, hvt]
        · exact hall i (Finset.mem_erase.mpr ⟨hit, Finset.mem_univ _⟩)
    · rintro (rfl | rfl) c hc
      · rw [hσx, Function.update_of_ne (Finset.mem_erase.mp hc).1]
      · rw [hσy]
  have hoff_xy : ∀ z : Fin m → Bool, (∀ i, i ≠ t → σ z i = true) → (z = x ∨ z = y) := fun z hz => by
    cases hzt : σ z t
    · left; apply σ.injective; rw [hσx]; funext i
      by_cases hit : i = t
      · rw [hit, hzt, Function.update_self]
      · rw [Function.update_of_ne hit]; exact hz i hit
    · right; apply σ.injective; rw [hσy]; funext i
      by_cases hit : i = t
      · rw [hit, hzt]
      · exact hz i hit
  by_cases hvx : v = x
  · subst hvx
    have hctrl : ∀ c ∈ Finset.univ.erase t, σ v c = true := hctrl_iff.mpr (Or.inl rfl)
    by_cases hux : u = v
    · rw [hux, ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
        ite_eq_left_iff.mpr fun h => absurd hctrl h]
      simp [hσx, boolToFin2Mat]
    · by_cases huy : u = y
      · subst huy
        have hoff : ∀ i, i ≠ t → σ u i = σ v i := fun i hi => by
          rw [hσy, hσx, Function.update_of_ne hi]
        rw [ite_eq_left_iff.mpr fun h => absurd hoff h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h]
        simp [hσx, hσy, hux, hu_x, hv_y, boolToFin2Mat]
      · have hnoff : ¬ ∀ i, i ≠ t → σ u i = σ v i := fun hoff => by
          have hall : ∀ i, i ≠ t → σ u i = true := fun i hi => by
            rw [hoff i hi, hσx, Function.update_of_ne hi]
          rcases hoff_xy u hall with h | h <;> contradiction
        rw [ite_eq_right_iff.mpr fun h => absurd h hnoff]
        simp [hux, huy, hu_x, hu_y, hv_y]
  · by_cases hvy : v = y
    · subst hvy
      have hctrl : ∀ c ∈ Finset.univ.erase t, σ v c = true := hctrl_iff.mpr (Or.inr rfl)
      by_cases hux : u = x
      · subst hux
        have hoff : ∀ i, i ≠ t → σ u i = σ v i := fun i hi => by
          rw [hσx, hσy, Function.update_of_ne hi]
        rw [ite_eq_left_iff.mpr fun h => absurd hoff h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h]
        simp [hσx, hσy, hvx, hv_x, boolToFin2Mat]
      · by_cases huy : u = v
        · rw [huy, ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
            ite_eq_left_iff.mpr fun h => absurd hctrl h]
          simp [hσy, hvx, hv_x, boolToFin2Mat]
        · have hnoff : ¬ ∀ i, i ≠ t → σ u i = σ v i := fun hoff => by
            have hall : ∀ i, i ≠ t → σ u i = true := fun i hi => by
              rw [hoff i hi, hσy]
            rcases hoff_xy u hall with h | h <;> contradiction
          rw [ite_eq_right_iff.mpr fun h => absurd h hnoff]
          simp [hux, huy, hu_x, hu_y, hv_x]
    · have hnctrl : ¬ ∀ c ∈ Finset.univ.erase t, σ v c = true := fun h => by
        rcases hctrl_iff.mp h with rfl | rfl <;> contradiction
      by_cases huv' : u = v
      · rw [huv', ite_eq_left_iff.mpr fun h => absurd (fun _ _ => rfl) h,
          ite_eq_right_iff.mpr fun h => absurd h hnctrl]
        simp [hvx, hvy, hv_x, hv_y]
      · have hne : ¬ ((∀ i, i ≠ t → σ u i = σ v i) ∧ σ u t = σ v t) := by
          rintro ⟨h1, h2⟩; apply huv'; apply σ.injective; funext i
          by_cases hit : i = t
          · rw [hit, h2]
          · exact h1 i hit
        by_cases hoff : ∀ i, i ≠ t → σ u i = σ v i
        · have hne_t : σ u t ≠ σ v t := fun h => hne ⟨hoff, h⟩
          rw [ite_eq_left_iff.mpr fun h => absurd hoff h,
            ite_eq_right_iff.mpr fun h => absurd h hnctrl]
          simp [hne_t, hvx, hvy, huv', hu_x, hu_y, hv_x, hv_y, huv]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
          simp [hvx, hvy, huv', hu_x, hu_y, hv_x, hv_y, huv]

/-! ### Ancilla-free two-level `SU_2(ℛ_8)` operators (`m ≥ 2`) and 1-qubit gates (`m = 1`) -/

/-- Helper: ancilla-free synthesis of `twoLevelOp (boolToFin2Mat M)` on `m ≥ 2` qubits whenever
`ctrlOp S t M` is synthesizable for nonempty `S` with `t ∉ S`. -/
private theorem hasExactRepWithAncillas_zero_twoLevel_of_ctrl {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix Bool Bool ℂ}
    (hM : ∀ (S : Finset (Fin m)) (t : Fin m), S.Nonempty → t ∉ S →
      HasCircuitOver 8 m (ctrlOp S t M))
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas 8 m 0 (twoLevelOp (boolToFin2Mat M) j j' hne) := by
  let x := (bitsEquivFin m).symm j
  let y := (bitsEquivFin m).symm j'
  have hxy : x ≠ y := fun h => hne ((bitsEquivFin m).symm.injective h)
  obtain ⟨t, σ, hσ, hσx, hσy⟩ := hasCircuitOver_perm_pair 8 hxy
  have hSne : (Finset.univ.erase t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hC : HasCircuitOver 8 m ((permMat σ)ᴴ * ctrlOp (Finset.univ.erase t) t M * permMat σ) :=
    ((hσ.conjTranspose (by norm_num)).mul (hM _ t hSne (Finset.notMem_erase t _))).mul hσ
  have heq := twoLevelOp_of_perm_ctrlOp hxy hσx hσy M
  have hjx : bitsEquivFin m x = j := (bitsEquivFin m).apply_symm_apply j
  have hjy : bitsEquivFin m y = j' := (bitsEquivFin m).apply_symm_apply j'
  have hreindex : Matrix.reindex (bitsEquivFin m).symm (bitsEquivFin m).symm
      (twoLevelOp (boolToFin2Mat M) j j' hne) =
      (permMat σ)ᴴ * ctrlOp (Finset.univ.erase t) t M * permMat σ := by
    have h2 : twoLevelOp (boolToFin2Mat M) (bitsEquivFin m x) (bitsEquivFin m y)
        (fun h => hxy ((bitsEquivFin m).injective h)) =
        twoLevelOp (boolToFin2Mat M) j j' hne := by
      ext a b; simp only [twoLevelOp_apply, hjx, hjy]
    rw [← h2, ← heq]
    ext u v; simp
  exact hasExactRepWithAncillas_zero_of_circuit (hreindex ▸ hC)

/-- Ancilla-free two-level `G_T` on `m ≥ 2` qubits over `𝒢_8`. -/
theorem hasExactRepWithAncillas_zero_twoLevel_GT {m : ℕ} (hm : 2 ≤ m)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas 8 m 0 (twoLevelOp matGT j j' hne) := by
  have hmat : boolToFin2Mat matBoolGT = matGT := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [boolToFin2Mat, matBoolGT_apply, matGT_apply]
  rw [← hmat]
  exact hasExactRepWithAncillas_zero_twoLevel_of_ctrl hm
    (fun S t hS ht => hasCircuitOver_ctrlOp_GT hS ht) hne

/-- Ancilla-free two-level `G_H` on `m ≥ 2` qubits over `𝒢_8`. -/
theorem hasExactRepWithAncillas_zero_twoLevel_GH {m : ℕ} (hm : 2 ≤ m)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas 8 m 0 (twoLevelOp matGH j j' hne) := by
  have hmat : boolToFin2Mat matBoolGH = matGH := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boolToFin2Mat, matBoolGH_apply, matBoolZ_apply, matBoolH_apply, Gate.hadamardMatrix,
        matGH_apply, Matrix.mul_apply]
  rw [← hmat]
  exact hasExactRepWithAncillas_zero_twoLevel_of_ctrl hm
    (fun S t hS ht => hasCircuitOver_ctrlOp_GH hS ht) hne

/-- Ancilla-free two-level `G_X` on `m ≥ 2` qubits over `𝒢_8`. -/
theorem hasExactRepWithAncillas_zero_twoLevel_GX {m : ℕ} (hm : 2 ≤ m)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas 8 m 0 (twoLevelOp matGX j j' hne) := by
  have hmat : boolToFin2Mat matBoolGX = matGX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boolToFin2Mat, matBoolGX_apply, matBoolZ_apply, matBoolX_apply, matGX_apply,
        Matrix.mul_apply]
  rw [← hmat]
  exact hasExactRepWithAncillas_zero_twoLevel_of_ctrl hm
    (fun S t hS ht => hasCircuitOver_ctrlOp_GX hS ht) hne

private theorem hasExactRepWithAncillas_zero_oneQubit_of_ctrl
    (M : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix Bool Bool ℂ)
    (hMB : ∀ b c : Bool, M (if b then 1 else 0) (if c then 1 else 0) = B b c)
    (hB : HasCircuitOver 8 1 (ctrlOp ∅ (0 : Fin 1) B)) :
    HasExactRepWithAncillas 8 1 0 M := by
  apply hasExactRepWithAncillas_zero_of_circuit
  have heq : Matrix.reindex (bitsEquivFin 1).symm (bitsEquivFin 1).symm M =
      ctrlOp ∅ (0 : Fin 1) B := by
    ext y x
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ctrlOp_apply]
    have h0 : ∀ i : Fin 1, i ≠ 0 → y i = x i := fun i hi => absurd (Fin.eq_zero i) hi
    rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
    simp only [Finset.notMem_empty, false_implies, forall_const, ↓reduceIte]
    have hy' : bitsEquivFin 1 y = if y 0 then 1 else 0 :=
      Fin.ext (by rw [bitsEquivFin_one y]; cases y 0 <;> rfl)
    have hx' : bitsEquivFin 1 x = if x 0 then 1 else 0 :=
      Fin.ext (by rw [bitsEquivFin_one x]; cases x 0 <;> rfl)
    rw [Equiv.symm_symm, hy', hx']
    exact hMB (y 0) (x 0)
  rwa [heq]

/-- Ancilla-free `1`-qubit `H` gate over `𝒢_8` (reindexed to `Fin 2`). -/
theorem hasExactRepWithAncillas_zero_oneQubit_H :
    HasExactRepWithAncillas 8 1 0 matH :=
  hasExactRepWithAncillas_zero_oneQubit_of_ctrl matH matBoolH
    (fun b c => by cases b <;> cases c <;> simp [matH_apply, matBoolH_apply, Gate.hadamardMatrix])
    (hasCircuitOver_H 8 0)

/-- Ancilla-free `1`-qubit `S` gate over `𝒢_8` (reindexed to `Fin 2`). -/
theorem hasExactRepWithAncillas_zero_oneQubit_S :
    HasExactRepWithAncillas 8 1 0 (Matrix.diagonal ![1, Complex.I]) :=
  hasExactRepWithAncillas_zero_oneQubit_of_ctrl _ matBoolS
    (fun b c => by cases b <;> cases c <;> simp [matBoolS_apply])
    (hasCircuitOver_S 8 0)

/-- Ancilla-free `1`-qubit `T_8` gate over `𝒢_8` (reindexed to `Fin 2`). -/
theorem hasExactRepWithAncillas_zero_oneQubit_T8 :
    HasExactRepWithAncillas 8 1 0 (Matrix.diagonal ![1, zeta 8]) :=
  hasExactRepWithAncillas_zero_oneQubit_of_ctrl _ (matBoolT 8)
    (fun b c => by cases b <;> cases c <;> simp [matBoolT_apply])
    (hasCircuitOver_T (n := 8) (by norm_num) 0)

/-! ### Section 3, Theorem `thm:gstwo` (Giles & Selinger) -/

/-- Helper lifting an `m`-qubit permutation `σ` to `m + 1` qubits acting as identity on ancilla
wire `Fin.last m`. -/
private def liftPermAncilla {m : ℕ} (σ : Equiv.Perm (Fin m → Bool)) :
    Equiv.Perm (Fin (m + 1) → Bool) where
  toFun f := Fin.append (σ (fun i => f (Fin.castAdd 1 i))) (fun k => f (Fin.natAdd m k))
  invFun f := Fin.append (σ.symm (fun i => f (Fin.castAdd 1 i))) (fun k => f (Fin.natAdd m k))
  left_inv f := by
    funext idx
    dsimp only
    by_cases h : idx.val < m
    · have hidx : idx = Fin.castAdd 1 ⟨idx.val, h⟩ := Fin.ext rfl
      conv_lhs => rw [hidx]
      rw [Fin.append_left]
      have hsub : (fun i => Fin.append (σ (fun i => f (Fin.castAdd 1 i)))
          (fun k => f (Fin.natAdd m k)) (Fin.castAdd 1 i)) =
          σ (fun i => f (Fin.castAdd 1 i)) := funext fun i => Fin.append_left _ _ i
      rw [hsub, σ.symm_apply_apply, ← hidx]
    · have hidx : idx = Fin.natAdd m ⟨idx.val - m, by omega⟩ :=
        Fin.ext (by change idx.val = m + (idx.val - m); omega)
      conv_lhs => rw [hidx]
      rw [Fin.append_right, Fin.append_right, ← hidx]
  right_inv f := by
    funext idx
    dsimp only
    by_cases h : idx.val < m
    · have hidx : idx = Fin.castAdd 1 ⟨idx.val, h⟩ := Fin.ext rfl
      conv_lhs => rw [hidx]
      rw [Fin.append_left]
      have hsub : (fun i => Fin.append (σ.symm (fun i => f (Fin.castAdd 1 i)))
          (fun k => f (Fin.natAdd m k)) (Fin.castAdd 1 i)) =
          σ.symm (fun i => f (Fin.castAdd 1 i)) := funext fun i => Fin.append_left _ _ i
      rw [hsub, σ.apply_symm_apply, ← hidx]
    · have hidx : idx = Fin.natAdd m ⟨idx.val - m, by omega⟩ :=
        Fin.ext (by change idx.val = m + (idx.val - m); omega)
      conv_lhs => rw [hidx]
      rw [Fin.append_right, Fin.append_right, ← hidx]

private theorem liftPermAncilla_apply {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (f : Fin (m + 1) → Bool) :
    liftPermAncilla σ f =
      Fin.append (σ (fun i => f (Fin.castAdd 1 i))) (fun k => f (Fin.natAdd m k)) := rfl

private theorem liftPermAncilla_append {m : ℕ} (σ : Equiv.Perm (Fin m → Bool))
    (u : Fin m → Bool) (z : Fin 1 → Bool) :
    liftPermAncilla σ (Fin.append u z) = Fin.append (σ u) z := by
  rw [liftPermAncilla_apply]
  congr 1
  · congr 1; funext i; exact Fin.append_left u z i
  · funext k; exact Fin.append_right u z k

private theorem hasCircuitOver_liftPermAncilla {n m : ℕ} {σ : Equiv.Perm (Fin m → Bool)}
    (hσ : HasCircuitOver n m (permMat σ)) :
    HasCircuitOver n (m + 1) (permMat (liftPermAncilla σ)) := by
  let e : Fin m ↪ Fin (m + 1) :=
    ⟨Fin.castAdd 1, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
  have heq : permMat (liftPermAncilla σ) = Matrix.of fun y x =>
      if AgreeOff e y x then permMat σ (y ∘ e) (x ∘ e) else 0 := by
    ext y x
    rw [permMat_apply, Matrix.of_apply, permMat_apply]
    have hiff : (y = liftPermAncilla σ x) ↔ AgreeOff e y x ∧ y ∘ e = σ (x ∘ e) := by
      constructor
      · rintro rfl
        refine ⟨fun j hj => ?_, funext fun i => ?_⟩
        · have hj' : j = Fin.natAdd m (0 : Fin 1) := Fin.ext (by
            have hge : m ≤ j.val := by
              by_contra hlt; exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
            simp; omega)
          rw [hj', liftPermAncilla_apply]
          exact Fin.append_right _ _ (0 : Fin 1)
        · change liftPermAncilla σ x (Fin.castAdd 1 i) = σ (fun k => x (Fin.castAdd 1 k)) i
          rw [liftPermAncilla_apply]
          exact Fin.append_left _ _ i
      · rintro ⟨hag, hon⟩
        funext idx
        by_cases h : idx.val < m
        · have hidx : idx = Fin.castAdd 1 ⟨idx.val, h⟩ := Fin.ext rfl
          rw [hidx, liftPermAncilla_apply, Fin.append_left]
          exact congrFun hon ⟨idx.val, h⟩
        · have hidx : idx = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp; omega)
          have hnot : ∀ i : Fin m, e i ≠ idx := fun i hi => by
            have hval : (Fin.castAdd 1 i).val = idx.val := congrArg Fin.val hi
            simp at hval; omega
          rw [hag idx hnot, hidx, liftPermAncilla_apply, Fin.append_right]
    rw [if_congr hiff rfl rfl]
    split_ifs <;> tauto
  rw [heq]
  exact hσ.mapWires e

/-- Section 3, Theorem `thm:gstwo` (Giles & Selinger), one-level `ζ_n`: for every `n` with
`8 ∣ n`, `n ≠ 0`, every `m : ℕ`, and every `j : Fin (2 ^ m)`, the one-level operator
`(ζ_n)_{[j]}` is exactly representable over `𝒢_n` using at most `1` ancilla. -/
theorem thm_gstwo_oneLevel_zeta {n m : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0) (j : Fin (2 ^ m)) :
    HasExactRepWithAncillas n m 1 (oneLevelOp (zeta n) j) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    -- On `0 + 1 = 1` qubit (ancilla wire `0`), `X * T_n * X |0⟩ = ζ_n |0⟩`!
    let W := ctrlOp ∅ (0 : Fin 1) matBoolX * ctrlOp ∅ (0 : Fin 1) (matBoolT n) *
      ctrlOp ∅ (0 : Fin 1) matBoolX
    have hW : HasCircuitOver n 1 W :=
      ((hasCircuitOver_X n 0).mul (hasCircuitOver_T hn 0)).mul (hasCircuitOver_X n 0)
    refine hasExactRepWithAncillas_one_of_circuit hW fun y x z => ?_
    have hW_eq : W = ctrlOp ∅ (0 : Fin 1) (matBoolX * matBoolT n * matBoolX) := by
      dsimp only [W]; rw [ctrlOp_mul (Finset.notMem_empty 0), ctrlOp_mul (Finset.notMem_empty 0)]
    rw [hW_eq, ctrlOp_apply]
    have h0 : ∀ i : Fin 1, i ≠ 0 →
        Fin.append y z i = Fin.append x (fun _ : Fin 1 => false) i :=
      fun i hi => absurd (Fin.eq_zero i) hi
    rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
    simp only [Finset.notMem_empty, false_implies, forall_const, ↓reduceIte]
    have hz0 : Fin.append y z 0 = z 0 := Fin.append_right y z 0
    have hf0 : Fin.append x (fun _ : Fin 1 => false) 0 = false := Fin.append_right x _ 0
    rw [hz0, hf0]
    have hzeq : (z = fun _ => false) ↔ z 0 = false :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hzeq rfl rfl]
    have hby : bitsEquivFin 0 y = 0 := Fin.ext (by omega)
    have hbx : bitsEquivFin 0 x = 0 := Fin.ext (by omega)
    cases hz : z 0 <;>
      simp [matBoolX_apply, matBoolT_apply, Matrix.mul_apply, hby, hbx, oneLevelOp_apply]
  · -- `m ≥ 1`: permute `x₀ := (bitsEquivFin m).symm j` to `1^m`, then conjugate `T_n(a)` by
    -- `C^m(iX; a)` where `a = Fin.last m`!
    let x₀ := (bitsEquivFin m).symm j
    obtain ⟨σ, hσ, hσx₀⟩ := hasCircuitOver_perm_single n x₀
    let a : Fin (m + 1) := Fin.last m
    let S : Finset (Fin (m + 1)) := Finset.univ.erase a
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by
      intro h; have := congrArg Fin.val h; simp [a] at this; omega, Finset.mem_univ _⟩⟩
    have haS : a ∉ S := Finset.notMem_erase a _
    let C_ix := ctrlOp S a matBoolIX
    let Core := C_ixᴴ * ctrlOp ∅ a (matBoolT n) * C_ix
    let P := permMat (liftPermAncilla σ)
    let W := Pᴴ * Core * P
    have hC_ix : HasCircuitOver n (m + 1) C_ix :=
      (hasCircuitOver_ctrlOp_iX hSne haS).of_dvd h8 hn
    have hCore : HasCircuitOver n (m + 1) Core :=
      ((hC_ix.conjTranspose hn).mul (hasCircuitOver_T hn a)).mul hC_ix
    have hP : HasCircuitOver n (m + 1) P := hasCircuitOver_liftPermAncilla hσ
    have hW : HasCircuitOver n (m + 1) W := ((hP.conjTranspose hn).mul hCore).mul hP
    refine hasExactRepWithAncillas_one_of_circuit hW fun y x z => ?_
    dsimp only [W, P, Core, C_ix]
    rw [permMat_conj_apply, liftPermAncilla_append, liftPermAncilla_append,
      ctrlOp_conjTranspose haS]
    -- Evaluate `ctrlOp S a iXᴴ * ctrlOp ∅ a T_n * ctrlOp S a iX` directly on `(u, v)`!
    have hCore_eval : ∀ (u v : Fin (m + 1) → Bool),
        (ctrlOp S a matBoolIXᴴ * ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) u v =
        if ∀ i, i ≠ a → u i = v i then
          ((if ∀ c ∈ S, v c = true then matBoolIXᴴ else 1) * matBoolT n *
           (if ∀ c ∈ S, v c = true then matBoolIX else 1)) (u a) (v a)
        else 0 := by
      intro u v
      rw [show ctrlOp S a matBoolIXᴴ * ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX =
          ctrlOp S a matBoolIXᴴ * (ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) by
          simp only [mul_assoc]]
      rw [Matrix.mul_apply]
      by_cases hoff : ∀ i, i ≠ a → u i = v i
      · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
        have hne_upd : Function.update v a false ≠ Function.update v a true := fun h => by
          have := congrFun h a; simp at this
        have hsum : ∑ w : Fin (m + 1) → Bool,
            ctrlOp S a matBoolIXᴴ u w * (ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) w v =
            ∑ b : Bool, ctrlOp S a matBoolIXᴴ u (Function.update v a b) *
              (ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) (Function.update v a b) v := by
          rw [← Finset.sum_subset (Finset.subset_univ
              ({Function.update v a false, Function.update v a true} : Finset _))]
          · rw [Finset.sum_pair hne_upd, Fintype.sum_bool, add_comm]
          · intro w _ hw
            have hnot : ¬ ∀ i, i ≠ a → w i = v i := by
              intro hall
              have hweq : w = Function.update v a (w a) := by
                funext i; by_cases hit : i = a
                · rw [hit, Function.update_self]
                · rw [Function.update_of_ne hit]; exact hall i hit
              cases hb : w a <;> rw [hb] at hweq <;> exact hw (by simp [hweq])
            rw [ctrlOp_mul_gen (Finset.notMem_empty a) haS,
              ite_eq_right_iff.mpr fun h => absurd h hnot, mul_zero]
        rw [hsum]
        have hterm : ∀ b : Bool,
            ctrlOp S a matBoolIXᴴ u (Function.update v a b) *
            (ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) (Function.update v a b) v =
            (if ∀ c ∈ S, v c = true then matBoolIXᴴ else 1) (u a) b *
            (matBoolT n * (if ∀ c ∈ S, v c = true then matBoolIX else 1)) b (v a) := fun b => by
          rw [ctrlOp_apply, ctrlOp_mul_gen (Finset.notMem_empty a) haS]
          have hu : ∀ i, i ≠ a → u i = Function.update v a b i := fun i hi => by
            rw [Function.update_of_ne hi]; exact hoff i hi
          have hv : ∀ i, i ≠ a → Function.update v a b i = v i := fun i hi =>
            Function.update_of_ne hi b v
          have hS : (∀ c ∈ S, Function.update v a b c = true) ↔ (∀ c ∈ S, v c = true) :=
            forall₂_congr fun c hc => by
              rw [Function.update_of_ne (show c ≠ a from fun h => haS (h ▸ hc))]
          rw [ite_eq_left_iff.mpr fun h => absurd hu h, ite_eq_left_iff.mpr fun h => absurd hv h]
          simp only [hS, Function.update_self]
          have hempty : ∀ c ∈ (∅ : Finset (Fin (m + 1))), v c = true :=
            fun _ hc => absurd hc (Finset.notMem_empty _)
          rw [ite_eq_left_iff.mpr fun h => absurd hempty h]
          by_cases hSv : ∀ c ∈ S, v c = true
          · rw [ite_eq_left_iff.mpr fun h => absurd hSv h,
              ite_eq_left_iff.mpr fun h => absurd hSv h,
              ite_eq_left_iff.mpr fun h => absurd hSv h]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hSv,
              ite_eq_right_iff.mpr fun h => absurd h hSv,
              ite_eq_right_iff.mpr fun h => absurd h hSv]
            by_cases huab : u a = b <;> simp [Matrix.one_apply, huab]
        simp_rw [hterm, ← Matrix.mul_apply, mul_assoc]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases h1 : ∀ i, i ≠ a → u i = w i
        · have h2 : ¬ ∀ i, i ≠ a → w i = v i := fun h => hoff fun i hi => (h1 i hi).trans (h i hi)
          have hzr : (ctrlOp ∅ a (matBoolT n) * ctrlOp S a matBoolIX) w v = 0 := by
            rw [ctrlOp_mul_gen (Finset.notMem_empty a) haS,
              ite_eq_right_iff.mpr fun h => absurd h h2]
          rw [hzr, mul_zero]
        · rw [ctrlOp_apply, ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]
    rw [hCore_eval]
    have ha_eq : ∀ (u : Fin m → Bool) (w : Fin 1 → Bool), Fin.append u w a = w 0 := fun u w => by
      have : a = Fin.natAdd m 0 := Fin.ext (by simp [a])
      rw [this, Fin.append_right]
    have hoff_iff : (∀ i : Fin (m + 1), i ≠ a →
          Fin.append (σ y) z i = Fin.append (σ x) (fun _ : Fin 1 => false) i) ↔ y = x := by
      constructor
      · intro hall
        apply σ.injective; funext i
        have hia : Fin.castAdd 1 i ≠ a := fun h => by
          have := congrArg Fin.val h; simp [a] at this; omega
        simpa [Fin.append_left] using hall (Fin.castAdd 1 i) hia
      · rintro rfl i hia
        have hlt : i.val < m := by
          have := i.isLt; by_contra hge; apply hia; exact Fin.ext (by simp [a]; omega)
        have hi1 : i = Fin.castAdd 1 ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [hi1, Fin.append_left, Fin.append_left]
    have hS_iff : (∀ c ∈ S, Fin.append (σ x) (fun _ : Fin 1 => false) c = true) ↔
        bitsEquivFin m x = j := by
      constructor
      · intro hall
        have hσx : σ x = fun _ => true := funext fun i => by
          have hcS : Fin.castAdd 1 i ∈ S := Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; simp [a] at this; omega, Finset.mem_univ _⟩
          simpa [Fin.append_left] using hall (Fin.castAdd 1 i) hcS
        have hx0 : x = x₀ := σ.injective (hσx.trans hσx₀.symm)
        rw [hx0]; exact (bitsEquivFin m).apply_symm_apply j
      · intro hxj c hc
        have hx0 : x = x₀ := by dsimp only [x₀]; rw [← hxj, Equiv.symm_apply_apply]
        have hca : c ≠ a := (Finset.mem_erase.mp hc).1
        have hlt : c.val < m := by
          have := c.isLt; by_contra hge; apply hca; exact Fin.ext (by simp [a]; omega)
        have hc1 : c = Fin.castAdd 1 ⟨c.val, hlt⟩ := Fin.ext rfl
        rw [hc1, Fin.append_left, hx0, hσx₀]
    have hzeq : (z = fun _ => false) ↔ z 0 = false :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    have hIX_conj : matBoolIXᴴ * matBoolT n * matBoolIX =
        Matrix.of fun b₁ b₂ => if b₁ = b₂ then (if b₂ then 1 else zeta n) else 0 := by
      ext b₁ b₂; cases b₁ <;> cases b₂ <;>
        simp [matBoolIX_apply, matBoolT_apply, Matrix.mul_apply, Matrix.conjTranspose_apply];
        ring_nf; simp [Complex.I_sq]
    rw [if_congr hoff_iff rfl rfl, if_congr hS_iff rfl rfl, if_congr hS_iff rfl rfl, ha_eq, ha_eq]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, oneLevelOp_apply]
      by_cases hxj : bitsEquivFin m y = j
      · simp only [hxj, ↓reduceIte, hIX_conj, Matrix.of_apply]
        cases hz0 : z 0
        · simp [hzeq.mpr hz0]
        · have hne : z ≠ fun _ => false := fun h => by rw [hzeq.mp h] at hz0; cases hz0
          simp [hne]
      · simp only [hxj, ↓reduceIte, one_mul, mul_one, matBoolT_apply]
        cases hz0 : z 0
        · simp [hzeq.mpr hz0]
        · have hne : z ≠ fun _ => false := fun h => by rw [hzeq.mp h] at hz0; cases hz0
          simp [hne]
    · have hne : bitsEquivFin m y ≠ bitsEquivFin m x := fun h => hyx ((bitsEquivFin m).injective h)
      simp [hyx, hne, oneLevelOp_apply]

/-- Section 3, Theorem `thm:gstwo` (Giles & Selinger), two-level `X`: for every `n` with
`8 ∣ n`, `n ≠ 0`, every `m : ℕ`, and every `j ≠ j' : Fin (2 ^ m)`, the two-level operator
`X_{[j, j']}` is exactly representable over `𝒢_n` using at most `1` ancilla. -/
theorem thm_gstwo_twoLevel_X {n m : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas n m 1 (twoLevelOp matX j j' hne) := by
  let x₀ := (bitsEquivFin m).symm j
  let y₀ := (bitsEquivFin m).symm j'
  have hxy : x₀ ≠ y₀ := fun h => hne ((bitsEquivFin m).symm.injective h)
  obtain ⟨t, σ, hσ, hσx₀, hσy₀⟩ := hasCircuitOver_perm_pair 8 hxy
  let a : Fin (m + 1) := Fin.last m
  let t' : Fin (m + 1) := Fin.castAdd 1 t
  let S : Finset (Fin (m + 1)) := (Finset.univ.erase a).erase t'
  have ht'a : t' ≠ a := fun h => by have := congrArg Fin.val h; simp [t', a] at this; omega
  have ht'S : t' ∉ S := Finset.notMem_erase t' _
  have haS : a ∉ S := fun h => Finset.notMem_erase a _ (Finset.mem_of_mem_erase h)
  let Core := ctrlOp S t' matBoolX
  let P := permMat (liftPermAncilla σ)
  let W := Pᴴ * Core * P
  have hCore : HasCircuitOver n (m + 1) Core :=
    (hasCircuitOver_ctrlOp_X_oneDirty ht'S ht'a.symm haS).of_dvd h8 hn
  have hP : HasCircuitOver n (m + 1) P :=
    (hasCircuitOver_liftPermAncilla hσ).of_dvd h8 hn
  have hW : HasCircuitOver n (m + 1) W := ((hP.conjTranspose hn).mul hCore).mul hP
  refine hasExactRepWithAncillas_one_of_circuit hW fun y x z => ?_
  dsimp only [W, P, Core]
  rw [permMat_conj_apply, liftPermAncilla_append, liftPermAncilla_append, ctrlOp_apply]
  have hz_iff : (z = fun _ => false) ↔ z 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  have ha_eq : ∀ (u : Fin m → Bool) (w : Fin 1 → Bool), Fin.append u w a = w 0 := fun u w => by
    have : a = Fin.natAdd m 0 := Fin.ext (by simp [a])
    rw [this, Fin.append_right]
  by_cases hz : z = fun _ => false
  · subst hz
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hCore_m : ctrlOp S t' matBoolX (Fin.append (σ y) (fun _ => false))
        (Fin.append (σ x) (fun _ => false)) =
        ctrlOp (Finset.univ.erase t) t matBoolX (σ y) (σ x) := by
      rw [ctrlOp_apply, ctrlOp_apply]
      have hoff_iff : (∀ i : Fin (m + 1), i ≠ t' →
            Fin.append (σ y) (fun _ : Fin 1 => false) i =
            Fin.append (σ x) (fun _ : Fin 1 => false) i) ↔
          (∀ i : Fin m, i ≠ t → σ y i = σ x i) := by
        constructor
        · intro hall i hit
          have hi' : Fin.castAdd 1 i ≠ t' :=
            fun h => hit (Fin.ext (by simpa [t'] using congrArg Fin.val h))
          simpa [Fin.append_left] using hall (Fin.castAdd 1 i) hi'
        · intro hall i hit
          by_cases him : i.val < m
          · have hi1 : i = Fin.castAdd 1 ⟨i.val, him⟩ := Fin.ext rfl
            rw [hi1, Fin.append_left, Fin.append_left]
            exact hall ⟨i.val, him⟩ (fun h => hit (by rw [hi1, h]))
          · have hi1 : i = Fin.natAdd m 0 := Fin.ext (by simp; omega)
            rw [hi1, Fin.append_right, Fin.append_right]
      have hS_iff : (∀ c ∈ S, Fin.append (σ x) (fun _ : Fin 1 => false) c = true) ↔
          (∀ c ∈ Finset.univ.erase t, σ x c = true) := by
        constructor
        · intro hall c hc
          have hct : c ≠ t := (Finset.mem_erase.mp hc).1
          have hcS : Fin.castAdd 1 c ∈ S := by
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => hct (Fin.ext (by simpa [t'] using congrArg Fin.val h)),
              fun h => by have := congrArg Fin.val h; simp [a] at this; omega⟩
          simpa [Fin.append_left] using hall (Fin.castAdd 1 c) hcS
        · intro hall c hc
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
          have hct' : c ≠ t' := (Finset.mem_erase.mp hc).1
          have hlt : c.val < m := by
            have := c.isLt; by_contra hge; apply hca; exact Fin.ext (by simp [a]; omega)
          have hc1 : c = Fin.castAdd 1 ⟨c.val, hlt⟩ := Fin.ext rfl
          rw [hc1, Fin.append_left]
          exact hall ⟨c.val, hlt⟩ (Finset.mem_erase.mpr
            ⟨fun h => hct' (by rw [hc1, h]), Finset.mem_univ _⟩)
      rw [if_congr hoff_iff rfl rfl, if_congr hS_iff rfl rfl]
      simp only [t', Fin.append_left]
    rw [← ctrlOp_apply, hCore_m]
    have htwo := congrFun (congrFun (twoLevelOp_of_perm_ctrlOp hxy hσx₀ hσy₀ matBoolX)
      (bitsEquivFin m y)) (bitsEquivFin m x)
    have hXeq : boolToFin2Mat matBoolX = matX := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [boolToFin2Mat, matBoolX_apply, matX_apply]
    have hjx : bitsEquivFin m x₀ = j := (bitsEquivFin m).apply_symm_apply j
    have hjy : bitsEquivFin m y₀ = j' := (bitsEquivFin m).apply_symm_apply j'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      permMat_conj_apply, hXeq, hjx, hjy] at htwo
    exact htwo
  · rw [ite_eq_right_iff.mpr fun h => absurd h hz]
    have hnot : ¬ ∀ i, i ≠ t' → Fin.append (σ y) z i = Fin.append (σ x) (fun _ => false) i := by
      intro hall
      have := hall a ht'a.symm
      rw [ha_eq, ha_eq] at this
      exact hz (hz_iff.mpr this)
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot]

/-- Section 3, Theorem `thm:gstwo` (Giles & Selinger), two-level `H`: for every `n` with
`8 ∣ n`, `n ≠ 0`, every `m : ℕ`, and every `j ≠ j' : Fin (2 ^ m)`, the two-level operator
`H_{[j, j']}` is exactly representable over `𝒢_n` using at most `1` ancilla. -/
theorem thm_gstwo_twoLevel_H {n m : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas n m 1 (twoLevelOp matH j j' hne) := by
  let x₀ := (bitsEquivFin m).symm j
  let y₀ := (bitsEquivFin m).symm j'
  have hxy : x₀ ≠ y₀ := fun h => hne ((bitsEquivFin m).symm.injective h)
  obtain ⟨t, σ, hσ, hσx₀, hσy₀⟩ := hasCircuitOver_perm_pair 8 hxy
  let a : Fin (m + 1) := Fin.last m
  let t' : Fin (m + 1) := Fin.castAdd 1 t
  let S : Finset (Fin (m + 1)) := (Finset.univ.erase a).erase t'
  have ht'a : t' ≠ a := fun h => by have := congrArg Fin.val h; simp [t', a] at this; omega
  have haS : a ∉ S := fun h => Finset.notMem_erase a _ (Finset.mem_of_mem_erase h)
  have ht'S : t' ∉ S := Finset.notMem_erase t' _
  -- Compute `a ← ∧_{c ∈ S} c` via `Q = ctrlOp S a X` (dirty `t'`), apply `CH(a, t')`, uncompute!
  let Q := ctrlOp S a matBoolX
  let Core := Q * ctrlOp {a} t' matBoolH * Q
  let P := permMat (liftPermAncilla σ)
  let W := Pᴴ * Core * P
  have hQ : HasCircuitOver n (m + 1) Q :=
    (hasCircuitOver_ctrlOp_X_oneDirty haS ht'a ht'S).of_dvd h8 hn
  have hCH : HasCircuitOver n (m + 1) (ctrlOp {a} t' matBoolH) :=
    (hasCircuitOver_CH ht'a.symm).of_dvd h8 hn
  have hCore : HasCircuitOver n (m + 1) Core := (hQ.mul hCH).mul hQ
  have hP : HasCircuitOver n (m + 1) P := (hasCircuitOver_liftPermAncilla hσ).of_dvd h8 hn
  have hW : HasCircuitOver n (m + 1) W := ((hP.conjTranspose hn).mul hCore).mul hP
  refine hasExactRepWithAncillas_one_of_circuit hW fun y x z => ?_
  dsimp only [W, P, Core, Q]
  rw [permMat_conj_apply, liftPermAncilla_append, liftPermAncilla_append]
  -- Evaluate `(Q * CH(a, t') * Q)` explicitly using the involution `τ` of `Q`!
  let τ (f : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
    if ∀ c ∈ S, f c = true then Function.update f a (!f a) else f
  have hτ_inv : Function.Involutive τ := fun f => by
    dsimp only [τ]
    by_cases hS : ∀ c ∈ S, f c = true
    · have hS' : ∀ c ∈ S, Function.update f a (!f a) c = true := fun c hc => by
        rw [Function.update_of_ne (show c ≠ a from fun h => haS (h ▸ hc))]; exact hS c hc
      rw [ite_eq_left_iff.mpr fun h => absurd hS h, ite_eq_left_iff.mpr fun h => absurd hS' h]
      funext i; by_cases hi : i = a <;> simp [hi]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hS, ite_eq_right_iff.mpr fun h => absurd h hS]
  have hQ_perm : ∀ u v, ctrlOp S a matBoolX u v = if u = τ v then 1 else 0 := fun u v => by
    rw [ctrlOp_apply]
    by_cases hu : u = τ v
    · subst hu
      have hoff : ∀ i, i ≠ a → τ v i = v i := fun i hi => by
        dsimp only [τ]; split_ifs <;> simp [Function.update_of_ne hi]
      rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
      by_cases hS : ∀ c ∈ S, v c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hS h]
        simp only [τ, ite_eq_left_iff.mpr fun h => absurd hS h, Function.update_self,
          matBoolX_apply, ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hS]
        simp only [τ, ite_eq_right_iff.mpr fun h => absurd h hS, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      by_cases hoff : ∀ i, i ≠ a → u i = v i
      · rw [ite_eq_left_iff.mpr fun h => absurd hoff h]
        by_cases hS : ∀ c ∈ S, v c = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hS h]
          have hne' : u a ≠ !v a := fun h => hu (funext fun i => by
            dsimp only [τ]; rw [ite_eq_left_iff.mpr fun h => absurd hS h]
            by_cases hi : i = a
            · rw [hi, h, Function.update_self]
            · rw [Function.update_of_ne hi, hoff i hi])
          simp [matBoolX_apply, hne']
        · rw [ite_eq_right_iff.mpr fun h => absurd h hS]
          have hne' : u a ≠ v a := fun h => hu (funext fun i => by
            dsimp only [τ]; rw [ite_eq_right_iff.mpr fun h => absurd h hS]
            by_cases hi : i = a
            · rw [hi, h]
            · exact hoff i hi)
          simp [hne']
      · rw [ite_eq_right_iff.mpr fun h => absurd h hoff]
  have hQ_conj : ∀ (A : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ) u v,
      (ctrlOp S a matBoolX * A * ctrlOp S a matBoolX) u v = A (τ u) (τ v) := fun A u v => by
    rw [Matrix.mul_apply]; simp_rw [hQ_perm]
    rw [Finset.sum_eq_single (τ v)]
    · simp only [↓reduceIte, mul_one, Matrix.mul_apply]; simp_rw [hQ_perm]
      rw [Finset.sum_eq_single (τ u)]
      · rw [hτ_inv u]; simp
      · intro w _ hw
        have hne' : u ≠ τ w := fun h => hw (by rw [h, hτ_inv])
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hQ_conj, ctrlOp_apply]
  have ha_eq : ∀ (u : Fin m → Bool) (w : Fin 1 → Bool), Fin.append u w a = w 0 := fun u w => by
    have : a = Fin.natAdd m 0 := Fin.ext (by simp [a])
    rw [this, Fin.append_right]
  have hS_iff : ∀ u w, (∀ c ∈ S, Fin.append u w c = true) ↔
      (∀ c ∈ Finset.univ.erase t, u c = true) := fun u w => by
    constructor
    · intro hall c hc
      have hct : c ≠ t := (Finset.mem_erase.mp hc).1
      have hcS : Fin.castAdd 1 c ∈ S := by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hct (Fin.ext (by simpa [t'] using congrArg Fin.val h)),
          fun h => by have := congrArg Fin.val h; simp [a] at this; omega⟩
      simpa [Fin.append_left] using hall (Fin.castAdd 1 c) hcS
    · intro hall c hc
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
      have hct' : c ≠ t' := (Finset.mem_erase.mp hc).1
      have hlt : c.val < m := by
        have := c.isLt; by_contra hge; apply hca; exact Fin.ext (by simp [a]; omega)
      have hc1 : c = Fin.castAdd 1 ⟨c.val, hlt⟩ := Fin.ext rfl
      rw [hc1, Fin.append_left]
      exact hall ⟨c.val, hlt⟩ (Finset.mem_erase.mpr
        ⟨fun h => hct' (by rw [hc1, h]), Finset.mem_univ _⟩)
  have hτ_off_a : ∀ f i, i ≠ a → τ f i = f i := fun f i hi => by
    dsimp only [τ]; split_ifs <;> simp [Function.update_of_ne hi]
  have hτ_a : ∀ u w, τ (Fin.append u w) a =
      if ∀ c ∈ Finset.univ.erase t, u c = true then !(w 0) else w 0 := fun u w => by
    dsimp only [τ]
    rw [if_congr (hS_iff u w) rfl rfl]
    split_ifs <;> simp [ha_eq]
  have hz_iff : (z = fun _ => false) ↔ z 0 = false :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  by_cases hz : z = fun _ => false
  · subst hz
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hCore_m : (if ∀ i, i ≠ t' → τ (Fin.append (σ y) (fun _ => false)) i =
            τ (Fin.append (σ x) (fun _ => false)) i then
          if ∀ c ∈ ({a} : Finset (Fin (m + 1))),
              τ (Fin.append (σ x) (fun _ => false)) c = true then
            matBoolH (τ (Fin.append (σ y) (fun _ => false)) t')
              (τ (Fin.append (σ x) (fun _ => false)) t')
          else if τ (Fin.append (σ y) (fun _ => false)) t' =
              τ (Fin.append (σ x) (fun _ => false)) t' then 1 else 0
        else 0) = ctrlOp (Finset.univ.erase t) t matBoolH (σ y) (σ x) := by
      rw [ctrlOp_apply]
      have hoff_iff : (∀ i, i ≠ t' → τ (Fin.append (σ y) (fun _ => false)) i =
            τ (Fin.append (σ x) (fun _ => false)) i) ↔
          (∀ i : Fin m, i ≠ t → σ y i = σ x i) := by
        constructor
        · intro hall i hit
          have hi' : Fin.castAdd 1 i ≠ t' :=
            fun h => hit (Fin.ext (by simpa [t'] using congrArg Fin.val h))
          have hia : Fin.castAdd 1 i ≠ a := fun h => by
            have := congrArg Fin.val h; simp [a] at this; omega
          have h1 := hall (Fin.castAdd 1 i) hi'
          rw [hτ_off_a _ _ hia, hτ_off_a _ _ hia, Fin.append_left, Fin.append_left] at h1
          exact h1
        · intro hall i hit
          by_cases hia : i = a
          · subst hia
            rw [hτ_a, hτ_a]
            have hS : (∀ c ∈ Finset.univ.erase t, σ y c = true) ↔
                (∀ c ∈ Finset.univ.erase t, σ x c = true) :=
              forall₂_congr fun c hc => by rw [hall c (Finset.mem_erase.mp hc).1]
            rw [if_congr hS rfl rfl]
          · rw [hτ_off_a _ _ hia, hτ_off_a _ _ hia]
            have hlt : i.val < m := by
              have := i.isLt; by_contra hge; apply hia; exact Fin.ext (by simp [a]; omega)
            have hi1 : i = Fin.castAdd 1 ⟨i.val, hlt⟩ := Fin.ext rfl
            rw [hi1, Fin.append_left, Fin.append_left]
            exact hall ⟨i.val, hlt⟩ (fun h => hit (by rw [hi1, h]))
      rw [if_congr hoff_iff rfl rfl]
      simp only [Finset.mem_singleton, forall_eq, hτ_a, hτ_off_a _ _ ht'a, t', Fin.append_left]
      by_cases hctrl : ∀ c ∈ Finset.univ.erase t, σ x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hctrl h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h]
        simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hctrl,
          ite_eq_right_iff.mpr fun h => absurd h hctrl]
        simp
    rw [hCore_m]
    have htwo := congrFun (congrFun (twoLevelOp_of_perm_ctrlOp hxy hσx₀ hσy₀ matBoolH)
      (bitsEquivFin m y)) (bitsEquivFin m x)
    have hHeq : boolToFin2Mat matBoolH = matH := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [boolToFin2Mat, matBoolH_apply, Gate.hadamardMatrix, matH_apply]
    have hjx : bitsEquivFin m x₀ = j := (bitsEquivFin m).apply_symm_apply j
    have hjy : bitsEquivFin m y₀ = j' := (bitsEquivFin m).apply_symm_apply j'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      permMat_conj_apply, hHeq, hjx, hjy] at htwo
    exact htwo
  · rw [ite_eq_right_iff.mpr fun h => absurd h hz]
    have hnot : ¬ ∀ i, i ≠ t' →
        τ (Fin.append (σ y) z) i = τ (Fin.append (σ x) (fun _ => false)) i := by
      intro hall
      have hmain : ∀ c ∈ Finset.univ.erase t, σ y c = σ x c := fun c hc => by
        have hct : c ≠ t := (Finset.mem_erase.mp hc).1
        have hc' : Fin.castAdd 1 c ≠ t' :=
          fun h => hct (Fin.ext (by simpa [t'] using congrArg Fin.val h))
        have hca : Fin.castAdd 1 c ≠ a := fun h => by
          have := congrArg Fin.val h; simp [a] at this; omega
        have h1 := hall (Fin.castAdd 1 c) hc'
        rw [hτ_off_a _ _ hca, hτ_off_a _ _ hca, Fin.append_left, Fin.append_left] at h1
        exact h1
      have ha1 := hall a ht'a.symm
      rw [hτ_a, hτ_a] at ha1
      have hS : (∀ c ∈ Finset.univ.erase t, σ y c = true) ↔
          (∀ c ∈ Finset.univ.erase t, σ x c = true) :=
        forall₂_congr fun c hc => by rw [hmain c hc]
      rw [if_congr hS rfl rfl] at ha1
      have hz0 : z 0 = true := by cases h : z 0 <;> [exact absurd (hz_iff.mpr h) hz; exact rfl]
      by_cases hctrl : ∀ c ∈ Finset.univ.erase t, σ x c = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hctrl h,
          ite_eq_left_iff.mpr fun h => absurd hctrl h, hz0] at ha1
        simp at ha1
      · rw [ite_eq_right_iff.mpr fun h => absurd h hctrl,
          ite_eq_right_iff.mpr fun h => absurd h hctrl, hz0] at ha1
        simp at ha1
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot]

/-- Corollary of `thm:gstwo`: for `8 ∣ n`, `n ≠ 0`, `twoLevelOp matH' j j' hne` is exactly
representable over `𝒢_n` using at most `1` ancilla. -/
theorem thm_gstwo_twoLevel_H' {n m : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0)
    {j j' : Fin (2 ^ m)} (hne : j ≠ j') :
    HasExactRepWithAncillas n m 1 (twoLevelOp matH' j j' hne) := by
  rw [twoLevelOp_matH'_eq]
  have h1 : HasExactRepWithAncillas n m 1 (oneLevelOp (zeta 8) j) :=
    hasExactRepWithAncillas_of_dvd h8 hn (thm_gstwo_oneLevel_zeta (dvd_refl 8) (by norm_num) j)
  have h2 : HasExactRepWithAncillas n m 1 (oneLevelOp (zeta 8) j') :=
    hasExactRepWithAncillas_of_dvd h8 hn (thm_gstwo_oneLevel_zeta (dvd_refl 8) (by norm_num) j')
  have h3 : HasExactRepWithAncillas n m 1 (twoLevelOp matH j j' hne) :=
    thm_gstwo_twoLevel_H h8 hn hne
  exact hasExactRepWithAncillas_mul h3 (hasExactRepWithAncillas_mul h2 h1)

end Papers.arxiv_2508_14674

end

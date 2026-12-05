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

public import Papers.arxiv_2508_14674.GilesSelinger
public import Papers.arxiv_2508_14674.AppendixA

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Clifford-Cyclotomic Circuits of Degree `2^k` (Section 6)

This module formalizes the degree-`2^k` exact synthesis theorems in Section 6 (`sec:16`) of
Linh Dinh & Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits*
(`arXiv:2508.14674`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Theorem `thm:sixteenth`: a `2^m × 2^m` matrix `U` is exactly representable over `𝒢_{16}` iff
  `U ∈ U_{2^m}(ℛ_{16})`, and a single ancilla suffices.
* Corollary `cor:16catemb`: for `k ≥ 4`, a `2^m × 2^m` matrix `U` is exactly representable over
  `𝒢_{2^k}` iff `U ∈ U_{2^m}(ℛ_{2^k})`, and `k - 3` ancillas suffice.
* Non-degenerate joint non-vacuity witness on an intended-domain unitary matrix.

## Main results

* `Papers.arxiv_2508_14674.thm_sixteenth`: exact synthesis characterization over `𝒢_{16}` with
  at most `1` ancilla.
* `Papers.arxiv_2508_14674.cor_16catemb`: exact synthesis characterization over `𝒢_{2^k}`
  (`k ≥ 4`) with at most `k - 3` ancillas.
* `Papers.arxiv_2508_14674.thm_sixteenth_witness`: non-degenerate witness in `U_2(ℛ_{16})`.
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix

/-- Section 6, Theorem `thm:sixteenth` (1-ancilla synthesis): every `U ∈ U_{2^m}(ℛ_{16})` can be
exactly represented by an `m`-qubit circuit over `𝒢_{16}` using `1` ancilla. -/
theorem thm_sixteenth_one_ancilla {m : ℕ} {U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hU : U ∈ unitaryMatrices (ringR 16) (2 ^ m)) :
    HasExactRepWithAncillas 16 m 1 U := by
  have hdet_mem : U.det ∈ ringR 16 := by
    let Usub : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ringR 16) :=
      Matrix.of fun i j => ⟨U i j, (mem_unitaryMatrices_iff.mp hU).2 i j⟩
    have hmap : Usub.map (ringR 16).subtype = U := by ext i j; rfl
    have heq : (Usub.det : ℂ) = U.det :=
      (RingHom.map_det (ringR 16).subtype Usub).trans (congrArg Matrix.det hmap)
    exact heq ▸ Usub.det.2
  have hdet_norm : ‖U.det‖ = 1 := by
    have hunit := Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp hU).1
    have hdet1 : star U.det * U.det = 1 := by
      have h := congrArg Matrix.det hunit
      rw [Matrix.det_mul, Matrix.det_one] at h
      simpa [star_eq_conjTranspose, Matrix.det_conjTranspose, RCLike.star_def] using h
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hdet1
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg U.det]
  obtain ⟨ℓ, _, hdet_eq⟩ := lem_dyadicunit hdet_mem hdet_norm
  let jLast : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt (Nat.one_le_pow m 2 (by norm_num)) (by omega)⟩
  let P : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := oneLevelOp (zeta 16 ^ ℓ) jLast
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
    apply oneLevelOp_mem_unitaryGroup
    rw [norm_pow, norm_zeta (by norm_num), one_pow]
  have hP_mem : P ∈ unitaryMatrices (ringR 16) (2 ^ m) := by
    rw [mem_unitaryMatrices_iff]
    refine ⟨hP_unit, fun i j => ?_⟩
    simp only [P, oneLevelOp_apply]
    split_ifs
    · exact pow_mem (zeta_mem_ringR 16) ℓ
    · exact one_mem _
    · exact zero_mem _
  have hP_det : P.det = zeta 16 ^ ℓ := by
    have hdiag : P = Matrix.diagonal fun i => if i = jLast then zeta 16 ^ ℓ else 1 := by
      ext i j; simp only [P, oneLevelOp_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single jLast]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ jLast) h
  let V := Pᴴ * U
  have hPstar_mem : Pᴴ ∈ unitaryMatrices (ringR 16) (2 ^ m) := by
    rw [mem_unitaryMatrices_iff]
    refine ⟨?_, fun i j => star_mem_ringR (by norm_num) ((mem_unitaryMatrices_iff.mp hP_mem).2 j i)⟩
    rw [Matrix.mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hP_unit
  have hV_mem : V ∈ unitaryMatrices (ringR 16) (2 ^ m) := unitaryMatrices_mul hPstar_mem hU
  have hV_det : V.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hP_det, hdet_eq, star_pow,
      conj_zeta_eq_inv (by norm_num), inv_pow, inv_mul_cancel₀ (pow_ne_zero ℓ (zeta_ne_zero 16))]
  let e := prop_cyclocatemb1 4 (by norm_num)
  have hV16 : V ∈ unitaryMatrices (ringR (2 ^ 4)) (2 ^ m) := by simpa using hV_mem
  have hphi_mem : e.toFun V ∈ unitaryMatrices (ringR 8) (2 ^ m * 2) := by
    simpa using e.maps_mem hV16
  let W : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
    Matrix.reindex (finCongr (pow_succ 2 m).symm) (finCongr (pow_succ 2 m).symm) (e.toFun V)
  have hW_mem : W ∈ unitaryMatrices (ringR 8) (2 ^ (m + 1)) := by
    rw [mem_unitaryMatrices_iff] at hphi_mem ⊢
    refine ⟨?_, fun i j => hphi_mem.2 _ _⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff.mp hphi_mem.1
    rw [star_eq_conjTranspose] at h1 ⊢
    simp only [W, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      h1, Matrix.submatrix_one_equiv]
  have hW_det : W.det = 1 := by
    rw [Matrix.det_reindex_self]
    have hdet_phi := cor_detblock16 (k := 4) (by norm_num) hV16
    rw [prop_cyclocatemb1_toFun, hdet_phi, hV_det, cycloScalarMat_one, Matrix.det_one]
  have hW_rep8 : HasExactRepWithAncillas 8 (m + 1) 0 W := thm_gsone hW_mem hW_det
  have hW_rep16 : HasExactRepWithAncillas 16 (m + 1) 0 W :=
    hasExactRepWithAncillas_of_dvd (by norm_num) (by norm_num) hW_rep8
  have hV_rep : HasExactRepWithAncillas 16 m 1 V := by
    refine exactRep_of_catalytic (n := 16) (m := m) (a := 0) (by norm_num) (W := W) ?_ hW_rep16
    intro u
    have hcat := e.catalytic_eq hV16 u
    have hW_re : Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W =
        e.toFun V := by ext i j; simp [W]
    have hc_eq : e.catalyst =
        fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta 16 :=
      funext fun i => by simpa [e] using prop_cyclocatemb1_catalyst 4 (by norm_num) i
    rw [hW_re, ← hc_eq]
    exact hcat
  have hP_rep : HasExactRepWithAncillas 16 m 1 P := by
    have hpow : P = oneLevelOp (zeta 16) jLast ^ ℓ := (oneLevelOp_pow (zeta 16) jLast ℓ).symm
    rw [hpow]
    have h1 := thm_gstwo_oneLevel_zeta (n := 16) (m := m) (by norm_num) (by norm_num) jLast
    have hpow_rep : ∀ r : ℕ, HasExactRepWithAncillas 16 m 1 (oneLevelOp (zeta 16) jLast ^ r) := by
      intro r; induction r with
      | zero => exact ⟨[], exactRepWithAncillas_one 16 m 1⟩
      | succ r ihr => rw [pow_succ]; exact hasExactRepWithAncillas_mul h1 ihr
    exact hpow_rep ℓ
  have hPV : P * V = U := by
    dsimp only [V]
    have hPP : P * Pᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP_unit
    rw [← mul_assoc, hPP, one_mul]
  rw [← hPV]
  exact hasExactRepWithAncillas_mul hV_rep hP_rep

/-- Section 6, Theorem `thm:sixteenth`: a `2^m × 2^m` matrix `U` can be exactly represented by an
`m`-qubit circuit over `𝒢_{16}` iff `U ∈ U_{2^m}(ℛ_{16})`; furthermore, `1` ancilla suffices. -/
theorem thm_sixteenth {m : ℕ} (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (HasExactRep 16 m U ↔ U ∈ unitaryMatrices (ringR 16) (2 ^ m)) ∧
      (U ∈ unitaryMatrices (ringR 16) (2 ^ m) → HasExactRepWithAncillas 16 m 1 U) :=
  ⟨⟨exactRep_mem_unitaryMatrices (by norm_num) (by norm_num),
    fun hU => ⟨1, thm_sixteenth_one_ancilla hU⟩⟩,
   thm_sixteenth_one_ancilla⟩

/-- Section 6, Corollary `cor:16catemb` (`k - 3` ancillas): for `k ≥ 4` and
`U ∈ U_{2^m}(ℛ_{2^k})`, `U` is exactly representable over `𝒢_{2^k}` using `k - 3` ancillas. -/
theorem cor_16catemb_ancillas : ∀ (k : ℕ), 4 ≤ k →
    ∀ (m : ℕ) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      U ∈ unitaryMatrices (ringR (2 ^ k)) (2 ^ m) →
      HasExactRepWithAncillas (2 ^ k) m (k - 3) U
  | 0, hk, _, _, _ => by omega
  | 1, hk, _, _, _ => by omega
  | 2, hk, _, _, _ => by omega
  | 3, hk, _, _, _ => by omega
  | 4, _, m, U, hU => thm_sixteenth_one_ancilla (by simpa using hU)
  | k + 5, _, m, U, hU => by
    let e := prop_cyclocatemb1 (k + 5) (by omega)
    have hphi_mem : e.toFun U ∈ unitaryMatrices (ringR (2 ^ (k + 4))) (2 ^ m * 2) := by
      simpa using e.maps_mem hU
    let W : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
      Matrix.reindex (finCongr (pow_succ 2 m).symm) (finCongr (pow_succ 2 m).symm) (e.toFun U)
    have hW_mem : W ∈ unitaryMatrices (ringR (2 ^ (k + 4))) (2 ^ (m + 1)) := by
      rw [mem_unitaryMatrices_iff] at hphi_mem ⊢
      refine ⟨?_, fun i j => hphi_mem.2 _ _⟩
      rw [Matrix.mem_unitaryGroup_iff]
      have h1 := Matrix.mem_unitaryGroup_iff.mp hphi_mem.1
      rw [star_eq_conjTranspose] at h1 ⊢
      simp only [W, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv,
        h1, Matrix.submatrix_one_equiv]
    have hW_ih := cor_16catemb_ancillas (k + 4) (by omega) (m + 1) W hW_mem
    have hdvd : 2 ^ (k + 4) ∣ 2 ^ (k + 5) := ⟨2, by ring⟩
    have hne : 2 ^ (k + 5) ≠ 0 := by positivity
    have hW_lift := hasExactRepWithAncillas_of_dvd hdvd hne hW_ih
    have hanc : (k + 4 - 3) + 1 = (k + 5) - 3 := by omega
    rw [← hanc]
    refine exactRep_of_catalytic hne (W := W) ?_ hW_lift
    intro u
    have hcat := e.catalytic_eq hU u
    have hW_re : Matrix.reindex (finCongr (pow_succ 2 m)) (finCongr (pow_succ 2 m)) W =
        e.toFun U := by ext i j; simp [W]
    have hc_eq : e.catalyst =
        fun i : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else zeta (2 ^ (k + 5)) :=
      funext fun i => prop_cyclocatemb1_catalyst (k + 5) (by omega) i
    rw [hW_re, ← hc_eq]
    exact hcat

/-- Section 6, Corollary `cor:16catemb`: for every `k ≥ 4` and `2^m × 2^m` matrix `U`, `U` can be
exactly represented by an `m`-qubit circuit over `𝒢_{2^k}` iff `U ∈ U_{2^m}(ℛ_{2^k})`;
furthermore, `k - 3` ancillas suffice. -/
theorem cor_16catemb {k m : ℕ} (hk : 4 ≤ k) (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (HasExactRep (2 ^ k) m U ↔ U ∈ unitaryMatrices (ringR (2 ^ k)) (2 ^ m)) ∧
      (U ∈ unitaryMatrices (ringR (2 ^ k)) (2 ^ m) →
        HasExactRepWithAncillas (2 ^ k) m (k - 3) U) := by
  have h8 : 8 ∣ 2 ^ k := by
    rw [show k = (k - 3) + 3 by omega, pow_add]; exact ⟨2 ^ (k - 3), by ring⟩
  have hne : 2 ^ k ≠ 0 := by positivity
  exact ⟨⟨exactRep_mem_unitaryMatrices h8 hne,
    fun hU => ⟨k - 3, cor_16catemb_ancillas k hk m U hU⟩⟩,
    cor_16catemb_ancillas k hk m U⟩

/-- Non-degenerate joint non-vacuity witness for `thm_sixteenth` and `cor_16catemb`:
`diag(1, ζ_{16})` is a non-identity element of `U_2(ℛ_{16})`. -/
theorem thm_sixteenth_witness :
    ∃ U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ,
      U ∈ unitaryMatrices (ringR 16) (2 ^ 1) ∧ U ≠ 1 := by
  let U : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ := Matrix.diagonal ![1, zeta 16]
  refine ⟨U, ?_, fun h => ?_⟩
  · rw [mem_unitaryMatrices_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, fun i j => ?_⟩
    · have hzz : zeta 16 * (starRingEnd ℂ) (zeta 16) = 1 := by
        rw [← RCLike.star_def, conj_zeta_eq_inv (by norm_num),
          mul_inv_cancel₀ (zeta_ne_zero 16)]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.star_apply, hzz]
    · fin_cases i <;> fin_cases j <;> simp [U, zeta_mem_ringR 16]
  · have h11 : zeta 16 = 1 := by simpa [U] using congrFun (congrFun h 1) 1
    have h8 : zeta 16 ^ 8 = -1 := zeta_two_mul_pow_half (n := 8) (by norm_num)
    rw [h11, one_pow] at h8
    norm_num at h8

end Papers.arxiv_2508_14674

end

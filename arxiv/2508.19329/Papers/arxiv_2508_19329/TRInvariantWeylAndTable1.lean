module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.FineTunedModels
public import Papers.arxiv_2508_19329.AlmostLocalModels
public import Papers.arxiv_2508_19329.TRBrokenConverse
public import Papers.arxiv_2508_19329.SpinelAndFKMModels
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time-Reversal Invariant 4-Node Weyl Semimetal and Table 1 Converse Summary

Formalization of Section 4.4.3 (`sec:TinvariantWeyl`, `eq:TinvWeyl`) and Table 1 (`tab:results`)
of `arXiv:2508.19329v1` under standard Lean axioms:

1. Minimal cubic-lattice time-reversal invariant 4-node Weyl semimetal `hTRSWSM Q δ`
   (`eq:TinvWeyl`): spin-`1/2` time-reversal invariance under `utTR4`, block diagonalization into
   `hTRSWSMPlus` and `hTRSWSMMinus`, closed-form determinant and gapless locus, exact 4-node
   classification at `(0, 0, ±km)` and `(0, 0, ±kp)` in `[-π, π]³` for `0 < Q < π` and
   `0 < δ < 1 - cos Q`, equal chiralities at opposite momenta (`+1` at `±km`, `-1` at `±kp`),
   and vanishing net chirality and layer anomaly (`q_R¹ + q_R² = 0`, `q_L¹ + q_L² = 0`).
2. `table1_converse_summary`: bundled verification of all six realized converse cells of Table 1
   (`tab:results`) on the canonical model definitions from `FineTunedModels`, `AlmostLocalModels`,
   `TRBrokenConverse`, `SpinelAndFKMModels`, and this module.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

/-! ## 1. Time-Reversal Invariant 4-Node Weyl Semimetal (`sec:TinvariantWeyl`, `eq:TinvWeyl`) -/

/-- Mass function `m(k) = 2 - cos k_x - cos k_y + cos k_z - cos Q` of the TR-invariant 4-node
Weyl semimetal. -/
noncomputable def hTRSWSMMass (Q : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  2 - Real.cos (k 0) - Real.cos (k 1) + Real.cos (k 2) - Real.cos Q

theorem hTRSWSMMass_def (Q : ℝ) (k : Fin 3 → ℝ) :
    hTRSWSMMass Q k = 2 - Real.cos (k 0) - Real.cos (k 1) + Real.cos (k 2) - Real.cos Q :=
  (rfl)

/-- Minimal cubic-lattice time-reversal invariant 4-node Weyl semimetal Bloch Hamiltonian
`sin k_x σᶻ sˣ + sin k_y σᶻ sʸ + m(k) σˣ + δ sin k_z sᶻ`. -/
noncomputable def hTRSWSM (Q δ : ℝ) : BlochHamiltonian 3 4 where
  toFun k :=
    (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliX +
    (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliY +
    (hTRSWSMMass Q k : ℂ) • kron4 pauliX pauliI +
    ((δ * Real.sin (k 2) : ℝ) : ℂ) • kron4 pauliI pauliZ
  continuous_toFun := continuous_pi fun _ => continuous_pi fun _ => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hTRSWSMMass]
    fun_prop
  isHermitian k :=
    (((kron4_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliX _).add
      (kron4_isHermitian_real_smul isHermitian_pauliZ isHermitian_pauliY _)).add
      (kron4_isHermitian_real_smul isHermitian_pauliX isHermitian_pauliI _)).add
      (kron4_isHermitian_real_smul isHermitian_pauliI isHermitian_pauliZ _)
  periodic k i := by simp only [hTRSWSMMass, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem hTRSWSM_apply (Q δ : ℝ) (k : Fin 3 → ℝ) :
    hTRSWSM Q δ k =
      (Real.sin (k 0) : ℂ) • kron4 pauliZ pauliX +
      (Real.sin (k 1) : ℂ) • kron4 pauliZ pauliY +
      (hTRSWSMMass Q k : ℂ) • kron4 pauliX pauliI +
      ((δ * Real.sin (k 2) : ℝ) : ℂ) • kron4 pauliI pauliZ :=
  (rfl)

/-- `hTRSWSM Q δ` preserves spin-`1/2` time-reversal symmetry `Θ = -i sʸ K` (`utTR4`). -/
theorem hTRSWSM_hasTimeReversalSymm (Q δ : ℝ) : HasTimeReversalSymm (hTRSWSM Q δ) utTR4 := by
  refine ⟨utTR4_sq, fun k => ?_⟩
  rw [hTRSWSM_apply, hTRSWSM_apply]
  change (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) *
      ((Real.sin (k 0) : ℂ) • k4 3 1 + (Real.sin (k 1) : ℂ) • k4 3 2 +
        (hTRSWSMMass Q k : ℂ) • k4 1 0 + ((δ * Real.sin (k 2) : ℝ) : ℂ) • k4 0 3).map star *
      star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) =
    (Real.sin ((-k) 0) : ℂ) • k4 3 1 + (Real.sin ((-k) 1) : ℂ) • k4 3 2 +
      (hTRSWSMMass Q (-k) : ℂ) • k4 1 0 + ((δ * Real.sin ((-k) 2) : ℝ) : ℂ) • k4 0 3
  simp only [map_star_add, mul_add, add_mul, k4_tr_smul]
  refine sum4_smul_congr ?_ ?_ ?_ ?_ <;>
    (simp only [p4StarSign_zero, p4StarSign_one, p4StarSign_three, p4TRSign_zero, p4TRSign_one,
      p4TRSign_two, p4TRSign_three, hTRSWSMMass, Pi.neg_apply, Real.sin_neg, Real.cos_neg];
      push_cast; ring)

/-- Helper `2 × 2` Weyl block parametrized by `b ∈ {1, -1}` in the `σˣ sᶻ` eigenbasis of
`hTRSWSM`. -/
noncomputable def trswsmBlock (Q δ b : ℝ) : BlochHamiltonian 3 2 where
  toFun k :=
    TauCeti.pauli ![Real.sin (k 0), Real.sin (k 1), b * hTRSWSMMass Q k + δ * Real.sin (k 2)]
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;>
      simp only [TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hTRSWSMMass] <;> fun_prop
  isHermitian k := TauCeti.isHermitian_pauli _
  periodic k i := by simp only [hTRSWSMMass, sin_add_two_pi_coord, cos_add_two_pi_coord]

@[simp] theorem trswsmBlock_apply (Q δ b : ℝ) (k : Fin 3 → ℝ) :
    trswsmBlock Q δ b k =
      TauCeti.pauli ![Real.sin (k 0), Real.sin (k 1), b * hTRSWSMMass Q k + δ * Real.sin (k 2)] :=
  (rfl)

/-- Upper `2 × 2` Weyl block of `hTRSWSM` in the `σˣ sᶻ` eigenbasis. -/
noncomputable def hTRSWSMPlus (Q δ : ℝ) : BlochHamiltonian 3 2 := trswsmBlock Q δ 1

theorem hTRSWSMPlus_def (Q δ : ℝ) : hTRSWSMPlus Q δ = trswsmBlock Q δ 1 := (rfl)

/-- Lower `2 × 2` Weyl block of `hTRSWSM` in the `σˣ sᶻ` eigenbasis. -/
noncomputable def hTRSWSMMinus (Q δ : ℝ) : BlochHamiltonian 3 2 := trswsmBlock Q δ (-1)

theorem hTRSWSMMinus_def (Q δ : ℝ) : hTRSWSMMinus Q δ = trswsmBlock Q δ (-1) := (rfl)

private def trswsmW : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, -1, 0; 0, -1, 0, 1]

private def blockDiag2 (P M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![P 0 0, P 0 1, 0, 0; P 1 0, P 1 1, 0, 0; 0, 0, M 0 0, M 0 1; 0, 0, M 1 0, M 1 1]

private theorem blockDiag2_det (P M : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiag2 P M).det = P.det * M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    Fin.isValue, Matrix.submatrix_apply, blockDiag2, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.det_fin_three, Matrix.det_fin_two]
  dsimp [Fin.succAbove]; norm_num; ring

/-- Closed-form determinant of `hTRSWSM Q δ k`, obtained by orthogonal block diagonalization into
`hTRSWSMPlus` and `hTRSWSMMinus`. -/
theorem hTRSWSM_det (Q δ : ℝ) (k : Fin 3 → ℝ) :
    (hTRSWSM Q δ k).det =
      (((Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + (hTRSWSMMass Q k + δ * Real.sin (k 2)) ^ 2) *
        (Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 +
          (hTRSWSMMass Q k - δ * Real.sin (k 2)) ^ 2) : ℝ) : ℂ) := by
  have s0 : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by decide
  have s1 : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
  have s2 : finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) := by decide
  have s3 : finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by decide
  have htw : trswsmWᵀ * trswsmW = (2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [trswsmW, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hbasis :
      (trswsmWᵀ * kron4 pauliZ pauliX * trswsmW = (2 : ℂ) • blockDiag2 pauliX pauliX) ∧
      (trswsmWᵀ * kron4 pauliZ pauliY * trswsmW = (2 : ℂ) • blockDiag2 pauliY pauliY) ∧
      (trswsmWᵀ * kron4 pauliX pauliI * trswsmW = (2 : ℂ) • blockDiag2 pauliZ (-pauliZ)) ∧
      (trswsmWᵀ * kron4 pauliI pauliZ * trswsmW = (2 : ℂ) • blockDiag2 pauliZ pauliZ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [trswsmW, blockDiag2, kron4_def, s0, s1, s2, s3, pauliI_eq_one, Matrix.one_apply,
        pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of, Matrix.mul_apply, Fin.sum_univ_four] <;> ring)
  have hbd : trswsmWᵀ * hTRSWSM Q δ k * trswsmW =
      (2 : ℂ) • blockDiag2 (hTRSWSMPlus Q δ k) (hTRSWSMMinus Q δ k) := by
    simp only [hTRSWSM_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hbasis.1,
      hbasis.2.1, hbasis.2.2.1, hbasis.2.2.2, smul_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockDiag2, hTRSWSMPlus, hTRSWSMMinus, trswsmBlock_apply, TauCeti.pauli_apply,
        pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of] <;> ring
  have hd := congrArg Matrix.det hbd
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, htw, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, Matrix.det_smul, Fintype.card_fin,
    blockDiag2_det] at hd
  have hdet := mul_left_cancel₀ (by norm_num : (2 : ℂ) ^ 4 ≠ 0) hd
  rw [hdet, hTRSWSMPlus_def, hTRSWSMMinus_def, trswsmBlock_apply, trswsmBlock_apply,
    TauCeti.det_pauli, TauCeti.det_pauli, neg_mul_neg]
  push_cast; simp [dotProduct, Fin.sum_univ_three]; ring

/-- Exact zero-energy gapless locus of `hTRSWSM Q δ`. -/
theorem hTRSWSM_gapless_iff (Q δ : ℝ) (k : Fin 3 → ℝ) :
    ¬ (hTRSWSM Q δ).HasGapAt k 0 ↔
      Real.sin (k 0) = 0 ∧ Real.sin (k 1) = 0 ∧
        (hTRSWSMMass Q k = -δ * Real.sin (k 2) ∨ hTRSWSMMass Q k = δ * Real.sin (k 2)) := by
  rw [(hTRSWSM Q δ).not_hasGapAt_zero_iff_det, hTRSWSM_det, Complex.ofReal_eq_zero, mul_eq_zero]
  have hsq (a b c : ℝ) : a ^ 2 + b ^ 2 + c ^ 2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 :=
    ⟨fun h => ⟨by nlinarith [sq_nonneg b, sq_nonneg c], by nlinarith [sq_nonneg a, sq_nonneg c],
      by nlinarith [sq_nonneg a, sq_nonneg b]⟩, fun ⟨ha, hb, hc⟩ => by simp [ha, hb, hc]⟩
  rw [hsq, hsq]
  exact ⟨fun h => h.elim (fun ⟨h0, h1, _⟩ => ⟨h0, h1, Or.inl (by linarith)⟩)
      fun ⟨h0, h1, _⟩ => ⟨h0, h1, Or.inr (by linarith)⟩,
    fun ⟨h0, h1, hm⟩ => hm.elim (fun _ => Or.inl ⟨h0, h1, by linarith⟩)
      fun _ => Or.inr ⟨h0, h1, by linarith⟩⟩

private theorem trswsm_cos_add_sin_unique {Q δ z₁ z₂ : ℝ} (hQ0 : 0 < Q) (hQpi : Q < Real.pi)
    (hδ : 0 < δ) (hz₁ : z₁ ∈ Set.Icc 0 Real.pi) (hz₂ : z₂ ∈ Set.Icc 0 Real.pi)
    (h1 : Real.cos z₁ + δ * Real.sin z₁ = Real.cos Q)
    (h2 : Real.cos z₂ + δ * Real.sin z₂ = Real.cos Q) : z₁ = z₂ := by
  by_contra hne; wlog hlt : z₁ < z₂ generalizing z₁ z₂
  · exact this hz₂ hz₁ h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  set s := (z₁ + z₂) / 2; set d := (z₂ - z₁) / 2
  have hs : s ∈ Set.Ioo 0 Real.pi :=
    ⟨by dsimp [s]; linarith [hz₁.1], by dsimp [s]; linarith [hz₂.2]⟩
  have hd : d ∈ Set.Ioc 0 (Real.pi / 2) :=
    ⟨by dsimp [d]; linarith, by dsimp [d]; linarith [hz₁.1, hz₂.2]⟩
  have hsd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2, Real.pi_pos])
  have hss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hsd_eq : Real.cos (s - d) + δ * Real.sin (s - d) =
      Real.cos (s + d) + δ * Real.sin (s + d) := by
    rw [show s - d = z₁ by ring, show s + d = z₂ by ring, h1, h2]
  rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add] at hsd_eq
  have htan : Real.sin s = δ * Real.cos s := by
    have hz : (Real.sin s - δ * Real.cos s) * Real.sin d = 0 := by linarith
    linarith [(mul_eq_zero.mp hz).resolve_right hsd.ne']
  have hcs : 0 < Real.cos s := by
    by_contra hc; push Not at hc; linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hc]
  have hle_d : Real.cos s ≤ Real.cos d := Real.strictAntiOn_cos.antitoneOn
    ⟨hd.1.le, by linarith [hd.2]⟩ ⟨hs.1.le, hs.2.le⟩ (by simp only [s, d]; linarith [hz₁.1])
  have htrig := congrArg (Real.cos s * ·)
    (show Real.cos (s - d) + δ * Real.sin (s - d) = Real.cos Q by rw [show s - d = z₁ by ring, h1])
  rw [Real.cos_sub, Real.sin_sub] at htrig
  have hprod : Real.cos s * Real.cos Q = Real.cos d := by
    calc Real.cos s * Real.cos Q
        = (Real.cos s ^ 2 + (δ * Real.cos s) * Real.sin s) * Real.cos d +
            (Real.cos s * Real.sin s - (δ * Real.cos s) * Real.cos s) * Real.sin d := by
          rw [← htrig]; ring
      _ = (Real.cos s ^ 2 + Real.sin s ^ 2) * Real.cos d := by rw [← htan]; ring
      _ = Real.cos d := by rw [Real.cos_sq_add_sin_sq, one_mul]
  linarith [mul_lt_of_lt_one_right hcs (cos_lt_one_of_pos_lt_pi hQ0 hQpi.le)]

private theorem trswsm_cos_sub_sin_unique {Q δ z₁ z₂ : ℝ} (hQ0 : 0 < Q) (hQpi : Q < Real.pi)
    (hδ : 0 < δ) (hz₁ : z₁ ∈ Set.Icc 0 Real.pi) (hz₂ : z₂ ∈ Set.Icc 0 Real.pi)
    (h1 : Real.cos z₁ - δ * Real.sin z₁ = Real.cos Q)
    (h2 : Real.cos z₂ - δ * Real.sin z₂ = Real.cos Q) : z₁ = z₂ := by
  have heq := trswsm_cos_add_sin_unique (Q := Real.pi - Q) (z₁ := Real.pi - z₁) (z₂ := Real.pi - z₂)
    (by linarith) (by linarith) hδ ⟨by linarith [hz₁.2], by linarith [hz₁.1]⟩
    ⟨by linarith [hz₂.2], by linarith [hz₂.1]⟩
    (by simp only [Real.cos_pi_sub, Real.sin_pi_sub]; linarith)
    (by simp only [Real.cos_pi_sub, Real.sin_pi_sub]; linarith)
  linarith

private theorem trswsm_block_deriv (Q δ b s : ℝ) :
    HasFDerivAt (trswsmBlock Q δ b).toFun
      (diagWeylCLM (b * (-Real.sin s) + δ * Real.cos s)) ![0, 0, s] := by
  have hc2 : HasFDerivAt (fun k : Fin 3 → ℝ => Real.cos (k 2))
      ((-Real.sin s) • coordCLM 2) ![0, 0, s] := by simpa using hasDerivAt_cos_coord 2 ![0, 0, s]
  have hmass : HasFDerivAt (hTRSWSMMass Q) ((-Real.sin s) • coordCLM 2) ![0, 0, s] := by
    have h1 := ((hc2.sub (by simpa using hasDerivAt_cos_coord 0 ![0, 0, s])).sub
      (by simpa using hasDerivAt_cos_coord 1 ![0, 0, s])).add_const (2 - Real.cos Q)
    simpa only [sub_zero] using h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun k => by dsimp [hTRSWSMMass]; ring)
  have heq : b • ((-Real.sin s) • coordCLM 2) + δ • (Real.cos s • coordCLM 2) =
      (b * (-Real.sin s) + δ * Real.cos s) • coordCLM 2 := by
    rw [smul_smul, smul_smul, ← add_smul]
  exact hasFDerivAt_pauli_vec (by simpa using hasDerivAt_sin_coord 0 ![0, 0, s])
    (by simpa using hasDerivAt_sin_coord 1 ![0, 0, s])
    (heq ▸ ((hmass.const_mul b).add ((hasDerivAt_sin_coord 2 ![0, 0, s]).const_mul δ)))

private theorem trswsm_vel_pos {Q δ z b : ℝ} (hQ0 : 0 < Q) (hQpi : Q < Real.pi)
    (hz : z ∈ Set.Ioo 0 Real.pi) (heq : Real.cos z + b * δ * Real.sin z = Real.cos Q) :
    0 < Real.sin z - b * δ * Real.cos z := by
  have hQlt := cos_lt_one_of_pos_lt_pi hQ0 hQpi.le
  have hQgt := neg_one_lt_cos_of_pos_lt_pi hQ0.le hQpi
  have hsinz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  by_contra hle; push Not at hle
  have hQsq : Real.cos Q ^ 2 < 1 := by nlinarith
  have hgt1 : 1 < (Real.cos z + b * δ * Real.sin z) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq z, sq_pos_of_pos hsinz, sq_nonneg (b * δ * Real.sin z)]
  linarith [show Real.cos Q ^ 2 = (Real.cos z + b * δ * Real.sin z) ^ 2 by rw [heq]]

/-- For `0 < Q < π` and `0 < δ < 1 - cos Q`, `hTRSWSM Q δ` has exactly four Weyl nodes in
`[-π, π]³` at `(0, 0, ±km)` and `(0, 0, ±kp)` with `0 < km < Q < kp < π`, equal chiralities at
opposite momenta (`+1` at `±km`, `-1` at `±kp`), vanishing net chirality, and vanishing layer
anomaly (`q_R¹ + q_R² = 0`, `q_L¹ + q_L² = 0`). -/
theorem hTRSWSM_four_nodes_and_cancellation {Q δ : ℝ} (hQ0 : 0 < Q) (hQpi : Q < Real.pi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - Real.cos Q) :
    ∃ km ∈ Set.Ioo 0 Q, ∃ kp ∈ Set.Ioo Q Real.pi,
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ (hTRSWSM Q δ).HasGapAt k 0 ↔
          k = ![0, 0, km] ∨ k = ![0, 0, -km] ∨ k = ![0, 0, kp] ∨ k = ![0, 0, -kp])) ∧
      (∃ Lm Lp : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        HasFDerivAt (hTRSWSMMinus Q δ).toFun Lm ![0, 0, km] ∧
        weylChirality (weylVelocity (Lm : _ →ₗ[ℝ] _)) = 1 ∧
        HasFDerivAt (hTRSWSMPlus Q δ).toFun Lp ![0, 0, -km] ∧
        weylChirality (weylVelocity (Lp : _ →ₗ[ℝ] _)) = 1) ∧
      (∃ Lp Lm : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        HasFDerivAt (hTRSWSMPlus Q δ).toFun Lp ![0, 0, kp] ∧
        weylChirality (weylVelocity (Lp : _ →ₗ[ℝ] _)) = -1 ∧
        HasFDerivAt (hTRSWSMMinus Q δ).toFun Lm ![0, 0, -kp] ∧
        weylChirality (weylVelocity (Lm : _ →ₗ[ℝ] _)) = -1) ∧
      (km - kp) + ((-km) - (-kp)) = 0 ∧
      (km ^ 3 - kp ^ 3) + ((-km) ^ 3 - (-kp) ^ 3) = 0 ∧
      km + (-km) = 0 ∧ kp + (-kp) = 0 ∧ (1 : ℤ) + 1 + (-1) + (-1) = 0 := by
  have hQlt := cos_lt_one_of_pos_lt_pi hQ0 hQpi.le
  have hQgt := neg_one_lt_cos_of_pos_lt_pi hQ0.le hQpi
  have hsinQ : 0 < Real.sin Q := Real.sin_pos_of_pos_of_lt_pi hQ0 hQpi
  let fp : ℝ → ℝ := fun z => Real.cos z - Real.cos Q - δ * Real.sin z
  let fm : ℝ → ℝ := fun z => Real.cos z - Real.cos Q + δ * Real.sin z
  obtain ⟨km, hkmI, hkm0⟩ := intermediate_value_Icc' hQ0.le
    (by fun_prop : Continuous fp).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (fp Q) (fp 0) from ⟨by simp [fp]; nlinarith, by simp [fp]; linarith⟩)
  obtain ⟨kp, hkpI, hkp0⟩ := intermediate_value_Icc' hQpi.le
    (by fun_prop : Continuous fm).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (fm Real.pi) (fm Q) from
      ⟨by simp [fm]; linarith, by simp [fm]; nlinarith⟩)
  have hkm_oo : km ∈ Set.Ioo 0 Q :=
    ⟨lt_of_le_of_ne hkmI.1 (fun h => by rw [← h] at hkm0; simp [fp] at hkm0; linarith),
      lt_of_le_of_ne hkmI.2 (fun h => by rw [h] at hkm0; simp only [fp] at hkm0; nlinarith)⟩
  have hkp_oo : kp ∈ Set.Ioo Q Real.pi :=
    ⟨lt_of_le_of_ne hkpI.1 (fun h => by rw [← h] at hkp0; simp only [fm] at hkp0; nlinarith),
      lt_of_le_of_ne hkpI.2 (fun h => by rw [h] at hkp0; simp [fm] at hkp0; linarith)⟩
  have hkm_eq : Real.cos km - δ * Real.sin km = Real.cos Q := by simp [fp] at hkm0; linarith
  have hkp_eq : Real.cos kp + δ * Real.sin kp = Real.cos Q := by simp [fm] at hkp0; linarith
  have hkm_cc : km ∈ Set.Icc 0 Real.pi := ⟨hkm_oo.1.le, hkm_oo.2.le.trans hQpi.le⟩
  have hkp_cc : kp ∈ Set.Icc 0 Real.pi := ⟨hQ0.le.trans hkp_oo.1.le, hkp_oo.2.le⟩
  refine ⟨km, hkm_oo, kp, hkp_oo, ?_, ?_, ?_, by ring, by ring, by ring, by ring, by norm_num⟩
  · intro k hk; rw [hTRSWSM_gapless_iff]; constructor
    · rintro ⟨hs0, hs1, hmass⟩
      have habs : |δ * Real.sin (k 2)| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le (Real.abs_sin_le_one _)
      have hbad : 2 - Real.cos (k 0) - Real.cos (k 1) < 2 := by
        have hb : hTRSWSMMass Q k < 1 - Real.cos Q := by
          rcases hmass with hm | hm <;> linarith [abs_le.mp habs]
        dsimp only [hTRSWSMMass] at hb; linarith [Real.neg_one_le_cos (k 2)]
      obtain ⟨h0, h1⟩ := xy_zero_of_sin_cos_lt_two (hk 0) (hk 1) hs0 hs1 hbad
      have hm_simp : Real.cos (k 2) - Real.cos Q = -δ * Real.sin (k 2) ∨
          Real.cos (k 2) - Real.cos Q = δ * Real.sin (k 2) := by
        simp only [hTRSWSMMass, h0, h1, Real.cos_zero] at hmass
        rcases hmass with h | h <;> [left; right] <;> linarith
      have hzI := hk 2
      have hk2 : k 2 = km ∨ k 2 = -km ∨ k 2 = kp ∨ k 2 = -kp := by
        rcases le_total 0 (k 2) with hz0 | hz0
        · rcases hm_simp with hm | hm
          · exact Or.inr (Or.inr (Or.inl (trswsm_cos_add_sin_unique hQ0 hQpi hδ0 ⟨hz0, hzI.2⟩
              hkp_cc (by linarith) hkp_eq)))
          · exact Or.inl (trswsm_cos_sub_sin_unique hQ0 hQpi hδ0 ⟨hz0, hzI.2⟩ hkm_cc
              (by linarith) hkm_eq)
        · have hnz : -k 2 ∈ Set.Icc 0 Real.pi := ⟨neg_nonneg.mpr hz0, by linarith [hzI.1]⟩
          rcases hm_simp with hm | hm
          · have := trswsm_cos_sub_sin_unique hQ0 hQpi hδ0 hnz hkm_cc
              (by rw [Real.cos_neg, Real.sin_neg]; linarith) hkm_eq
            exact Or.inr (Or.inl (by linarith))
          · have := trswsm_cos_add_sin_unique hQ0 hQpi hδ0 hnz hkp_cc
              (by rw [Real.cos_neg, Real.sin_neg]; linarith) hkp_eq
            exact Or.inr (Or.inr (Or.inr (by linarith)))
      rcases hk2 with h2 | h2 | h2 | h2 <;>
        [left; (right; left); (right; right; left); (right; right; right)] <;>
        (ext i; fin_cases i <;> assumption)
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨Real.sin_zero, Real.sin_zero, by
        simp only [hTRSWSMMass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.cos_zero, Real.cos_neg, Real.sin_neg]; first | (right; linarith) | (left; linarith)⟩
  · have hv := trswsm_vel_pos (b := -1) (δ := δ) hQ0 hQpi
      ⟨hkm_oo.1, hkm_oo.2.trans hQpi⟩ (by linarith)
    let a2 := Real.sin km + δ * Real.cos km
    exact ⟨diagWeylCLM a2, diagWeylCLM a2,
      by simpa only [hTRSWSMMinus, a2, neg_mul, one_mul, neg_neg] using
        trswsm_block_deriv Q δ (-1) km,
      weylChirality_diagWeylCLM_pos (by linarith),
      by simpa only [hTRSWSMPlus, a2, one_mul, Real.sin_neg, Real.cos_neg, neg_neg] using
        trswsm_block_deriv Q δ 1 (-km),
      weylChirality_diagWeylCLM_pos (by linarith)⟩
  · have hv := trswsm_vel_pos (b := 1) (δ := δ) hQ0 hQpi
      ⟨hQ0.trans hkp_oo.1, hkp_oo.2⟩ (by linarith)
    let b2 := -Real.sin kp + δ * Real.cos kp
    exact ⟨diagWeylCLM b2, diagWeylCLM b2,
      by simpa only [hTRSWSMPlus, b2, one_mul] using trswsm_block_deriv Q δ 1 kp,
      weylChirality_diagWeylCLM_neg (by linarith),
      by simpa only [hTRSWSMMinus, b2, neg_mul, one_mul, neg_neg, Real.sin_neg, Real.cos_neg] using
        trswsm_block_deriv Q δ (-1) (-kp),
      weylChirality_diagWeylCLM_neg (by linarith)⟩

/-! ## 2. Table 1 Converse Summary (`tab:results`, `arxiv.tex:129-141`) -/

/-- Bundled verification of all six realized converse cells of Table 1 (`tab:results`) using the
canonical model definitions across the lattice converse modules:
1. Fine-tuned single Dirac semimetal (`hFT`, `hFTPerturbed`);
2. Almost-local single Dirac node models (`h1DSMBdG`, `symS1`, `h1DSMBdGOther`, `tildeC2`);
3. Time-reversal-broken two-node Weyl semimetal (`hWSM`);
4. Non-symmorphic time-reversal-broken single Dirac semimetal (`hDSMRepaired`, `c2zScrew`);
5. Time-reversal invariant multi-Dirac semimetals (distorted spinel `spinelHX`/`spinelHT`/
   `spinelHTp` and Fu–Kane–Mele `fkmHXx`/`fkmHXy`/`fkmHXz`);
6. Time-reversal invariant four-node Weyl semimetal (`hTRSWSM`). -/
theorem table1_converse_summary :
    (HasTimeReversalSymm hFT utTR4 ∧
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ hFT.HasGapAt k 0 ↔ k = 0)) ∧
      (∀ ε : ℝ, 0 < ε → HasTimeReversalSymm (hFTPerturbed ε) utTR4 ∧
        (hFTPerturbed ε).IsGapped 0)) ∧
    ((HasTimeReversalSymm h1DSMBdG utTR8 ∧
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ h1DSMBdG.HasGapAt k 0 ↔ k = 0)) ∧
      (∀ k : Fin 3 → ℝ, symS1 k * h1DSMBdG k = h1DSMBdG k * symS1 k) ∧
      (∃ k : Fin 3 → ℝ, symS1 k ≠ 0 ∧ symS1 k ^ 2 ≠ 1) ∧
      (∃ k₁ k₂ : Fin 3 → ℝ, symS1 k₁ ≠ symS1 k₂)) ∧
      (HasTimeReversalSymm h1DSMBdGOther utTR8 ∧
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ h1DSMBdGOther.HasGapAt k 0 ↔ k = 0)) ∧
      (∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
        (∀ k : Fin 3 → ℝ,
          (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) * h1DSMBdGOther k *
            star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) = h1DSMBdGOther ![-k 0, -k 1, k 2]) ∧
        (∃ k : Fin 3 → ℝ, ∀ φ : ℝ,
          (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) *
            (u1VBdG (Real.pi / 2) : Matrix (Fin 8) (Fin 8) ℂ) *
            star (tildeC2 ε k : Matrix (Fin 8) (Fin 8) ℂ) ≠
            (u1VBdG φ : Matrix (Fin 8) (Fin 8) ℂ))))) ∧
    (∀ Q : ℝ, 0 < Q → Q < Real.pi / 2 →
      (∀ UT : Matrix.unitaryGroup (Fin 2) ℂ, ¬ HasTimeReversalSymm (hWSM Q) UT) ∧
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ (hWSM Q).HasGapAt k 0 ↔ k = ![0, 0, Q] ∨ k = ![0, 0, Real.pi - Q])) ∧
      (∃ L₁ L₂ : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
        HasFDerivAt (hWSM Q).toFun L₁ ![0, 0, Q] ∧
        weylChirality (weylVelocity (L₁ : _ →ₗ[ℝ] _)) = -1 ∧
        HasFDerivAt (hWSM Q).toFun L₂ ![0, 0, Real.pi - Q] ∧
        weylChirality (weylVelocity (L₂ : _ →ₗ[ℝ] _)) = 1)) ∧
    ((∀ UT : Matrix.unitaryGroup (Fin 4) ℂ, ¬ HasTimeReversalSymm hDSMRepaired UT) ∧
      (∀ k : Fin 3 → ℝ,
        (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) * hDSMRepaired k *
          star (c2zScrew (k 2) : Matrix (Fin 4) (Fin 4) ℂ) = hDSMRepaired ![-k 0, -k 1, k 2]) ∧
      (∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
        (¬ hDSMRepaired.HasGapAt k 0 ↔ k = 0))) ∧
    ((∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        ¬ ∃ n : Fin 3 → ℤ,
          spinelT a b c - spinelTp a b c = ∑ i, (n i : ℝ) • spinelRecipVec a b c i) ∧
      (∀ ts tl lss lsl lll γ : ℝ, ts ≠ tl → (spinelHX ts tl lss lsl lll γ 0).det ≠ 0) ∧
      (∀ ts tl lss lsl lll γ q,
        spinelC2xOp * spinelHT ts tl lss lsl lll γ q * star spinelC2xOp =
          spinelHTp ts tl lss lsl lll γ ![q 0, -q 1, -q 2]) ∧
      (∀ a : ℝ, a ≠ 0 → ∀ i j : Fin 3, i ≠ j →
        ¬ ∃ n : Fin 3 → ℤ, fkmX a i - fkmX a j = ∑ m, (n m : ℝ) • fkmG a m) ∧
      (∀ t lso a q,
        (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (fkmHXx t lso a (-q)).map star *
          star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = fkmHXx t lso a q ∧
        (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (fkmHXy t lso a (-q)).map star *
          star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = fkmHXy t lso a q ∧
        (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (fkmHXz t lso a (-q)).map star *
          star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = fkmHXz t lso a q)) ∧
    ((∀ Q δ : ℝ, HasTimeReversalSymm (hTRSWSM Q δ) utTR4) ∧
      (∀ Q δ : ℝ, 0 < Q → Q < Real.pi → 0 < δ → δ < 1 - Real.cos Q →
        ∃ km ∈ Set.Ioo 0 Q, ∃ kp ∈ Set.Ioo Q Real.pi,
          ∀ k : Fin 3 → ℝ, (∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) →
            (¬ (hTRSWSM Q δ).HasGapAt k 0 ↔
              k = ![0, 0, km] ∨ k = ![0, 0, -km] ∨ k = ![0, 0, kp] ∨ k = ![0, 0, -kp]))) := by
  refine ⟨⟨hFT_hasTimeReversalSymm, fun _ hk => hFT_unique_node_Icc hk,
      fun _ hε => ⟨hFTPerturbed_hasTimeReversalSymm _, hFTPerturbed_gapped hε⟩⟩,
    ⟨⟨h1DSMBdG_hasTimeReversalSymm, fun _ hk => h1DSMBdG_unique_node_Icc hk,
        symS1_comm_h1DSMBdG, symS1_nonquantized, symS1_not_onSite⟩,
      ⟨h1DSMBdGOther_hasTimeReversalSymm, fun _ hk => h1DSMBdGOther_unique_node_Icc hk,
        fun _ hε hε2 => ⟨h1DSMBdGOther_tildeC2_symm hε, tildeC2_not_normalizing_u1V hε hε2⟩⟩⟩,
    fun Q hQ0 hQpi => ?_,
    ⟨hDSMRepaired_breaks_tr, hDSMRepaired_c2zScrew,
      fun _ hk => hDSMRepaired_unique_node_Icc hk⟩,
    ⟨fun _ _ _ ha hb hc => spinel_T_Tp_inequiv ha hb hc,
      fun _ _ _ _ _ _ ht => (spinelHX_gapped_at_zero _ _ _ _ _ _ ht).2,
      spinel_c2x_relates_HT_HTp, fun _ ha _ _ hij => fkm_X_inequiv ha hij, fkmHX_tr_symm⟩,
    ⟨hTRSWSM_hasTimeReversalSymm, fun _ _ hQ0 hQpi hδ0 hδ1 =>
      let ⟨km, hkm, kp, hkp, hnodes, _⟩ := hTRSWSM_four_nodes_and_cancellation hQ0 hQpi hδ0 hδ1
      ⟨km, hkm, kp, hkp, hnodes⟩⟩⟩
  obtain ⟨L₁, hL₁, _, hc₁⟩ := hWSM_weyl_left hQ0.le hQpi
  obtain ⟨L₂, hL₂, _, hc₂⟩ := hWSM_weyl_right hQ0.le hQpi
  exact ⟨hWSM_breaks_tr Q, fun _ hk => hWSM_node_iff_Icc hQ0 hQpi hk,
    ⟨L₁, L₂, hL₁, hc₁, hL₂, hc₂⟩⟩

end Papers.arxiv_2508_19329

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

public import Papers.arxiv_2508_19329.MatrixPauliTools
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Distorted Dirac Spinel (`sec:spinel`, App. C) and Diamond Fu–Kane–Mele (`sec:FKM`, App. D)

Formalization of Sections 4.4.1–4.4.2 and Appendices C–D of `arXiv:2508.19329v1` under standard
Lean axioms:
- Distorted Dirac spinel (space group 74): reciprocal lattice, inequivalence of `T` and `T'`,
  `T_{t_3}` CDW obstruction (`arxiv.tex:1699`), `H_X`/`H_T`/`H_{T'}`, `C_{2x}`, non-symmorphic
  `C_{2z}^y`, little-group protection, LLL chiral anomaly cancellation, and the Appendix C line
  1733 `T' + g₂` vs `T' + g₃` discrepancy.
- Fu–Kane–Mele diamond lattice model (space group 227): `X^x`/`X^y`/`X^z` inequivalence,
  `H_{X^r}`, `C_{2α}`, `M_z Θ` protections, axis expansion vs the Appendix D line 1935
  `k_z / (2a)` vs `k_z a / 2` discrepancy, and the line 1955 `σ^z` TR-even vs `s^z` TR-odd check.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

private theorem eq_zero_of_k4_flip {c d : Fin 4} {r : ℝ}
    (h : (-(r : ℂ)) • k4 c d = (r : ℂ) • k4 c d) : r = 0 := by
  have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M * k4 c d) h
  rw [neg_smul, neg_mul, smul_mul_assoc, k4_sq] at hm
  have h00 := congrFun (congrFun hm 0) 0
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Complex.ofReal_eq_zero.mp (eq_zero_of_eq_neg (by linear_combination -h00))

/-! ## 1. Distorted Dirac Spinel Model (`sec:spinel`, `app:distorteddirac`) -/

/-- Reciprocal lattice vectors `g₁, g₂, g₃` of the body-centered orthorhombic Dirac spinel. -/
noncomputable def spinelRecipVec (a b c : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![2 * Real.pi / a, 2 * Real.pi / b, 0]
  | 1 => ![0, 2 * Real.pi / b, 2 * Real.pi / c]
  | 2 => ![2 * Real.pi / a, 0, 2 * Real.pi / c]

/-- Orthorhombic unit translation vectors `a ê_x, b ê_y, c ê_z`. -/
def spinelPrimVec (a b c : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![a, 0, 0]
  | 1 => ![0, b, 0]
  | 2 => ![0, 0, c]

/-- BCO half-translation vector `t₃ = (a/2, b/2, c/2)` (`arxiv.tex:1169`). -/
noncomputable def spinelT3 (a b c : ℝ) : Fin 3 → ℝ := ![a / 2, b / 2, c / 2]

/-- High-symmetry point `X` of the distorted Dirac spinel (`arxiv.tex:1184`). -/
noncomputable def spinelX (_a _b c : ℝ) : Fin 3 → ℝ := ![0, 0, 2 * Real.pi / c]
/-- High-symmetry point `T` of the distorted Dirac spinel (`arxiv.tex:1184`). -/
noncomputable def spinelT (a b _c : ℝ) : Fin 3 → ℝ := ![Real.pi / a, Real.pi / b, 0]
/-- High-symmetry point `T'` of the distorted Dirac spinel (`arxiv.tex:1184`). -/
noncomputable def spinelTp (a b _c : ℝ) : Fin 3 → ℝ := ![Real.pi / a, -Real.pi / b, 0]

/-- `T` and `T'` are inequivalent in the BCO Brillouin zone (`arxiv.tex:1186`). -/
theorem spinel_T_Tp_inequiv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ ∃ n : Fin 3 → ℤ,
      spinelT a b c - spinelTp a b c = ∑ i, (n i : ℝ) • spinelRecipVec a b c i := by
  rintro ⟨n, hn⟩
  have h0 := congrFun hn 0; have h1 := congrFun hn 1; have h2 := congrFun hn 2
  simp only [Pi.sub_apply, Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    spinelT, spinelTp, spinelRecipVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hm {x : ℝ} {k : ℤ} (hx : x ≠ 0) (h : (k : ℝ) * (2 * Real.pi / x) = 0) : k = 0 := by
    exact_mod_cast (mul_eq_zero.mp h).resolve_right (div_ne_zero (by positivity) hx)
  have z0 := hm ha (by push_cast; linear_combination -h0 : ((n 0 + n 2 : ℤ) : ℝ) * _ = 0)
  have z1 := hm hb (by push_cast; linear_combination -h1 : ((n 0 + n 1 - 1 : ℤ) : ℝ) * _ = 0)
  have z2 := hm hc (by push_cast; linear_combination -h2 : ((n 1 + n 2 : ℤ) : ℝ) * _ = 0)
  omega

/-- `2T = g₁`, `2T' = g₃ - g₂`, and `2X = -g₁ + g₂ + g₃` lie in the reciprocal lattice. -/
theorem spinel_T_Tp_X_isTRIM (a b c : ℝ) :
    (2 : ℝ) • spinelT a b c = spinelRecipVec a b c 0 ∧
      (2 : ℝ) • spinelTp a b c = spinelRecipVec a b c 2 - spinelRecipVec a b c 1 ∧
      (2 : ℝ) • spinelX a b c =
        -spinelRecipVec a b c 0 + spinelRecipVec a b c 1 + spinelRecipVec a b c 2 := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
    fin_cases i <;> simp [spinelT, spinelTp, spinelX, spinelRecipVec] <;> ring

/-- **Erratum 6 (App. C line 1733)**: `T' + g₂ = (π/a, π/b, 2π/c)` while `T' + g₃ ≠ (π, π, 2π)`
at unit constants, and `(0, 0, 4π/c) = g₂ + g₃ - g₁`. -/
theorem spinel_Tp_add_g2 (a b c : ℝ) :
    spinelTp a b c + spinelRecipVec a b c 1 = ![Real.pi / a, Real.pi / b, 2 * Real.pi / c] := by
  ext i; fin_cases i <;> simp [spinelTp, spinelRecipVec]; ring

theorem spinel_Tp_add_g3_ne :
    spinelTp 1 1 1 + spinelRecipVec 1 1 1 2 ≠ ![Real.pi, Real.pi, 2 * Real.pi] := by
  intro h; have h0 := congrFun h 0; simp [spinelTp, spinelRecipVec] at h0

theorem spinel_kz_period_4pi (a b c : ℝ) :
    ![0, 0, 4 * Real.pi / c] =
      spinelRecipVec a b c 1 + spinelRecipVec a b c 2 - spinelRecipVec a b c 0 := by
  ext i; fin_cases i <;> simp [spinelRecipVec]; ring

/-- Half-translation `T_{t₃}` distinguishes `T` and `T' + g₂` (phase `-1`), whereas primitive
lattice translations `(a ê_x, b ê_y, c ê_z)` leave `(T' + g₂) - T = (0, 0, 2π/c)` invariant
(`arxiv.tex:1699`). -/
theorem spinel_t3_forbids_T_Tp_cdw {a b c : ℝ} (hc : c ≠ 0) :
    let q : Fin 3 → ℝ := (spinelTp a b c + spinelRecipVec a b c 1) - spinelT a b c
    q = ![0, 0, 2 * Real.pi / c] ∧
      (∀ i : Fin 3, Complex.exp (I * (q ⬝ᵥ spinelPrimVec a b c i)) = 1) ∧
      Complex.exp (I * (q ⬝ᵥ spinelT3 a b c)) = -1 := by
  intro q
  have hq : q = ![0, 0, 2 * Real.pi / c] := by
    ext i; fin_cases i <;> simp [q, spinelTp, spinelRecipVec, spinelT]; ring
  refine ⟨hq, fun i => ?_, ?_⟩
  · rw [hq]; fin_cases i
    · simp [spinelPrimVec, dotProduct, Fin.sum_univ_three]
    · simp [spinelPrimVec, dotProduct, Fin.sum_univ_three]
    · have hc0 : (2 * Real.pi / c) * c = 2 * Real.pi := by field_simp
      simp [spinelPrimVec, dotProduct, Fin.sum_univ_three, hc0, mul_comm I,
        Complex.exp_two_pi_mul_I]
  · rw [hq]
    have hdot : ![(0 : ℝ), 0, 2 * Real.pi / c] ⬝ᵥ spinelT3 a b c = Real.pi := by
      simp [spinelT3, dotProduct, Fin.sum_univ_three]; field_simp
    rw [hdot, mul_comm I, Complex.exp_pi_mul_I]

/-- Low-energy Dirac Hamiltonian `H_X` of the distorted Dirac spinel (Eq. 1189). -/
noncomputable def spinelHX (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (((ts - tl) * q 1 + tl * q 2 : ℝ) : ℂ) • k4 2 0 +
    ((((1 - 4 * γ) * lsl + 4 * γ * lss) * q 1 : ℝ) : ℂ) • k4 3 1 +
    ((((1 - 4 * γ) * lll + 4 * γ * lsl) * q 0 : ℝ) : ℂ) • k4 3 2 +
    ((2 * (ts - tl) : ℝ) : ℂ) • k4 1 0

/-- Low-energy Dirac Hamiltonian `H_T` of the distorted Dirac spinel (Eq. 1192). -/
noncomputable def spinelHT (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((-(ts * q 1 + tl * q 0) : ℝ) : ℂ) • k4 2 0 +
    (((4 * γ * lsl * q 1 - (1 - 4 * γ) * lll * q 0) : ℝ) : ℂ) • k4 3 2 +
    ((-(4 * γ * lss * q 1 - (1 - 4 * γ) * lsl * q 0) : ℝ) : ℂ) • k4 3 1 +
    ((-lsl * q 2 : ℝ) : ℂ) • k4 3 3

/-- Low-energy Dirac Hamiltonian `H_{T'}` of the distorted Dirac spinel (Eq. 1195). -/
noncomputable def spinelHTp (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((-(ts * q 1 - tl * q 0) : ℝ) : ℂ) • k4 2 0 +
    ((-(4 * γ * lsl * q 1 + (1 - 4 * γ) * lll * q 0) : ℝ) : ℂ) • k4 3 2 +
    ((-(4 * γ * lss * q 1 + (1 - 4 * γ) * lsl * q 0) : ℝ) : ℂ) • k4 3 1 +
    ((lsl * q 2 : ℝ) : ℂ) • k4 3 3

theorem spinelHX_sq (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    spinelHX ts tl lss lsl lll γ q ^ 2 =
      ((((ts - tl) * q 1 + tl * q 2) ^ 2 +
        (((1 - 4 * γ) * lsl + 4 * γ * lss) * q 1) ^ 2 +
        (((1 - 4 * γ) * lll + 4 * γ * lsl) * q 0) ^ 2 +
        4 * (ts - tl) ^ 2 : ℝ) : ℂ) • 1 := by
  have h := k4_sum4_sq 2 0 3 1 3 2 1 0 (by decide)
    ((ts - tl) * q 1 + tl * q 2) (((1 - 4 * γ) * lsl + 4 * γ * lss) * q 1)
    (((1 - 4 * γ) * lll + 4 * γ * lsl) * q 0) (2 * (ts - tl))
  rw [spinelHX, h]; congr 2; ring

theorem spinelHX_gapped_at_zero (ts tl lss lsl lll γ : ℝ) (ht : ts ≠ tl) :
    spinelHX ts tl lss lsl lll γ 0 ^ 2 = ((4 * (ts - tl) ^ 2 : ℝ) : ℂ) • 1 ∧
      (spinelHX ts tl lss lsl lll γ 0).det ≠ 0 := by
  have hsq : spinelHX ts tl lss lsl lll γ 0 ^ 2 = ((4 * (ts - tl) ^ 2 : ℝ) : ℂ) • 1 := by
    simpa using spinelHX_sq ts tl lss lsl lll γ 0
  exact ⟨hsq, by rw [ne_eq, det_eq_zero_iff_of_sq_eq_smul_one hsq]; positivity [sub_ne_zero.mpr ht]⟩

theorem spinelHT_sq (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    spinelHT ts tl lss lsl lll γ q ^ 2 =
      (((ts * q 1 + tl * q 0) ^ 2 +
        (4 * γ * lsl * q 1 - (1 - 4 * γ) * lll * q 0) ^ 2 +
        (4 * γ * lss * q 1 - (1 - 4 * γ) * lsl * q 0) ^ 2 +
        (lsl * q 2) ^ 2 : ℝ) : ℂ) • 1 := by
  have h := k4_sum4_sq 2 0 3 2 3 1 3 3 (by decide)
    (-(ts * q 1 + tl * q 0)) (4 * γ * lsl * q 1 - (1 - 4 * γ) * lll * q 0)
    (-(4 * γ * lss * q 1 - (1 - 4 * γ) * lsl * q 0)) (-lsl * q 2)
  rw [spinelHT, h]; congr 2; ring

theorem spinelHTp_sq (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    spinelHTp ts tl lss lsl lll γ q ^ 2 =
      (((ts * q 1 - tl * q 0) ^ 2 +
        (4 * γ * lsl * q 1 + (1 - 4 * γ) * lll * q 0) ^ 2 +
        (4 * γ * lss * q 1 + (1 - 4 * γ) * lsl * q 0) ^ 2 +
        (lsl * q 2) ^ 2 : ℝ) : ℂ) • 1 := by
  have h := k4_sum4_sq 2 0 3 2 3 1 3 3 (by decide)
    (-(ts * q 1 - tl * q 0)) (-(4 * γ * lsl * q 1 + (1 - 4 * γ) * lll * q 0))
    (-(4 * γ * lss * q 1 + (1 - 4 * γ) * lsl * q 0)) (lsl * q 2)
  rw [spinelHTp, h]; congr 2; ring

/-- Space group 74 rotation operator `C_{2x} = i σˣ sˣ` relating `H_T` and `H_T'`. -/
def spinelC2xOp : Matrix (Fin 4) (Fin 4) ℂ := I • k4 1 1

theorem spinel_c2x_relates_HT_HTp (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    spinelC2xOp * spinelHT ts tl lss lsl lll γ q * star spinelC2xOp =
      spinelHTp ts tl lss lsl lll γ ![q 0, -q 1, -q 2] := by
  simp only [spinelC2xOp, spinelHT, spinelHTp, mul_add, add_mul]
  simp_rw [conj_unit_k4_smul I (by simp)]
  refine sum4_smul_congr ?_ ?_ ?_ ?_ <;>
    (simp only [p4CommSign_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring))

/-- Non-symmorphic `C_{2z}^y(k_y) = i diag(e^{-i k_y}, 1) ⊗ sᶻ` (`eq:1709`). -/
noncomputable def spinelC2zyOp (ky : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  I • kron4 (Matrix.diagonal ![Complex.exp (-I * ky), 1]) pauliZ

private theorem spinelC2zyOp_at_pm_pi {s : ℝ} (hs : Complex.exp (-I * s) = -1) :
    spinelC2zyOp s = (-I) • k4 3 3 := by
  rw [spinelC2zyOp, show Matrix.diagonal ![Complex.exp (-I * s), (1 : ℂ)] = (-1 : ℂ) • pauliZ by
    rw [hs, pauliZ_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    kron4_smul_left, smul_smul, mul_neg, mul_one, ← pauli4_three, ← k4_def]

theorem spinelC2zyOp_at_pi : spinelC2zyOp Real.pi = (-I) • k4 3 3 :=
  spinelC2zyOp_at_pm_pi <| by
    rw [show -I * (Real.pi : ℂ) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one]

theorem spinelC2zyOp_at_neg_pi : spinelC2zyOp (-Real.pi) = (-I) • k4 3 3 :=
  spinelC2zyOp_at_pm_pi <| by
    rw [show -I * ((-Real.pi : ℝ) : ℂ) = Real.pi * I by push_cast; ring, Complex.exp_pi_mul_I]

theorem spinel_c2zy_symm (ts tl lss lsl lll γ : ℝ) (q : Fin 3 → ℝ) :
    (spinelC2zyOp Real.pi * spinelHT ts tl lss lsl lll γ q *
        star (spinelC2zyOp Real.pi) =
      spinelHT ts tl lss lsl lll γ ![-q 0, -q 1, q 2]) ∧
    (spinelC2zyOp (-Real.pi) * spinelHTp ts tl lss lsl lll γ q *
        star (spinelC2zyOp (-Real.pi)) =
      spinelHTp ts tl lss lsl lll γ ![-q 0, -q 1, q 2]) := by
  rw [spinelC2zyOp_at_pi, spinelC2zyOp_at_neg_pi]
  constructor <;>
    (simp only [spinelHT, spinelHTp, mul_add, add_mul];
      simp_rw [conj_unit_k4_smul (-I) (by simp)];
      refine sum4_smul_congr ?_ ?_ ?_ ?_ <;>
        (simp only [p4CommSign_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; first | (norm_num; done) | (norm_num; ring)))

theorem spinel_c2zy_comm_TR :
    (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (spinelC2zyOp Real.pi).map star *
      star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = spinelC2zyOp Real.pi := by
  rw [spinelC2zyOp_at_pi,
    show ((-I) • k4 3 3).map star = I • (((1 : ℝ) : ℂ) • k4 3 3).map star by ext i j; simp,
    mul_smul_comm, smul_mul_assoc, k4_tr_smul]
  simp

theorem spinel_c2zy_forbids_masses (c : ℝ) :
    (spinelC2zyOp Real.pi * ((c : ℂ) • kron4 pauliX pauliI) *
        star (spinelC2zyOp Real.pi) = (c : ℂ) • kron4 pauliX pauliI → c = 0) ∧
    (spinelC2zyOp Real.pi * ((c : ℂ) • kron4 pauliY pauliI) *
        star (spinelC2zyOp Real.pi) = (c : ℂ) • kron4 pauliY pauliI → c = 0) ∧
    (spinelC2zyOp Real.pi * ((c : ℂ) • kron4 pauliY pauliZ) *
        star (spinelC2zyOp Real.pi) = (c : ℂ) • kron4 pauliY pauliZ → c = 0) := by
  rw [spinelC2zyOp_at_pi, ← pauli4_zero, ← pauli4_one, ← pauli4_two, ← pauli4_three,
    ← k4_def, ← k4_def, ← k4_def]
  exact ⟨k4_anti_forbids (-I) (by simp) 3 3 1 0 (by decide) c,
    k4_anti_forbids (-I) (by simp) 3 3 2 0 (by decide) c,
    k4_anti_forbids (-I) (by simp) 3 3 2 3 (by decide) c⟩

/-- Little group `{C_{2z}^y, P, Θ}` at `T` and `T'` allows only real scalar chemical-potential
shifts (`arxiv.tex:1721`), fixing the 4-fold Dirac node at `q = 0`. -/
theorem spinel_littleGroup_only_scalar {M : Matrix (Fin 4) (Fin 4) ℂ} (hH : M.IsHermitian)
    (hTR : (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * M.map star *
      star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = M)
    (hC2 : spinelC2zyOp Real.pi * M * star (spinelC2zyOp Real.pi) = M)
    (hP : kron4 pauliX pauliI * M * kron4 pauliX pauliI = M) :
    ∃ c : ℝ, M = (c : ℂ) • 1 := by
  have hsym (i j : Fin 4) : star (M j i) = M i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  have hk433 : k4 3 3 * M * k4 3 3 = M := by
    have hs : star ((-I) • k4 3 3) = I • k4 3 3 := by
      rw [star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
        Matrix.star_eq_conjTranspose, (k4_isHermitian 3 3).eq]
    rw [spinelC2zyOp_at_pi, hs] at hC2
    simpa only [neg_smul, neg_mul, smul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
      I_mul_I, one_smul] using hC2
  have hkdiag : k4 3 3 = Matrix.diagonal ![1, -1, -1, 1] := k4_three_three_diagonal
  have hkill {i j : Fin 4}
      (hij : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) :
      M i j = 0 := by
    have h := congrFun (congrFun hk433 i) j
    rw [hkdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact eq_zero_of_eq_neg (by simp at h; exact h.symm)
  have hP_at (i j : Fin 4) := congrFun (congrFun hP i) j
  have hTR_at (i j : Fin 4) := congrFun (congrFun hTR i) j
  have hXI_mul (u v b c : Fin 2) :
      (kron4 pauliX pauliI * M * kron4 pauliX pauliI)
          (finProdFinEquiv (u, v)) (finProdFinEquiv (b, c)) =
        M (finProdFinEquiv (1 - u, v)) (finProdFinEquiv (1 - b, c)) := by
    rw [mat4_mul_apply]
    have hinner (x y : Fin 2) : (kron4 pauliX pauliI * M)
        (finProdFinEquiv (u, v)) (finProdFinEquiv (x, y)) = M (finProdFinEquiv (1 - u, v))
          (finProdFinEquiv (x, y)) := by
      rw [mat4_mul_apply]
      fin_cases u <;> fin_cases v <;>
        simp [Fin.sum_univ_two, kron4_def, pauliX_eq_of, pauliI_eq_one]
    simp_rw [hinner]
    fin_cases b <;> fin_cases c <;>
      simp [Fin.sum_univ_two, kron4_def, pauliX_eq_of, pauliI_eq_one]
  have f00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
  have f01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := rfl
  have f10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := rfl
  have f11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := rfl
  have h03_p : M 2 1 = M 0 3 := by
    have h := hP_at (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
      (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))
    rw [hXI_mul] at h; simpa [f00, f11, f10, f01] using h
  have h22 : M 2 2 = M 0 0 := by
    have h := hP_at (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))
    rw [hXI_mul] at h; simpa [f00, f10] using h
  have h33 : M 3 3 = M 1 1 := by
    have h := hP_at (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
      (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))
    rw [hXI_mul] at h; simpa [f01, f11] using h
  have h03_tr : -star (M 1 2) = M 0 3 := by
    have h := hTR_at 0 3; rw [utTR4_star_explicit, utTR4_explicit] at h
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using h
  have h11 : M 1 1 = M 0 0 := by
    have h := congrArg star (by
      have ht := hTR_at 0 0; rw [utTR4_star_explicit, utTR4_explicit] at ht
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] using ht :
        star (M 1 1) = M 0 0)
    rwa [star_star, hsym 0 0] at h
  have h03 : M 0 3 = 0 := eq_zero_of_eq_neg <| by
    have h12 := congrArg star (hsym 1 2)
    rw [star_star, ← neg_neg (star (M 1 2)), h03_tr] at h12; exact h03_p.symm.trans h12
  have h01 : M 0 1 = 0 := hkill (Or.inl ⟨rfl, rfl⟩)
  have h02 : M 0 2 = 0 := hkill (Or.inr <| Or.inl ⟨rfl, rfl⟩)
  have h13 : M 1 3 = 0 := hkill (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl⟩)
  have h23 : M 2 3 = 0 := hkill (Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl⟩)
  have hM00 : M 0 0 = ((M 0 0).re : ℂ) := by
    have him := congrArg Complex.im (hsym 0 0)
    simp at him; exact Complex.ext rfl (by simp; linarith)
  refine ⟨(M 0 0).re, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h13, h23, h03, h22, h33, h11, ← hM00, ← hsym 1 0, ← hsym 2 0, ← hsym 3 1,
      ← hsym 3 2, ← hsym 3 0, show M 2 1 = 0 from h03_p.trans h03,
      show M 1 2 = 0 from by rw [← hsym 1 2, h03_p.trans h03, star_zero]]

/-- Lowest-Landau-level mass along `(π, π, k_z)` (`eq:1735`, `1777`, `1803`). -/
noncomputable def spinelHAxisMass (lsl kz : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-2 * lsl * Real.sin (kz / 2) : ℝ) : ℂ) • k4 3 3

theorem spinel_axis_mass_eigenvalues (lsl kz : ℝ) :
    let χ : Fin 4 → ℂ := ![0, 0, 1, 0]
    let η : Fin 4 → ℂ := ![0, 0, 0, 1]
    spinelC2zyOp Real.pi *ᵥ χ = I • χ ∧
      spinelC2zyOp Real.pi *ᵥ η = (-I) • η ∧
      spinelHAxisMass lsl kz *ᵥ χ = (2 * lsl * Real.sin (kz / 2) : ℂ) • χ ∧
      spinelHAxisMass lsl kz *ᵥ η = (-2 * lsl * Real.sin (kz / 2) : ℂ) • η := by
  dsimp only
  rw [spinelC2zyOp_at_pi, spinelHAxisMass, k4_three_three_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

/-- Rotation charge operator `Q_{cz} = -σ^z s^z / 2` (`C_{2z} = e^{iπ Q_{cz}}`, App. C/D). -/
noncomputable def c2zChargeOp : Matrix (Fin 4) (Fin 4) ℂ := (-(1 / 2 : ℂ)) • k4 3 3

theorem c2zChargeOp_eigenvalues :
    let χ : Fin 4 → ℂ := ![0, 0, 1, 0]
    let η : Fin 4 → ℂ := ![0, 0, 0, 1]
    c2zChargeOp *ᵥ χ = ((1 / 2 : ℝ) : ℂ) • χ ∧
      c2zChargeOp *ᵥ η = (-(1 / 2 : ℝ) : ℂ) • η := by
  dsimp only; rw [c2zChargeOp, k4_three_three_diagonal]
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

private theorem hasDerivAt_mul_sin_mul (c ω x : ℝ) :
    HasDerivAt (fun t : ℝ => c * Real.sin (t * ω)) (c * ω * Real.cos (x * ω)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * ω) ω x := by simpa using (hasDerivAt_id x).mul_const ω
  have h2 := (h1.sin).const_mul c
  convert h2 using 1; ring

theorem spinel_axis_chirality_cancellation {lsl : ℝ} (hlsl : 0 < lsl) :
    let χ : Fin 4 → ℂ := ![0, 0, 1, 0]
    let η : Fin 4 → ℂ := ![0, 0, 0, 1]
    let dChi (kz : ℝ) : ℝ := 2 * lsl * Real.sin (kz / 2)
    let dEta (kz : ℝ) : ℝ := -2 * lsl * Real.sin (kz / 2)
    let dQ (kz : ℝ) : ℝ :=
      (if 0 < deriv dChi kz then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if 0 < deriv dEta kz then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
    c2zChargeOp *ᵥ χ = ((1 / 2 : ℝ) : ℂ) • χ ∧
      c2zChargeOp *ᵥ η = (-(1 / 2 : ℝ) : ℂ) • η ∧
      dChi 0 = 0 ∧ dChi (2 * Real.pi) = 0 ∧
      dEta 0 = 0 ∧ dEta (2 * Real.pi) = 0 ∧
      HasDerivAt dChi lsl 0 ∧ HasDerivAt dEta (-lsl) 0 ∧
      HasDerivAt dChi (-lsl) (2 * Real.pi) ∧ HasDerivAt dEta lsl (2 * Real.pi) ∧
      dQ 0 = 1 ∧ dQ (2 * Real.pi) = -1 ∧ dQ 0 + dQ (2 * Real.pi) = 0 := by
  dsimp only
  have hChi0 : HasDerivAt (fun kz => 2 * lsl * Real.sin (kz / 2)) lsl 0 := by
    have h := hasDerivAt_mul_sin_mul (2 * lsl) (2 : ℝ)⁻¹ 0
    convert h using 1
    · ext t; simp [div_eq_mul_inv]
    · simp; ring
  have hEta0 : HasDerivAt (fun kz => -2 * lsl * Real.sin (kz / 2)) (-lsl) 0 := by
    have h := hasDerivAt_mul_sin_mul (-2 * lsl) (2 : ℝ)⁻¹ 0
    convert h using 1
    · ext t; simp [div_eq_mul_inv]
    · simp; ring
  have hChi2pi : HasDerivAt (fun kz => 2 * lsl * Real.sin (kz / 2)) (-lsl) (2 * Real.pi) := by
    have h := hasDerivAt_mul_sin_mul (2 * lsl) (2 : ℝ)⁻¹ (2 * Real.pi)
    rw [show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring, Real.cos_pi] at h
    convert h using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have hEta2pi : HasDerivAt (fun kz => -2 * lsl * Real.sin (kz / 2)) lsl (2 * Real.pi) := by
    have h := hasDerivAt_mul_sin_mul (-2 * lsl) (2 : ℝ)⁻¹ (2 * Real.pi)
    rw [show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring, Real.cos_pi] at h
    convert h using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  obtain ⟨hQχ, hQη⟩ := c2zChargeOp_eigenvalues
  have hneg : ¬ (0 < -lsl) := by linarith
  refine ⟨hQχ, hQη, by norm_num [Real.sin_zero], by norm_num [Real.sin_pi],
    by norm_num [Real.sin_zero], by norm_num [Real.sin_pi],
    hChi0, hEta0, hChi2pi, hEta2pi, ?_, ?_, ?_⟩
  · rw [hChi0.deriv, hEta0.deriv, ite_eq_left hlsl, ite_eq_right hneg]; norm_num
  · rw [hChi2pi.deriv, hEta2pi.deriv, ite_eq_right hneg, ite_eq_left hlsl]; norm_num
  · simp only [hChi0.deriv, hEta0.deriv, hChi2pi.deriv, hEta2pi.deriv,
      ite_eq_left hlsl, ite_eq_right hneg]; norm_num

/-! ## 2. Fu–Kane–Mele Diamond Lattice Model (`sec:FKM`, `app:FKM`) -/

/-- Diamond-lattice primitive translation vectors `t₁, t₂, t₃` (`arxiv.tex:1220–1223`). -/
noncomputable def fkmT (a : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, a / 2, a / 2]
  | 1 => ![a / 2, 0, a / 2]
  | 2 => ![a / 2, a / 2, 0]

/-- Diamond-lattice reciprocal vectors `g₁, g₂, g₃` (`arxiv.tex:1225–1227`). -/
noncomputable def fkmG (a : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0 => ![-(2 * Real.pi / a), 2 * Real.pi / a, 2 * Real.pi / a]
  | 1 => ![2 * Real.pi / a, -(2 * Real.pi / a), 2 * Real.pi / a]
  | 2 => ![2 * Real.pi / a, 2 * Real.pi / a, -(2 * Real.pi / a)]

theorem fkm_t_dot_g {a : ℝ} (ha : a ≠ 0) (i j : Fin 3) :
    fkmT a i ⬝ᵥ fkmG a j = if i = j then 2 * Real.pi else 0 := by
  fin_cases i <;> fin_cases j <;> simp [fkmT, fkmG, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- High-symmetry points `X^x, X^y, X^z` at `(2π/a) ê_r` (`arxiv.tex:1233`). -/
noncomputable def fkmX (a : ℝ) (i : Fin 3) : Fin 3 → ℝ := Pi.single i (2 * Real.pi / a)

/-- `X^x, X^y, X^z` are pairwise inequivalent modulo the FCC reciprocal lattice. -/
theorem fkm_X_inequiv {a : ℝ} (ha : a ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ¬ ∃ n : Fin 3 → ℤ, fkmX a i - fkmX a j = ∑ m, (n m : ℝ) • fkmG a m := by
  rintro ⟨n, hn⟩
  have hdot := congrArg (fkmT a i ⬝ᵥ ·) hn
  have hti : fkmT a i i = 0 := by fin_cases i <;> simp [fkmT]
  have htj : fkmT a i j = a / 2 := by fin_cases i <;> fin_cases j <;> simp_all [fkmT]
  have h1 : fkmT a i ⬝ᵥ fkmX a i = 0 := by simp [fkmX, dotProduct, Pi.single_apply, hti]
  have h2 : fkmT a i ⬝ᵥ fkmX a j = Real.pi := by
    simp [fkmX, dotProduct, Pi.single_apply, htj]; field_simp
  rw [dotProduct_sub, h1, h2, zero_sub, dotProduct_sum] at hdot
  simp only [dotProduct_smul, smul_eq_mul, fkm_t_dot_g ha, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
  have hni : 2 * n i + 1 = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by push_cast; linarith :
      ((2 * n i + 1 : ℤ) : ℝ) * Real.pi = 0)).resolve_right Real.pi_ne_zero
  omega

/-- Each `X^r` is a TRIM and `X^x + g₁ = (0, 2π/a, 2π/a)` lies above `X^y` with `4π/a`
periodicity (`arxiv.tex:1911`). -/
theorem fkm_X_isTRIM (a : ℝ) :
    (2 : ℝ) • fkmX a 0 = fkmG a 1 + fkmG a 2 ∧
      (2 : ℝ) • fkmX a 1 = fkmG a 0 + fkmG a 2 ∧
      (2 : ℝ) • fkmX a 2 = fkmG a 0 + fkmG a 1 := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
    fin_cases i <;> simp [fkmX, fkmG] <;> ring

theorem fkm_Xx_add_g1 (a : ℝ) :
    fkmX a 0 + fkmG a 0 = ![0, 2 * Real.pi / a, 2 * Real.pi / a] := by
  ext i; fin_cases i <;> simp [fkmX, fkmG]

theorem fkm_kz_period_4pi (a : ℝ) :
    ![0, 0, 4 * Real.pi / a] = fkmG a 0 + fkmG a 1 := by
  ext i; fin_cases i <;> simp [fkmG]; ring

/-- Low-energy Fu–Kane–Mele Dirac Hamiltonian `H_{X^x}` (`eq:1235`). -/
noncomputable def fkmHXx (t lso a : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-t * a * q 0 : ℝ) : ℂ) • k4 2 0 + ((-4 * lso * a * q 1 : ℝ) : ℂ) • k4 3 2 +
    ((4 * lso * a * q 2 : ℝ) : ℂ) • k4 3 3

/-- Low-energy Fu–Kane–Mele Dirac Hamiltonian `H_{X^y}` (`eq:1236`). -/
noncomputable def fkmHXy (t lso a : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-t * a * q 1 : ℝ) : ℂ) • k4 2 0 + ((4 * lso * a * q 0 : ℝ) : ℂ) • k4 3 1 +
    ((-4 * lso * a * q 2 : ℝ) : ℂ) • k4 3 3

/-- Low-energy Fu–Kane–Mele Dirac Hamiltonian `H_{X^z}` (`eq:1237`). -/
noncomputable def fkmHXz (t lso a : ℝ) (q : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-t * a * q 2 : ℝ) : ℂ) • k4 2 0 + ((-4 * lso * a * q 0 : ℝ) : ℂ) • k4 3 1 +
    ((4 * lso * a * q 1 : ℝ) : ℂ) • k4 3 2

theorem fkmHXx_sq (t lso a : ℝ) (q : Fin 3 → ℝ) :
    fkmHXx t lso a q ^ 2 =
      (((t * a * q 0) ^ 2 + (4 * lso * a * q 1) ^ 2 + (4 * lso * a * q 2) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [fkmHXx, k4_sum3_sq 2 0 3 2 3 3 (by decide)]; congr 2; ring

theorem fkmHXy_sq (t lso a : ℝ) (q : Fin 3 → ℝ) :
    fkmHXy t lso a q ^ 2 =
      (((t * a * q 1) ^ 2 + (4 * lso * a * q 0) ^ 2 + (4 * lso * a * q 2) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [fkmHXy, k4_sum3_sq 2 0 3 1 3 3 (by decide)]; congr 2; ring

theorem fkmHXz_sq (t lso a : ℝ) (q : Fin 3 → ℝ) :
    fkmHXz t lso a q ^ 2 =
      (((t * a * q 2) ^ 2 + (4 * lso * a * q 0) ^ 2 + (4 * lso * a * q 1) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [fkmHXz, k4_sum3_sq 2 0 3 1 3 2 (by decide)]; congr 2; ring

theorem fkmHX_tr_symm (t lso a : ℝ) (q : Fin 3 → ℝ) :
    let U := (utTR4 : Matrix (Fin 4) (Fin 4) ℂ)
    U * (fkmHXx t lso a (-q)).map star * star U = fkmHXx t lso a q ∧
      U * (fkmHXy t lso a (-q)).map star * star U = fkmHXy t lso a q ∧
      U * (fkmHXz t lso a (-q)).map star * star U = fkmHXz t lso a q := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [fkmHXx, fkmHXy, fkmHXz, map_star_add, mul_add, add_mul, k4_tr_smul];
      refine sum3_smul_congr ?_ ?_ ?_ <;> (simp only [p4TRSign_zero, p4TRSign_one, p4TRSign_two,
        p4TRSign_three, p4StarSign_two, p4StarSign_three, Fin.isValue, Pi.neg_apply]; norm_num))

/-- Fu–Kane–Mele `π`-rotation operators `C_{2x}, C_{2y}, C_{2z}` (Eqs. 1254–1265). -/
noncomputable def fkmC2 (a : ℝ) (i : Fin 3) (k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  I • kron4 (Matrix.diagonal ![Complex.exp (I * (k ⬝ᵥ fkmT a i)), 1])
    (![pauliX, pauliY, pauliZ] i)

theorem fkmC2_at_X {a : ℝ} (ha : a ≠ 0) (i r : Fin 3) :
    fkmC2 a i (fkmX a r) =
      (if r = i then I else -I) •
        kron4 (if r = i then pauliI else pauliZ) (![pauliX, pauliY, pauliZ] i) := by
  have hdot : fkmX a r ⬝ᵥ fkmT a i = if r = i then 0 else Real.pi := by
    fin_cases i <;> fin_cases r <;> simp [fkmX, fkmT, dotProduct, Fin.sum_univ_three] <;>
      field_simp
  rw [fkmC2, hdot]; split_ifs
  · rw [show Matrix.diagonal ![Complex.exp (I * (0 : ℝ)), (1 : ℂ)] = pauliI by
      ext u v; fin_cases u <;> fin_cases v <;> simp [pauliI_eq_one]]
  · rw [show Matrix.diagonal ![Complex.exp (I * Real.pi), (1 : ℂ)] = (-1 : ℂ) • pauliZ by
      rw [pauliZ_eq_of, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      ext u v; fin_cases u <;> fin_cases v <;> simp,
      kron4_smul_left, smul_smul, mul_neg, mul_one]

theorem fkmC2z_at_X {a : ℝ} (ha : a ≠ 0) :
    fkmC2 a 2 (fkmX a 0) = (-I) • k4 3 3 ∧
      fkmC2 a 2 (fkmX a 1) = (-I) • k4 3 3 ∧
      fkmC2 a 2 (fkmX a 2) = I • k4 0 3 :=
  ⟨by simpa [k4_def, pauli4_zero, pauli4_three] using fkmC2_at_X ha 2 0,
    by simpa [k4_def, pauli4_zero, pauli4_three] using fkmC2_at_X ha 2 1,
    by simpa [k4_def, pauli4_zero, pauli4_three] using fkmC2_at_X ha 2 2⟩

theorem fkmC2z_symm {a : ℝ} (ha : a ≠ 0) (t lso : ℝ) (q : Fin 3 → ℝ) :
    (fkmC2 a 2 (fkmX a 0) * fkmHXx t lso a q * star (fkmC2 a 2 (fkmX a 0)) =
      fkmHXx t lso a ![-q 0, -q 1, q 2]) ∧
    (fkmC2 a 2 (fkmX a 1) * fkmHXy t lso a q * star (fkmC2 a 2 (fkmX a 1)) =
      fkmHXy t lso a ![-q 0, -q 1, q 2]) ∧
    (fkmC2 a 2 (fkmX a 2) * fkmHXz t lso a q * star (fkmC2 a 2 (fkmX a 2)) =
      fkmHXz t lso a ![-q 0, -q 1, q 2]) := by
  obtain ⟨h0, h1, h2⟩ := fkmC2z_at_X ha; rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [fkmHXx, fkmHXy, fkmHXz, mul_add, add_mul];
      (first | simp_rw [conj_unit_k4_smul (-I) (by simp)] |
        simp_rw [conj_unit_k4_smul I (by simp)]);
      refine sum3_smul_congr ?_ ?_ ?_ <;>
        (simp only [p4CommSign_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num))

theorem fkmC2z_forbids_Xx_Xy_masses {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    let U := fkmC2 a 2 (fkmX a 0)
    (U * ((c : ℂ) • kron4 pauliX pauliI) * star U = (c : ℂ) • kron4 pauliX pauliI → c = 0) ∧
      (U * ((c : ℂ) • kron4 pauliY pauliI) * star U = (c : ℂ) • kron4 pauliY pauliI → c = 0) ∧
      (U * ((c : ℂ) • kron4 pauliZ pauliX) * star U = (c : ℂ) • kron4 pauliZ pauliX → c = 0) ∧
      (U * ((c : ℂ) • kron4 pauliZ pauliY) * star U = (c : ℂ) • kron4 pauliZ pauliY → c = 0) := by
  dsimp only; rw [(fkmC2z_at_X ha).1, ← pauli4_zero, ← pauli4_one, ← pauli4_two, ← pauli4_three,
    ← k4_def, ← k4_def, ← k4_def, ← k4_def]
  exact ⟨k4_anti_forbids (-I) (by simp) 3 3 1 0 (by decide) c,
    k4_anti_forbids (-I) (by simp) 3 3 2 0 (by decide) c,
    k4_anti_forbids (-I) (by simp) 3 3 3 1 (by decide) c,
    k4_anti_forbids (-I) (by simp) 3 3 3 2 (by decide) c⟩

theorem fkmC2z_allows_Xz_mass {a : ℝ} (ha : a ≠ 0) (t lso m : ℝ) (q : Fin 3 → ℝ) :
    let Uz := fkmC2 a 2 (fkmX a 2)
    let M1 := (m : ℂ) • kron4 pauliX pauliI
    let M2 := (m : ℂ) • kron4 pauliZ pauliZ
    Uz * M1 * star Uz = M1 ∧
      (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * M1.map star *
        star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = M1 ∧
      Uz * M2 * star Uz = M2 ∧
      (fkmHXz t lso a q + M1) ^ 2 =
        (((t * a * q 2) ^ 2 + (4 * lso * a * q 0) ^ 2 +
          (4 * lso * a * q 1) ^ 2 + m ^ 2 : ℝ) : ℂ) • 1 ∧
      (fkmHXz t lso a q + M2) ^ 2 =
        (((t * a * q 2) ^ 2 + (4 * lso * a * q 0) ^ 2 +
          (4 * lso * a * q 1) ^ 2 + m ^ 2 : ℝ) : ℂ) • 1 := by
  dsimp only; rw [(fkmC2z_at_X ha).2.2, ← pauli4_zero, ← pauli4_one, ← pauli4_three, ← k4_def,
    ← k4_def]
  refine ⟨by rw [conj_unit_k4_smul I (by simp), p4CommSign_zero_left, p4CommSign_def]; simp,
    by rw [k4_tr_smul]; simp,
    by rw [conj_unit_k4_smul I (by simp), p4CommSign_zero_left, p4CommSign_self]; simp, ?_, ?_⟩
  · have h := k4_sum4_sq 2 0 3 1 3 2 1 0 (by decide) (-t * a * q 2) (-4 * lso * a * q 0)
      (4 * lso * a * q 1) m
    simpa [fkmHXz, add_assoc] using h
  · have h := k4_sum4_sq 2 0 3 1 3 2 3 3 (by decide) (-t * a * q 2) (-4 * lso * a * q 0)
      (4 * lso * a * q 1) m
    simpa [fkmHXz, add_assoc] using h

/-- Non-symmorphic mirror-TR operators `M_x Θ`, `M_y Θ`, `M_z Θ` (`eq:1887–1898`). -/
noncomputable def fkmMThetaOp (a : ℝ) (i : Fin 3) (k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.exp (I * (k ⬝ᵥ fkmT a i)); 1, 0]
  match i with
  | 0 => (-I) • kron4 A pauliZ
  | 1 => (-1 : ℂ) • kron4 A pauliI
  | 2 => I • kron4 A pauliX

theorem fkmMzTheta_at_X {a : ℝ} (ha : a ≠ 0) :
    fkmMThetaOp a 2 (fkmX a 0) = k4 2 1 ∧ fkmMThetaOp a 2 (fkmX a 2) = I • k4 1 1 := by
  have hd0 : !![(0 : ℂ), Complex.exp (I * (fkmX a 0 ⬝ᵥ fkmT a 2)); 1, 0] = (-I) • pauliY := by
    have hpi : fkmX a 0 ⬝ᵥ fkmT a 2 = Real.pi := by
      simp [fkmX, fkmT, dotProduct, Fin.sum_univ_three]; field_simp
    rw [hpi, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I, pauliY_eq_of]
    ext u v; fin_cases u <;> fin_cases v <;> simp
  have hd2 : !![(0 : ℂ), Complex.exp (I * (fkmX a 2 ⬝ᵥ fkmT a 2)); 1, 0] = pauliX := by
    simp [fkmX, fkmT, dotProduct, Fin.sum_univ_three, pauliX_eq_of]
  exact ⟨by rw [fkmMThetaOp, hd0, kron4_smul_left, smul_smul, k4_def, pauli4_two, pauli4_one]; simp,
    by simp [fkmMThetaOp, hd2, k4_def]⟩

theorem fkmMzTheta_Xx_symm {a : ℝ} (ha : a ≠ 0) (t lso c : ℝ) (q : Fin 3 → ℝ) :
    let Uz := fkmMThetaOp a 2 (fkmX a 0)
    Uz * (fkmHXx t lso a q).map star * star Uz = fkmHXx t lso a ![-q 0, -q 1, q 2] ∧
      (Uz * ((c : ℂ) • kron4 pauliX pauliI).map star * star Uz =
        (c : ℂ) • kron4 pauliX pauliI → c = 0) ∧
      (Uz * ((c : ℂ) • kron4 pauliZ pauliX).map star * star Uz =
        (c : ℂ) • kron4 pauliZ pauliX → c = 0) := by
  dsimp only; rw [(fkmMzTheta_at_X ha).1]
  have h1 : k4 2 1 = (1 : ℂ) • k4 2 1 := (one_smul ℂ _).symm
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [h1]; simp only [fkmHXx, map_star_add, mul_add, add_mul]
    simp_rw [k4_map_star_smul, conj_unit_k4_smul 1 (by simp)]
    refine sum3_smul_congr ?_ ?_ ?_ <;>
      (simp only [p4CommSign_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; norm_num)
  · rw [h1, ← pauli4_one, ← pauli4_zero, ← k4_def, k4_map_star_smul,
      conj_unit_k4_smul 1 (by simp)] at h
    exact eq_zero_of_k4_flip (by simpa [p4CommSign_def] using h)
  · rw [h1, ← pauli4_three, ← pauli4_one, ← k4_def, k4_map_star_smul,
      conj_unit_k4_smul 1 (by simp)] at h
    exact eq_zero_of_k4_flip (by simpa [p4CommSign_def] using h)

/-- **Erratum 7 (App. D line 1935)**: dimensional typo `sin(k_z / (2a))` vs `sin(k_z a / 2)`
and spurious prefactor `a` on `-8 λ_SO a sin(...)`. They agree for `a = 1`, while at `a = 2`,
`X^x + g₁` has `k_z = π` where the repaired mass vanishes and the `1935` expression is nonzero
for `λ_SO ≠ 0`. -/
noncomputable def fkmHAxisPaper (lso a kz : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-8 * lso * a * Real.sin (kz / (2 * a)) : ℝ) : ℂ) • k4 3 3

/-- Repaired dimensional scaling `-8 λ_SO sin(k_z a / 2) σ^z ⊗ s^z` along `(0, 2π/a, k_z)`. -/
noncomputable def fkmHAxisRepaired (lso a kz : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-8 * lso * Real.sin (kz * a / 2) : ℝ) : ℂ) • k4 3 3

theorem fkmHAxis_discrepancy (lso : ℝ) (hl : lso ≠ 0) :
    (∀ kz, fkmHAxisPaper lso 1 kz = fkmHAxisRepaired lso 1 kz) ∧
      (∀ a : ℝ, a ≠ 0 → fkmHAxisRepaired lso a ((fkmX a 0 + fkmG a 0) 2) = 0) ∧
      fkmHAxisPaper lso 2 ((fkmX 2 0 + fkmG 2 0) 2) ≠ 0 := by
  refine ⟨fun kz => by simp [fkmHAxisPaper, fkmHAxisRepaired], fun a ha => ?_, fun h => ?_⟩
  · have hkz : (fkmX a 0 + fkmG a 0) 2 = 2 * Real.pi / a := by simp [fkmX, fkmG]
    simp [fkmHAxisRepaired, hkz, show 2 * Real.pi / a * a / 2 = Real.pi by field_simp]
  · have h00 := congrFun (congrFun h 0) 0
    have hkk : (k4 3 3) 0 0 = 1 := k4_three_three_zero_zero
    have hkz : (fkmX 2 0 + fkmG 2 0) 2 = Real.pi := by simp [fkmX, fkmG]
    simp only [fkmHAxisPaper, hkz, Matrix.smul_apply, smul_eq_mul, hkk, mul_one,
      Matrix.zero_apply, Complex.ofReal_eq_zero] at h00
    have hsin : Real.sin (Real.pi / (2 * 2)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hne : -8 * lso * 2 * Real.sin (Real.pi / (2 * 2)) ≠ 0 := by
      simp [hl, hsin]
    exact hne h00

/-- Full repaired FKM axis expansion around `(0, 2π/a, k_z)` (`arxiv.tex:1935–1937` with
`k_z a / 2`, `k_z a / 4`, and corrected `-8 λ_SO sin(k_z a / 2)` prefactor): recovers `H_{X^y}`
at `k_z = 0` and `H_{X^x}` at `k_z = 2π/a` for all `a ≠ 0`. -/
noncomputable def fkmHAxisFullRepaired (t lso a kz : ℝ) (qx qy : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((-8 * lso * Real.sin (kz * a / 2) : ℝ) : ℂ) • k4 3 3 +
    ((-(t * a / 2) * (qx + qy) : ℝ) : ℂ) • k4 2 0 +
    ((t * a / 2 * (qx - qy) * Real.cos (kz * a / 2) : ℝ) : ℂ) • k4 2 0 +
    ((-(t * a / 2) * (qx - qy) * Real.sin (kz * a / 2) : ℝ) : ℂ) • k4 1 0 +
    ((4 * lso * a * qx * Real.cos (kz * a / 4) ^ 2 : ℝ) : ℂ) • k4 3 1 +
    ((-(4 * lso * a * qy) * Real.sin (kz * a / 4) ^ 2 : ℝ) : ℂ) • k4 3 2

theorem fkmHAxisFullRepaired_on_axis (t lso a kz : ℝ) :
    fkmHAxisFullRepaired t lso a kz 0 0 = fkmHAxisRepaired lso a kz := by
  simp [fkmHAxisFullRepaired, fkmHAxisRepaired]

theorem fkmHAxisFullRepaired_endpoints (t lso a qx qy : ℝ) (ha : a ≠ 0) :
    fkmHAxisFullRepaired t lso a 0 qx qy = fkmHXy t lso a ![qx, qy, 0] ∧
      fkmHAxisFullRepaired t lso a (2 * Real.pi / a) qx qy = fkmHXx t lso a ![qx, qy, 0] := by
  have h1 : 2 * Real.pi / a * a / 2 = Real.pi := by field_simp
  have h2 : 2 * Real.pi / a * a / 4 = Real.pi / 2 := by field_simp; ring
  constructor
  · simp [fkmHAxisFullRepaired, fkmHXy]; module
  · simp [fkmHAxisFullRepaired, fkmHXx, h1, h2]; module

/-- First-order `k_z`-derivatives of `fkmHAxisRepaired` at `k_z = 0` (`X^y`) and
`k_z = 2π/a` (`X^x + g₁`) match the `q_z`-coefficients `-4 λ_SO a` and `+4 λ_SO a` of
`fkmHXy` and `fkmHXx` for all `a ≠ 0`. -/
theorem fkmHAxisRepaired_hasDerivAt {a : ℝ} (ha : a ≠ 0) (lso : ℝ) :
    HasDerivAt (fun kz : ℝ => -8 * lso * Real.sin (kz * a / 2)) (-4 * lso * a) 0 ∧
      HasDerivAt (fun kz : ℝ => -8 * lso * Real.sin (kz * a / 2))
        (4 * lso * a) (2 * Real.pi / a) := by
  constructor
  · have h := hasDerivAt_mul_sin_mul (-8 * lso) (a / 2) 0
    convert h using 1
    · ext t; simp [mul_div_assoc]
    · simp; ring
  · have h := hasDerivAt_mul_sin_mul (-8 * lso) (a / 2) (2 * Real.pi / a)
    have harg : 2 * Real.pi / a * (a / 2) = Real.pi := by field_simp
    rw [harg, Real.cos_pi] at h
    convert h using 1
    · ext t; simp [mul_div_assoc]
    · ring

private theorem k4_zero_three_diagonal :
    k4 0 3 = Matrix.diagonal ![(1 : ℂ), -1, 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kron4_def, pauli4_zero, pauli4_three, pauliI_eq_one, pauliZ_eq_of,
      finProdFinEquiv, Fin.divNat, Fin.modNat]

private theorem k4_two_zero_mulVec_vP :
    k4 2 0 *ᵥ (![1, 0, I, 0] : Fin 4 → ℂ) = ![1, 0, I, 0] := by
  ext i; fin_cases i <;>
    simp [kron4_def, pauli4_two, pauli4_zero, pauliI_eq_one, pauliY_eq_of,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, finProdFinEquiv, Fin.divNat, Fin.modNat,
      Matrix.one_apply, Fin.ext_iff]

private theorem k4_two_zero_mulVec_vM :
    k4 2 0 *ᵥ (![1, 0, -I, 0] : Fin 4 → ℂ) = -(![1, 0, -I, 0] : Fin 4 → ℂ) := by
  ext i; fin_cases i <;>
    simp [kron4_def, pauli4_two, pauli4_zero, pauliI_eq_one, pauliY_eq_of,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, finProdFinEquiv, Fin.divNat, Fin.modNat,
      Matrix.one_apply, Fin.ext_iff]

/-- **Pairwise `C_{2z}` chiral-anomaly cancellation in FKM (`arxiv.tex:1949–1953`)**:
Along `(0, 2π/a, k_z)`, the LLL spinors `χ, η` are eigenstates of `C_{2z}(X^y) = C_{2z}(X^x)`
with rotation charges `±1/2` (`c2zChargeOp`) and opposite `k_z`-velocities at `X^y` (`k_z = 0`)
and `X^x + g₁` (`k_z = 2π/a`), yielding `ΔQ^{X^y}_{cz} = 1`, `ΔQ^{X^x}_{cz} = -1`, and total
`ΔQ^{X^y}_{cz} + ΔQ^{X^x}_{cz} = 0`. At `X^z`, the two opposite-velocity LLL modes `v₊, v₋` share
the same `C_{2z}(X^z)` eigenvalue `+i` and charge `+1/2`, giving `ΔQ^{X^z}_{cz} = 0`. -/
theorem fkm_pairwise_anomaly_cancellation {t lso a : ℝ}
    (ha : 0 < a) (hlso : 0 < lso) (ht : 0 < t) :
    let χ : Fin 4 → ℂ := ![0, 0, 1, 0]
    let η : Fin 4 → ℂ := ![0, 0, 0, 1]
    let vP : Fin 4 → ℂ := ![1, 0, I, 0]
    let vM : Fin 4 → ℂ := ![1, 0, -I, 0]
    let dChi (kz : ℝ) : ℝ := 8 * lso * Real.sin (kz * a / 2)
    let dEta (kz : ℝ) : ℝ := -8 * lso * Real.sin (kz * a / 2)
    let dQAxis (kz : ℝ) : ℝ :=
      (if 0 < deriv dChi kz then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if 0 < deriv dEta kz then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
    let dQ_Xz : ℝ :=
      (if 0 < deriv (fun qz : ℝ => -t * a * qz) 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if 0 < deriv (fun qz : ℝ => t * a * qz) 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    (fkmC2 a 2 (fkmX a 1) *ᵥ χ = I • χ ∧ fkmC2 a 2 (fkmX a 1) *ᵥ η = (-I) • η) ∧
      (fkmC2 a 2 (fkmX a 0) *ᵥ χ = I • χ ∧ fkmC2 a 2 (fkmX a 0) *ᵥ η = (-I) • η) ∧
      (∀ kz, fkmHAxisRepaired lso a kz *ᵥ χ = (dChi kz : ℂ) • χ ∧
        fkmHAxisRepaired lso a kz *ᵥ η = (dEta kz : ℂ) • η) ∧
      dQAxis 0 = 1 ∧ dQAxis (2 * Real.pi / a) = -1 ∧ dQAxis 0 + dQAxis (2 * Real.pi / a) = 0 ∧
      (fkmC2 a 2 (fkmX a 2) *ᵥ vP = I • vP ∧ fkmC2 a 2 (fkmX a 2) *ᵥ vM = I • vM) ∧
      (∀ qz, fkmHXz t lso a ![0, 0, qz] *ᵥ vP = ((-t * a * qz : ℝ) : ℂ) • vP ∧
        fkmHXz t lso a ![0, 0, qz] *ᵥ vM = ((t * a * qz : ℝ) : ℂ) • vM) ∧
      dQ_Xz = 0 := by
  dsimp only
  have ha0 : a ≠ 0 := ha.ne'
  obtain ⟨hC0, hC1, hC2⟩ := fkmC2z_at_X ha0
  obtain ⟨hD0, hDpi⟩ := fkmHAxisRepaired_hasDerivAt ha0 lso
  have hChi0 : HasDerivAt (fun kz => 8 * lso * Real.sin (kz * a / 2)) (4 * lso * a) 0 := by
    have h := hD0.neg
    convert h using 1
    · ext x; simp only [Pi.neg_apply]; ring
    · ring
  have hChipi : HasDerivAt (fun kz => 8 * lso * Real.sin (kz * a / 2))
      (-4 * lso * a) (2 * Real.pi / a) := by
    have h := hDpi.neg
    convert h using 1
    · ext x; simp only [Pi.neg_apply]; ring
    · ring
  have hvP_deriv : HasDerivAt (fun qz : ℝ => -t * a * qz) (-t * a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-t * a)
  have hvM_deriv : HasDerivAt (fun qz : ℝ => t * a * qz) (t * a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (t * a)
  have h4pos : 0 < 4 * lso * a := by positivity
  have h4neg' : ¬ (0 < -4 * lso * a) := by linarith
  have htapos : 0 < t * a := by positivity
  have htaneg : ¬ (0 < -t * a) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC1, k4_three_three_diagonal]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  · rw [hC0, k4_three_three_diagonal]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  · intro kz; rw [fkmHAxisRepaired, k4_three_three_diagonal]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  · rw [hChi0.deriv, hD0.deriv, ite_eq_left h4pos, ite_eq_right h4neg']; norm_num
  · rw [hChipi.deriv, hDpi.deriv, ite_eq_right h4neg', ite_eq_left h4pos]; norm_num
  · simp only [hChi0.deriv, hD0.deriv, hChipi.deriv, hDpi.deriv,
      ite_eq_left h4pos, ite_eq_right h4neg']; norm_num
  · rw [hC2, k4_zero_three_diagonal]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  · intro qz
    have hXz : fkmHXz t lso a ![0, 0, qz] = ((-t * a * qz : ℝ) : ℂ) • k4 2 0 := by
      simp [fkmHXz]
    rw [hXz]
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mulVec, k4_two_zero_mulVec_vP]
    · rw [Matrix.smul_mulVec, k4_two_zero_mulVec_vM, smul_neg, ← neg_smul]
      congr 1; push_cast; ring
  · rw [hvP_deriv.deriv, hvM_deriv.deriv, ite_eq_right htaneg, ite_eq_left htapos]; norm_num

/-- **App. D line 1955 check**: `σ^z ⊗ 1` (`k4 3 0`) is TR-even under `utTR4`, whereas
`1 ⊗ s^z` (`k4 0 3`) is TR-odd (`arxiv.tex:1955` vs `1849`). -/
theorem fkm_sigmaZ_tr_even_vs_sZ_tr_odd (m : ℝ) :
    ((utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * ((m : ℂ) • kron4 pauliZ pauliI).map star *
        star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = (m : ℂ) • kron4 pauliZ pauliI) ∧
      ((utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * ((m : ℂ) • kron4 pauliI pauliZ).map star *
        star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = (-m : ℂ) • kron4 pauliI pauliZ) := by
  constructor
  · rw [← pauli4_three, ← pauli4_zero, ← k4_def, k4_tr_smul]; simp
  · rw [← pauli4_zero, ← pauli4_three, ← k4_def, k4_tr_smul]; simp

end Papers.arxiv_2508_19329

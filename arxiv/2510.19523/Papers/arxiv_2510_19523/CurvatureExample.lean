module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.Curvature

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Example 5.5 and Remark 5.6: Incompleteness of Curvature for $B_1^s(\Omega_q)$

Formalizes Example 5.5 and Remark 5.6 of Section 5.2 of `arXiv:2510.19523`
(`sn-article.tex`, lines 1405--1476) under standard Lean axioms, building on the bundle curvature
API in `Papers.arxiv_2510_19523.Curvature`:

- `example55T`, `example55TTilde`, `example55T_matrix_entries`, `example55TTilde_matrix_entries`:
  the banded operators $T, \widetilde{T} \in L_r(\ell^2(\mathbb{N}, \mathbb{H}))$.
- `example55Domain`, `example55Gamma`, `example55GammaTilde`, `example55T_isQuatCowenDouglasRed`,
  `example55TTilde_isQuatCowenDouglasRed`, `example55Gamma_rightHolomorphicFrame`,
  `example55GammaTilde_rightHolomorphicFrame`: membership in $B_1^s(\Omega_q)$ and explicit global
  right holomorphic frames on $\Omega_{\mathrm{red}} = B(i, 1)$.
- `example55_norm_sq_eq`, `example55_curvature_eq`,
  `exists_quatBundleCurvature_ne_quatInner_formula`: identical squared norms and identical bundle
  curvature on $\Omega_{\mathrm{red}}$, together with a direct witness showing why the naive
  quaternionic inner-product curvature formula fails.
- `example55T_canonicalMatrix_01`, `example55TTilde_canonicalMatrix_01`,
  `example55_not_unitarilyEquiv`, `exists_equalCurvature_not_unitarilyEquiv`: canonical matrix
  entry distinction at $\omega = \mathbf{i}$ showing that equal curvature does not imply
  quaternionic unitary equivalence in $B_1^s(\Omega_q)$.

## Formalization Notes
- Line 1467 of `sn-article.tex` prints $\langle (T\widetilde{e_1}(\mathbf{i}),
  \widetilde{e_0}(\mathbf{i}) \rangle_{\mathbb{H}} = \frac{\sqrt{2}}{2}$ (omitting the tilde on $T$
  and with an unmatched parenthesis); the actual identity is $\langle \widetilde{T}
  \widetilde{e}_1(\mathbf{i}), \widetilde{e}_0(\mathbf{i}) \rangle_{\mathbb{H}} =
  \frac{\sqrt{2}}{2}$, proved in `example55TTilde_canonicalMatrix_01`.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### Example 5.5 & Remark 5.6: Equal-Curvature Non-Equivalent Operators -/

section Example55

/-- Standard imaginary unit $\mathbf{i} = \langle 0, 1, 0, 0 \rangle \in \mathbb{H}$. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩
/-- Standard imaginary unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle \in \mathbb{H}$. -/
def qJ : ℍ := ⟨0, 0, 1, 0⟩
/-- Quaternionic product $\mathbf{j}\mathbf{i} = \langle 0, 0, 0, -1 \rangle \in \mathbb{H}$. -/
def qJI : ℍ := qJ * qI
/-- Definitional unfolding of `qI`. -/
theorem qI_def : qI = ⟨0, 1, 0, 0⟩ := by rw [qI]
/-- Definitional unfolding of `qJ`. -/
theorem qJ_def : qJ = ⟨0, 0, 1, 0⟩ := by rw [qJ]
/-- Definitional unfolding of `qJI`. -/
theorem qJI_def : qJI = qJ * qI := by rw [qJI]
@[simp, grind =] theorem qI_coeComplex : (Complex.I : ℍ) = qI := by rw [qI_def]; ext <;> simp
@[simp, grind =] theorem qJI_val : qJI = ⟨0, 0, 0, -1⟩ := by
  rw [qJI_def, qJ_def, qI_def]; ext <;> simp

private theorem qJ_mul_qJ : qJ * qJ = -1 := by rw [qJ_def]; ext <;> simp
private theorem two_eq_coe_two : (2 : ℍ) = ((2 : ℝ) : ℍ) := by
  rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Quaternion.coe_add, Quaternion.coe_one,
    one_add_one_eq_two]
private theorem norm_qI : ‖qI‖ = 1 := by
  rw [← qI_coeComplex, ← Quaternion.sliceEmbed_imI,
    Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere, Complex.norm_I]
private theorem quatLeftJst_sub (p q : ℍ) : quatLeftJst (p - q) = quatLeftJst p - quatLeftJst q :=
  by rw [quatLeftJst_def, quatLeftJst_def, quatLeftJst_def, Quaternion.cFst_sub]
private theorem quatLeftJSnd_sub (p q : ℍ) :
    quatLeftJSnd (p - q) = quatLeftJSnd p - quatLeftJSnd q := by
  rw [quatLeftJSnd_def, quatLeftJSnd_def, quatLeftJSnd_def, Quaternion.cSnd_sub, star_sub]
private theorem quatLeftJst_smul (r : ℝ) (q : ℍ) : quatLeftJst (r • q) = (r : ℂ) * quatLeftJst q :=
  by rw [quatLeftJst_def, quatLeftJst_def, Quaternion.cFst_smul, Complex.real_smul]
private theorem quatLeftJSnd_smul (r : ℝ) (q : ℍ) :
    quatLeftJSnd (r • q) = (r : ℂ) * quatLeftJSnd q := by
  rw [quatLeftJSnd_def, quatLeftJSnd_def, Quaternion.cSnd_smul, star_smul, star_trivial,
    Complex.real_smul]
private theorem quatLeftJst_mul (a b : ℍ) :
    quatLeftJst (a * b) = quatLeftJst a * quatLeftJst b - star (quatLeftJSnd a) * quatLeftJSnd b :=
  by simp only [quatLeftJst_def, quatLeftJSnd_def, Quaternion.cFst_mul, star_star]
private theorem quatLeftJSnd_mul (a b : ℍ) :
    quatLeftJSnd (a * b) = quatLeftJSnd a * quatLeftJst b + star (quatLeftJst a) * quatLeftJSnd b :=
  by simp only [quatLeftJst_def, quatLeftJSnd_def, Quaternion.cSnd_mul, star_add, star_mul,
    star_star]; ring
private theorem quatLeftJst_coeComplex (z : ℂ) : quatLeftJst (z : ℍ) = z := by
  rw [quatLeftJst_def, Quaternion.cFst_coeComplex]
private theorem quatLeftJSnd_coeComplex (z : ℂ) : quatLeftJSnd (z : ℍ) = 0 := by
  rw [quatLeftJSnd_def, Quaternion.cSnd_coeComplex, star_zero]
private theorem quatLeftJst_qI : quatLeftJst qI = Complex.I := by
  rw [← qI_coeComplex, quatLeftJst_coeComplex]
private theorem quatLeftJSnd_qI : quatLeftJSnd qI = 0 := by
  rw [← qI_coeComplex, quatLeftJSnd_coeComplex]
private theorem quatLeftJst_qJ : quatLeftJst qJ = 0 := by
  rw [quatLeftJst_def, qJ_def, Quaternion.cFst_j]
private theorem quatLeftJSnd_qJ : quatLeftJSnd qJ = 1 := by
  rw [quatLeftJSnd_def, qJ_def, Quaternion.cSnd_j, star_one]
private theorem quatLeftJst_qJI : quatLeftJst qJI = 0 := by
  rw [qJI_def, quatLeftJst_mul, quatLeftJst_qJ, quatLeftJSnd_qI]; simp
private theorem quatLeftJSnd_qJI : quatLeftJSnd qJI = Complex.I := by
  rw [qJI_def, quatLeftJSnd_mul, quatLeftJSnd_qJ, quatLeftJst_qI, quatLeftJst_qJ]; simp
private theorem quatLeftJst_two : quatLeftJst (2 : ℍ) = 2 := by
  rw [← one_add_one_eq_two, quatLeftJst_add, quatLeftJst_one, one_add_one_eq_two]
private theorem quatLeftJSnd_two : quatLeftJSnd (2 : ℍ) = 0 := by
  rw [← one_add_one_eq_two, quatLeftJSnd_add, quatLeftJSnd_one, add_zero]
private theorem quat_eq_of_leftJ {p q : ℍ} (h1 : quatLeftJst p = quatLeftJst q)
    (h2 : quatLeftJSnd p = quatLeftJSnd q) : p = q := by
  rw [← coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd p,
    ← coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd q, h1, h2]
private theorem lp2_summable_sq {E : Type*} [NormedAddCommGroup E] (x : lp (fun _ : ℕ ↦ E) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by simpa using (lp.memℓp x).summable (by norm_num)
private theorem lp2_norm_sq_eq_tsum {E : Type*} [NormedAddCommGroup E] (x : lp (fun _ : ℕ ↦ E) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
private theorem memℓp2_iff_summable {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) :
    Memℓp f 2 ↔ Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private noncomputable def mkBandedQuatL2 (a₀ b₀ c₀ a₁ b₁ : ℍ) : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 := by
  let seq (x : QuatL2) : ℕ → ℍ
    | 0 => a₀ * x 0 + b₀ * x 1 + c₀ * x 2 | 1 => a₁ * x 1 + b₁ * x 2
    | n + 2 => qI * x (n + 2) + x (n + 3)
  let C₀ : ℝ := ‖a₀‖ + ‖b₀‖ + ‖c₀‖; let C₁ : ℝ := ‖a₁‖ + ‖b₁‖
  have htail_bd : ∀ x n, ‖seq x (n + 2)‖ ^ 2 ≤ 2 * (‖x (n + 2)‖ ^ 2 + ‖x (n + 3)‖ ^ 2) := fun x n ↦
    by
      have h1 : ‖qI * x (n + 2) + x (n + 3)‖ ≤ ‖x (n + 2)‖ + ‖x (n + 3)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_qI, one_mul])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x (n + 2)‖ - ‖x (n + 3)‖)]
  have hs_tail : ∀ x : QuatL2, Summable (fun n ↦ 2 * (‖x (n + 2)‖ ^ 2 + ‖x (n + 3)‖ ^ 2)) :=
    fun x ↦ (((summable_nat_add_iff 2).mpr (lp2_summable_sq x)).add
      ((summable_nat_add_iff 3).mpr (lp2_summable_sq x))).mul_left 2
  let L : QuatL2 →ₗ[ℍᵐᵒᵖ] QuatL2 :=
    { toFun := fun x ↦ ⟨seq x, by
        change Memℓp (seq x) 2
        rw [memℓp2_iff_summable, ← summable_nat_add_iff 2]
        exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (htail_bd x) (hs_tail x)⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        rcases n with _ | _ | k <;> simp only [seq, lp.coeFn_add, Pi.add_apply] <;> noncomm_ring)
      map_smul' := fun q x ↦ lp.ext (funext fun n ↦ by
        rcases n with _ | _ | k
        · change a₀ * (x 0 * unop q) + b₀ * (x 1 * unop q) + c₀ * (x 2 * unop q) =
            (a₀ * x 0 + b₀ * x 1 + c₀ * x 2) * unop q; noncomm_ring
        · change a₁ * (x 1 * unop q) + b₁ * (x 2 * unop q) =
            (a₁ * x 1 + b₁ * x 2) * unop q; noncomm_ring
        · change qI * (x (k + 2) * unop q) + x (k + 3) * unop q =
            (qI * x (k + 2) + x (k + 3)) * unop q; noncomm_ring) }
  refine ⟨L, AddMonoidHomClass.continuous_of_bound L (C₀ + C₁ + 3) fun x ↦ ?_⟩
  have hk : ∀ k, ‖x k‖ ≤ ‖x‖ := fun k ↦ lp.norm_apply_le_norm (by norm_num) x k
  have hb₀ : ‖L x 0‖ ≤ C₀ * ‖x‖ := calc
    ‖a₀ * x 0 + b₀ * x 1 + c₀ * x 2‖ ≤ ‖a₀‖ * ‖x 0‖ + ‖b₀‖ * ‖x 1‖ + ‖c₀‖ * ‖x 2‖ :=
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_eq (by simp [norm_mul])
    _ ≤ ‖a₀‖ * ‖x‖ + ‖b₀‖ * ‖x‖ + ‖c₀‖ * ‖x‖ := by gcongr <;> exact hk _
    _ = C₀ * ‖x‖ := by ring
  have hb₁ : ‖L x 1‖ ≤ C₁ * ‖x‖ := calc
    ‖a₁ * x 1 + b₁ * x 2‖ ≤ ‖a₁‖ * ‖x 1‖ + ‖b₁‖ * ‖x 2‖ := (norm_add_le _ _).trans_eq (by simp)
    _ ≤ ‖a₁‖ * ‖x‖ + ‖b₁‖ * ‖x‖ := by gcongr <;> exact hk _
    _ = C₁ * ‖x‖ := by ring
  have hsq : ‖L x‖ ^ 2 ≤ ((C₀ + C₁ + 3) * ‖x‖) ^ 2 := by
    rw [lp2_norm_sq_eq_tsum (L x), ← (lp2_summable_sq (L x)).sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := pow_le_pow_left₀ (norm_nonneg _) hb₀ 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hb₁ 2
    have htail_le : (∑' n : ℕ, ‖L x (n + 2)‖ ^ 2) ≤ 4 * ‖x‖ ^ 2 := by
      refine (((summable_nat_add_iff 2).mpr (lp2_summable_sq (L x))).tsum_le_tsum
        (htail_bd x) (hs_tail x)).trans ?_
      rw [tsum_mul_left, ((summable_nat_add_iff 2).mpr (lp2_summable_sq x)).tsum_add
        ((summable_nat_add_iff 3).mpr (lp2_summable_sq x))]
      have hle : ∀ k, (∑' n : ℕ, ‖x (n + k)‖ ^ 2) ≤ ‖x‖ ^ 2 := fun k ↦ by
        rw [lp2_norm_sq_eq_tsum x, ← (lp2_summable_sq x).sum_add_tsum_nat_add k]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith [hle 2, hle 3]
    have hC₀ : 0 ≤ C₀ := by positivity
    have hC₁ : 0 ≤ C₁ := by positivity
    rw [mul_pow] at h0 h1 ⊢
    nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_right
      (show C₀ ^ 2 + C₁ ^ 2 + 4 ≤ (C₀ + C₁ + 3) ^ 2 by nlinarith) (sq_nonneg ‖x‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg x))).mp hsq

/-- First operator $T$ from Example 5.5. -/
noncomputable def example55T : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 :=
  mkBandedQuatL2 qI (1 + 2 * qJI) (1 + qJ) qI 1
/-- Coordinate evaluation of `example55T` at index `0`. -/
@[simp, grind =] theorem example55T_apply_zero (x : QuatL2) :
    example55T x 0 = qI * x 0 + (1 + 2 * qJI) * x 1 + (1 + qJ) * x 2 := by rw [example55T]; rfl
/-- Coordinate evaluation of `example55T` at index `n + 1`. -/
@[simp, grind =] theorem example55T_apply_succ (x : QuatL2) (n : ℕ) :
    example55T x (n + 1) = qI * x (n + 1) + x (n + 2) := by
  rw [example55T]; cases n with | zero => exact congrArg (qI * x 1 + ·) (one_mul _) | succ _ => rfl

/-- Second operator $\widetilde{T}$ from Example 5.5. -/
noncomputable def example55TTilde : QuatL2 →L[ℍᵐᵒᵖ] QuatL2 :=
  mkBandedQuatL2 qI ((1 / 2 : ℝ) • ((1 : ℍ) - qJ)) 1 qJI (1 + qJ)
/-- Coordinate evaluation of `example55TTilde` at index `0`. -/
@[simp, grind =] theorem example55TTilde_apply_zero (x : QuatL2) :
    example55TTilde x 0 = qI * x 0 + ((1 / 2 : ℝ) • ((1 : ℍ) - qJ)) * x 1 + x 2 := by
  rw [example55TTilde]; exact congrArg (_ + ·) (one_mul _)
/-- Coordinate evaluation of `example55TTilde` at index `1`. -/
@[simp, grind =] theorem example55TTilde_apply_one (x : QuatL2) :
    example55TTilde x 1 = qJI * x 1 + (1 + qJ) * x 2 := by rw [example55TTilde]; rfl
/-- Coordinate evaluation of `example55TTilde` at index `n + 2`. -/
@[simp, grind =] theorem example55TTilde_apply_add_two (x : QuatL2) (n : ℕ) :
    example55TTilde x (n + 2) = qI * x (n + 2) + x (n + 3) := by rw [example55TTilde]; rfl

/-- Matrix representation entries $\langle T e_i, e_j \rangle_{\mathbb{H}}$ of `example55T`. -/
theorem example55T_matrix_entries (j i : ℕ) :
    quatInner (example55T (quatL2Basis i)) (quatL2Basis j) =
      if j = 0 then
        if i = 0 then qI else if i = 1 then 1 + 2 * qJI else if i = 2 then 1 + qJ else 0
      else if i = j then qI else if i = j + 1 then 1 else 0 := by
  rw [quatInner_left_quatL2Basis]; cases j with
  | zero =>
    rw [example55T_apply_zero, quatL2Basis_apply, quatL2Basis_apply, quatL2Basis_apply]
    rcases i with _ | _ | _ | k <;> simp
  | succ m =>
    rw [example55T_apply_succ, quatL2Basis_apply, quatL2Basis_apply]
    by_cases h1 : i = m + 1; · subst h1; simp
    · by_cases h2 : i = m + 2; · subst h2; simp
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Matrix entries $\langle \widetilde{T} e_i, e_j \rangle_{\mathbb{H}}$ of `example55TTilde`. -/
theorem example55TTilde_matrix_entries (j i : ℕ) :
    quatInner (example55TTilde (quatL2Basis i)) (quatL2Basis j) =
      if j = 0 then
        if i = 0 then qI else if i = 1 then (1 / 2 : ℝ) • ((1 : ℍ) - qJ)
        else if i = 2 then 1 else 0
      else if j = 1 then if i = 1 then qJI else if i = 2 then 1 + qJ else 0
      else if i = j then qI else if i = j + 1 then 1 else 0 := by
  rw [quatInner_left_quatL2Basis]; rcases j with _ | _ | k
  · rw [example55TTilde_apply_zero, quatL2Basis_apply, quatL2Basis_apply, quatL2Basis_apply]
    rcases i with _ | _ | _ | r <;> simp
  · rw [example55TTilde_apply_one, quatL2Basis_apply, quatL2Basis_apply]
    rcases i with _ | _ | _ | r <;> simp
  · rw [example55TTilde_apply_add_two, quatL2Basis_apply, quatL2Basis_apply]
    by_cases h1 : i = k + 2; · subst h1; simp
    · by_cases h2 : i = k + 3; · subst h2; simp
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Axially reduced domain $\Omega_{\mathrm{red}} = \{\omega \in \mathbb{C} \mid |\omega - i| < 1\}$
of Example 5.5. -/
noncomputable def example55Domain : Set ℂ := Metric.ball Complex.I 1
/-- Definitional unfolding of `example55Domain`. -/
theorem example55Domain_def : example55Domain = Metric.ball Complex.I 1 := by rw [example55Domain]
/-- Membership characterization for `example55Domain`. -/
@[simp, grind =] theorem mem_example55Domain_iff {ω : ℂ} :
    ω ∈ example55Domain ↔ ‖ω - Complex.I‖ < 1 := by
  rw [example55Domain_def, Metric.mem_ball, dist_eq_norm]
/-- `example55Domain` is open in $\mathbb{C}$. -/
theorem isOpen_example55Domain : IsOpen example55Domain :=
  example55Domain_def ▸ Metric.isOpen_ball
/-- `example55Domain` is connected in $\mathbb{C}$. -/
theorem isConnected_example55Domain : IsConnected example55Domain :=
  example55Domain_def ▸
    ⟨⟨Complex.I, Metric.mem_ball_self zero_lt_one⟩, (convex_ball Complex.I 1).isPreconnected⟩
/-- `Complex.I` belongs to `example55Domain`. -/
theorem complexI_mem_example55Domain : Complex.I ∈ example55Domain := by
  rw [mem_example55Domain_iff, sub_self, norm_zero]; exact zero_lt_one
/-- Every $\omega \in \Omega_{\mathrm{red}}$ has strictly positive imaginary part. -/
theorem example55Domain_im_pos {ω : ℂ} (hω : ω ∈ example55Domain) : 0 < ω.im := by
  rw [mem_example55Domain_iff] at hω
  have him : |ω.im - 1| ≤ ‖ω - Complex.I‖ := by simpa using Complex.abs_im_le_norm (ω - Complex.I)
  linarith [(abs_lt.mp (him.trans_lt hω)).1]

private noncomputable def mkEx55Coeff (u v : ℍ) : ℕ → QuatL2
  | 0 => quatL2Basis 0 | 1 => quatL2Basis 0 <• u + quatL2Basis 1 <• v | n + 2 => quatL2Basis (n + 2)
private theorem mkEx55Coeff_apply (u v : ℍ) (n k : ℕ) :
    mkEx55Coeff u v n k = match n with
      | 0 => if k = 0 then 1 else 0
      | 1 => (if k = 0 then u else 0) + (if k = 1 then v else 0)
      | m + 2 => if k = m + 2 then 1 else 0 := by
  rcases n with _ | _ | m
  · simp [mkEx55Coeff, quatL2Basis_apply]
  · change quatL2Basis 0 k * u + quatL2Basis 1 k * v = _; simp [quatL2Basis_apply]
  · simp [mkEx55Coeff, quatL2Basis_apply]
private noncomputable def mkEx55Frame (u v : ℍ) (ω : ℂ) : QuatL2 :=
  ∑' n : ℕ, mkEx55Coeff u v n <• (((ω - Complex.I) ^ n : ℂ) : ℍ)
private theorem mkEx55Frame_series_props (u v : ℍ) :
    (∀ ω ∈ example55Domain, HasSum
        (fun n : ℕ ↦ mkEx55Coeff u v n <• (((ω - Complex.I) ^ n : ℂ) : ℍ))
        (mkEx55Frame u v ω)) ∧
      IsRightHolomorphicOn (mkEx55Frame u v) example55Domain ∧
      ∀ k : ℕ, iteratedRightHolomDeriv k (mkEx55Frame u v) Complex.I =
        (k.factorial : ℝ) • mkEx55Coeff u v k :=
  isRightHolomorphicOn_tsum_powerSeries_of_bound (a := mkEx55Coeff u v) (C := ‖u‖ + ‖v‖ + 1)
    zero_lt_one fun n ↦ by
      rw [one_pow, mul_one]; rcases n with _ | _ | k
      · rw [mkEx55Coeff, norm_quatL2Basis]; linarith [norm_nonneg u, norm_nonneg v]
      · have h1 : ‖quatL2Basis 0 <• u + quatL2Basis 1 <• v‖ ≤ ‖u‖ + ‖v‖ :=
          (norm_add_le _ _).trans (by simp [norm_smul, norm_op, norm_quatL2Basis])
        change ‖quatL2Basis 0 <• u + quatL2Basis 1 <• v‖ ≤ _; linarith
      · rw [mkEx55Coeff, norm_quatL2Basis]; linarith [norm_nonneg u, norm_nonneg v]
private theorem mkEx55Frame_apply (u v : ℍ) {ω : ℂ} (hω : ω ∈ example55Domain) (k : ℕ) :
    mkEx55Frame u v ω k =
      if k = 0 then 1 + u * ((ω - Complex.I : ℂ) : ℍ)
      else if k = 1 then v * ((ω - Complex.I : ℂ) : ℍ)
      else (((ω - Complex.I) ^ k : ℂ) : ℍ) := by
  have heval : HasSum (fun n : ℕ ↦ mkEx55Coeff u v n k * (((ω - Complex.I) ^ n : ℂ) : ℍ))
      (mkEx55Frame u v ω k) :=
    ((mkEx55Frame_series_props u v).1 ω hω).map (lp.evalCLM ℍ (fun _ : ℕ ↦ ℍ) 2 k).toAddMonoidHom
      (lp.evalCLM ℍ (fun _ : ℕ ↦ ℍ) 2 k).continuous
  refine heval.unique ?_; rcases k with _ | _ | r
  · rw [show (fun n ↦ mkEx55Coeff u v n 0 * (((ω - Complex.I) ^ n : ℂ) : ℍ)) = fun n ↦
        (if n = 0 then (1 : ℍ) else 0) + (if n = 1 then u * ((ω - Complex.I : ℂ) : ℍ) else 0)
      from funext fun n ↦ by rcases n with _ | _ | s <;> simp [mkEx55Coeff_apply]]
    exact (hasSum_ite_eq 0 (1 : ℍ)).add (hasSum_ite_eq 1 _)
  · rw [show (fun n ↦ mkEx55Coeff u v n 1 * (((ω - Complex.I) ^ n : ℂ) : ℍ)) =
        fun n ↦ if n = 1 then v * ((ω - Complex.I : ℂ) : ℍ) else 0
      from funext fun n ↦ by rcases n with _ | _ | s <;> simp [mkEx55Coeff_apply]]
    exact hasSum_ite_eq 1 _
  · rw [show (fun n ↦ mkEx55Coeff u v n (r + 2) * (((ω - Complex.I) ^ n : ℂ) : ℍ)) =
        fun n ↦ if n = r + 2 then (((ω - Complex.I) ^ (r + 2) : ℂ) : ℍ) else 0
      from funext fun n ↦ by
        rcases n with _ | _ | s
        · simp [mkEx55Coeff_apply]
        · simp [mkEx55Coeff_apply]
        · by_cases h : r = s <;> simp [mkEx55Coeff_apply, h, eq_comm]]
    simpa using hasSum_ite_eq (r + 2) (((ω - Complex.I) ^ (r + 2) : ℂ) : ℍ)
private theorem mkEx55Frame_at_I (u v : ℍ) : mkEx55Frame u v Complex.I = quatL2Basis 0 :=
  lp.ext (funext fun k ↦ by
    rw [mkEx55Frame_apply u v complexI_mem_example55Domain k, quatL2Basis_apply]
    rcases k with _ | _ | m <;> simp [eq_comm])

/-- Right holomorphic frame $\gamma(\omega)$ of $E_T$ on $\Omega_{\mathrm{red}}$. -/
noncomputable def example55Gamma (ω : ℂ) : QuatL2 := mkEx55Frame (1 + qJ) 1 ω
/-- Right holomorphic frame $\widetilde{\gamma}(\omega)$ of $E_{\widetilde{T}}$. -/
noncomputable def example55GammaTilde (ω : ℂ) : QuatL2 := mkEx55Frame 1 (1 + qJ) ω
private theorem example55Gamma_eq : example55Gamma = mkEx55Frame (1 + qJ) 1 := rfl
private theorem example55GammaTilde_eq : example55GammaTilde = mkEx55Frame 1 (1 + qJ) := rfl

/-- Coordinate evaluation of `example55Gamma` on `example55Domain`. -/
theorem example55Gamma_apply {ω : ℂ} (hω : ω ∈ example55Domain) (k : ℕ) :
    example55Gamma ω k = if k = 0 then 1 + (1 + qJ) * ((ω - Complex.I : ℂ) : ℍ)
      else (((ω - Complex.I) ^ k : ℂ) : ℍ) := by
  rw [example55Gamma_eq, mkEx55Frame_apply _ _ hω k]; rcases k with _ | _ | _ <;> simp
/-- Coordinate evaluation of `example55GammaTilde` on `example55Domain`. -/
theorem example55GammaTilde_apply {ω : ℂ} (hω : ω ∈ example55Domain) (k : ℕ) :
    example55GammaTilde ω k = if k = 0 then 1 + ((ω - Complex.I : ℂ) : ℍ)
      else if k = 1 then (1 + qJ) * ((ω - Complex.I : ℂ) : ℍ)
      else (((ω - Complex.I) ^ k : ℂ) : ℍ) := by
  rw [example55GammaTilde_eq, mkEx55Frame_apply _ _ hω k]; rcases k with _ | _ | _ <;> simp
/-- `example55Gamma` is right holomorphic on `example55Domain`. -/
theorem example55Gamma_isRightHolomorphicOn :
    IsRightHolomorphicOn example55Gamma example55Domain :=
  (mkEx55Frame_series_props (1 + qJ) 1).2.1
/-- `example55GammaTilde` is right holomorphic on `example55Domain`. -/
theorem example55GammaTilde_isRightHolomorphicOn :
    IsRightHolomorphicOn example55GammaTilde example55Domain :=
  (mkEx55Frame_series_props 1 (1 + qJ)).2.1

private theorem example55T_leftJ_coords (x : QuatL2) (ω : ℂ) :
    (quatLeftJst (example55T x 0 - x 0 * (ω : ℍ)) =
      -(ω - Complex.I) * quatLeftJst (x 0) + quatLeftJst (x 1) +
        2 * Complex.I * quatLeftJSnd (x 1) + quatLeftJst (x 2) - quatLeftJSnd (x 2)) ∧
    (quatLeftJSnd (example55T x 0 - x 0 * (ω : ℍ)) =
      -(ω + Complex.I) * quatLeftJSnd (x 0) + quatLeftJSnd (x 1) +
        2 * Complex.I * quatLeftJst (x 1) + quatLeftJst (x 2) + quatLeftJSnd (x 2)) ∧
    (∀ n : ℕ, quatLeftJst (example55T x (n + 1) - x (n + 1) * (ω : ℍ)) =
      quatLeftJst (x (n + 2)) - (ω - Complex.I) * quatLeftJst (x (n + 1))) ∧
    (∀ n : ℕ, quatLeftJSnd (example55T x (n + 1) - x (n + 1) * (ω : ℍ)) =
      quatLeftJSnd (x (n + 2)) - (ω + Complex.I) * quatLeftJSnd (x (n + 1))) := by
  have h2ji1 : quatLeftJst (2 * qJI) = 0 := by
    rw [quatLeftJst_mul, quatLeftJst_two, quatLeftJSnd_two, quatLeftJst_qJI]; simp
  have h2ji2 : quatLeftJSnd (2 * qJI) = 2 * Complex.I := by
    rw [quatLeftJSnd_mul, quatLeftJst_two, quatLeftJSnd_two, quatLeftJst_qJI, quatLeftJSnd_qJI]
    simp
  refine ⟨?_, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [example55T_apply_zero, quatLeftJst_sub, quatLeftJst_add, quatLeftJSnd_add,
      quatLeftJst_mul, quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_one, quatLeftJSnd_one,
      h2ji1, h2ji2, quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex,
      quatLeftJSnd_coeComplex, star_zero, star_one, star_add, star_mul, Complex.star_def,
      Complex.conj_I, map_ofNat]; ring
  · simp only [example55T_apply_zero, quatLeftJSnd_sub, quatLeftJSnd_add, quatLeftJst_add,
      quatLeftJSnd_mul, quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_one, quatLeftJSnd_one,
      h2ji1, h2ji2, quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex,
      quatLeftJSnd_coeComplex, star_zero, star_one, star_add, Complex.star_def,
      Complex.conj_I]; ring
  · simp only [example55T_apply_succ, quatLeftJst_sub, quatLeftJst_add, quatLeftJst_mul,
      quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      star_zero]; ring
  · simp only [example55T_apply_succ, quatLeftJSnd_sub, quatLeftJSnd_add, quatLeftJSnd_mul,
      quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      Complex.star_def, Complex.conj_I]; ring

private theorem example55TTilde_leftJ_coords (x : QuatL2) (ω : ℂ) :
    (quatLeftJst (example55TTilde x 0 - x 0 * (ω : ℍ)) =
      -(ω - Complex.I) * quatLeftJst (x 0) +
        ((1 / 2 : ℝ) : ℂ) * (quatLeftJst (x 1) + quatLeftJSnd (x 1)) + quatLeftJst (x 2)) ∧
    (quatLeftJSnd (example55TTilde x 0 - x 0 * (ω : ℍ)) =
      -(ω + Complex.I) * quatLeftJSnd (x 0) +
        ((1 / 2 : ℝ) : ℂ) * (quatLeftJSnd (x 1) - quatLeftJst (x 1)) + quatLeftJSnd (x 2)) ∧
    (quatLeftJst (example55TTilde x 1 - x 1 * (ω : ℍ)) =
      -(ω * quatLeftJst (x 1)) + Complex.I * quatLeftJSnd (x 1) +
        quatLeftJst (x 2) - quatLeftJSnd (x 2)) ∧
    (quatLeftJSnd (example55TTilde x 1 - x 1 * (ω : ℍ)) =
      -(ω * quatLeftJSnd (x 1)) + Complex.I * quatLeftJst (x 1) +
        quatLeftJst (x 2) + quatLeftJSnd (x 2)) ∧
    (∀ n : ℕ, quatLeftJst (example55TTilde x (n + 2) - x (n + 2) * (ω : ℍ)) =
      quatLeftJst (x (n + 3)) - (ω - Complex.I) * quatLeftJst (x (n + 2))) ∧
    (∀ n : ℕ, quatLeftJSnd (example55TTilde x (n + 2) - x (n + 2) * (ω : ℍ)) =
      quatLeftJSnd (x (n + 3)) - (ω + Complex.I) * quatLeftJSnd (x (n + 2))) := by
  refine ⟨?_, ?_, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [example55TTilde_apply_zero, quatLeftJst_sub, quatLeftJst_add, quatLeftJst_mul,
      quatLeftJst_smul, quatLeftJSnd_smul, quatLeftJSnd_sub, quatLeftJst_qI, quatLeftJSnd_qI,
      quatLeftJst_one, quatLeftJSnd_one, quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex,
      quatLeftJSnd_coeComplex, star_zero, star_one, star_mul, star_sub, Complex.star_def,
      Complex.conj_ofReal]; ring
  · simp only [example55TTilde_apply_zero, quatLeftJSnd_sub, quatLeftJSnd_add, quatLeftJSnd_mul,
      quatLeftJst_smul, quatLeftJSnd_smul, quatLeftJst_sub, quatLeftJst_qI, quatLeftJSnd_qI,
      quatLeftJst_one, quatLeftJSnd_one, quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex,
      quatLeftJSnd_coeComplex, star_zero, star_one, star_mul, star_sub, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]; ring
  · simp only [example55TTilde_apply_one, quatLeftJst_sub, quatLeftJst_add, quatLeftJst_mul,
      quatLeftJSnd_add, quatLeftJst_qJI, quatLeftJSnd_qJI, quatLeftJst_one, quatLeftJSnd_one,
      quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      Complex.star_def, map_add, map_zero, map_one, Complex.conj_I]; ring
  · simp only [example55TTilde_apply_one, quatLeftJSnd_sub, quatLeftJSnd_add, quatLeftJSnd_mul,
      quatLeftJst_add, quatLeftJst_qJI, quatLeftJSnd_qJI, quatLeftJst_one, quatLeftJSnd_one,
      quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      Complex.star_def, map_add, map_zero, map_one]; ring
  · simp only [example55TTilde_apply_add_two, quatLeftJst_sub, quatLeftJst_add, quatLeftJst_mul,
      quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      star_zero]; ring
  · simp only [example55TTilde_apply_add_two, quatLeftJSnd_sub, quatLeftJSnd_add, quatLeftJSnd_mul,
      quatLeftJst_qI, quatLeftJSnd_qI, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex,
      Complex.star_def, Complex.conj_I]; ring

private theorem example55Gamma_leftJ {ω : ℂ} (hω : ω ∈ example55Domain) (k : ℕ) :
    quatLeftJst (example55Gamma ω k) =
        (if k = 0 then 1 + (ω - Complex.I) else (ω - Complex.I) ^ k) ∧
      quatLeftJSnd (example55Gamma ω k) = (if k = 0 then ω - Complex.I else 0) := by
  rw [example55Gamma_apply hω k]; split_ifs
  · simp [quatLeftJst_add, quatLeftJSnd_add, quatLeftJst_mul, quatLeftJSnd_mul,
      quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex]
  · simp [quatLeftJst_coeComplex, quatLeftJSnd_coeComplex]

private theorem example55GammaTilde_leftJ {ω : ℂ} (hω : ω ∈ example55Domain) (k : ℕ) :
    quatLeftJst (example55GammaTilde ω k) =
        (if k = 0 then 1 + (ω - Complex.I) else (ω - Complex.I) ^ k) ∧
      quatLeftJSnd (example55GammaTilde ω k) = (if k = 1 then ω - Complex.I else 0) := by
  rw [example55GammaTilde_apply hω k]; rcases k with _ | _ | r
  · simp [quatLeftJst_add, quatLeftJSnd_add, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex]
  · simp [quatLeftJst_mul, quatLeftJSnd_mul, quatLeftJst_add, quatLeftJSnd_add,
      quatLeftJst_qJ, quatLeftJSnd_qJ, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex]
  · simp [quatLeftJst_coeComplex, quatLeftJSnd_coeComplex]

/-- Eigenvalue equation $T \gamma(\omega) = \gamma(\omega)\,\omega$ on $\Omega_{\mathrm{red}}$. -/
theorem example55T_apply_gamma {ω : ℂ} (hω : ω ∈ example55Domain) :
    example55T (example55Gamma ω) = example55Gamma ω <• (ω : ℍ) := by
  have hc := example55T_leftJ_coords (example55Gamma ω) ω
  refine lp.ext (funext fun k ↦ sub_eq_zero.mp (quat_eq_of_leftJ ?_ ?_))
  · change quatLeftJst (example55T (example55Gamma ω) k - example55Gamma ω k * (ω : ℍ)) =
      quatLeftJst 0
    cases k with
    | zero =>
      rw [hc.1, (example55Gamma_leftJ hω 0).1, (example55Gamma_leftJ hω 1).1,
        (example55Gamma_leftJ hω 2).1, (example55Gamma_leftJ hω 1).2,
        (example55Gamma_leftJ hω 2).2, quatLeftJst_zero]; simp; ring
    | succ m =>
      rw [hc.2.2.1 m, (example55Gamma_leftJ hω (m + 2)).1, (example55Gamma_leftJ hω (m + 1)).1,
        quatLeftJst_zero]; simp [pow_succ']
  · change quatLeftJSnd (example55T (example55Gamma ω) k - example55Gamma ω k * (ω : ℍ)) =
      quatLeftJSnd 0
    cases k with
    | zero =>
      rw [hc.2.1, (example55Gamma_leftJ hω 0).2, (example55Gamma_leftJ hω 1).1,
        (example55Gamma_leftJ hω 2).1, (example55Gamma_leftJ hω 1).2,
        (example55Gamma_leftJ hω 2).2, quatLeftJSnd_zero]; simp; ring
    | succ m =>
      rw [hc.2.2.2 m, (example55Gamma_leftJ hω (m + 2)).2, (example55Gamma_leftJ hω (m + 1)).2,
        quatLeftJSnd_zero]; simp

/-- Eigenvalue equation $\widetilde{T} \widetilde{\gamma}(\omega) = \widetilde{\gamma}(\omega)\,
\omega$ on $\Omega_{\mathrm{red}}$. -/
theorem example55TTilde_apply_gammaTilde {ω : ℂ} (hω : ω ∈ example55Domain) :
    example55TTilde (example55GammaTilde ω) = example55GammaTilde ω <• (ω : ℍ) := by
  have hc := example55TTilde_leftJ_coords (example55GammaTilde ω) ω
  refine lp.ext (funext fun k ↦ sub_eq_zero.mp (quat_eq_of_leftJ ?_ ?_))
  · change quatLeftJst (example55TTilde (example55GammaTilde ω) k -
      example55GammaTilde ω k * (ω : ℍ)) = quatLeftJst 0
    rcases k with _ | _ | n
    · rw [hc.1, (example55GammaTilde_leftJ hω 0).1, (example55GammaTilde_leftJ hω 1).1,
        (example55GammaTilde_leftJ hω 1).2, (example55GammaTilde_leftJ hω 2).1, quatLeftJst_zero]
      simp; ring
    · rw [hc.2.2.1, (example55GammaTilde_leftJ hω 1).1, (example55GammaTilde_leftJ hω 1).2,
        (example55GammaTilde_leftJ hω 2).1, (example55GammaTilde_leftJ hω 2).2, quatLeftJst_zero]
      simp; ring
    · rw [hc.2.2.2.2.1 n, (example55GammaTilde_leftJ hω (n + 3)).1,
        (example55GammaTilde_leftJ hω (n + 2)).1, quatLeftJst_zero]; simp [pow_succ']
  · change quatLeftJSnd (example55TTilde (example55GammaTilde ω) k -
      example55GammaTilde ω k * (ω : ℍ)) = quatLeftJSnd 0
    rcases k with _ | _ | n
    · rw [hc.2.1, (example55GammaTilde_leftJ hω 0).2, (example55GammaTilde_leftJ hω 1).1,
        (example55GammaTilde_leftJ hω 1).2, (example55GammaTilde_leftJ hω 2).2, quatLeftJSnd_zero]
      simp
    · rw [hc.2.2.2.1, (example55GammaTilde_leftJ hω 1).1, (example55GammaTilde_leftJ hω 1).2,
        (example55GammaTilde_leftJ hω 2).1, (example55GammaTilde_leftJ hω 2).2, quatLeftJSnd_zero]
      simp; ring
    · rw [hc.2.2.2.2.2 n, (example55GammaTilde_leftJ hω (n + 3)).2,
        (example55GammaTilde_leftJ hω (n + 2)).2, quatLeftJSnd_zero]
      simp [show n + 3 ≠ 1 by omega, show n + 2 ≠ 1 by omega]

private theorem example55Domain_one_add_sub_I_ne_zero {ω : ℂ} (hω : ω ∈ example55Domain) :
    1 + (ω - Complex.I) ≠ 0 := fun h0 ↦ by
  have hlt := mem_example55Domain_iff.mp hω
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt; linarith
private theorem example55_frame_ne_zero {γ : ℂ → QuatL2} {ω : ℂ} (hω : ω ∈ example55Domain)
    (h0 : quatLeftJst (γ ω 0) = 1 + (ω - Complex.I)) : γ ω ≠ 0 := fun h ↦
  example55Domain_one_add_sub_I_ne_zero hω <| by
    have h1 := congrArg (fun x : QuatL2 ↦ quatLeftJst (x 0)) h
    rw [h0, lp.coeFn_zero, Pi.zero_apply, quatLeftJst_zero] at h1; exact h1
private theorem mem_example55Domain_norm_add_I_gt_one {ω : ℂ} (hω : ω ∈ example55Domain) :
    1 < ‖ω + Complex.I‖ := by
  have him : 0 < ω.im := example55Domain_im_pos hω
  have hsq : 1 < ‖ω + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
    nlinarith [mul_self_nonneg ω.re]
  nlinarith [norm_nonneg (ω + Complex.I)]
private theorem example55Domain_add_I_ne_zero {ω : ℂ} (hω : ω ∈ example55Domain) :
    ω + Complex.I ≠ 0 := fun h0 ↦ by
  have := mem_example55Domain_norm_add_I_gt_one hω; rw [h0, norm_zero] at this; linarith

private theorem complexShift_sub_surjective {μ : ℂ} (hμ : ‖μ‖ ≠ 1) (b : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ a : lp (fun _ : ℕ ↦ ℂ) 2, ∀ n : ℕ, a (n + 1) - μ * a n = b n := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let S₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1),
        (memℓp2_iff_summable _).mpr ((lp2_summable_sq x).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ ↦ lp.ext rfl, map_smul' := fun _ _ ↦ lp.ext rfl }
  have hS₀ : ∀ x, ‖S₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by positivity)
    rw [((lp.memℓp x).summable h2).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  let fF (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ | 0 => 0 | k + 1 => x k
  let F₀ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fF x,
        (memℓp2_iff_summable _).mpr ((summable_nat_add_iff 1).mp (lp2_summable_sq x))⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        rw [lp.coeFn_add, Pi.add_apply]; cases n with | zero => simp [fF] | succ _ => rfl)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        cases n with | zero => simp [fF] | succ _ => rfl) }
  have hF₀ : ∀ x, ‖F₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) ?_)
    rw [((lp.memℓp (F₀ x)).summable h2).tsum_eq_zero_add]
    have h0 : F₀ x 0 = 0 := rfl; have hs : ∀ n, F₀ x (n + 1) = x n := fun _ ↦ rfl; simp [h0, hs]
  let S := S₀.mkContinuous 1 hS₀; let F := F₀.mkContinuous 1 hF₀
  rcases lt_or_gt_of_ne hμ with hlt | hgt
  · have hnorm : ‖μ • F‖ < 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one hF₀)
        (norm_nonneg μ)).trans_lt (by simpa using hlt)
    let u := Units.oneSub (μ • F) hnorm
    refine ⟨F ((↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) b), fun n ↦ ?_⟩
    have hcomp : (S - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∘L F = (u : _) :=
      by ext v k; rfl
    exact congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n)
      ((DFunLike.congr_fun hcomp _).trans (DFunLike.congr_fun u.mul_inv b))
  · have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
    have hnorm : ‖μ⁻¹ • S‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one hS₀)
        (by positivity)).trans_lt (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hgt)
    let u := Units.oneSub (μ⁻¹ • S) hnorm
    refine ⟨(-μ)⁻¹ • ((↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) b), fun n ↦ ?_⟩
    have hfac : S - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        (-μ) • (u : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
      ext v k; change S v k - μ * v k = (-μ) * (v k - μ⁻¹ * S v k)
      rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul,
        neg_add_eq_sub]
    have hact : (S - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
        ((-μ)⁻¹ • ((↑u⁻¹ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) b)) = b := by
      rw [hfac, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hμ0), one_smul]
      exact DFunLike.congr_fun u.mul_inv b
    exact congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ g n) hact

private theorem tail_geom_and_zero {x : QuatL2} {ω : ℂ} (hω : ω ∈ example55Domain) (k₀ : ℕ)
    (hst : ∀ n : ℕ, quatLeftJst (x (n + k₀ + 1)) = (ω - Complex.I) * quatLeftJst (x (n + k₀)))
    (hnd : ∀ n : ℕ, quatLeftJSnd (x (n + k₀ + 1)) = (ω + Complex.I) * quatLeftJSnd (x (n + k₀))) :
    (∀ n : ℕ, quatLeftJst (x (n + k₀)) = (ω - Complex.I) ^ n * quatLeftJst (x k₀)) ∧
      (∀ n : ℕ, quatLeftJSnd (x (n + k₀)) = 0) := by
  have hb0 : quatLeftJSnd (x k₀) = 0 := by
    by_contra hc0
    have hrec : ∀ m : ℕ, quatLeftJSnd (x (m + k₀)) = (ω + Complex.I) ^ m * quatLeftJSnd (x k₀) :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [show m + 1 + k₀ = m + k₀ + 1 by omega, hnd m, ih, pow_succ']; ring
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖quatL2RightPart x n‖) atTop (𝓝 0) :=
      (((Real.continuous_sqrt.tendsto 0).comp
        (Nat.cofinite_eq_atTop ▸ (lp2_summable_sq (quatL2RightPart x)).tendsto_cofinite_zero)).congr
        (fun n ↦ Real.sqrt_sq (norm_nonneg _))) |> fun h ↦ by simpa [Real.sqrt_zero] using h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (norm_pos_iff.mpr hc0)))
    have hlt : ‖quatLeftJSnd (x (N + k₀))‖ < ‖quatLeftJSnd (x k₀)‖ := hN (N + k₀) (by omega)
    rw [hrec N, norm_mul, norm_pow] at hlt
    nlinarith [one_le_pow₀ (mem_example55Domain_norm_add_I_gt_one hω).le (n := N),
      norm_nonneg (quatLeftJSnd (x k₀))]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => simp
    | succ k ih => rw [show k + 1 + k₀ = k + k₀ + 1 by omega, hst k, ih, pow_succ']; ring
  · induction n with
    | zero => simpa using hb0
    | succ k ih => rw [show k + 1 + k₀ = k + k₀ + 1 by omega, hnd k, ih, mul_zero]

private noncomputable def tailLp2 (x : lp (fun _ : ℕ ↦ ℂ) 2) (k₀ : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ x (n + k₀), (memℓp2_iff_summable _).mpr
    ((lp2_summable_sq x).comp_injective fun _ _ h ↦ by omega)⟩
private noncomputable def patchLp2 {k₀ : ℕ} (f : Fin k₀ → ℂ) (a : ℕ → ℂ)
    (ha : Memℓp a 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ if h : n < k₀ then f ⟨n, h⟩ else a (n - k₀), by
    change Memℓp (fun n ↦ if h : n < k₀ then f ⟨n, h⟩ else a (n - k₀)) 2
    rw [memℓp2_iff_summable, ← summable_nat_add_iff k₀]
    exact ((memℓp2_iff_summable a).mp ha).congr fun n ↦ by simp [show ¬ n + k₀ < k₀ by omega]⟩
private theorem memℓp_add_geom {z t : ℂ} (hz : ‖z‖ < 1) (a : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ a n + t * z ^ n) 2 :=
  (lp.memℓp a).add <| (memℓp2_iff_summable _).mpr <|
    ((summable_geometric_of_lt_one (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z])).mul_left
      (‖t‖ ^ 2)).congr fun n ↦ by simp [norm_pow, mul_pow, ← pow_mul, mul_comm 2 n]
private theorem geom_shift_sub {a : ℕ → ℂ} {z t b : ℂ} {m : ℕ} (h : a (m + 1) - z * a m = b) :
    a (m + 1) + t * z ^ (m + 1) - z * (a m + t * z ^ m) = b := by
  rw [pow_succ']; linear_combination h
private noncomputable def lp2OfComplexParts (A B : lp (fun _ : ℕ ↦ ℂ) 2) : ComplexRep QuatL2 :=
  quatL2ComplexEquiv.symm (WithLp.toLp 2 (A, B))
private theorem lp2OfComplexParts_leftJ (A B : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    quatLeftJst ((lp2OfComplexParts A B).toQuat k) = A k ∧
      quatLeftJSnd ((lp2OfComplexParts A B).toQuat k) = B k := by
  have hxy := quatL2ComplexEquiv.apply_symm_apply (WithLp.toLp 2 (A, B))
  exact ⟨congrArg (fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
      (WithLp.ofLp p).1 k) hxy,
    congrArg (fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ↦
      (WithLp.ofLp p).2 k) hxy⟩

private theorem example55T_ker_complex {ω : ℂ} (hω : ω ∈ example55Domain) :
    LinearMap.ker ((toComplexCLM example55T -
        ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
      ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2) =
      ℂ ∙ ComplexRep.ofQuat (example55Gamma ω) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr <|
    (mem_ker_toComplexCLM_sub_iff example55T ω _).mpr
      (mem_rightEigenspace_iff.mpr (example55T_apply_gamma hω)))
  intro u hu
  have hcoord0 : ∀ k, example55T u.toQuat k - u.toQuat k * (ω : ℍ) = 0 := fun k ↦
    congrArg (fun f : QuatL2 ↦ f k)
      (sub_eq_zero.mpr ((mem_ker_toComplexCLM_sub_iff example55T ω u).mp hu))
  have hcoords := example55T_leftJ_coords u.toQuat ω
  obtain ⟨ha_all, hb_all⟩ := tail_geom_and_zero (x := u.toQuat) hω 1
    (fun n ↦ sub_eq_zero.mp <| by
      have h1 := hcoords.2.2.1 n; rw [hcoord0 (n + 1), quatLeftJst_zero] at h1; exact h1.symm)
    (fun n ↦ sub_eq_zero.mp <| by
      have h1 := hcoords.2.2.2 n; rw [hcoord0 (n + 1), quatLeftJSnd_zero] at h1; exact h1.symm)
  set z : ℂ := ω - Complex.I; set c : ℂ := quatLeftJst (u.toQuat 0) / (1 + z)
  have h1z := example55Domain_one_add_sub_I_ne_zero hω
  have ha0 : quatLeftJst (u.toQuat 0) = (1 + z) * c := (mul_div_cancel₀ _ h1z).symm
  have ha1 : quatLeftJst (u.toQuat 1) = z * c := by
    have h1 := hcoords.1
    rw [hcoord0 0, quatLeftJst_zero, hb_all 0, hb_all 1,
      show quatLeftJst (u.toQuat 2) = z * quatLeftJst (u.toQuat 1) by simpa [z] using ha_all 1,
      ha0] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (1 + z) * (quatLeftJst (u.toQuat 1) - z * c) = 0 by
      linear_combination -h1)).resolve_left h1z)
  have hb0 : quatLeftJSnd (u.toQuat 0) = z * c := by
    have h1 := hcoords.2.1
    rw [hcoord0 0, quatLeftJSnd_zero, hb_all 0, hb_all 1,
      show quatLeftJst (u.toQuat 2) = z * quatLeftJst (u.toQuat 1) by simpa [z] using ha_all 1,
      ha1] at h1
    have h2 : (ω + Complex.I) * (quatLeftJSnd (u.toQuat 0) - z * c) = 0 := by
      rw [show ω + Complex.I = 2 * Complex.I + z from by simp [z]; ring] at h1 ⊢
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (example55Domain_add_I_ne_zero hω))
  refine Submodule.mem_span_singleton.mpr ⟨c, ComplexRep.ext (lp.ext (funext fun k ↦
    quat_eq_of_leftJ ?_ ?_))⟩
  · change quatLeftJst (example55Gamma ω k * (c : ℍ)) = quatLeftJst (u.toQuat k)
    rw [quatLeftJst_mul, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex, mul_zero, sub_zero,
      (example55Gamma_leftJ hω k).1]
    cases k with | zero => simp [ha0, z] | succ m => simp [ha_all m, ha1, pow_succ']; ring
  · change quatLeftJSnd (example55Gamma ω k * (c : ℍ)) = quatLeftJSnd (u.toQuat k)
    rw [quatLeftJSnd_mul, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex, mul_zero, add_zero,
      (example55Gamma_leftJ hω k).2]
    cases k with | zero => simp [hb0, z] | succ m => simp [hb_all m]

private theorem example55TTilde_ker_complex {ω : ℂ} (hω : ω ∈ example55Domain) :
    LinearMap.ker ((toComplexCLM example55TTilde -
        ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
      ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2) =
      ℂ ∙ ComplexRep.ofQuat (example55GammaTilde ω) := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr <|
    (mem_ker_toComplexCLM_sub_iff example55TTilde ω _).mpr
      (mem_rightEigenspace_iff.mpr (example55TTilde_apply_gammaTilde hω)))
  intro u hu
  have hcoord0 : ∀ k, example55TTilde u.toQuat k - u.toQuat k * (ω : ℍ) = 0 := fun k ↦
    congrArg (fun f : QuatL2 ↦ f k)
      (sub_eq_zero.mpr ((mem_ker_toComplexCLM_sub_iff example55TTilde ω u).mp hu))
  have hcoords := example55TTilde_leftJ_coords u.toQuat ω
  obtain ⟨ha_all, hb_all⟩ := tail_geom_and_zero (x := u.toQuat) hω 2
    (fun n ↦ sub_eq_zero.mp <| by
      have h1 := hcoords.2.2.2.2.1 n; rw [hcoord0 (n + 2), quatLeftJst_zero] at h1; exact h1.symm)
    (fun n ↦ sub_eq_zero.mp <| by
      have h1 := hcoords.2.2.2.2.2 n; rw [hcoord0 (n + 2), quatLeftJSnd_zero] at h1; exact h1.symm)
  set z : ℂ := ω - Complex.I; set c : ℂ := quatLeftJst (u.toQuat 0) / (1 + z)
  have h1z := example55Domain_one_add_sub_I_ne_zero hω
  have haddI := example55Domain_add_I_ne_zero hω
  have hb1_eq_a1 : quatLeftJSnd (u.toQuat 1) = quatLeftJst (u.toQuat 1) := by
    have h1 := hcoords.2.2.1; have h2 := hcoords.2.2.2.1
    rw [hcoord0 1, quatLeftJst_zero, hb_all 0] at h1
    rw [hcoord0 1, quatLeftJSnd_zero, hb_all 0] at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (ω + Complex.I) *
      (quatLeftJSnd (u.toQuat 1) - quatLeftJst (u.toQuat 1)) = 0 by
      linear_combination h2 - h1)).resolve_left haddI)
  have ha2_eq : quatLeftJst (u.toQuat 2) = z * quatLeftJst (u.toQuat 1) := by
    have h1 := hcoords.2.2.1; rw [hcoord0 1, quatLeftJst_zero, hb_all 0, hb1_eq_a1] at h1
    change _ = (ω - Complex.I) * quatLeftJst (u.toQuat 1); linear_combination -h1
  have ha0 : quatLeftJst (u.toQuat 0) = (1 + z) * c := (mul_div_cancel₀ _ h1z).symm
  have ha1 : quatLeftJst (u.toQuat 1) = z * c := by
    have h1 := hcoords.1; rw [hcoord0 0, quatLeftJst_zero, hb1_eq_a1, ha2_eq, ha0] at h1
    have h2 : (1 + z) * (quatLeftJst (u.toQuat 1) - z * c) = 0 := by
      have hhalf : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
      calc (1 + z) * (quatLeftJst (u.toQuat 1) - z * c)
          = ((1 / 2 : ℝ) : ℂ) * 2 * quatLeftJst (u.toQuat 1) + z * quatLeftJst (u.toQuat 1) -
              z * ((1 + z) * c) := by rw [hhalf]; ring
        _ = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h1z)
  have hb0 : quatLeftJSnd (u.toQuat 0) = 0 := by
    have h1 := hcoords.2.1; rw [hcoord0 0, quatLeftJSnd_zero, hb1_eq_a1, hb_all 0] at h1
    exact (mul_eq_zero.mp (show (ω + Complex.I) * quatLeftJSnd (u.toQuat 0) = 0 by
      linear_combination h1)).resolve_left haddI
  refine Submodule.mem_span_singleton.mpr ⟨c, ComplexRep.ext (lp.ext (funext fun k ↦
    quat_eq_of_leftJ ?_ ?_))⟩
  · change quatLeftJst (example55GammaTilde ω k * (c : ℍ)) = quatLeftJst (u.toQuat k)
    rw [quatLeftJst_mul, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex, mul_zero, sub_zero,
      (example55GammaTilde_leftJ hω k).1]
    rcases k with _ | _ | r
    · simp [ha0, z]
    · simp [ha1, z]
    · simp [ha_all r, ha2_eq, ha1, pow_succ']; ring
  · change quatLeftJSnd (example55GammaTilde ω k * (c : ℍ)) = quatLeftJSnd (u.toQuat k)
    rw [quatLeftJSnd_mul, quatLeftJst_coeComplex, quatLeftJSnd_coeComplex, mul_zero, add_zero,
      (example55GammaTilde_leftJ hω k).2]
    rcases k with _ | _ | r
    · simp [hb0]
    · simp [hb1_eq_a1, ha1, z]
    · simp [hb_all r]

private theorem example55T_surjective {ω : ℂ} (hω : ω ∈ example55Domain) :
    Function.Surjective (toComplexCLM example55T -
      ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) := by
  intro y
  set α := quatL2LeftPart y.toQuat; set β := quatL2RightPart y.toQuat; set z : ℂ := ω - Complex.I
  obtain ⟨a_tilde, ha_tilde⟩ :=
    complexShift_sub_surjective (mem_example55Domain_iff.mp hω).ne (tailLp2 α 1)
  obtain ⟨b_tilde, hb_tilde⟩ :=
    complexShift_sub_surjective (mem_example55Domain_norm_add_I_gt_one hω).ne' (tailLp2 β 1)
  set t : ℂ := (α 0 - (a_tilde 0 + a_tilde 1 + 2 * Complex.I * b_tilde 0 - b_tilde 1)) / (1 + z)
  set a1 : ℂ := a_tilde 0 + t; set a2 : ℂ := a_tilde 1 + t * z
  set b0 : ℂ := (-β 0 + b_tilde 0 + 2 * Complex.I * a1 + a2 + b_tilde 1) / (ω + Complex.I)
  have hmem_a := memℓp_add_geom (mem_example55Domain_iff.mp hω) (t := t) a_tilde
  let A := patchLp2 (fun _ : Fin 1 ↦ 0) _ hmem_a
  let B := patchLp2 (fun _ : Fin 1 ↦ b0) _ (lp.memℓp b_tilde)
  set x := lp2OfComplexParts A B; have hx := lp2OfComplexParts_leftJ A B
  have hA0 : A 0 = 0 := by simp [A, patchLp2]
  have hA_s : ∀ m, A (m + 1) = a_tilde m + t * z ^ m := fun m ↦ by simp [A, patchLp2, z]
  have hB0 : B 0 = b0 := by simp [B, patchLp2]
  have hB_s : ∀ m, B (m + 1) = b_tilde m := fun m ↦ by simp [B, patchLp2]
  have hcoords := example55T_leftJ_coords x.toQuat ω
  refine ⟨x, ComplexRep.ext (lp.ext (funext fun k ↦ quat_eq_of_leftJ ?_ ?_))⟩
  · change quatLeftJst (example55T x.toQuat k - x.toQuat k * (ω : ℍ)) = quatLeftJst (y.toQuat k)
    cases k with
    | zero =>
      rw [hcoords.1, (hx 0).1, (hx 1).1, (hx 2).1, (hx 1).2, (hx 2).2,
        hA0, hA_s 0, hA_s 1, hB_s 0, hB_s 1]
      have htz := mul_div_cancel₀
        (α 0 - (a_tilde 0 + a_tilde 1 + 2 * Complex.I * b_tilde 0 - b_tilde 1))
        (example55Domain_one_add_sub_I_ne_zero hω)
      change -z * 0 + (a_tilde 0 + t * z ^ 0) + 2 * Complex.I * b_tilde 0 +
        (a_tilde 1 + t * z ^ 1) - b_tilde 1 = α 0
      simp only [pow_zero, pow_one, mul_one]; linear_combination htz
    | succ m =>
      rw [hcoords.2.2.1 m, (hx (m + 2)).1, (hx (m + 1)).1, hA_s (m + 1), hA_s m]
      exact geom_shift_sub (ha_tilde m)
  · change quatLeftJSnd (example55T x.toQuat k - x.toQuat k * (ω : ℍ)) = quatLeftJSnd (y.toQuat k)
    cases k with
    | zero =>
      rw [hcoords.2.1, (hx 0).2, (hx 1).2, (hx 2).2, (hx 1).1, (hx 2).1,
        hB0, hB_s 0, hB_s 1, hA_s 0, hA_s 1]
      have hbw := mul_div_cancel₀ (-β 0 + b_tilde 0 + 2 * Complex.I * a1 + a2 + b_tilde 1)
        (example55Domain_add_I_ne_zero hω)
      change -(ω + Complex.I) * b0 + b_tilde 0 + 2 * Complex.I * (a_tilde 0 + t * z ^ 0) +
        (a_tilde 1 + t * z ^ 1) + b_tilde 1 = β 0
      simp only [pow_zero, pow_one, mul_one]; linear_combination -hbw
    | succ m =>
      rw [hcoords.2.2.2 m, (hx (m + 2)).2, (hx (m + 1)).2, hB_s (m + 1), hB_s m, hb_tilde m]; rfl

private theorem example55TTilde_surjective {ω : ℂ} (hω : ω ∈ example55Domain) :
    Function.Surjective (toComplexCLM example55TTilde -
      ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) := by
  intro y
  set α := quatL2LeftPart y.toQuat; set β := quatL2RightPart y.toQuat; set z : ℂ := ω - Complex.I
  obtain ⟨a_tilde, ha_tilde⟩ :=
    complexShift_sub_surjective (mem_example55Domain_iff.mp hω).ne (tailLp2 α 2)
  obtain ⟨b_tilde, hb_tilde⟩ :=
    complexShift_sub_surjective (mem_example55Domain_norm_add_I_gt_one hω).ne' (tailLp2 β 2)
  set d : ℂ := (α 1 - β 1 + 2 * b_tilde 0) / (ω + Complex.I)
  set R₁ : ℂ := α 1 - Complex.I * d - a_tilde 0 + b_tilde 0
  set a1 : ℂ := (α 0 - ((1 / 2 : ℝ) : ℂ) * d - a_tilde 0 - R₁) / (1 + z)
  set b1 : ℂ := a1 + d; set t : ℂ := z * a1 + R₁
  set b0 : ℂ := (-β 0 + ((1 / 2 : ℝ) : ℂ) * (b1 - a1) + b_tilde 0) / (ω + Complex.I)
  have hmem_a := memℓp_add_geom (mem_example55Domain_iff.mp hω) (t := t) a_tilde
  let A := patchLp2 ![0, a1] _ hmem_a; let B := patchLp2 ![b0, b1] _ (lp.memℓp b_tilde)
  set x := lp2OfComplexParts A B; have hx := lp2OfComplexParts_leftJ A B
  have hA0 : A 0 = 0 := by simp [A, patchLp2]
  have hA1 : A 1 = a1 := by simp [A, patchLp2]
  have hA_s : ∀ m, A (m + 2) = a_tilde m + t * z ^ m := fun m ↦ by simp [A, patchLp2, z]
  have hB0 : B 0 = b0 := by simp [B, patchLp2]
  have hB1 : B 1 = b1 := by simp [B, patchLp2]
  have hB_s : ∀ m, B (m + 2) = b_tilde m := fun m ↦ by simp [B, patchLp2]
  have hcoords := example55TTilde_leftJ_coords x.toQuat ω
  refine ⟨x, ComplexRep.ext (lp.ext (funext fun k ↦ quat_eq_of_leftJ ?_ ?_))⟩
  · change quatLeftJst (example55TTilde x.toQuat k - x.toQuat k * (ω : ℍ)) =
      quatLeftJst (y.toQuat k)
    rcases k with _ | _ | m
    · rw [hcoords.1, (hx 0).1, (hx 1).1, (hx 2).1, (hx 1).2, hA0, hA1, hA_s 0, hB1]
      have ha1_eq := mul_div_cancel₀ (α 0 - ((1 / 2 : ℝ) : ℂ) * d - a_tilde 0 - R₁)
        (example55Domain_one_add_sub_I_ne_zero hω)
      have hhalf : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
      change -z * 0 + ((1 / 2 : ℝ) : ℂ) * (a1 + (a1 + d)) +
        (a_tilde 0 + (z * a1 + R₁) * z ^ 0) = α 0
      calc -z * 0 + ((1 / 2 : ℝ) : ℂ) * (a1 + (a1 + d)) + (a_tilde 0 + (z * a1 + R₁) * z ^ 0)
          = ((1 / 2 : ℝ) : ℂ) * 2 * a1 + z * a1 + ((1 / 2 : ℝ) : ℂ) * d + a_tilde 0 + R₁ := by ring
        _ = (1 + z) * a1 + ((1 / 2 : ℝ) : ℂ) * d + a_tilde 0 + R₁ := by rw [hhalf]; ring
        _ = α 0 := by linear_combination ha1_eq
    · rw [hcoords.2.2.1, (hx 1).1, (hx 2).1, (hx 1).2, (hx 2).2, hA1, hA_s 0, hB1, hB_s 0]
      change -(ω * a1) + Complex.I * (a1 + d) +
        (a_tilde 0 + (z * a1 + R₁) * z ^ 0) - b_tilde 0 = α 1
      simp only [R₁, z]; ring
    · rw [hcoords.2.2.2.2.1 m, (hx (m + 3)).1, (hx (m + 2)).1, hA_s (m + 1), hA_s m]
      exact geom_shift_sub (ha_tilde m)
  · change quatLeftJSnd (example55TTilde x.toQuat k - x.toQuat k * (ω : ℍ)) =
      quatLeftJSnd (y.toQuat k)
    rcases k with _ | _ | m
    · rw [hcoords.2.1, (hx 0).2, (hx 1).2, (hx 2).2, (hx 1).1, hA1, hB0, hB1, hB_s 0]
      have hb0_eq := mul_div_cancel₀ (-β 0 + ((1 / 2 : ℝ) : ℂ) * (b1 - a1) + b_tilde 0)
        (example55Domain_add_I_ne_zero hω)
      change -(ω + Complex.I) * b0 + ((1 / 2 : ℝ) : ℂ) * (b1 - a1) + b_tilde 0 = β 0
      linear_combination -hb0_eq
    · rw [hcoords.2.2.2.1, (hx 1).1, (hx 2).1, (hx 1).2, (hx 2).2, hA1, hA_s 0, hB1, hB_s 0]
      have hd_eq := mul_div_cancel₀ (α 1 - β 1 + 2 * b_tilde 0) (example55Domain_add_I_ne_zero hω)
      change -(ω * (a1 + d)) + Complex.I * a1 +
        (a_tilde 0 + (z * a1 + R₁) * z ^ 0) + b_tilde 0 = β 1
      simp only [R₁, z, pow_zero, mul_one]; linear_combination -hd_eq
    · rw [hcoords.2.2.2.2.2 m, (hx (m + 3)).2, (hx (m + 2)).2, hB_s (m + 1), hB_s m, hb_tilde m]
      rfl

private theorem example55_isQuatCowenDouglasRed_of {T : QuatL2 →L[ℍᵐᵒᵖ] QuatL2} {u v : ℍ}
    (hv : v ≠ 0)
    (heig : ∀ ω ∈ example55Domain, T (mkEx55Frame u v ω) = mkEx55Frame u v ω <• (ω : ℍ))
    (hne : ∀ ω ∈ example55Domain, mkEx55Frame u v ω ≠ 0)
    (hsurj : ∀ ω ∈ example55Domain,
      Function.Surjective (toComplexCLM T - ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)))
    (hker : ∀ ω ∈ example55Domain,
      LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
        ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2) = ℂ ∙ ComplexRep.ofQuat (mkEx55Frame u v ω)) :
    IsQuatCowenDouglasRed 1 example55Domain T := by
  rw [isQuatCowenDouglasRed_iff]
  refine ⟨fun ω hω ↦ sPointSpectrum_subset_sSpectrum _ <| by
      rw [← rightEigenvalues_eq_sPointSpectrum, mem_rightEigenvalues_iff]
      exact ⟨mkEx55Frame u v ω, hne ω hω, heig ω hω⟩,
    fun ω hω ↦ LinearMap.range_eq_top.mpr <|
      (surjective_toComplexCLM_sub_iff_surjective_sQuadraticPencil T ω).mp (hsurj ω hω), ?_,
    fun ω hω ↦ by
      have hneC : ComplexRep.ofQuat (mkEx55Frame u v ω) ≠ 0 :=
        fun h0 ↦ hne ω hω (congrArg ComplexRep.toQuat h0)
      rw [rank_ker_sQuadraticPencil_eq_rank_ker_toComplexCLM T (example55Domain_im_pos hω).ne',
        hker ω hω, rank_span_set (LinearIndepOn.singleton hneC), Cardinal.mk_singleton,
        Nat.cast_one]⟩
  rw [quatClosedSpan_eq_top_iff]
  intro x hx
  have hk_orth : ∀ k : ℕ, quatInner (mkEx55Coeff u v k) x = 0 := fun k ↦ by
    have hf0 : ∀ ω ∈ example55Domain, quatInner (mkEx55Frame u v ω) x = 0 := fun ω hω ↦
      hx _ (Set.mem_biUnion hω <| by
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change Quaternion.sQuadraticPencil (ω : ℍ) T (mkEx55Frame u v ω) = 0
        rw [sQuadraticPencil_apply_eq_rightShift_comp_star, heig ω hω, sub_self, map_zero,
          smul_zero, sub_self])
    have hev : (fun ω ↦ ComplexRep.ofQuat (quatInner (mkEx55Frame u v ω) x)) =ᶠ[𝓝 Complex.I]
        fun _ ↦ (0 : ComplexRep ℍ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨example55Domain, isOpen_example55Domain.mem_nhds complexI_mem_example55Domain,
          fun ω hω ↦ by simp [hf0 ω hω]⟩
    have hd0 : iteratedRightHolomDeriv k (fun ω ↦ quatInner (mkEx55Frame u v ω) x) Complex.I = 0 :=
      by rw [iteratedRightHolomDeriv_def, hev.iteratedDeriv_eq]; simp
    rw [iteratedRightHolomDeriv_quatInner_const isOpen_example55Domain
        (mkEx55Frame_series_props u v).2.1 x k complexI_mem_example55Domain,
      (mkEx55Frame_series_props u v).2.2 k, quatInner_smul_real_left] at hd0
    exact (smul_eq_zero.mp hd0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hx0 : x 0 = 0 := by simpa [mkEx55Coeff] using hk_orth 0
  have hx1 : x 1 = 0 := by
    have h1 := hk_orth 1
    simp only [mkEx55Coeff, quatInner_add_left, quatInner_op_smul_left,
      quatInner_quatL2Basis_left, hx0, star_zero, zero_mul, zero_add] at h1
    exact star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hv)
  refine lp.ext (funext fun n ↦ ?_)
  rcases n with _ | _ | k
  · exact hx0
  · exact hx1
  · simpa [mkEx55Coeff] using hk_orth (k + 2)

/-- Example 5.5: `example55T` belongs to $B_1^s(\Omega_{\mathrm{red}})$. -/
theorem example55T_isQuatCowenDouglasRed : IsQuatCowenDouglasRed 1 example55Domain example55T :=
  example55_isQuatCowenDouglasRed_of one_ne_zero
    (fun _ hω ↦ example55T_apply_gamma hω)
    (fun _ hω ↦ example55_frame_ne_zero (γ := example55Gamma) hω
      (by simpa using (example55Gamma_leftJ hω 0).1))
    (fun _ hω ↦ example55T_surjective hω) (fun _ hω ↦ example55T_ker_complex hω)

/-- Example 5.5: `example55TTilde` belongs to $B_1^s(\Omega_{\mathrm{red}})$. -/
theorem example55TTilde_isQuatCowenDouglasRed :
    IsQuatCowenDouglasRed 1 example55Domain example55TTilde :=
  example55_isQuatCowenDouglasRed_of
    (fun h0 ↦ by have := congrArg QuaternionAlgebra.re h0; simp [qJ_def] at this)
    (fun _ hω ↦ example55TTilde_apply_gammaTilde hω)
    (fun _ hω ↦ example55_frame_ne_zero (γ := example55GammaTilde) hω
      (by simpa using (example55GammaTilde_leftJ hω 0).1))
    (fun _ hω ↦ example55TTilde_surjective hω) (fun _ hω ↦ example55TTilde_ker_complex hω)

/-- `example55T` belongs to $B_1^s(\Omega_q)$ on the axial completion of `example55Domain`. -/
theorem example55T_isQuatCowenDouglas :
    IsQuatCowenDouglas 1 (axialCompletion example55Domain) example55T := by
  rw [isQuatCowenDouglas_iff_red (isAxiallySymmetric_axialCompletion _),
    axiallyReducedSet_axialCompletion (fun _ hω ↦ (example55Domain_im_pos hω).le)]
  exact example55T_isQuatCowenDouglasRed

/-- `example55TTilde` belongs to $B_1^s(\Omega_q)$ on the axial completion of
`example55Domain`. -/
theorem example55TTilde_isQuatCowenDouglas :
    IsQuatCowenDouglas 1 (axialCompletion example55Domain) example55TTilde := by
  rw [isQuatCowenDouglas_iff_red (isAxiallySymmetric_axialCompletion _),
    axiallyReducedSet_axialCompletion (fun _ hω ↦ (example55Domain_im_pos hω).le)]
  exact example55TTilde_isQuatCowenDouglasRed

private theorem example55_rightHolomorphicFrame_of {T : QuatL2 →L[ℍᵐᵒᵖ] QuatL2} {γ : ℂ → QuatL2}
    (hhol : IsRightHolomorphicOn γ example55Domain)
    (heig : ∀ ω ∈ example55Domain, T (γ ω) = γ ω <• (ω : ℍ))
    (hne : ∀ ω ∈ example55Domain, γ ω ≠ 0)
    (hker : ∀ ω ∈ example55Domain,
      LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
        ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2) = ℂ ∙ ComplexRep.ofQuat (γ ω)) :
    RightHolomorphicFrame (cowenDouglasCurve T) example55Domain 1 (fun _ ↦ γ) := by
  refine ⟨fun _ ↦ hhol, fun ω hω ↦ ?_⟩
  have hmem : γ ω ∈ rightEigenspace T (ω : ℍ) := mem_rightEigenspace_iff.mpr (heig ω hω)
  have hliC : LinearIndependent ℂ (fun _ : Fin 1 ↦ ComplexRep.ofQuat (γ ω)) :=
    linearIndependent_unique_iff.mpr fun h0 ↦ hne ω hω (congrArg ComplexRep.toQuat h0)
  have hspanC : Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦ ComplexRep.ofQuat (γ ω))) =
      LinearMap.ker ((toComplexCLM T - ω • (1 : ComplexRep QuatL2 →L[ℂ] ComplexRep QuatL2)) :
        ComplexRep QuatL2 →ₗ[ℂ] ComplexRep QuatL2) := by
    rw [show Set.range (fun _ : Fin 1 ↦ ComplexRep.ofQuat (γ ω)) = {ComplexRep.ofQuat (γ ω)} by
      ext; simp, hker ω hω]
  exact ⟨(linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace T
      (example55Domain_im_pos hω).ne' (fun _ ↦ hmem)).mpr hliC,
    (span_quatOp_eq_ker_sQuadraticPencil_iff_complex T
      (example55Domain_im_pos hω).ne' (fun _ ↦ hmem)).mpr hspanC⟩

/-- `example55Gamma` is a global rank-$1$ right holomorphic frame of `cowenDouglasCurve
example55T` over `example55Domain`. -/
theorem example55Gamma_rightHolomorphicFrame :
    RightHolomorphicFrame (cowenDouglasCurve example55T) example55Domain 1
      (fun _ ↦ example55Gamma) :=
  example55_rightHolomorphicFrame_of example55Gamma_isRightHolomorphicOn
    (fun _ hω ↦ example55T_apply_gamma hω)
    (fun _ hω ↦ example55_frame_ne_zero (γ := example55Gamma) hω
      (by simpa using (example55Gamma_leftJ hω 0).1))
    (fun _ hω ↦ example55T_ker_complex hω)

/-- `example55GammaTilde` is a global rank-$1$ right holomorphic frame of `cowenDouglasCurve
example55TTilde` over `example55Domain`. -/
theorem example55GammaTilde_rightHolomorphicFrame :
    RightHolomorphicFrame (cowenDouglasCurve example55TTilde) example55Domain 1
      (fun _ ↦ example55GammaTilde) :=
  example55_rightHolomorphicFrame_of example55GammaTilde_isRightHolomorphicOn
    (fun _ hω ↦ example55TTilde_apply_gammaTilde hω)
    (fun _ hω ↦ example55_frame_ne_zero (γ := example55GammaTilde) hω
      (by simpa using (example55GammaTilde_leftJ hω 0).1))
    (fun _ hω ↦ example55TTilde_ker_complex hω)

/-- Norm-squared equality $\|\gamma(\omega)\|^2 = \|\widetilde{\gamma}(\omega)\|^2$ on
$\Omega_{\mathrm{red}}$ (line 1444). -/
theorem example55_norm_sq_eq {ω : ℂ} (hω : ω ∈ example55Domain) :
    ‖example55Gamma ω‖ ^ 2 = ‖example55GammaTilde ω‖ ^ 2 := by
  rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum,
    ← (lp2_summable_sq (example55Gamma ω)).sum_add_tsum_nat_add 2,
    ← (lp2_summable_sq (example55GammaTilde ω)).sum_add_tsum_nat_add 2,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · rw [norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (example55Gamma ω 0),
      norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (example55Gamma ω 1),
      norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (example55GammaTilde ω 0),
      norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd (example55GammaTilde ω 1),
      (example55Gamma_leftJ hω 0).1, (example55Gamma_leftJ hω 0).2,
      (example55Gamma_leftJ hω 1).1, (example55Gamma_leftJ hω 1).2,
      (example55GammaTilde_leftJ hω 0).1, (example55GammaTilde_leftJ hω 0).2,
      (example55GammaTilde_leftJ hω 1).1, (example55GammaTilde_leftJ hω 1).2]
    simp; ring
  · exact tsum_congr fun k ↦ by
      rw [example55Gamma_apply hω (k + 2), example55GammaTilde_apply hω (k + 2)]; simp

/-- Curvature equality $\mathcal{K}_T(\omega) = \mathcal{K}_{\widetilde{T}}(\omega)$ on
$\Omega_{\mathrm{red}}$ (line 1449). -/
theorem example55_curvature_eq {ω : ℂ} (hω : ω ∈ example55Domain) :
    quatBundleCurvature example55Gamma ω = quatBundleCurvature example55GammaTilde ω :=
  quatBundleCurvature_eq_of_norm_sq_eq isOpen_example55Domain
    (fun _ hz ↦ example55_norm_sq_eq hz) hω

private theorem norm_sq_one_add_qJ : ‖(1 : ℍ) + qJ‖ ^ 2 = 2 := by
  rw [norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd, quatLeftJst_add, quatLeftJSnd_add,
    quatLeftJst_one, quatLeftJSnd_one, quatLeftJst_qJ, quatLeftJSnd_qJ]; norm_num

/-- Counterexample showing that replacing the complex inner product by the quaternionic inner
product in the curvature formula fails at $\omega = \mathbf{i}$ (`-2 ≠ -1`, line 1403). -/
theorem exists_quatBundleCurvature_ne_quatInner_formula :
    quatBundleCurvature example55Gamma Complex.I ≠
      (‖quatInner (rightHolomDeriv example55Gamma Complex.I)
            (example55Gamma Complex.I)‖ ^ 2 -
          ‖rightHolomDeriv example55Gamma Complex.I‖ ^ 2 *
            ‖example55Gamma Complex.I‖ ^ 2) /
        (‖example55Gamma Complex.I‖ ^ 4) := by
  have hγ0 : example55Gamma Complex.I = quatL2Basis 0 := mkEx55Frame_at_I (1 + qJ) 1
  have hγ' : rightHolomDeriv example55Gamma Complex.I =
      quatL2Basis 0 <• (1 + qJ) + quatL2Basis 1 := by
    rw [← iteratedRightHolomDeriv_one, example55Gamma_eq,
      (mkEx55Frame_series_props (1 + qJ) 1).2.2 1]; simp [mkEx55Coeff]
  have hnorm0 : ‖example55Gamma Complex.I‖ = 1 := by rw [hγ0, norm_quatL2Basis]
  have hnorm' : ‖rightHolomDeriv example55Gamma Complex.I‖ ^ 2 = 3 := by
    rw [hγ', ← re_quatInner_self]
    simp only [quatInner_add_left, quatInner_add_right, quatInner_op_smul_left,
      quatInner_op_smul_right, quatInner_quatL2Basis, ↓reduceIte, Nat.zero_ne_add_one,
      Nat.add_one_ne_zero, one_mul, zero_mul, add_zero, zero_add, Quaternion.re_add,
      Quaternion.re_one]
    have hq : (star (1 + qJ) * (1 + qJ)).re = 2 := by simp [qJ_def]; norm_num
    linarith
  have hinnerH :
      quatInner (rightHolomDeriv example55Gamma Complex.I) (example55Gamma Complex.I) = 1 + qJ := by
    rw [hγ0, hγ', quatInner_left_quatL2Basis]
    change quatL2Basis 0 0 * (1 + qJ) + quatL2Basis 1 0 = 1 + qJ; simp [quatL2Basis_apply]
  have hinnerC : ⟪ComplexRep.ofQuat (rightHolomDeriv example55Gamma Complex.I),
      ComplexRep.ofQuat (example55Gamma Complex.I)⟫_ℂ = 1 := by
    rw [ComplexRep.inner_def, quatInner_conj_symm, hinnerH, Quaternion.cFst_star,
      Quaternion.cFst_add, Quaternion.cFst_one, qJ_def, Quaternion.cFst_j, add_zero, star_one]
  rw [quatBundleCurvature_eq_complex_formula isOpen_example55Domain
      example55Gamma_isRightHolomorphicOn complexI_mem_example55Domain
      (example55_frame_ne_zero (γ := example55Gamma) complexI_mem_example55Domain
        (by simpa using (example55Gamma_leftJ complexI_mem_example55Domain 0).1)),
    hinnerC, norm_one, hinnerH, norm_sq_one_add_qJ, hnorm', hnorm0]; norm_num

/-- Zeroth jet orthonormal basis vector at $\omega = \mathbf{i}$ for `example55Gamma`. -/
theorem example55_jetOrthonormalBasis_zero :
    jetOrthonormalBasis example55Gamma Complex.I 0 = quatL2Basis 0 := by
  rw [jetOrthonormalBasis_zero, example55Gamma_eq, mkEx55Frame_at_I, norm_quatL2Basis, inv_one,
    one_smul]

/-- First jet orthonormal basis vector at $\omega = \mathbf{i}$ for `example55Gamma`. -/
theorem example55_jetOrthonormalBasis_one :
    jetOrthonormalBasis example55Gamma Complex.I 1 = quatL2Basis 1 := by
  have hγ1 : iteratedRightHolomDeriv 1 example55Gamma Complex.I =
      quatL2Basis 0 <• (1 + qJ) + quatL2Basis 1 := by
    rw [example55Gamma_eq, (mkEx55Frame_series_props (1 + qJ) 1).2.2 1]; simp [mkEx55Coeff]
  have hproj : quatOrthProj (jetOrthonormalBasis example55Gamma Complex.I) 0
      (iteratedRightHolomDeriv 1 example55Gamma Complex.I) = quatL2Basis 0 <• (1 + qJ) := by
    rw [quatOrthProj_zero, example55_jetOrthonormalBasis_zero, hγ1, quatInner_left_quatL2Basis,
      show (quatL2Basis 0 <• (1 + qJ) + quatL2Basis 1) 0 = 1 + qJ from by
        change quatL2Basis 0 0 * (1 + qJ) + quatL2Basis 1 0 = 1 + qJ; simp [quatL2Basis_apply]]
  rw [jetOrthonormalBasis_succ, hproj, hγ1, add_sub_cancel_left, norm_quatL2Basis, inv_one,
    one_smul]

/-- Zeroth jet orthonormal basis vector at $\omega = \mathbf{i}$ for `example55GammaTilde`. -/
theorem example55Tilde_jetOrthonormalBasis_zero :
    jetOrthonormalBasis example55GammaTilde Complex.I 0 = quatL2Basis 0 := by
  rw [jetOrthonormalBasis_zero, example55GammaTilde_eq, mkEx55Frame_at_I, norm_quatL2Basis,
    inv_one, one_smul]

/-- First jet orthonormal basis vector at $\omega = \mathbf{i}$ for `example55GammaTilde`. -/
theorem example55Tilde_jetOrthonormalBasis_one :
    jetOrthonormalBasis example55GammaTilde Complex.I 1 =
      quatL2Basis 1 <• ((Real.sqrt 2 / 2 : ℝ) • ((1 : ℍ) + qJ)) := by
  have hγ1 : iteratedRightHolomDeriv 1 example55GammaTilde Complex.I =
      quatL2Basis 0 + quatL2Basis 1 <• (1 + qJ) := by
    rw [example55GammaTilde_eq, (mkEx55Frame_series_props 1 (1 + qJ)).2.2 1]; simp [mkEx55Coeff]
  have hproj : quatOrthProj (jetOrthonormalBasis example55GammaTilde Complex.I) 0
      (iteratedRightHolomDeriv 1 example55GammaTilde Complex.I) = quatL2Basis 0 := by
    rw [quatOrthProj_zero, example55Tilde_jetOrthonormalBasis_zero, hγ1,
      quatInner_left_quatL2Basis,
      show (quatL2Basis 0 + quatL2Basis 1 <• (1 + qJ)) 0 = 1 from by
        change quatL2Basis 0 0 + quatL2Basis 1 0 * (1 + qJ) = 1; simp [quatL2Basis_apply],
      op_one, one_smul]
  have hnorm_1j : ‖(1 : ℍ) + qJ‖ = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _), norm_sq_one_add_qJ]
  have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [Real.sq_sqrt (by norm_num)]
  rw [jetOrthonormalBasis_succ, hproj, hγ1, add_sub_cancel_left, norm_smul, norm_op,
    norm_quatL2Basis, mul_one, hnorm_1j, hinv_eq]
  change (Real.sqrt 2 / 2 : ℝ) • (op ((1 : ℍ) + qJ) • quatL2Basis 1) =
    op ((Real.sqrt 2 / 2 : ℝ) • ((1 : ℍ) + qJ)) • quatL2Basis 1
  rw [op_smul, smul_assoc]

/-- Canonical matrix entry $(0, 1)$ of `example55T` at $\omega = \mathbf{i}$ (line 1466). -/
theorem example55T_canonicalMatrix_01 :
    canonicalMatrix example55T example55Gamma Complex.I 0 1 = 1 + 2 * qJI := by
  rw [canonicalMatrix_def, example55_jetOrthonormalBasis_zero, example55_jetOrthonormalBasis_one]
  simpa using example55T_matrix_entries 0 1

/-- Canonical matrix entry $(0, 1)$ of `example55TTilde` at $\omega = \mathbf{i}$ (line 1467). -/
theorem example55TTilde_canonicalMatrix_01 :
    canonicalMatrix example55TTilde example55GammaTilde Complex.I 0 1 =
      ((Real.sqrt 2 / 2 : ℝ) : ℍ) := by
  rw [canonicalMatrix_def, example55Tilde_jetOrthonormalBasis_zero,
    example55Tilde_jetOrthonormalBasis_one, example55TTilde.map_smul, quatInner_op_smul_left]
  have hm : quatInner (example55TTilde (quatL2Basis 1)) (quatL2Basis 0) =
      (1 / 2 : ℝ) • ((1 : ℍ) - qJ) := by simpa using example55TTilde_matrix_entries 0 1
  have hmul : ((1 : ℍ) - qJ) * ((1 : ℍ) + qJ) = ((2 : ℝ) : ℍ) := by
    rw [show ((1 : ℍ) - qJ) * ((1 : ℍ) + qJ) = 1 - qJ * qJ by noncomm_ring,
      qJ_mul_qJ, ← two_eq_coe_two]; norm_num
  rw [hm, smul_mul_smul_comm, hmul, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
  congr 1; ring

/-- Example 5.5: `example55T` and `example55TTilde` are not quaternionic
unitarily equivalent. -/
theorem example55_not_unitarilyEquiv : ¬ IsQuatUnitarilyEquiv example55T example55TTilde := by
  intro hequiv
  obtain ⟨θ₀, _, hmat⟩ := (isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red
    isOpen_example55Domain isConnected_example55Domain (fun _ hω ↦ (example55Domain_im_pos hω).ne')
    example55T_isQuatCowenDouglasRed example55TTilde_isQuatCowenDouglasRed
    Subset.rfl isOpen_example55Domain complexI_mem_example55Domain
    example55Gamma_rightHolomorphicFrame
    Subset.rfl isOpen_example55Domain complexI_mem_example55Domain
    example55GammaTilde_rightHolomorphicFrame).mp hequiv
  have hnorm := congrArg norm (congrFun (congrFun hmat 0) 1)
  rw [norm_adPhase, example55T_canonicalMatrix_01, example55TTilde_canonicalMatrix_01] at hnorm
  have hsq : ‖(1 : ℍ) + 2 * qJI‖ ^ 2 = ‖((Real.sqrt 2 / 2 : ℝ) : ℍ)‖ ^ 2 := by rw [hnorm]
  have h5 : ‖(1 : ℍ) + 2 * qJI‖ ^ 2 = 5 := by
    rw [norm_sq_eq_norm_sq_quatLeftJst_add_quatLeftJSnd, quatLeftJst_add, quatLeftJSnd_add,
      quatLeftJst_mul, quatLeftJSnd_mul, quatLeftJst_one, quatLeftJSnd_one, quatLeftJst_two,
      quatLeftJSnd_two, quatLeftJst_qJI, quatLeftJSnd_qJI]; simp; norm_num
  have hhalf : ‖((Real.sqrt 2 / 2 : ℝ) : ℍ)‖ ^ 2 = 1 / 2 := by
    rw [Quaternion.norm_coe, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  linarith

/-- Remark 5.6: There exist operators $T, \widetilde{T} \in B_1^s(\Omega_q)$ on an axially
symmetric connected open domain $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ admitting
global right holomorphic frames with identical bundle curvature on $\Omega_{\mathrm{red}}$, yet $T$
and $\widetilde{T}$ are not quaternionic unitarily equivalent. -/
theorem exists_equalCurvature_not_unitarilyEquiv :
    ∃ (Ω_q : Set ℍ) (T₁ T₂ : QuatL2 →L[ℍᵐᵒᵖ] QuatL2) (γ₁ γ₂ : ℂ → QuatL2),
      Quaternion.IsAxiallySymmetric Ω_q ∧ IsOpen Ω_q ∧ IsConnected Ω_q ∧
      (∀ ω ∈ Ω_q, ω.im ≠ 0) ∧
      IsQuatCowenDouglas 1 Ω_q T₁ ∧ IsQuatCowenDouglas 1 Ω_q T₂ ∧
      RightHolomorphicFrame (cowenDouglasCurve T₁) (axiallyReducedSet Ω_q) 1 (fun _ ↦ γ₁) ∧
      RightHolomorphicFrame (cowenDouglasCurve T₂) (axiallyReducedSet Ω_q) 1 (fun _ ↦ γ₂) ∧
      (∀ ω ∈ axiallyReducedSet Ω_q,
        quatBundleCurvature γ₁ ω = quatBundleCurvature γ₂ ω) ∧
      ¬ IsQuatUnitarilyEquiv T₁ T₂ := by
  have hred := axiallyReducedSet_axialCompletion (fun _ hω ↦ (example55Domain_im_pos hω).le)
  refine ⟨axialCompletion example55Domain, example55T, example55TTilde,
    example55Gamma, example55GammaTilde,
    isAxiallySymmetric_axialCompletion _, isOpen_axialCompletion isOpen_example55Domain,
    isConnected_axialCompletion (fun _ hω ↦ example55Domain_im_pos hω) isConnected_example55Domain,
    fun q hq hq0 ↦ by have him := example55Domain_im_pos hq; simp [hq0] at him,
    example55T_isQuatCowenDouglas, example55TTilde_isQuatCowenDouglas,
    hred.symm ▸ example55Gamma_rightHolomorphicFrame,
    hred.symm ▸ example55GammaTilde_rightHolomorphicFrame,
    fun _ hω ↦ example55_curvature_eq (hred ▸ hω), example55_not_unitarilyEquiv⟩

end Example55
end Papers.arxiv_2510_19523

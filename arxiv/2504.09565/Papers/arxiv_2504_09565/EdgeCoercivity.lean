module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.FloquetBloch
public import Papers.arxiv_2504_09565.BulkGap

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Tail Coercivity, Compactness, and Spectral Isolation for Edge Hamiltonians

1D constant-bulk sum-of-squares coercivity, spatial core/tail cutoff projections, compactness
coercivity on `(ker T)ᗮ`, finite-dimensional zero eigenspaces, Fredholm invertibility, and
spectral isolation / Weyl-sequence non-accumulation inside the bulk spectral gap
`(-min |δ₊| |δ₋|, min |δ₊| |δ₋|)` for `hamI` and `hamII` in Borui Miao and Yi Zhu,
*Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured Materials*
(`arXiv:2504.09565v2`, `Manuscript_rev2.tex`, Sections 3 and 4).

## Main declarations

* `l2Comp`, `edgeShiftUnitary`, `hamI_const_norm_sq_ge`, `hamII_const_norm_sq_ge`.
* `cutPred`, `cutIcc`, `cutGe`, `cutLe`, `cutCore`, `cutPos`, `cutNeg`.
* `abstract_coercive_ortho_ker`, `exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive`,
  `exists_pos_ball_inter_spectrum_eq_zero_of_ker_ne_bot`,
  `exists_pos_ball_inter_spectrum_subset_of_tail_coercive`,
  `infDist_pos_spectrum_sdiff_of_tail_coercive`,
  `not_tendsto_norm_sub_smul_of_tail_coercive`, and `hamI`/`hamII` instantiations
  (`exists_pos_ball_inter_spectrum_subset_hamI_of_lt_gap`,
  `exists_pos_ball_inter_spectrum_subset_hamII_of_lt_gap`,
  `no_weyl_sequence_in_bulk_gap_hamI`, `no_weyl_sequence_in_bulk_gap_hamII`,
  `infDist_zero_spectrum_hamI_zero_pos`, `infDist_zero_spectrum_hamII_zero_pos`).

## Source correspondence

Corresponds to the tail-coercivity and essential-spectrum arguments in
`Manuscript_rev2.tex`:
- Remark `\label{rmk:spectral_isolation}` (`L770–814`): isolation inside the bulk spectral gap
  `|E| < min |δ₊| |δ₋|` for `hamI`, non-existence of Weyl sequences / accumulating distinct
  eigenvalues, and positive spectral distance `dist(0, σ(H_I(0)) \ {0}) > 0`.
- Type-II spectral isolation remark (`L1276–1278`): isolation inside the bulk spectral gap,
  Weyl-sequence obstruction, and `dist(0, σ(H_II(0)) \ {0}) > 0` for `hamII`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. 1D constant-bulk SOS coercivity via unitary shifts -/

private lemma lp_summable_norm_sq {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) : Summable (fun i ↦ ‖f i‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma lp_norm_sq_eq_tsum {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : lp E 2) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f

private lemma memℓp_two_of_norm_le {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    {f : ∀ i, E i} {g : lp F 2} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using (lp_summable_norm_sq g).of_nonneg_of_le (fun _ ↦ by positivity)
    fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2

private lemma lp_norm_le_of_pointwise {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    {f : lp E 2} {g : lp F 2} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ 1 * ‖g‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum,
    lp_norm_sq_eq_tsum]
  exact Summable.tsum_le_tsum (fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    (lp_summable_norm_sq f) (lp_summable_norm_sq g)

/-- Bounded projection extracting the `j`-th sublattice component `ℤ → ℂ` of an `EdgeState`. -/
def l2Comp (j : Fin 6) : EdgeState →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ u n j, memℓp_two_of_norm_le fun n ↦ PiLp.norm_apply_le (u n) j⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun u ↦ lp_norm_le_of_pointwise fun n ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact PiLp.norm_apply_le (u n) j

@[simp] theorem l2Comp_apply (j : Fin 6) (u : EdgeState) (n : ℤ) : l2Comp j u n = u n j := by
  rw [l2Comp]; rfl

/-- Parseval decomposition of `‖u‖ ^ 2` across the six sublattice components. -/
theorem sum_norm_sq_l2Comp (u : EdgeState) : ∑ j : Fin 6, ‖l2Comp j u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsum : ∀ j : Fin 6, Summable (fun n : ℤ ↦ ‖u n j‖ ^ 2) := fun j ↦ by
    simpa [l2Comp_apply] using lp_summable_norm_sq (l2Comp j u)
  have hL : ∀ j : Fin 6, ‖l2Comp j u‖ ^ 2 = ∑' n : ℤ, ‖u n j‖ ^ 2 := fun j ↦ by
    rw [lp_norm_sq_eq_tsum]; exact tsum_congr fun n ↦ by rw [l2Comp_apply]
  simp_rw [hL]; rw [← Summable.tsum_finsetSum fun j _ ↦ hsum j, lp_norm_sq_eq_tsum]
  exact tsum_congr fun n ↦ (EuclideanSpace.norm_sq_eq (u n)).symm

private lemma memℓp_phase_shift (d : ℤ) (phase : ℂ) (hp : ‖phase‖ = 1)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) : Memℓp (fun n ↦ phase * v (n + d)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact ((Equiv.summable_iff (shiftZ d)).mpr (lp_summable_norm_sq v)).congr fun n ↦ by
    simp [hp, shiftZ_apply]

private lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

/-- Unitary shift-and-phase operator `v ↦ (n ↦ phase * v (n + d))` on `lp (fun _ : ℤ ↦ ℂ) 2`. -/
def edgeShiftUnitary (d : ℤ) (phase : ℂ) (hp : ‖phase‖ = 1) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun v := ⟨fun n ↦ phase * v (n + d), memℓp_phase_shift d phase hp v⟩
  invFun v := ⟨fun n ↦ star phase * v (n - d), by
    change Memℓp (fun n ↦ star phase * v (n - d)) 2
    simpa only [sub_eq_add_neg] using memℓp_phase_shift (-d) (star phase) (by simp [hp]) v⟩
  left_inv v := by
    ext n; change star phase * (phase * v ((n - d) + d)) = v n
    rw [sub_add_cancel, ← mul_assoc, star_mul_self_of_norm_one hp, one_mul]
  right_inv v := by
    ext n; change phase * (star phase * v ((n + d) - d)) = v n
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm phase, star_mul_self_of_norm_one hp, one_mul]
  map_add' u v := by ext n; exact mul_add phase (u (n + d)) (v (n + d))
  map_smul' c u := by ext n; change phase * (c * u (n + d)) = c * (phase * u (n + d)); ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine (tsum_congr fun n ↦ ?_).trans ((shiftZ d).tsum_eq fun n ↦ ‖v n‖ ^ 2)
    simp [hp, shiftZ_apply]

@[simp] theorem edgeShiftUnitary_apply (d : ℤ) (phase : ℂ) (hp : ‖phase‖ = 1)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    edgeShiftUnitary d phase hp v n = phase * v (n + d) := by rw [edgeShiftUnitary]; rfl

@[simp] theorem edgeShiftUnitary_symm_apply (d : ℤ) (phase : ℂ) (hp : ‖phase‖ = 1)
    (v : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (edgeShiftUnitary d phase hp).symm v n = star phase * v (n - d) := by
  rw [edgeShiftUnitary]; rfl

private lemma edgeShiftUnitary_comm {d₁ d₂ : ℤ} {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    edgeShiftUnitary d₁ z₁ hz₁ (edgeShiftUnitary d₂ z₂ hz₂ x) =
      edgeShiftUnitary d₂ z₂ hz₂ (edgeShiftUnitary d₁ z₁ hz₁ x) := by
  ext n; simp only [edgeShiftUnitary_apply, mul_left_comm z₁ z₂, add_assoc, add_comm d₂ d₁]

private lemma unitary_symm_comm {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H ≃ₗᵢ[ℂ] H) (hab : ∀ x, a (b x) = b (a x)) (x : H) :
    a.symm (b.symm x) = b.symm (a.symm x) := by
  apply b.injective; apply a.injective
  calc a (b (a.symm (b.symm x))) = b (a (a.symm (b.symm x))) := hab _
    _ = x := by rw [a.apply_symm_apply, b.apply_symm_apply]
    _ = a (b (b.symm (a.symm x))) := by rw [b.apply_symm_apply, a.apply_symm_apply]

private lemma edgeShift_double_sos_of_eq (d₁ d₂ d₃ : ℤ) (z₁ z₂ z₃ : ℂ)
    (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) (hz₃ : ‖z₃‖ = 1)
    (hd : d₁ + d₂ + d₃ = 0) (hz : z₁ * (z₂ * z₃) = 1)
    {b ε : ℝ} (hb : 0 ≤ b) (hbe : 0 ≤ b + ε) (u H : EdgeState)
    (h0 : -l2Comp 0 H = (b : ℂ) • (l2Comp 3 u + l2Comp 4 u) +
      ((b + ε : ℝ) : ℂ) • edgeShiftUnitary d₁ z₁ hz₁ (l2Comp 5 u))
    (h1 : -l2Comp 1 H = (b : ℂ) • (l2Comp 3 u + l2Comp 5 u) +
      ((b + ε : ℝ) : ℂ) • edgeShiftUnitary d₂ z₂ hz₂ (l2Comp 4 u))
    (h2 : -l2Comp 2 H = (b : ℂ) • (l2Comp 4 u + l2Comp 5 u) +
      ((b + ε : ℝ) : ℂ) • edgeShiftUnitary d₃ z₃ hz₃ (l2Comp 3 u))
    (h3 : -l2Comp 3 H = (b : ℂ) • (l2Comp 0 u + l2Comp 1 u) +
      ((b + ε : ℝ) : ℂ) • (edgeShiftUnitary d₃ z₃ hz₃).symm (l2Comp 2 u))
    (h4 : -l2Comp 4 H = (b : ℂ) • (l2Comp 0 u + l2Comp 2 u) +
      ((b + ε : ℝ) : ℂ) • (edgeShiftUnitary d₂ z₂ hz₂).symm (l2Comp 1 u))
    (h5 : -l2Comp 5 H = (b : ℂ) • (l2Comp 1 u + l2Comp 2 u) +
      ((b + ε : ℝ) : ℂ) • (edgeShiftUnitary d₁ z₁ hz₁).symm (l2Comp 0 u)) :
    ε ^ 2 * ‖u‖ ^ 2 ≤ ‖H‖ ^ 2 := by
  let w₁ := edgeShiftUnitary d₁ z₁ hz₁; let w₂ := edgeShiftUnitary d₂ z₂ hz₂
  let w₃ := edgeShiftUnitary d₃ z₃ hz₃
  have h12 : ∀ x, w₁ (w₂ x) = w₂ (w₁ x) := edgeShiftUnitary_comm hz₁ hz₂
  have h13 : ∀ x, w₁ (w₃ x) = w₃ (w₁ x) := edgeShiftUnitary_comm hz₁ hz₃
  have h23 : ∀ x, w₂ (w₃ x) = w₃ (w₂ x) := edgeShiftUnitary_comm hz₂ hz₃
  have hprod : ∀ x, w₁ (w₂ (w₃ x)) = x := fun x ↦ by
    ext n; have hidx : n + d₁ + d₂ + d₃ = n := by omega
    simp only [w₁, w₂, w₃, edgeShiftUnitary_apply, hidx, ← mul_assoc, hz, one_mul]
  have hprod_symm : ∀ x, w₃.symm (w₂.symm (w₁.symm x)) = x := fun x ↦ by
    calc w₃.symm (w₂.symm (w₁.symm x))
        = w₁ (w₂ (w₃ (w₃.symm (w₂.symm (w₁.symm x))))) := (hprod _).symm
      _ = x := by rw [w₃.apply_symm_apply, w₂.apply_symm_apply, w₁.apply_symm_apply]
  have hup := commuting_unitary_block_norm_sq_ge w₁ w₂ w₃ h12 h13 h23 hprod hb hbe
    (l2Comp 3 u) (l2Comp 4 u) (l2Comp 5 u)
  have hlo := commuting_unitary_block_norm_sq_ge w₃.symm w₂.symm w₁.symm
    (unitary_symm_comm w₃ w₂ fun x ↦ (h23 x).symm)
    (unitary_symm_comm w₃ w₁ fun x ↦ (h13 x).symm)
    (unitary_symm_comm w₂ w₁ fun x ↦ (h12 x).symm)
    hprod_symm hb hbe (l2Comp 0 u) (l2Comp 1 u) (l2Comp 2 u)
  have hcomp (j : Fin 6) : ‖l2Comp j H‖ ^ 2 = ‖-l2Comp j H‖ ^ 2 := by rw [norm_neg]
  have hsum_u := sum_norm_sq_l2Comp u; have hsum_H := sum_norm_sq_l2Comp H
  simp only [Fin.sum_univ_six] at hsum_u hsum_H
  rw [← hsum_H, hcomp 0, hcomp 1, hcomp 2, hcomp 3, hcomp 4, hcomp 5, h0, h1, h2, h3, h4, h5,
    ← hsum_u]
  linarith

private lemma neg_l2Comp_eq_shift (b ε : ℝ) (H : EdgeState) (j j₁ j₂ j₃ : Fin 6)
    (d : ℤ) (z : ℂ) (hz : ‖z‖ = 1) (u : EdgeState)
    (h : ∀ n : ℤ, -H n j =
      (b : ℂ) * (u n j₁ + u n j₂) + ((b + ε : ℝ) : ℂ) * (z * u (n + d) j₃)) :
    -l2Comp j H = (b : ℂ) • (l2Comp j₁ u + l2Comp j₂ u) +
      ((b + ε : ℝ) : ℂ) • edgeShiftUnitary d z hz (l2Comp j₃ u) := by
  ext n; simp only [lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, l2Comp_apply, edgeShiftUnitary_apply]; exact h n

private lemma neg_l2Comp_eq_shift_symm (b ε : ℝ) (H : EdgeState) (j j₁ j₂ j₃ : Fin 6)
    (d : ℤ) (z : ℂ) (hz : ‖z‖ = 1) (u : EdgeState)
    (h : ∀ n : ℤ, -H n j =
      (b : ℂ) * (u n j₁ + u n j₂) + ((b + ε : ℝ) : ℂ) * (star z * u (n - d) j₃)) :
    -l2Comp j H = (b : ℂ) • (l2Comp j₁ u + l2Comp j₂ u) +
      ((b + ε : ℝ) : ℂ) • (edgeShiftUnitary d z hz).symm (l2Comp j₃ u) := by
  ext n; simp only [lp.coeFn_neg, lp.coeFn_add, lp.coeFn_smul, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, l2Comp_apply, edgeShiftUnitary_symm_apply]; exact h n

private lemma norm_cexp_neg_I_mul (k : ℝ) : ‖Complex.exp (-Complex.I * k)‖ = 1 := by
  simpa [neg_mul, mul_comm] using Complex.norm_exp_ofReal_mul_I (-k)

private lemma cexp_neg_mul_pos_I (k : ℝ) :
    Complex.exp (-Complex.I * k) * (Complex.exp (Complex.I * k) * 1) = 1 := by
  simp only [mul_one, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring

private lemma star_cexp_pos_I (k : ℝ) :
    star (Complex.exp (Complex.I * k)) = Complex.exp (-Complex.I * k) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [neg_mul]

private lemma star_cexp_neg_I (k : ℝ) :
    star (Complex.exp (-Complex.I * k)) = Complex.exp (Complex.I * k) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

/-- Uniform $|\varepsilon|^2$ lower bound for the constant-bulk Type-I 1D Hamiltonian
$\widehat{H}_{\mathrm{I}}(k)$ across all real quasi-momenta $k \in \mathbb{R}$. -/
theorem hamI_const_norm_sq_ge (b ε : ℝ) (hb : 0 ≤ b) (hbe : 0 ≤ b + ε) (k : ℝ)
    (u : EdgeState) :
    ε ^ 2 * ‖u‖ ^ 2 ≤ ‖hamI b ε b ε (b + ε) (k : ℂ) u‖ ^ 2 := by
  let z₁ := Complex.exp (-Complex.I * k); let z₂ := Complex.exp (Complex.I * k)
  have hz₁ : ‖z₁‖ = 1 := norm_cexp_neg_I_mul k; have hz₂ : ‖z₂‖ = 1 := by simp [z₂]
  have hs₁ : star z₁ = _ := star_cexp_neg_I k; have hs₂ : star z₂ = _ := star_cexp_pos_I k
  have hb_eq n : bI b b n = b := by rw [bI_def]; split_ifs <;> rfl
  have hc_eq n : cI b ε b ε (b + ε) n = b + ε := by rw [cI_def, aI_def]; split_ifs <;> rfl
  have hd_eq n : dI b ε b ε n = b + ε := by rw [dI_def]; split_ifs <;> rfl
  let H := hamI b ε b ε (b + ε) (k : ℂ) u; have hH := hamI_apply b ε b ε (b + ε) (k : ℂ) u
  refine edgeShift_double_sos_of_eq (-1) 0 1 z₁ z₂ 1 hz₁ hz₂ norm_one (by omega)
    (cexp_neg_mul_pos_I k) hb hbe u H ?_ ?_ ?_ ?_ ?_ ?_
  · exact neg_l2Comp_eq_shift b ε H 0 3 4 5 (-1) z₁ hz₁ u fun n ↦ by
      rw [show H n 0 = _ from (hH n).1, hb_eq, hc_eq, ← sub_eq_add_neg]; push_cast; ring
  · exact neg_l2Comp_eq_shift b ε H 1 3 5 4 0 z₂ hz₂ u fun n ↦ by
      rw [show H n 1 = _ from (hH n).2.1, hb_eq, hd_eq, add_zero]; push_cast; ring
  · exact neg_l2Comp_eq_shift b ε H 2 4 5 3 1 1 norm_one u fun n ↦ by
      rw [show H n 2 = _ from (hH n).2.2.1, hb_eq, hc_eq]; push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 3 0 1 2 1 1 norm_one u fun n ↦ by
      rw [show H n 3 = _ from (hH n).2.2.2.1, hb_eq, hc_eq, star_one]; push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 4 0 2 1 0 z₂ hz₂ u fun n ↦ by
      rw [show H n 4 = _ from (hH n).2.2.2.2.1, hb_eq, hd_eq, sub_zero, hs₂]; push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 5 1 2 0 (-1) z₁ hz₁ u fun n ↦ by
      rw [show H n 5 = _ from (hH n).2.2.2.2.2, hb_eq, hc_eq, sub_neg_eq_add, hs₁]
      push_cast; ring

/-- Uniform $|\varepsilon|^2$ lower bound for the constant-bulk Type-II 1D Hamiltonian
$\widehat{H}_{\mathrm{II}}(k)$ across all real quasi-momenta $k \in \mathbb{R}$. -/
theorem hamII_const_norm_sq_ge (b ε : ℝ) (hb : 0 ≤ b) (hbe : 0 ≤ b + ε) (k : ℝ)
    (w : EdgeState) :
    ε ^ 2 * ‖w‖ ^ 2 ≤ ‖hamII b ε b ε (b + ε) (k : ℂ) w‖ ^ 2 := by
  let z₁ := Complex.exp (-Complex.I * k); let z₂ := Complex.exp (Complex.I * k)
  have hz₁ : ‖z₁‖ = 1 := norm_cexp_neg_I_mul k; have hz₂ : ‖z₂‖ = 1 := by simp [z₂]
  have hs₁ : star z₁ = _ := star_cexp_neg_I k; have hs₂ : star z₂ = _ := star_cexp_pos_I k
  have hb_eq n : bII b b n = b := by rw [bII_def]; split_ifs <;> rfl
  have hc_eq n : cII b ε b ε (b + ε) n = b + ε := by rw [cII_def, aII_def]; split_ifs <;> rfl
  have hd_eq n : dII b ε b ε (b + ε) n = b + ε := by rw [dII_def]; split_ifs <;> rfl
  let H := hamII b ε b ε (b + ε) (k : ℂ) w; have hH := hamII_apply b ε b ε (b + ε) (k : ℂ) w
  refine edgeShift_double_sos_of_eq 1 (-2) 1 z₁ z₂ 1 hz₁ hz₂ norm_one (by omega)
    (cexp_neg_mul_pos_I k) hb hbe w H ?_ ?_ ?_ ?_ ?_ ?_
  · exact neg_l2Comp_eq_shift b ε H 0 3 4 5 1 z₁ hz₁ w fun n ↦ by
      rw [show H n 0 = _ from (hH n).1, hb_eq, hc_eq]; push_cast; ring
  · exact neg_l2Comp_eq_shift b ε H 1 3 5 4 (-2) z₂ hz₂ w fun n ↦ by
      rw [show H n 1 = _ from (hH n).2.1, hb_eq, hd_eq, show n + (-2 : ℤ) = n - 2 by omega]
      push_cast; ring
  · exact neg_l2Comp_eq_shift b ε H 2 4 5 3 1 1 norm_one w fun n ↦ by
      rw [show H n 2 = _ from (hH n).2.2.1, hb_eq, hc_eq]; push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 3 0 1 2 1 1 norm_one w fun n ↦ by
      rw [show H n 3 = _ from (hH n).2.2.2.1, hb_eq, hc_eq, star_one]; push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 4 0 2 1 (-2) z₂ hz₂ w fun n ↦ by
      rw [show H n 4 = _ from (hH n).2.2.2.2.1, hb_eq, hd_eq, sub_neg_eq_add, hs₂]
      push_cast; ring
  · exact neg_l2Comp_eq_shift_symm b ε H 5 1 2 0 1 z₁ hz₁ w fun n ↦ by
      rw [show H n 5 = _ from (hH n).2.2.2.2.2, hb_eq, hc_eq, hs₁]; push_cast; ring

/-! ### 2. Spatial cutoff projections and tail coercivity -/

/-- Orthogonal spatial cutoff projection on `EdgeState` supported on `{n : ℤ | P n}`. -/
def cutPred (P : ℤ → Prop) [DecidablePred P] : EdgeState →L[ℂ] EdgeState :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ if P n then u n else 0,
        memℓp_two_of_norm_le (g := u) fun n ↦ by split_ifs <;> simp⟩
      map_add' := fun u v ↦ by
        ext n j; change (if P n then u n + v n else 0) j =
          (if P n then u n else 0) j + (if P n then v n else 0) j; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext n j; change (if P n then c • u n else 0) j = c • (if P n then u n else 0) j
        split_ifs <;> simp }
    1 fun u ↦ lp_norm_le_of_pointwise (g := u) fun n ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

@[simp] theorem cutPred_apply (P : ℤ → Prop) [DecidablePred P] (u : EdgeState) (n : ℤ) :
    cutPred P u n = if P n then u n else 0 := by rw [cutPred]; rfl

/-- Spatial cutoff projection onto `[a, b] ∩ ℤ`. -/
def cutIcc (a b : ℤ) : EdgeState →L[ℂ] EdgeState := cutPred (fun n ↦ a ≤ n ∧ n ≤ b)
/-- Spatial cutoff projection onto `{n : ℤ | a ≤ n}`. -/
def cutGe (a : ℤ) : EdgeState →L[ℂ] EdgeState := cutPred (fun n ↦ a ≤ n)
/-- Spatial cutoff projection onto `{n : ℤ | n ≤ a}`. -/
def cutLe (a : ℤ) : EdgeState →L[ℂ] EdgeState := cutPred (fun n ↦ n ≤ a)
/-- Core cutoff projection onto `{-3, -2, -1, 0, 1, 2}` containing all interface bonds. -/
def cutCore : EdgeState →L[ℂ] EdgeState := cutIcc (-3) 2
/-- Right-tail cutoff projection onto `{n : ℤ | 3 ≤ n}`. -/
def cutPos : EdgeState →L[ℂ] EdgeState := cutGe 3
/-- Left-tail cutoff projection onto `{n : ℤ | n ≤ -4}`. -/
def cutNeg : EdgeState →L[ℂ] EdgeState := cutLe (-4)

@[simp] theorem cutCore_apply (u : EdgeState) (n : ℤ) :
    cutCore u n = if -3 ≤ n ∧ n ≤ 2 then u n else 0 := by rw [cutCore, cutIcc, cutPred_apply]
@[simp] theorem cutPos_apply (u : EdgeState) (n : ℤ) :
    cutPos u n = if 3 ≤ n then u n else 0 := by rw [cutPos, cutGe, cutPred_apply]
@[simp] theorem cutNeg_apply (u : EdgeState) (n : ℤ) :
    cutNeg u n = if n ≤ -4 then u n else 0 := by rw [cutNeg, cutLe, cutPred_apply]

/-- Partition of unity `cutCore + cutPos + cutNeg = 1` on `EdgeState`. -/
theorem cutCore_add_cutPos_add_cutNeg : cutCore + cutPos + cutNeg = 1 := by
  ext u n j
  simp only [add_apply, one_apply_eq_self, lp.coeFn_add, Pi.add_apply, PiLp.add_apply,
    cutCore_apply, cutPos_apply, cutNeg_apply]
  split_ifs <;> try omega
  all_goals simp

/-- The tail projections sum to the complement of `cutCore`. -/
theorem cutPos_add_cutNeg_eq_sub_cutCore (u : EdgeState) :
    cutPos u + cutNeg u = u - cutCore u := by
  have h1 := congrArg (fun T : EdgeState →L[ℂ] EdgeState ↦ T u) cutCore_add_cutPos_add_cutNeg
  simp only [add_apply, one_apply_eq_self] at h1; rw [add_assoc] at h1
  exact eq_sub_of_add_eq' h1

/-- The right-tail and left-tail cutoff projections have orthogonal ranges. -/
theorem inner_cutPos_cutNeg (u v : EdgeState) : ⟪cutPos u, cutNeg v⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  by_cases h : 3 ≤ n
  · simp [cutPos_apply, cutNeg_apply, h, show ¬ (n ≤ -4) by omega]
  · simp [cutPos_apply, h]

/-- `LinearMap.range cutCore.toLinearMap` is finite-dimensional. -/
theorem finiteDimensional_range_cutCore :
    FiniteDimensional ℂ (LinearMap.range cutCore.toLinearMap) := by
  let φ : LinearMap.range cutCore.toLinearMap →ₗ[ℂ] (Finset.Icc (-3 : ℤ) 2 → SiteVec) :=
    { toFun := fun y k ↦ (y : EdgeState) k.1
      map_add' := fun _ _ ↦ by ext k j; rfl
      map_smul' := fun _ _ ↦ by ext k j; rfl }
  refine FiniteDimensional.of_injective φ fun ⟨y₁, u₁, hu₁⟩ ⟨y₂, u₂, hu₂⟩ h ↦ ?_
  apply Subtype.ext; ext n j; by_cases hn : -3 ≤ n ∧ n ≤ 2
  · exact congrArg (fun v : SiteVec ↦ v j) (congrFun h ⟨n, Finset.mem_Icc.mpr hn⟩)
  · have hy₁ : y₁ n = 0 := by rw [← hu₁]; change cutCore u₁ n = 0; simp [hn]
    have hy₂ : y₂ n = 0 := by rw [← hu₂]; change cutCore u₂ n = 0; simp [hn]
    rw [hy₁, hy₂]

private lemma cutPos_zero {u : EdgeState} {n : ℤ} (hn : n ≤ 2) : cutPos u n = 0 := by
  rw [cutPos_apply, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma cutNeg_zero {u : EdgeState} {n : ℤ} (hn : -3 ≤ n) : cutNeg u n = 0 := by
  rw [cutNeg_apply, ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma inner_eq_zero_of_disjoint_int {f g : EdgeState}
    (hf : ∀ n : ℤ, n ≤ 0 → f n = 0) (hg : ∀ n : ℤ, -1 ≤ n → g n = 0) : ⟪f, g⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  by_cases hn : n ≤ 0
  · rw [hf n hn, inner_zero_left]
  · rw [hg n (by omega), inner_zero_right]

private lemma sq_add_sq_bounded_below {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℝ} (hm : 0 ≤ m) {k v Sk Sv : H}
    (hk : ⟪k, v⟫_ℂ = 0) (hS : ⟪Sk, Sv⟫_ℂ = 0)
    (hmk : m * ‖k‖ ≤ ‖Sk‖) (hmv : m * ‖v‖ ≤ ‖Sv‖) : m * ‖k + v‖ ≤ ‖Sk + Sv‖ := by
  have h1 : ‖k + v‖ ^ 2 = ‖k‖ ^ 2 + ‖v‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero k v hk
  have h2 : ‖Sk + Sv‖ ^ 2 = ‖Sk‖ ^ 2 + ‖Sv‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero Sk Sv hS
  refine (sq_le_sq₀ (mul_nonneg hm (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, h1, h2, mul_add]
  linarith [pow_le_pow_left₀ (mul_nonneg hm (norm_nonneg _)) hmk 2,
    pow_le_pow_left₀ (mul_nonneg hm (norm_nonneg _)) hmv 2, mul_pow m ‖k‖ 2, mul_pow m ‖v‖ 2]

private lemma tail_branch_le {δ₀ c uT y : ℝ} (hδ₀ : 0 ≤ δ₀) (hu : 0 ≤ uT) (hy : 0 ≤ y)
    (hδ : δ₀ ≤ |c|) (hsq : c ^ 2 * uT ^ 2 ≤ y ^ 2) : δ₀ * uT ≤ y := by
  refine (sq_le_sq₀ (mul_nonneg hδ₀ hu) hy).mp ?_; rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (sq_abs c ▸ pow_le_pow_left₀ hδ₀ hδ 2)
    (sq_nonneg _)).trans hsq

private lemma tail_coercive_of_split (T TPlus TMinus : EdgeState →L[ℂ] EdgeState)
    (δPlus δMinus : ℝ) (hPos_eq : ∀ u, T (cutPos u) = TPlus (cutPos u))
    (hNeg_eq : ∀ u, T (cutNeg u) = TMinus (cutNeg u))
    (hPos_supp : ∀ u, ∀ n : ℤ, n ≤ 0 → T (cutPos u) n = 0)
    (hNeg_supp : ∀ u, ∀ n : ℤ, -1 ≤ n → T (cutNeg u) n = 0)
    (hPlus_coerc : ∀ u, δPlus ^ 2 * ‖u‖ ^ 2 ≤ ‖TPlus u‖ ^ 2)
    (hMinus_coerc : ∀ u, δMinus ^ 2 * ‖u‖ ^ 2 ≤ ‖TMinus u‖ ^ 2) (u : EdgeState) :
    min |δPlus| |δMinus| * ‖u - cutCore u‖ ≤ ‖T (u - cutCore u)‖ := by
  rw [← cutPos_add_cutNeg_eq_sub_cutCore, map_add]
  let δ₀ := min |δPlus| |δMinus|; have hδ₀ : 0 ≤ δ₀ := le_min (abs_nonneg _) (abs_nonneg _)
  exact sq_add_sq_bounded_below hδ₀ (inner_cutPos_cutNeg u u)
    (inner_eq_zero_of_disjoint_int (hPos_supp u) (hNeg_supp u))
    (tail_branch_le hδ₀ (norm_nonneg _) (norm_nonneg _) (min_le_left _ _)
      ((hPos_eq u).symm ▸ hPlus_coerc _))
    (tail_branch_le hδ₀ (norm_nonneg _) (norm_nonneg _) (min_le_right _ _)
      ((hNeg_eq u).symm ▸ hMinus_coerc _))

@[elab_as_elim] private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (j : Fin 6) : P j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Support of `hamI ... (cutPos u)` lies in `{n ≥ 1}`. -/
theorem hamI_cutPos_support (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState)
    {n : ℤ} (hn : n ≤ 0) : hamI bPlus δPlus bMinus δMinus c k (cutPos u) n = 0 := by
  ext j; have ha := hamI_apply bPlus δPlus bMinus δMinus c k (cutPos u) n
  induction j using fin6_cases <;>
    simp (disch := omega) only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      cutPos_zero, PiLp.zero_apply, mul_zero, sub_zero]

/-- `hamI` agrees with the `+` constant-bulk operator on `cutPos u`. -/
theorem hamI_cutPos_eq_const (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    hamI bPlus δPlus bMinus δMinus c k (cutPos u) =
      hamI bPlus δPlus bPlus δPlus (bPlus + δPlus) k (cutPos u) := by
  ext n j; by_cases hn : n ≤ 0
  · rw [hamI_cutPos_support _ _ _ _ _ _ _ hn, hamI_cutPos_support _ _ _ _ _ _ _ hn]
  · have ha := hamI_apply bPlus δPlus bMinus δMinus c k (cutPos u) n
    have hb := hamI_apply bPlus δPlus bPlus δPlus (bPlus + δPlus) k (cutPos u) n
    induction j using fin6_cases <;>
      simp (disch := omega) only [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2.1,
        hb.2.2.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1, ha.2.2.2.2.2, hb.2.2.2.2.2,
        bI_of_nonneg, cI_of_nonneg, dI_of_nonneg]

/-- Support of `hamI ... (cutNeg u)` lies in `{n ≤ -2}`. -/
theorem hamI_cutNeg_support (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState)
    {n : ℤ} (hn : -1 ≤ n) : hamI bPlus δPlus bMinus δMinus c k (cutNeg u) n = 0 := by
  ext j; have ha := hamI_apply bPlus δPlus bMinus δMinus c k (cutNeg u) n
  induction j using fin6_cases <;>
    simp (disch := omega) only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      cutNeg_zero, PiLp.zero_apply, mul_zero, sub_zero]

/-- `hamI` agrees with the `-` constant-bulk operator on `cutNeg u`. -/
theorem hamI_cutNeg_eq_const (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    hamI bPlus δPlus bMinus δMinus c k (cutNeg u) =
      hamI bMinus δMinus bMinus δMinus (bMinus + δMinus) k (cutNeg u) := by
  ext n j; by_cases hn : -1 ≤ n
  · rw [hamI_cutNeg_support _ _ _ _ _ _ _ hn, hamI_cutNeg_support _ _ _ _ _ _ _ hn]
  · have ha := hamI_apply bPlus δPlus bMinus δMinus c k (cutNeg u) n
    have hb := hamI_apply bMinus δMinus bMinus δMinus (bMinus + δMinus) k (cutNeg u) n
    induction j using fin6_cases <;>
      simp (disch := omega) only [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2.1,
        hb.2.2.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1, ha.2.2.2.2.2, hb.2.2.2.2.2,
        bI_of_neg, cI_of_le_neg_two, dI_of_neg]

/-- Support of `hamII ... (cutPos w)` lies in `{n ≥ 1}`. -/
theorem hamII_cutPos_support (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState)
    {n : ℤ} (hn : n ≤ 0) : hamII bPlus δPlus bMinus δMinus c k (cutPos w) n = 0 := by
  ext j; have ha := hamII_apply bPlus δPlus bMinus δMinus c k (cutPos w) n
  induction j using fin6_cases <;>
    simp (disch := omega) only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      cutPos_zero, PiLp.zero_apply, mul_zero, sub_zero]

/-- `hamII` agrees with the `+` constant-bulk operator on `cutPos w`. -/
theorem hamII_cutPos_eq_const (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    hamII bPlus δPlus bMinus δMinus c k (cutPos w) =
      hamII bPlus δPlus bPlus δPlus (bPlus + δPlus) k (cutPos w) := by
  ext n j; by_cases hn : n ≤ 0
  · rw [hamII_cutPos_support _ _ _ _ _ _ _ hn, hamII_cutPos_support _ _ _ _ _ _ _ hn]
  · have ha := hamII_apply bPlus δPlus bMinus δMinus c k (cutPos w) n
    have hb := hamII_apply bPlus δPlus bPlus δPlus (bPlus + δPlus) k (cutPos w) n
    have hd2 : (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * Complex.exp (Complex.I * k) *
        cutPos w (n - 2) 4 = (dII bPlus δPlus bPlus δPlus (bPlus + δPlus) (n - 2) : ℂ) *
        Complex.exp (Complex.I * k) * cutPos w (n - 2) 4 := by
      by_cases h3 : 3 ≤ n
      · rw [dII_of_nonneg _ _ _ _ _ (by omega), dII_of_nonneg _ _ _ _ _ (by omega)]
      · rw [cutPos_zero (by omega)]; simp only [PiLp.zero_apply, mul_zero]
    induction j using fin6_cases <;>
      simp (disch := omega) only [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2.1,
        hb.2.2.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1, ha.2.2.2.2.2, hb.2.2.2.2.2, hd2,
        bII_of_nonneg, cII_of_nonneg, dII_of_nonneg]

/-- Support of `hamII ... (cutNeg w)` lies in `{n ≤ -2}`. -/
theorem hamII_cutNeg_support (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState)
    {n : ℤ} (hn : -1 ≤ n) : hamII bPlus δPlus bMinus δMinus c k (cutNeg w) n = 0 := by
  ext j; have ha := hamII_apply bPlus δPlus bMinus δMinus c k (cutNeg w) n
  induction j using fin6_cases <;>
    simp (disch := omega) only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
      cutNeg_zero, PiLp.zero_apply, mul_zero, sub_zero]

/-- `hamII` agrees with the `-` constant-bulk operator on `cutNeg w`. -/
theorem hamII_cutNeg_eq_const (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    hamII bPlus δPlus bMinus δMinus c k (cutNeg w) =
      hamII bMinus δMinus bMinus δMinus (bMinus + δMinus) k (cutNeg w) := by
  ext n j; by_cases hn : -1 ≤ n
  · rw [hamII_cutNeg_support _ _ _ _ _ _ _ hn, hamII_cutNeg_support _ _ _ _ _ _ _ hn]
  · have ha := hamII_apply bPlus δPlus bMinus δMinus c k (cutNeg w) n
    have hb := hamII_apply bMinus δMinus bMinus δMinus (bMinus + δMinus) k (cutNeg w) n
    have hde : (dII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k) *
        cutNeg w (n + 2) 1 = (dII bMinus δMinus bMinus δMinus (bMinus + δMinus) n : ℂ) *
        Complex.exp (-Complex.I * k) * cutNeg w (n + 2) 1 := by
      by_cases hm3 : n ≤ -3
      · rw [dII_of_le_neg_three _ _ _ _ _ hm3, dII_of_le_neg_three _ _ _ _ _ hm3]
      · rw [cutNeg_zero (by omega)]; simp only [PiLp.zero_apply, mul_zero]
    induction j using fin6_cases <;>
      simp (disch := omega) only [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2.1,
        hb.2.2.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1, ha.2.2.2.2.2, hb.2.2.2.2.2, hde,
        bII_of_neg, cII_of_le_neg_two, dII_of_le_neg_three]

/-- Tail coercivity for `hamI` across all $k \in \mathbb{R}$ on `u - cutCore u`. -/
theorem hamI_tail_coercive (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k : ℝ) (u : EdgeState) :
    min |δPlus| |δMinus| * ‖u - cutCore u‖ ≤
      ‖hamI bPlus δPlus bMinus δMinus c (k : ℂ) (u - cutCore u)‖ :=
  tail_coercive_of_split _ _ _ δPlus δMinus (hamI_cutPos_eq_const _ _ _ _ _ _)
    (hamI_cutNeg_eq_const _ _ _ _ _ _) (fun v _ ↦ hamI_cutPos_support _ _ _ _ _ _ v)
    (fun v _ ↦ hamI_cutNeg_support _ _ _ _ _ _ v)
    (hamI_const_norm_sq_ge bPlus δPlus hbPlus hbePlus k)
    (hamI_const_norm_sq_ge bMinus δMinus hbMinus hbeMinus k) u

/-- Tail coercivity for `hamII` across all $k \in \mathbb{R}$ on `w - cutCore w`. -/
theorem hamII_tail_coercive (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k : ℝ) (w : EdgeState) :
    min |δPlus| |δMinus| * ‖w - cutCore w‖ ≤
      ‖hamII bPlus δPlus bMinus δMinus c (k : ℂ) (w - cutCore w)‖ :=
  tail_coercive_of_split _ _ _ δPlus δMinus (hamII_cutPos_eq_const _ _ _ _ _ _)
    (hamII_cutNeg_eq_const _ _ _ _ _ _) (fun v _ ↦ hamII_cutPos_support _ _ _ _ _ _ v)
    (fun v _ ↦ hamII_cutNeg_support _ _ _ _ _ _ v)
    (hamII_const_norm_sq_ge bPlus δPlus hbPlus hbePlus k)
    (hamII_const_norm_sq_ge bMinus δMinus hbMinus hbeMinus k) w

/-! ### 3. Abstract compactness-coercivity and spectral isolation -/

private lemma eq_zero_of_mul_norm_le_zero {H : Type*} [NormedAddCommGroup H] {c : ℝ} (hc : 0 < c)
    {x : H} (hx : c * ‖x‖ ≤ 0) : x = 0 :=
  norm_eq_zero.mp
    ((mul_eq_zero.mp (le_antisymm hx (mul_nonneg hc.le (norm_nonneg x)))).resolve_left hc.ne')

/-- An operator coercive modulo a finite-rank core projection `P` has finite-dim kernel. -/
theorem finiteDimensional_ker_of_tail_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P T : H →L[ℂ] H)
    (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖) :
    FiniteDimensional ℂ (LinearMap.ker T.toLinearMap) := by
  refine FiniteDimensional.of_injective
    ({ toFun := fun u ↦ ⟨P u.1, LinearMap.mem_range_self _ _⟩
       map_add' := fun u v ↦ Subtype.ext (P.map_add u.1 v.1)
       map_smul' := fun c u ↦ Subtype.ext (P.map_smul c u.1) } :
      LinearMap.ker T.toLinearMap →ₗ[ℂ] LinearMap.range P.toLinearMap)
    fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_
  have huv' : P (u - v) = 0 := by
    rw [map_sub, show P u = P v from congrArg Subtype.val huv, sub_self]
  have hTu : T (u - v) = 0 := by
    rw [map_sub, show T u = 0 from hu, show T v = 0 from hv, sub_self]
  have hle := hTail (u - v); rw [huv', sub_zero, hTu, norm_zero] at hle
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_mul_norm_le_zero hδ₀ hle))

section AbstractCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Abstract compactness-coercivity theorem**: if `T` is coercive modulo a finite-rank core
projection `P`, then `T` is bounded below on `(LinearMap.ker T.toLinearMap)ᗮ`. -/
theorem abstract_coercive_ortho_ker (P T : H →L[ℂ] H)
    (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖) :
    ∃ c₀ > 0, ∀ u ∈ (LinearMap.ker T.toLinearMap)ᗮ, c₀ * ‖u‖ ≤ ‖T u‖ := by
  by_contra hnot; push Not at hnot
  choose u hu_mem hu_lt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hpos : ∀ n : ℕ, 0 < ‖u n‖ := fun n ↦ norm_pos_iff.mpr fun h0 ↦ by
    have := hu_lt n; rw [h0, map_zero, norm_zero, mul_zero] at this; exact lt_irrefl 0 this
  let x : ℕ → H := fun n ↦ ((‖u n‖⁻¹ : ℝ) : ℂ) • u n
  have hx_mem n : x n ∈ (LinearMap.ker T.toLinearMap)ᗮ := Submodule.smul_mem _ _ (hu_mem n)
  have hx_norm n : ‖x n‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ (hpos n).ne']
  have hTx_tendsto : Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le)]
    calc ‖u n‖⁻¹ * ‖T (u n)‖ ≤ ‖u n‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖u n‖) :=
          mul_le_mul_of_nonneg_left (hu_lt n).le (inv_nonneg.mpr (hpos n).le)
      _ = 1 / ((n : ℝ) + 1) := by field_simp [(hpos n).ne']
  let z : ℕ → LinearMap.range P.toLinearMap :=
    fun n ↦ ⟨P (x n), LinearMap.mem_range_self _ _⟩
  have hz_ball n : z n ∈ closedBall (0 : LinearMap.range P.toLinearMap) ‖P‖ := by
    rw [mem_closedBall, dist_zero_right]; change ‖P (x n)‖ ≤ ‖P‖
    simpa [hx_norm n] using P.le_opNorm (x n)
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : LinearMap.range P.toLinearMap) ‖P‖).tendsto_subseq hz_ball
  have hP_lim : Tendsto (fun k ↦ P (x (φ k))) atTop (𝓝 (y : H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hφ_lim
  have hTx_sub := hTx_tendsto.comp hφ_mono.tendsto_atTop
  have hTtail_sub :
      Tendsto (fun k ↦ T (x (φ k) - P (x (φ k)))) atTop (𝓝 (-T (y : H))) := by
    simpa [map_sub, zero_sub] using hTx_sub.sub (T.continuous.continuousAt.tendsto.comp hP_lim)
  have hcauchy_tail : CauchySeq (fun k ↦ x (φ k) - P (x (φ k))) := by
    have hcT := hTtail_sub.cauchySeq; rw [Metric.cauchySeq_iff] at hcT ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hcT (δ₀ * ε) (mul_pos hδ₀ hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hbd := hTail (x (φ j) - x (φ k))
    have hd : (x (φ j) - x (φ k)) - P (x (φ j) - x (φ k)) =
        (x (φ j) - P (x (φ j))) - (x (φ k) - P (x (φ k))) := by rw [map_sub]; abel
    rw [hd, map_sub, ← dist_eq_norm, ← dist_eq_norm] at hbd; have := hN j hj k hk; nlinarith
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_tail
  have hx_lim : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 (w + y)) := by simpa using hw_lim.add hP_lim
  have hnorm_lim : ‖w + (y : H)‖ = 1 := tendsto_nhds_unique hx_lim.norm (by simp [hx_norm])
  have hmem_lim : w + (y : H) ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hx_lim
      (Eventually.of_forall fun k ↦ hx_mem (φ k))
  have hT_lim : T (w + (y : H)) = 0 :=
    tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hx_lim) hTx_sub
  have hzero : w + (y : H) = 0 := inner_self_eq_zero.mp (hmem_lim (w + y) hT_lim)
  rw [hzero, norm_zero] at hnorm_lim; exact zero_ne_one hnorm_lim

/-- A self-adjoint bounded linear operator bounded below by a positive constant is a unit. -/
theorem isUnit_of_selfAdjoint_bounded_below {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ u : H, c * ‖u‖ ≤ ‖S u‖) : IsUnit S := by
  have hinj : Function.Injective S := fun u v huv ↦ by
    have hle := hbd (u - v); rw [map_sub, huv, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (eq_zero_of_mul_norm_le_zero hc hle)
  have hanti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ S := by
    refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖u - v‖ = c⁻¹ * (c * ‖u - v‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖S (u - v)‖ := mul_le_mul_of_nonneg_left (hbd (u - v)) (inv_nonneg.mpr hc.le)
  have hdense : S.range.topologicalClosure = ⊤ := by
    have hok := ContinuousLinearMap.orthogonal_ker S
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hS, LinearMap.ker_eq_bot.mpr hinj,
      Submodule.bot_orthogonal_eq_top] at hok; exact hok.symm
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ((ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz S).mpr
      ⟨hdense, ⟨⟨c⁻¹, inv_nonneg.mpr hc.le⟩, hanti⟩⟩)

/-- A self-adjoint operator with coercive tails modulo a finite-rank core and trivial kernel
is a unit. -/
theorem isUnit_of_tail_coercive_ker_eq_bot (P T : H →L[ℂ] H) (hSA : IsSelfAdjoint T)
    (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖)
    (hker : LinearMap.ker T.toLinearMap = ⊥) : IsUnit T := by
  obtain ⟨c₀, hc₀, hbd⟩ := abstract_coercive_ortho_ker P T hP hδ₀ hTail
  exact isUnit_of_selfAdjoint_bounded_below hSA hc₀ fun u ↦
    hbd u (by rw [hker, Submodule.bot_orthogonal_eq_top]; trivial)

/-- **Spectral isolation of `0`**: if `T` is self-adjoint and coercive modulo a finite-rank
core projection `P`, then some open ball around `0` intersects `spectrum ℂ T` in at most
`{0}`. -/
theorem exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive (P T : H →L[ℂ] H)
    (hSA : IsSelfAdjoint T) (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ T ⊆ {0} := by
  obtain ⟨c₀, hc₀, hbd⟩ := abstract_coercive_ortho_ker P T hP hδ₀ hTail
  refine ⟨c₀, hc₀, fun z ⟨hz_ball, hz_spec⟩ ↦ ?_⟩; by_contra hz_ne
  set t : ℝ := z.re
  have hz_eq : z = (t : ℂ) := Complex.ext rfl (by simp [hSA.im_eq_zero_of_mem_spectrum hz_spec])
  have hnorm_lt : |t| < c₀ := by
    simpa [hz_eq, Complex.norm_real, Real.norm_eq_abs] using mem_ball_zero_iff.mp hz_ball
  have ht_pos : 0 < |t| :=
    abs_pos.mpr fun ht0 ↦ hz_ne (by rw [hz_eq, ht0, Complex.ofReal_zero]; rfl)
  let S : H →L[ℂ] H := T - (t : ℂ) • (1 : H →L[ℂ] H)
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, map_smulₛₗ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA, ContinuousLinearMap.adjoint_one,
      Complex.conj_ofReal]
  let m : ℝ := min |t| (c₀ - |t|); have hm_pos : 0 < m := lt_min ht_pos (sub_pos.mpr hnorm_lt)
  have hS_bd : ∀ u : H, m * ‖u‖ ≤ ‖S u‖ := fun u ↦ by
    let K : Submodule ℂ H := LinearMap.ker T.toLinearMap
    let k : H := K.starProjection u; let v : H := u - k
    have hk_mem : k ∈ K := Submodule.starProjection_apply_mem K u
    have hv_mem : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hSk : S k = -(t : ℂ) • k := by simp [S, show T k = 0 from hk_mem, neg_smul]
    have hTv_mem : T v ∈ Kᗮ := fun w hw ↦ by
      rw [← ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA,
        ContinuousLinearMap.adjoint_inner_right, show T w = 0 from hw, inner_zero_left]
    have hSv_mem : S v ∈ Kᗮ := Kᗮ.sub_mem hTv_mem (Kᗮ.smul_mem (t : ℂ) hv_mem)
    have hSk_norm : m * ‖k‖ ≤ ‖S k‖ := by
      rw [hSk, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    have hSv_norm : m * ‖v‖ ≤ ‖S v‖ := by
      have hTv := hbd v hv_mem
      calc m * ‖v‖ ≤ (c₀ - |t|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ ≤ ‖T v‖ - ‖(t : ℂ) • v‖ := by
            rw [sub_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]; linarith
        _ ≤ ‖S v‖ := norm_sub_norm_le (T v) ((t : ℂ) • v)
    have hsq := sq_add_sq_bounded_below hm_pos.le (hv_mem k hk_mem)
      (hSv_mem (S k) (hSk ▸ K.smul_mem _ hk_mem)) hSk_norm hSv_norm
    rwa [← S.map_add, add_sub_cancel] at hsq
  have hunitS : IsUnit S := isUnit_of_selfAdjoint_bounded_below hS_sa hm_pos hS_bd
  have heq : algebraMap ℂ (H →L[ℂ] H) z - T = -S := by
    ext u; simp [S, hz_eq, Algebra.algebraMap_eq_smul_one]
  exact (spectrum.mem_iff.mp hz_spec) (heq ▸ hunitS.neg)

/-- If `T` is self-adjoint, coercive modulo a finite-rank core projection `P`, and has a
nontrivial kernel, then `0` is an isolated point of `spectrum ℂ T`. -/
theorem exists_pos_ball_inter_spectrum_eq_zero_of_ker_ne_bot (P T : H →L[ℂ] H)
    (hSA : IsSelfAdjoint T) (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖)
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ T = {0} := by
  obtain ⟨r, hr, hsub⟩ :=
    exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive P T hSA hP hδ₀ hTail
  refine ⟨r, hr, Set.Subset.antisymm hsub ?_⟩
  rw [Set.singleton_subset_iff, Set.mem_inter_iff]
  exact ⟨mem_ball_self hr, (spectrum.zero_mem_iff ℂ).mpr fun hunit ↦
    hker (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1)⟩

private lemma isSelfAdjoint_sub_real_smul {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (E : ℝ) :
    IsSelfAdjoint (S - (E : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, map_smulₛₗ,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hS, ContinuousLinearMap.adjoint_one,
    Complex.conj_ofReal]

/-- **Bulk-gap spectral isolation (`rmk:spectral_isolation`, `L770–814`)**: if `T` is
self-adjoint and coercive modulo a finite-rank core projection `P` with constant `δ₀`, then any
real energy `E` with `|E| < δ₀` is isolated from the rest of `spectrum ℂ T`. -/
theorem exists_pos_ball_inter_spectrum_subset_of_tail_coercive (P T : H →L[ℂ] H)
    (hSA : IsSelfAdjoint T) (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    {δ₀ : ℝ} (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖)
    {E : ℝ} (hE : |E| < δ₀) :
    ∃ r > 0, Metric.ball (E : ℂ) r ∩ spectrum ℂ T ⊆ {(E : ℂ)} := by
  let S : H →L[ℂ] H := T - (E : ℂ) • (1 : H →L[ℂ] H)
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_sub_real_smul hSA E
  have hS_tail : ∀ u : H, (δ₀ - |E|) * ‖u - P u‖ ≤ ‖S (u - P u)‖ := fun u ↦ by
    have hT := hTail u
    have hnorm : ‖(E : ℂ) • (u - P u)‖ = |E| * ‖u - P u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc (δ₀ - |E|) * ‖u - P u‖ = δ₀ * ‖u - P u‖ - |E| * ‖u - P u‖ := by ring
      _ ≤ ‖T (u - P u)‖ - ‖(E : ℂ) • (u - P u)‖ := by linarith
      _ ≤ ‖T (u - P u) - (E : ℂ) • (u - P u)‖ := norm_sub_norm_le _ _
      _ = ‖S (u - P u)‖ := by simp [S]
  obtain ⟨r, hr, hsub⟩ := exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive P S hS_sa hP
    (sub_pos.mpr hE) hS_tail
  refine ⟨r, hr, fun z ⟨hz_ball, hz_spec⟩ ↦ ?_⟩
  have hz_ball0 : z - (E : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hz_spec0 : z - (E : ℂ) ∈ spectrum ℂ S := by
    refine spectrum.mem_iff.mpr fun hunit ↦ (spectrum.mem_iff.mp hz_spec) ?_
    have heq : algebraMap ℂ (H →L[ℂ] H) z - T =
        algebraMap ℂ (H →L[ℂ] H) (z - (E : ℂ)) - S := by
      ext u; simp [S, Algebra.algebraMap_eq_smul_one, sub_smul]
    rwa [heq]
  have hz0 := hsub ⟨hz_ball0, hz_spec0⟩
  rw [Set.mem_singleton_iff] at hz0 ⊢
  exact sub_eq_zero.mp hz0

/-- Positive spectral distance `0 < dist((E : ℂ), spectrum ℂ T \ {(E : ℂ)})` whenever `T` is
self-adjoint, tail-coercive modulo finite-rank `P` with `|E| < δ₀`, and `∃ u, u - P u ≠ 0`. -/
theorem infDist_pos_spectrum_sdiff_of_tail_coercive (P T : H →L[ℂ] H)
    (hSA : IsSelfAdjoint T) (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    {δ₀ : ℝ} (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖)
    (hne : ∃ u : H, u - P u ≠ 0) {E : ℝ} (hE : |E| < δ₀) :
    0 < Metric.infDist (E : ℂ) (spectrum ℂ T \ {(E : ℂ)}) := by
  let S : H →L[ℂ] H := T - (E : ℂ) • (1 : H →L[ℂ] H)
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_sub_real_smul hSA E
  obtain ⟨u₀, hu₀⟩ := hne
  have hS_ne : S ≠ 0 := by
    intro h0
    have hle := hTail u₀
    have hSu₀ : S (u₀ - P u₀) = 0 := by rw [h0]; rfl
    have hTeq : T (u₀ - P u₀) = (E : ℂ) • (u₀ - P u₀) := by
      have h1 : T (u₀ - P u₀) - (E : ℂ) • (u₀ - P u₀) = 0 := by
        simpa [S] using hSu₀
      exact sub_eq_zero.mp h1
    rw [hTeq, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hle
    have hpos : 0 < (δ₀ - |E|) * ‖u₀ - P u₀‖ :=
      mul_pos (sub_pos.mpr hE) (norm_pos_iff.mpr hu₀)
    linarith
  have hne_spec : (spectrum ℂ T \ {(E : ℂ)}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub0 : spectrum ℂ S ⊆ {0} := by
      intro w hw
      have hwE : w + (E : ℂ) ∈ spectrum ℂ T := by
        refine spectrum.mem_iff.mpr fun hunit ↦ (spectrum.mem_iff.mp hw) ?_
        have heq : algebraMap ℂ (H →L[ℂ] H) w - S =
            algebraMap ℂ (H →L[ℂ] H) (w + (E : ℂ)) - T := by
          ext v; simp [S, Algebra.algebraMap_eq_smul_one, add_smul]; abel
        rwa [heq]
      by_contra hw0
      have hmem : w + (E : ℂ) ∈ spectrum ℂ T \ {(E : ℂ)} :=
        ⟨hwE, fun h ↦ hw0 (add_eq_right.mp (Set.mem_singleton_iff.mp h))⟩
      rw [hempty] at hmem
      exact hmem
    have hsr : spectralRadius ℂ S = 0 := by
      refine le_zero_iff.mp (iSup₂_le fun w hw ↦ ?_)
      rcases mem_quasispectrum_iff.mp hw with rfl | hw'
      · simp
      · have hw0 : w = 0 := Set.mem_singleton_iff.mp (hsub0 hw')
        simp [hw0]
    have hnn := hS_sa.spectralRadius_eq_nnNorm
    rw [hsr] at hnn
    have hS_norm0 : ‖S‖₊ = 0 := ENNReal.coe_eq_zero.mp hnn.symm
    exact hS_ne (nnNorm_eq_zero.mp hS_norm0)
  rw [← Metric.infDist_pos_iff_notMem_closure hne_spec]
  obtain ⟨r, hr, hsub⟩ :=
    exists_pos_ball_inter_spectrum_subset_of_tail_coercive P T hSA hP hTail hE
  intro hcl
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨z, hz_mem, hz_dist⟩ := hcl r hr
  have hz_ball : z ∈ Metric.ball (E : ℂ) r := by
    simpa [Metric.mem_ball, dist_comm] using hz_dist
  exact hz_mem.2 (hsub ⟨hz_ball, hz_mem.1⟩)

/-- **Weyl-sequence obstruction (`rmk:spectral_isolation`, `L770–814`)**: a weakly null
sequence of unit vectors cannot be a Weyl sequence for `T` at any real limit energy `E₀` with
`|E₀| < δ₀` when `T` is tail-coercive modulo finite-rank `P`. -/
theorem not_tendsto_norm_sub_smul_of_tail_coercive (P T : H →L[ℂ] H)
    (hP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    {δ₀ : ℝ} (hTail : ∀ u : H, δ₀ * ‖u - P u‖ ≤ ‖T (u - P u)‖)
    {E₀ : ℝ} (hE₀ : |E₀| < δ₀)
    {u : ℕ → H} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_weak : ∀ v : H, Tendsto (fun j ↦ ⟪v, u j⟫_ℂ) atTop (𝓝 0))
    {E : ℕ → ℝ} (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    ¬ Tendsto (fun j ↦ ‖T (u j) - (E j : ℂ) • u j‖) atTop (𝓝 0) := by
  intro hWeyl
  have hδ₀_nonneg : 0 ≤ δ₀ := (abs_nonneg E₀).trans hE₀.le
  let R := LinearMap.range P.toLinearMap
  let b := stdOrthonormalBasis ℂ R
  have hP_repr : ∀ j : ℕ, P (u j) = ∑ i, ⟪(P†) (b i : H), u j⟫_ℂ • (b i : H) := by
    intro j
    have hrep := congrArg Subtype.val (b.sum_repr' ⟨P (u j), LinearMap.mem_range_self _ _⟩)
    rw [Submodule.coe_sum] at hrep
    refine hrep.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [SetLike.val_smul, Submodule.coe_inner, ContinuousLinearMap.adjoint_inner_left]
  have hP_lim : Tendsto (fun j ↦ P (u j)) atTop (𝓝 0) := by
    simp_rw [hP_repr]
    induction (Finset.univ : Finset (Fin (Module.finrank ℂ R))) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hterm : Tendsto (fun j ↦ ⟪(P†) (b i : H), u j⟫_ℂ • (b i : H)) atTop (𝓝 0) := by
        simpa using (hu_weak ((P†) (b i : H))).smul_const (b i : H)
      simpa only [add_zero] using hterm.add ih
  have hTP_lim : Tendsto (fun j ↦ ‖T (P (u j))‖) atTop (𝓝 0) := by
    simpa [map_zero, norm_zero] using (T.continuous.continuousAt.tendsto.comp hP_lim).norm
  have hLHS : Tendsto (fun j ↦ δ₀ * (1 - ‖P (u j)‖)) atTop (𝓝 δ₀) := by
    have h1 : Tendsto (fun j ↦ 1 - ‖P (u j)‖) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by simpa using hP_lim.norm)
    simpa using tendsto_const_nhds.mul h1
  have hRHS :
      Tendsto (fun j ↦ ‖T (u j) - (E j : ℂ) • u j‖ + |E j| + ‖T (P (u j))‖) atTop
        (𝓝 (0 + |E₀| + 0)) :=
    (hWeyl.add hE_lim.abs).add hTP_lim
  have hle_all : ∀ j : ℕ,
      δ₀ * (1 - ‖P (u j)‖) ≤ ‖T (u j) - (E j : ℂ) • u j‖ + |E j| + ‖T (P (u j))‖ := by
    intro j
    have htail := hTail (u j)
    have hnorm_sub : 1 - ‖P (u j)‖ ≤ ‖u j - P (u j)‖ := by
      rw [← hu_norm j]; exact norm_sub_norm_le (u j) (P (u j))
    have h1 : δ₀ * (1 - ‖P (u j)‖) ≤ ‖T (u j - P (u j))‖ :=
      (mul_le_mul_of_nonneg_left hnorm_sub hδ₀_nonneg).trans htail
    have hid : T (u j - P (u j)) = (T (u j) - (E j : ℂ) • u j) +
        ((E j : ℂ) • u j - T (P (u j))) := by
      rw [map_sub]; abel
    have hsmul : ‖(E j : ℂ) • u j‖ = |E j| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm j, mul_one]
    have htri1 := norm_add_le (T (u j) - (E j : ℂ) • u j) ((E j : ℂ) • u j - T (P (u j)))
    have htri2 := norm_sub_le ((E j : ℂ) • u j) (T (P (u j)))
    rw [← hid] at htri1
    linarith
  have hlim_le := le_of_tendsto_of_tendsto' hLHS hRHS hle_all
  rw [zero_add, add_zero] at hlim_le
  exact not_lt_of_ge hlim_le hE₀

/-- Eigenvectors of a self-adjoint operator corresponding to distinct real eigenvalues are
pairwise orthogonal. -/
theorem inner_eq_zero_of_isSelfAdjoint_eigenvectors {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T)
    {E : ℕ → ℝ} (hE : ∀ i j, i ≠ j → E i ≠ E j) {u : ℕ → H}
    (hu_eig : ∀ j, T (u j) = (E j : ℂ) • u j) {i j : ℕ} (hij : i ≠ j) :
    ⟪u i, u j⟫_ℂ = 0 := by
  have h1 : ⟪T (u i), u j⟫_ℂ = (E i : ℂ) * ⟪u i, u j⟫_ℂ := by
    rw [hu_eig i, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪T (u i), u j⟫_ℂ = (E j : ℂ) * ⟪u i, u j⟫_ℂ := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA,
      ContinuousLinearMap.adjoint_inner_left, hu_eig j, inner_smul_right]
  have hdiff : ((E j : ℂ) - (E i : ℂ)) * ⟪u i, u j⟫_ℂ = 0 := by
    calc ((E j : ℂ) - (E i : ℂ)) * ⟪u i, u j⟫_ℂ
        = (E j : ℂ) * ⟪u i, u j⟫_ℂ - (E i : ℂ) * ⟪u i, u j⟫_ℂ := by ring
      _ = ⟪T (u i), u j⟫_ℂ - ⟪T (u i), u j⟫_ℂ := by rw [← h2, ← h1]
      _ = 0 := sub_self _
  have hne : (E j : ℂ) - (E i : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne (hE i j hij).symm)
  exact (mul_eq_zero.mp hdiff).resolve_left hne

end AbstractCoercivity

/-- Every orthonormal sequence in a complex inner-product space converges weakly to `0`. -/
theorem tendsto_inner_zero_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ℕ → H}
    (hu_norm : ∀ j, ‖u j‖ = 1) (hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0) (v : H) :
    Tendsto (fun j ↦ ⟪v, u j⟫_ℂ) atTop (𝓝 0) := by
  have hu_on : Orthonormal ℂ u := ⟨hu_norm, fun {i j} hij ↦ hu_orth i j hij⟩
  have hsum : Summable (fun j ↦ ‖⟪v, u j⟫_ℂ‖₊ ^ 2) := by
    have h := hu_on.inner_products_summable v
    have h' : Summable (fun j ↦ ‖⟪v, u j⟫_ℂ‖ ^ 2) := by
      simpa only [norm_inner_symm] using h
    rw [← NNReal.summable_coe]
    simpa using h'
  have hsq : Tendsto (fun j ↦ ‖⟪v, u j⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have hnn := (NNReal.tendsto_cofinite_zero_of_summable hsum)
    rw [Nat.cofinite_eq_atTop] at hnn
    simpa using NNReal.tendsto_coe.mpr hnn
  have hnorm : Tendsto (fun j ↦ ‖⟪v, u j⟫_ℂ‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-! ### 4. Instantiations for Type-I and Type-II operators and `rmk:spectral_isolation` -/

private lemma min_abs_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < min |a| |b| :=
  lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)

private lemma exists_sub_cutCore_ne_zero : ∃ u : EdgeState, u - cutCore u ≠ 0 := by
  let v : SiteVec := !₂[1, 0, 0, 0, 0, 0]
  let f : ℤ → SiteVec := fun n ↦ if n = 3 then v else 0
  have hf : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := {3}) fun n hn ↦ ?_
    simp [f, Finset.mem_singleton.not.mp hn]
  let u : EdgeState := ⟨f, hf⟩
  refine ⟨u, fun h ↦ ?_⟩
  have h3 := congrArg (fun w : EdgeState ↦ w 3 0) h
  have hcut : cutCore u 3 = 0 := by simp [cutCore_apply]
  have hu3 : u 3 0 = 1 := by simp [u, f, v]
  simp [hcut, hu3] at h3

private lemma hamI_tail_hyp (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (u : EdgeState) : min |δPlus| |δMinus| * ‖u - cutCore u‖ ≤
      ‖hamI bPlus δPlus bMinus δMinus c 0 (u - cutCore u)‖ :=
  Complex.ofReal_zero ▸
    hamI_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus 0 u

private lemma hamII_tail_hyp (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (w : EdgeState) : min |δPlus| |δMinus| * ‖w - cutCore w‖ ≤
      ‖hamII bPlus δPlus bMinus δMinus c 0 (w - cutCore w)‖ :=
  Complex.ofReal_zero ▸
    hamII_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus 0 w

/-- The zero eigenspace of `hamI ... 0` is finite-dimensional whenever `δPlus, δMinus ≠ 0`. -/
theorem finiteDimensional_ker_hamI_zero (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    FiniteDimensional ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) :=
  finiteDimensional_ker_of_tail_coercive cutCore _ finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamI_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus)

/-- The zero eigenspace of `hamII ... 0` is finite-dimensional whenever `δPlus, δMinus ≠ 0`. -/
theorem finiteDimensional_ker_hamII_zero (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    FiniteDimensional ℂ (LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap) :=
  finiteDimensional_ker_of_tail_coercive cutCore _ finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamII_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus)

/-- For `hamI ... 0`, `0` is isolated from the rest of `spectrum ℂ`. -/
theorem exists_pos_ball_inter_spectrum_hamI_zero (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamI bPlus δPlus bMinus δMinus c 0) ⊆ {0} :=
  exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive cutCore _
    (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamI_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus)

/-- For `hamII ... 0`, `0` is isolated from the rest of `spectrum ℂ`. -/
theorem exists_pos_ball_inter_spectrum_hamII_zero (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamII bPlus δPlus bMinus δMinus c 0) ⊆ {0} :=
  exists_pos_ball_inter_spectrum_subset_zero_of_tail_coercive cutCore _
    (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamII_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus)

/-- When `hamI ... 0` has a nontrivial kernel, `0` is an isolated point of its spectrum. -/
theorem exists_pos_ball_inter_spectrum_eq_zero_hamI_zero (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0)
    (hker : LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap ≠ ⊥) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamI bPlus δPlus bMinus δMinus c 0) = {0} :=
  exists_pos_ball_inter_spectrum_eq_zero_of_ker_ne_bot cutCore _
    (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamI_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus) hker

/-- When `hamII ... 0` has a nontrivial kernel, `0` is an isolated point of its spectrum. -/
theorem exists_pos_ball_inter_spectrum_eq_zero_hamII_zero (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0)
    (hker : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap ≠ ⊥) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ∩ spectrum ℂ (hamII bPlus δPlus bMinus δMinus c 0) = {0} :=
  exists_pos_ball_inter_spectrum_eq_zero_of_ker_ne_bot cutCore _
    (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamII_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus) hker

/-- Fredholm alternative for `hamI ... 0`: trivial kernel implies invertibility (`IsUnit`). -/
theorem isUnit_hamI_zero_of_ker_eq_bot (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0)
    (hker : LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap = ⊥) :
    IsUnit (hamI bPlus δPlus bMinus δMinus c 0) :=
  isUnit_of_tail_coercive_ker_eq_bot cutCore _
    (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamI_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus) hker

/-- Fredholm alternative for `hamII ... 0`: trivial kernel implies invertibility (`IsUnit`). -/
theorem isUnit_hamII_zero_of_ker_eq_bot (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus)
    (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0)
    (hker : LinearMap.ker (hamII bPlus δPlus bMinus δMinus c 0).toLinearMap = ⊥) :
    IsUnit (hamII bPlus δPlus bMinus δMinus c 0) :=
  isUnit_of_tail_coercive_ker_eq_bot cutCore _
    (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c 0) finiteDimensional_range_cutCore
    (min_abs_pos hδPlus hδMinus) (hamII_tail_hyp _ _ _ _ _ hbPlus hbePlus hbMinus hbeMinus) hker

/-- **Spectral isolation inside the bulk gap (`rmk:spectral_isolation`, `L770–814`)**: for any
`k : ℝ` and `|E| < min |δPlus| |δMinus|`, `(E : ℂ)` is isolated from the rest of
`spectrum ℂ (hamI ... (k : ℂ))`. -/
theorem exists_pos_ball_inter_spectrum_subset_hamI_of_lt_gap
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E : ℝ) (hE : |E| < min |δPlus| |δMinus|) :
    ∃ r > 0, Metric.ball (E : ℂ) r ∩ spectrum ℂ (hamI bPlus δPlus bMinus δMinus c (k : ℂ)) ⊆
      {(E : ℂ)} :=
  exists_pos_ball_inter_spectrum_subset_of_tail_coercive cutCore _
    (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c k) finiteDimensional_range_cutCore
    (hamI_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k) hE

/-- **Spectral isolation inside the bulk gap (`rmk:spectral_isolation`, `L770–814`,
`L1276–1278`)**: for any `k : ℝ` and `|E| < min |δPlus| |δMinus|`, `(E : ℂ)` is isolated from
the rest of `spectrum ℂ (hamII ... (k : ℂ))`. -/
theorem exists_pos_ball_inter_spectrum_subset_hamII_of_lt_gap
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E : ℝ) (hE : |E| < min |δPlus| |δMinus|) :
    ∃ r > 0, Metric.ball (E : ℂ) r ∩ spectrum ℂ (hamII bPlus δPlus bMinus δMinus c (k : ℂ)) ⊆
      {(E : ℂ)} :=
  exists_pos_ball_inter_spectrum_subset_of_tail_coercive cutCore _
    (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c k) finiteDimensional_range_cutCore
    (hamII_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k) hE

/-- **Weyl-sequence non-existence in the bulk gap (`rmk:spectral_isolation`, `L770–814`)** for
`hamI`: no weakly null unit sequence can satisfy `‖hamI ... (k : ℂ) (u j) - E j • u j‖ → 0`
with `E j → E₀` and `|E₀| < min |δPlus| |δMinus|`. -/
theorem no_weyl_sequence_in_bulk_gap_hamI
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_weak : ∀ v : EdgeState, Tendsto (fun j ↦ ⟪v, u j⟫_ℂ) atTop (𝓝 0))
    {E : ℕ → ℝ} (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    ¬ Tendsto (fun j ↦ ‖hamI bPlus δPlus bMinus δMinus c (k : ℂ) (u j) - (E j : ℂ) • u j‖)
      atTop (𝓝 0) :=
  not_tendsto_norm_sub_smul_of_tail_coercive cutCore _ finiteDimensional_range_cutCore
    (hamI_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k)
    hE₀ hu_norm hu_weak hE_lim

/-- **Weyl-sequence non-existence in the bulk gap (`rmk:spectral_isolation`, `L770–814`,
`L1276–1278`)** for `hamII`. -/
theorem no_weyl_sequence_in_bulk_gap_hamII
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_weak : ∀ v : EdgeState, Tendsto (fun j ↦ ⟪v, u j⟫_ℂ) atTop (𝓝 0))
    {E : ℕ → ℝ} (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    ¬ Tendsto (fun j ↦ ‖hamII bPlus δPlus bMinus δMinus c (k : ℂ) (u j) - (E j : ℂ) • u j‖)
      atTop (𝓝 0) :=
  not_tendsto_norm_sub_smul_of_tail_coercive cutCore _ finiteDimensional_range_cutCore
    (hamII_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k)
    hE₀ hu_norm hu_weak hE_lim

/-- Orthonormal Weyl-sequence obstruction inside the bulk gap for `hamI`
(`rmk:spectral_isolation`, `L770–814`). -/
theorem no_weyl_sequence_in_bulk_gap_hamI_of_orthonormal
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0)
    {E : ℕ → ℝ} (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    ¬ Tendsto (fun j ↦ ‖hamI bPlus δPlus bMinus δMinus c (k : ℂ) (u j) - (E j : ℂ) • u j‖)
      atTop (𝓝 0) :=
  no_weyl_sequence_in_bulk_gap_hamI bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus
    k E₀ hE₀ hu_norm (tendsto_inner_zero_of_orthonormal hu_norm hu_orth) hE_lim

/-- Orthonormal Weyl-sequence obstruction inside the bulk gap for `hamII`
(`rmk:spectral_isolation`, `L770–814`, `L1276–1278`). -/
theorem no_weyl_sequence_in_bulk_gap_hamII_of_orthonormal
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0)
    {E : ℕ → ℝ} (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    ¬ Tendsto (fun j ↦ ‖hamII bPlus δPlus bMinus δMinus c (k : ℂ) (u j) - (E j : ℂ) • u j‖)
      atTop (𝓝 0) :=
  no_weyl_sequence_in_bulk_gap_hamII bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus
    k E₀ hE₀ hu_norm (tendsto_inner_zero_of_orthonormal hu_norm hu_orth) hE_lim

/-- Non-accumulation of distinct eigenvalues of `hamI ... (k : ℂ)` inside the bulk spectral
gap `(-min |δPlus| |δMinus|, min |δPlus| |δMinus|)` (`rmk:spectral_isolation`, `L788–800`). -/
theorem no_distinct_eigenvalues_tendsto_in_bulk_gap_hamI
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {E : ℕ → ℝ} (hE_inj : ∀ i j, i ≠ j → E i ≠ E j) (hE_lim : Tendsto E atTop (𝓝 E₀))
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_eig : ∀ j, hamI bPlus δPlus bMinus δMinus c (k : ℂ) (u j) = (E j : ℂ) • u j) :
    False := by
  have hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0 := fun _ _ hij ↦
    inner_eq_zero_of_isSelfAdjoint_eigenvectors
      (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c k) hE_inj hu_eig hij
  refine no_weyl_sequence_in_bulk_gap_hamI_of_orthonormal bPlus δPlus bMinus δMinus c
    hbPlus hbePlus hbMinus hbeMinus k E₀ hE₀ hu_norm hu_orth hE_lim ?_
  simpa only [hu_eig, sub_self, norm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- Non-accumulation of distinct eigenvalues of `hamII ... (k : ℂ)` inside the bulk spectral
gap `(-min |δPlus| |δMinus|, min |δPlus| |δMinus|)` (`rmk:spectral_isolation`, `L788–800`,
`L1276–1278`). -/
theorem no_distinct_eigenvalues_tendsto_in_bulk_gap_hamII
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E₀ : ℝ) (hE₀ : |E₀| < min |δPlus| |δMinus|)
    {E : ℕ → ℝ} (hE_inj : ∀ i j, i ≠ j → E i ≠ E j) (hE_lim : Tendsto E atTop (𝓝 E₀))
    {u : ℕ → EdgeState} (hu_norm : ∀ j, ‖u j‖ = 1)
    (hu_eig : ∀ j, hamII bPlus δPlus bMinus δMinus c (k : ℂ) (u j) = (E j : ℂ) • u j) :
    False := by
  have hu_orth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ = 0 := fun _ _ hij ↦
    inner_eq_zero_of_isSelfAdjoint_eigenvectors
      (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c k) hE_inj hu_eig hij
  refine no_weyl_sequence_in_bulk_gap_hamII_of_orthonormal bPlus δPlus bMinus δMinus c
    hbPlus hbePlus hbMinus hbeMinus k E₀ hE₀ hu_norm hu_orth hE_lim ?_
  simpa only [hu_eig, sub_self, norm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- Positive spectral distance `0 < dist((E : ℂ), σ(H_I(k)) \ {(E : ℂ)})` for every `k : ℝ`
and `|E| < min |δPlus| |δMinus|` (`rmk:spectral_isolation`, `L801–807`). -/
theorem infDist_spectrum_hamI_of_lt_gap_pos
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E : ℝ) (hE : |E| < min |δPlus| |δMinus|) :
    0 < Metric.infDist (E : ℂ)
      (spectrum ℂ (hamI bPlus δPlus bMinus δMinus c (k : ℂ)) \ {(E : ℂ)}) :=
  infDist_pos_spectrum_sdiff_of_tail_coercive cutCore _
    (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c k) finiteDimensional_range_cutCore
    (hamI_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k)
    exists_sub_cutCore_ne_zero hE

/-- Positive spectral distance `0 < dist((E : ℂ), σ(H_II(k)) \ {(E : ℂ)})` for every `k : ℝ`
and `|E| < min |δPlus| |δMinus|` (`rmk:spectral_isolation`, `L801–807`, `L1276–1278`). -/
theorem infDist_spectrum_hamII_of_lt_gap_pos
    (bPlus δPlus bMinus δMinus c : ℝ) (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus)
    (hbMinus : 0 ≤ bMinus) (hbeMinus : 0 ≤ bMinus + δMinus)
    (k E : ℝ) (hE : |E| < min |δPlus| |δMinus|) :
    0 < Metric.infDist (E : ℂ)
      (spectrum ℂ (hamII bPlus δPlus bMinus δMinus c (k : ℂ)) \ {(E : ℂ)}) :=
  infDist_pos_spectrum_sdiff_of_tail_coercive cutCore _
    (isSelfAdjoint_hamII bPlus δPlus bMinus δMinus c k) finiteDimensional_range_cutCore
    (hamII_tail_coercive bPlus δPlus bMinus δMinus c hbPlus hbePlus hbMinus hbeMinus k)
    exists_sub_cutCore_ne_zero hE

/-- Positive spectral distance `dist(0, σ(H_I(0)) \ {0}) > 0` (`rmk:spectral_isolation`,
`L801–807`). -/
theorem infDist_zero_spectrum_hamI_zero_pos (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    0 < Metric.infDist (0 : ℂ) (spectrum ℂ (hamI bPlus δPlus bMinus δMinus c 0) \ {0}) := by
  have hE : |(0 : ℝ)| < min |δPlus| |δMinus| := by
    simpa only [abs_zero] using min_abs_pos hδPlus hδMinus
  simpa using infDist_spectrum_hamI_of_lt_gap_pos bPlus δPlus bMinus δMinus c
    hbPlus hbePlus hbMinus hbeMinus 0 0 hE

/-- Positive spectral distance `dist(0, σ(H_II(0)) \ {0}) > 0` (`rmk:spectral_isolation`,
`L801–807`, `L1276–1278`). -/
theorem infDist_zero_spectrum_hamII_zero_pos (bPlus δPlus bMinus δMinus c : ℝ)
    (hbPlus : 0 ≤ bPlus) (hbePlus : 0 ≤ bPlus + δPlus) (hbMinus : 0 ≤ bMinus)
    (hbeMinus : 0 ≤ bMinus + δMinus) (hδPlus : δPlus ≠ 0) (hδMinus : δMinus ≠ 0) :
    0 < Metric.infDist (0 : ℂ) (spectrum ℂ (hamII bPlus δPlus bMinus δMinus c 0) \ {0}) := by
  have hE : |(0 : ℝ)| < min |δPlus| |δMinus| := by
    simpa only [abs_zero] using min_abs_pos hδPlus hδMinus
  simpa using infDist_spectrum_hamII_of_lt_gap_pos bPlus δPlus bMinus δMinus c
    hbPlus hbePlus hbMinus hbeMinus 0 0 hE

end Papers.arxiv_2504_09565

end

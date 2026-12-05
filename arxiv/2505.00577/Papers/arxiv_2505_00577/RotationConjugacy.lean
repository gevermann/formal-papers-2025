module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "Topologically
   conjugate classification of diagonal operators", arXiv:2505.00577,
   https://arxiv.org/abs/2505.00577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00577.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rotation Conjugacy for Bounded Diagonal Operators on $\ell^p$

Formalizes Lemma `rotation` and its accompanying Remark from Yue Xin and Bingzhe Hou,
*Topologically conjugate classification of diagonal operators* (`arXiv:2505.00577`), Section 3.

## Main declarations

- `Papers.arxiv_2505_00577.radialPhaseTwist`, `Papers.arxiv_2505_00577.radialPhaseTwistInv`:
  the single-coordinate radial phase-twisting homeomorphism `f_w : ℂ → ℂ` and its inverse `f_w⁻¹`
  defined for `|w| ≠ 1`.
- `Papers.arxiv_2505_00577.radialPhaseTwist_norm_mul`: the single-coordinate conjugacy relation
  `f_w(|w| z) = w f_w(z)`.
- `Papers.arxiv_2505_00577.rotationHomeomorph`: the coordinatewise norm-preserving
  homeomorphism `F_{\mathfrak{W}} : \ell^p \simeqₜ \ell^p` (`1 ≤ p < ∞`) when `|w_n| ≠ 1` for
  all `n`.
- `Papers.arxiv_2505_00577.isTopologicallyConjugate_diagonalOp_absSeq`: Lemma `rotation`,
  proving `IsTopologicallyConjugate (diagonalOp p w hw) (diagonalOp p (absSeq w) _)` whenever
  `∀ n, ‖w n‖ ≠ 1`.
- `Papers.arxiv_2505_00577.not_isTopologicallyConjugate_neg_one_smul_id`: the Section 3 Remark
  showing that the hypothesis `|w_n| ≠ 1` cannot be dropped, since `-I` and `I = D_{|-1|}` are
  not topologically conjugate on `\ell^p`.

## Source correspondence

- Lemma `rotation` (`diagonal_operators.tex:495-537`): `radialPhaseTwist`,
  `radialPhaseTwistInv`, `norm_radialPhaseTwist`, `norm_radialPhaseTwistInv`,
  `radialPhaseTwistInv_radialPhaseTwist`, `radialPhaseTwist_radialPhaseTwistInv`,
  `continuous_radialPhaseTwist`, `continuous_radialPhaseTwistInv`, `radialPhaseTwist_norm_mul`,
  `rotationHomeomorph`, `rotationHomeomorph_apply`, `isTopologicallyConjugate_diagonalOp_absSeq`.
- Section 3 Remark (`diagonal_operators.tex:539-541`):
  `not_isTopologicallyConjugate_neg_one_smul_id`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00577

open Filter Function Topology
open scoped ENNReal NNReal lp

/-! ### 1. Single-coordinate radial phase twist on $\mathbb{C}$ -/

section RadialPhaseTwist

/-- The single-coordinate radial phase twist `f_w : ℂ → ℂ` used in Lemma `rotation`:
`f_w(0) = 0`, `f_0(z) = z`, and `f_w(z) = z * exp(i * (log |z| / log |w|) * arg w)` for
`w ≠ 0, z ≠ 0`. -/
noncomputable def radialPhaseTwist (w z : ℂ) : ℂ :=
  if z = 0 then 0
  else if w = 0 then z
  else z * Complex.exp
    (Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ))

lemma radialPhaseTwist_def (w z : ℂ) :
    radialPhaseTwist w z =
      if z = 0 then 0
      else if w = 0 then z
      else z * Complex.exp
        (Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) :=
  rfl

/-- The inverse single-coordinate radial phase twist `f_w⁻¹ : ℂ → ℂ`. -/
noncomputable def radialPhaseTwistInv (w z : ℂ) : ℂ :=
  if z = 0 then 0
  else if w = 0 then z
  else z * Complex.exp
    (-Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ))

lemma radialPhaseTwistInv_def (w z : ℂ) :
    radialPhaseTwistInv w z =
      if z = 0 then 0
      else if w = 0 then z
      else z * Complex.exp
        (-Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) :=
  rfl

@[simp]
lemma radialPhaseTwist_zero_right (w : ℂ) : radialPhaseTwist w 0 = 0 := by
  simp [radialPhaseTwist_def]

@[simp]
lemma radialPhaseTwist_zero_left (z : ℂ) : radialPhaseTwist 0 z = z := by
  by_cases hz : z = 0 <;> simp [radialPhaseTwist_def, hz]

lemma radialPhaseTwist_of_ne_zero {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    radialPhaseTwist w z =
      z * Complex.exp
        (Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) := by
  simp [radialPhaseTwist_def, hw, hz]

@[simp]
lemma radialPhaseTwistInv_zero_right (w : ℂ) : radialPhaseTwistInv w 0 = 0 := by
  simp [radialPhaseTwistInv_def]

@[simp]
lemma radialPhaseTwistInv_zero_left (z : ℂ) : radialPhaseTwistInv 0 z = z := by
  by_cases hz : z = 0 <;> simp [radialPhaseTwistInv_def, hz]

lemma radialPhaseTwistInv_of_ne_zero {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    radialPhaseTwistInv w z =
      z * Complex.exp
        (-Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) := by
  simp [radialPhaseTwistInv_def, hw, hz]

/-- `radialPhaseTwist w` preserves the complex modulus for every `w, z : ℂ`. -/
theorem norm_radialPhaseTwist (w z : ℂ) : ‖radialPhaseTwist w z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  rw [radialPhaseTwist_of_ne_zero hw hz, norm_mul]
  set θ : ℝ := (Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- `radialPhaseTwistInv w` preserves the complex modulus for every `w, z : ℂ`. -/
theorem norm_radialPhaseTwistInv (w z : ℂ) : ‖radialPhaseTwistInv w z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  rw [radialPhaseTwistInv_of_ne_zero hw hz, norm_mul]
  set θ : ℝ := (Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w
  have hexp : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    have hrew : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

lemma radialPhaseTwist_eq_zero_iff (w z : ℂ) : radialPhaseTwist w z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_radialPhaseTwist, norm_eq_zero]

lemma radialPhaseTwistInv_eq_zero_iff (w z : ℂ) : radialPhaseTwistInv w z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_radialPhaseTwistInv, norm_eq_zero]

/-- `radialPhaseTwistInv w` is a left inverse to `radialPhaseTwist w` when `‖w‖ ≠ 1`. -/
theorem radialPhaseTwistInv_radialPhaseTwist {w : ℂ} (hw1 : ‖w‖ ≠ 1) (z : ℂ) :
    radialPhaseTwistInv w (radialPhaseTwist w z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  have hlogw : Real.log ‖w‖ ≠ 0 :=
    Real.log_ne_zero.mpr ⟨norm_ne_zero_iff.mpr hw, hw1, by linarith [norm_nonneg w]⟩
  have hfz : radialPhaseTwist w z ≠ 0 := (radialPhaseTwist_eq_zero_iff w z).not.mpr hz
  rw [radialPhaseTwistInv_of_ne_zero hw hfz, norm_radialPhaseTwist,
    radialPhaseTwist_of_ne_zero hw hz]
  have hratio : Real.log ‖z‖ / Real.log ‖w‖ * Real.log ‖w‖ = Real.log ‖z‖ :=
    div_mul_cancel₀ _ hlogw
  set α : ℂ := Complex.I *
    (((Real.log ‖z‖ / Real.log ‖w‖ * Real.log ‖w‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)
  have hneg : -Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ) = -α := by
    simp [α, hratio]
  have hpos : Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ) = α := by
    simp [α, hratio]
  rw [hneg, hpos, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- `radialPhaseTwistInv w` is a right inverse to `radialPhaseTwist w` when `‖w‖ ≠ 1`. -/
theorem radialPhaseTwist_radialPhaseTwistInv {w : ℂ} (hw1 : ‖w‖ ≠ 1) (z : ℂ) :
    radialPhaseTwist w (radialPhaseTwistInv w z) = z := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  have hlogw : Real.log ‖w‖ ≠ 0 :=
    Real.log_ne_zero.mpr ⟨norm_ne_zero_iff.mpr hw, hw1, by linarith [norm_nonneg w]⟩
  have hfz : radialPhaseTwistInv w z ≠ 0 := (radialPhaseTwistInv_eq_zero_iff w z).not.mpr hz
  rw [radialPhaseTwist_of_ne_zero hw hfz, norm_radialPhaseTwistInv,
    radialPhaseTwistInv_of_ne_zero hw hz]
  have hratio : Real.log ‖z‖ / Real.log ‖w‖ * Real.log ‖w‖ = Real.log ‖z‖ :=
    div_mul_cancel₀ _ hlogw
  set α : ℂ := Complex.I *
    (((Real.log ‖z‖ / Real.log ‖w‖ * Real.log ‖w‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)
  have hneg : -Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ) = -α := by
    simp [α, hratio]
  have hpos : Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ) = α := by
    simp [α, hratio]
  rw [hneg, hpos, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma continuousAt_zero_of_norm_eq {f : ℂ → ℂ} (hf : ∀ z, ‖f z‖ = ‖z‖) :
    ContinuousAt f 0 := by
  have hf0 : f 0 = 0 := by
    rw [← norm_eq_zero, hf 0, norm_zero]
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
  rw [dist_eq_norm, hf0, sub_zero, hf]
  simpa [dist_eq_norm] using hz

/-- Continuity of `radialPhaseTwist w : ℂ → ℂ` for every `w : ℂ`. -/
theorem continuous_radialPhaseTwist (w : ℂ) : Continuous (radialPhaseTwist w) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : radialPhaseTwist 0 = id := funext radialPhaseTwist_zero_left
    rw [h0]
    exact continuous_id
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    exact continuousAt_zero_of_norm_eq (norm_radialPhaseTwist w)
  · have hev : Filter.EventuallyEq (nhds z₀) (radialPhaseTwist w)
        (fun z : ℂ ↦ z * Complex.exp
          (Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ))) := by
      filter_upwards [eventually_ne_nhds hz₀] with z hz
      exact radialPhaseTwist_of_ne_zero hw hz
    refine ContinuousAt.congr ?_ hev.symm
    have hlog : ContinuousAt (fun z : ℂ ↦ Real.log ‖z‖) z₀ :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz₀)).comp continuous_norm.continuousAt
    have harg : ContinuousAt
        (fun z : ℂ ↦ (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) z₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hlog.div_const (Real.log ‖w‖)).mul_const (Complex.arg w))
    exact continuousAt_id.mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul harg))

/-- Continuity of `radialPhaseTwistInv w : ℂ → ℂ` for every `w : ℂ`. -/
theorem continuous_radialPhaseTwistInv (w : ℂ) : Continuous (radialPhaseTwistInv w) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : radialPhaseTwistInv 0 = id := funext radialPhaseTwistInv_zero_left
    rw [h0]
    exact continuous_id
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    exact continuousAt_zero_of_norm_eq (norm_radialPhaseTwistInv w)
  · have hev : Filter.EventuallyEq (nhds z₀) (radialPhaseTwistInv w)
        (fun z : ℂ ↦ z * Complex.exp
          (-Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ))) := by
      filter_upwards [eventually_ne_nhds hz₀] with z hz
      exact radialPhaseTwistInv_of_ne_zero hw hz
    refine ContinuousAt.congr ?_ hev.symm
    have hlog : ContinuousAt (fun z : ℂ ↦ Real.log ‖z‖) z₀ :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz₀)).comp continuous_norm.continuousAt
    have harg : ContinuousAt
        (fun z : ℂ ↦ (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ)) z₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hlog.div_const (Real.log ‖w‖)).mul_const (Complex.arg w))
    exact continuousAt_id.mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul harg))

/-- Single-coordinate conjugacy relation `f_w(|w| z) = w f_w(z)` for `|w| ≠ 1`. -/
theorem radialPhaseTwist_norm_mul {w : ℂ} (hw1 : ‖w‖ ≠ 1) (z : ℂ) :
    radialPhaseTwist w ((‖w‖ : ℂ) * z) = w * radialPhaseTwist w z := by
  by_cases hw : w = 0
  · simp [hw]
  by_cases hz : z = 0
  · simp [hz]
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwz : (‖w‖ : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hnw_pos.ne') hz
  have hlogw_ne : Real.log ‖w‖ ≠ 0 := Real.log_ne_zero.mpr ⟨hnw_pos.ne', hw1, by linarith⟩
  have hnorm_mul : ‖(‖w‖ : ℂ) * z‖ = ‖w‖ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnw_pos]
  have hratio :
      (Real.log ‖(‖w‖ : ℂ) * z‖ / Real.log ‖w‖) * Complex.arg w =
        Complex.arg w + (Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w := by
    rw [hnorm_mul, Real.log_mul hnw_pos.ne' hnz_pos.ne', add_div, div_self hlogw_ne, add_mul,
      one_mul]
  rw [radialPhaseTwist_of_ne_zero hw hwz, radialPhaseTwist_of_ne_zero hw hz, hratio,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Complex.arg w : ℂ)]
  set β : ℂ := Complex.exp (Complex.I * (((Real.log ‖z‖ / Real.log ‖w‖) * Complex.arg w : ℝ) : ℂ))
  calc
    (‖w‖ : ℂ) * z * (Complex.exp ((Complex.arg w : ℂ) * Complex.I) * β) =
      ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) * (z * β) := by
      ring
    _ = w * (z * β) := by
      rw [Complex.norm_mul_exp_arg_mul_I]

end RadialPhaseTwist

/-! ### 2. Coordinatewise homeomorphism $F_{\mathfrak{W}}$ on $\ell^p$ -/

section RotationHomeomorph

private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hab : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hmax_nonneg : 0 ≤ max a b := le_max_of_le_left ha
  calc
    (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hab hq.le
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two hmax_nonneg
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
      rcases le_total a b with hle | hle
      · rw [max_eq_right hle]
        linarith [Real.rpow_nonneg ha q]
      · rw [max_eq_left hle]
        linarith [Real.rpow_nonneg hb q]

private lemma continuous_lp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x k) := by
  have hp_ne : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨ε, hε, fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hle : ‖(x - x₀) k‖ ≤ ‖x - x₀‖ := lp.norm_apply_le_norm hp_ne (x - x₀) k
  simpa [lp.coeFn_sub] using hle.trans_lt hx

private lemma continuous_finset_sum_coord {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℕ → ℂ → ℂ} (hg_cont : ∀ n, Continuous (g n))
    (x₀ : lp (fun _ : ℕ ↦ ℂ) p) {q : ℝ} (hq : 0 ≤ q) (M : ℕ) :
    Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦
      ∑ n ∈ Finset.range M, ‖g n (x n) - g n (x₀ n)‖ ^ q) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact continuous_const
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    have hterm : Continuous (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ ‖g k (x k) - g k (x₀ k)‖ ^ q) :=
      (((hg_cont k).comp (continuous_lp_apply k)).sub continuous_const).norm.rpow_const
        fun _ ↦ Or.inr hq
    exact ih.add hterm

/-- Coordinatewise `Memℓp` preservation under norm-preserving maps `g : ℕ → ℂ → ℂ`. -/
lemma memℓp_coordwise {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {g : ℕ → ℂ → ℂ} (hg_norm : ∀ n z, ‖g n z‖ = ‖z‖)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    Memℓp (fun n ↦ g n (x n)) p := by
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  rw [memℓp_gen_iff hp_pos]
  have hsum : Summable (fun n ↦ ‖x n‖ ^ p.toReal) := (lp.memℓp x).summable hp_pos
  simpa only [hg_norm] using hsum

/-- Coordinatewise norm-preserving map on `\ell^p` induced by `g : ℕ → ℂ → ℂ`. -/
noncomputable def coordwiseNormPreservingMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : ℕ → ℂ → ℂ) (hg_norm : ∀ n z, ‖g n z‖ = ‖z‖)
    (x : lp (fun _ : ℕ ↦ ℂ) p) : lp (fun _ : ℕ ↦ ℂ) p :=
  ⟨fun n ↦ g n (x n), memℓp_coordwise hp hg_norm x⟩

/-- Continuity of a coordinatewise continuous norm-preserving map on `\ell^p` (`1 ≤ p < ∞`). -/
theorem continuous_coordwiseNormPreservingMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : ℕ → ℂ → ℂ) (hg_norm : ∀ n z, ‖g n z‖ = ‖z‖) (hg_cont : ∀ n, Continuous (g n)) :
    Continuous (coordwiseNormPreservingMap p hp g hg_norm) := by
  set Φ := coordwiseNormPreservingMap p hp g hg_norm
  have hq_ge : 1 ≤ p.toReal := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hq_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hq_ge
  set q : ℝ := p.toReal
  set C : ℝ := 2 ^ q * (2 ^ q + 1)
  have hC_pos : 0 < C := by positivity
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hεq_pos : 0 < ε ^ q / 3 := div_pos (Real.rpow_pos_of_pos hε q) (by norm_num)
  have htail_tendsto : Tendsto (fun N ↦ C * tailSum p x₀ N) atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_tailSum_zero hq_pos x₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_tendsto.eventually (gt_mem_nhds hεq_pos))
  have hN_bound : C * tailSum p x₀ N < ε ^ q / 3 := hN N le_rfl
  let δ₁ : ℝ := ((ε ^ q / 3) / C) ^ (1 / q)
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos (div_pos hεq_pos hC_pos) _
  have hhead_cont := continuous_finset_sum_coord hg_cont x₀ hq_pos.le N
  have hhead_zero : (∑ n ∈ Finset.range N, ‖g n (x₀ n) - g n (x₀ n)‖ ^ q) = 0 := by
    simp [Real.zero_rpow hq_pos.ne']
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp hhead_cont.continuousAt (ε ^ q / 3) hεq_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {x} hx ↦ ?_⟩
  have hx₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : dist x x₀ < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hhead_lt : (∑ n ∈ Finset.range N, ‖(Φ x - Φ x₀) n‖ ^ q) < ε ^ q / 3 := by
    have h := hδ₂ hx₂
    rw [hhead_zero, Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · have hcoord_eq : ∀ n, ‖(Φ x - Φ x₀) n‖ ^ q = ‖g n (x n) - g n (x₀ n)‖ ^ q := fun _ ↦ rfl
      simp only [hcoord_eq]
      exact h
    · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_lt : C * ‖x - x₀‖ ^ q < ε ^ q / 3 := by
    have hd : ‖x - x₀‖ < δ₁ := by simpa [dist_eq_norm] using hx₁
    have hr : ‖x - x₀‖ ^ q < δ₁ ^ q :=
      Real.rpow_lt_rpow (norm_nonneg _) hd hq_pos
    have hδ₁q : δ₁ ^ q = (ε ^ q / 3) / C := by
      dsimp [δ₁]
      rw [← Real.rpow_mul (div_pos hεq_pos hC_pos).le, one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    rw [hδ₁q] at hr
    exact (lt_div_iff₀' hC_pos).mp hr
  have hpointwise : ∀ n : ℕ,
      ‖(Φ x - Φ x₀) n‖ ^ q ≤ C * ‖(x - x₀) n‖ ^ q + C * ‖x₀ n‖ ^ q := by
    intro n
    have h1 : ‖(Φ x - Φ x₀) n‖ ≤ ‖x n‖ + ‖x₀ n‖ := by
      calc
        ‖(Φ x - Φ x₀) n‖ = ‖g n (x n) - g n (x₀ n)‖ := rfl
        _ ≤ ‖g n (x n)‖ + ‖g n (x₀ n)‖ := norm_sub_le _ _
        _ = ‖x n‖ + ‖x₀ n‖ := by rw [hg_norm, hg_norm]
    have h2 : ‖x n‖ ≤ ‖(x - x₀) n‖ + ‖x₀ n‖ := by
      simpa [sub_add_cancel] using norm_add_le ((x - x₀) n) (x₀ n)
    have h1q : ‖(Φ x - Φ x₀) n‖ ^ q ≤ 2 ^ q * (‖x n‖ ^ q + ‖x₀ n‖ ^ q) :=
      (Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le).trans
        (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hq_pos)
    have h2q : ‖x n‖ ^ q ≤ 2 ^ q * (‖(x - x₀) n‖ ^ q + ‖x₀ n‖ ^ q) :=
      (Real.rpow_le_rpow (norm_nonneg _) h2 hq_pos.le).trans
        (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hq_pos)
    have h2q_nonneg : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg zero_le_two q
    have h2q_sq_le : (2 : ℝ) ^ q * 2 ^ q ≤ C := by
      dsimp [C]
      nlinarith [Real.rpow_nonneg zero_le_two q]
    calc
      ‖(Φ x - Φ x₀) n‖ ^ q ≤ 2 ^ q * (2 ^ q * (‖(x - x₀) n‖ ^ q + ‖x₀ n‖ ^ q) + ‖x₀ n‖ ^ q) := by
        refine h1q.trans (mul_le_mul_of_nonneg_left ?_ h2q_nonneg)
        gcongr
      _ = (2 ^ q * 2 ^ q) * ‖(x - x₀) n‖ ^ q + C * ‖x₀ n‖ ^ q := by
        dsimp [C]; ring
      _ ≤ C * ‖(x - x₀) n‖ ^ q + C * ‖x₀ n‖ ^ q := by
        gcongr
  have hsum_Φ : Summable (fun n ↦ ‖(Φ x - Φ x₀) n‖ ^ q) := (lp.memℓp (Φ x - Φ x₀)).summable hq_pos
  have htail_le :
      (∑' k : ℕ, ‖(Φ x - Φ x₀) (N + k)‖ ^ q) ≤ C * ‖x - x₀‖ ^ q + C * tailSum p x₀ N := by
    have hshift_Φ := summable_norm_rpow_shift hq_pos (Φ x - Φ x₀) N
    have hshift_dx := summable_norm_rpow_shift hq_pos (x - x₀) N
    have hshift_x₀ := summable_norm_rpow_shift hq_pos x₀ N
    have htsum_le :
        (∑' k : ℕ, ‖(Φ x - Φ x₀) (N + k)‖ ^ q) ≤
          ∑' k : ℕ, (C * ‖(x - x₀) (N + k)‖ ^ q + C * ‖x₀ (N + k)‖ ^ q) :=
      hshift_Φ.tsum_le_tsum (fun k ↦ hpointwise (N + k))
        ((hshift_dx.mul_left C).add (hshift_x₀.mul_left C))
    rw [(hshift_dx.mul_left C).tsum_add (hshift_x₀.mul_left C), tsum_mul_left, tsum_mul_left]
      at htsum_le
    have hdx_le : tailSum p (x - x₀) N ≤ ‖x - x₀‖ ^ q := by
      rw [← tailSum_zero_eq_norm_rpow hq_pos (x - x₀)]
      exact tailSum_antitone hq_pos (x - x₀) (Nat.zero_le N)
    calc
      (∑' k : ℕ, ‖(Φ x - Φ x₀) (N + k)‖ ^ q) ≤
          C * tailSum p (x - x₀) N + C * tailSum p x₀ N := htsum_le
      _ ≤ C * ‖x - x₀‖ ^ q + C * tailSum p x₀ N := by
        gcongr
  have htotal_lt : ‖Φ x - Φ x₀‖ ^ q < ε ^ q := by
    rw [lp.norm_rpow_eq_tsum hq_pos]
    have hsplit := hsum_Φ.sum_add_tsum_nat_add N
    simp only [Nat.add_comm _ N] at hsplit
    rw [← hsplit]
    linarith
  rw [dist_eq_norm]
  calc
    ‖Φ x - Φ x₀‖ = (‖Φ x - Φ x₀‖ ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    _ < (ε ^ q) ^ (1 / q) := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) htotal_lt
        (one_div_pos.mpr hq_pos)
    _ = ε := by
      rw [← Real.rpow_mul hε.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- The coordinatewise norm-preserving homeomorphism `F_{\mathfrak{W}} : \ell^p \simeqₜ \ell^p`
(`1 ≤ p < ∞`) induced by a sequence `w : ℕ → ℂ` with `|w_n| ≠ 1` for all `n`. -/
noncomputable def rotationHomeomorph (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw1 : ∀ n, ‖w n‖ ≠ 1) :
    lp (fun _ : ℕ ↦ ℂ) p ≃ₜ lp (fun _ : ℕ ↦ ℂ) p where
  toFun := coordwiseNormPreservingMap p hp (fun n ↦ radialPhaseTwist (w n))
    (fun n ↦ norm_radialPhaseTwist (w n))
  invFun := coordwiseNormPreservingMap p hp (fun n ↦ radialPhaseTwistInv (w n))
    (fun n ↦ norm_radialPhaseTwistInv (w n))
  left_inv x := by
    ext n
    exact radialPhaseTwistInv_radialPhaseTwist (hw1 n) (x n)
  right_inv x := by
    ext n
    exact radialPhaseTwist_radialPhaseTwistInv (hw1 n) (x n)
  continuous_toFun := continuous_coordwiseNormPreservingMap p hp
    (fun n ↦ radialPhaseTwist (w n)) (fun n ↦ norm_radialPhaseTwist (w n))
    (fun n ↦ continuous_radialPhaseTwist (w n))
  continuous_invFun := continuous_coordwiseNormPreservingMap p hp
    (fun n ↦ radialPhaseTwistInv (w n)) (fun n ↦ norm_radialPhaseTwistInv (w n))
    (fun n ↦ continuous_radialPhaseTwistInv (w n))

@[simp, grind =]
lemma rotationHomeomorph_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw1 : ∀ n, ‖w n‖ ≠ 1) (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    rotationHomeomorph p hp w hw1 x n = radialPhaseTwist (w n) (x n) :=
  rfl

end RotationHomeomorph

/-! ### 3. Lemma `rotation` and the unit-circle counterexample Remark -/

section LemmaRotation

/-- **Lemma `rotation`** (`arXiv:2505.00577`, Section 3): for `1 ≤ p < ∞`, any bounded diagonal
operator `D_{\mathfrak{W}}` on `\ell^p` whose diagonal entries satisfy `|w_n| ≠ 1` for all
`n ∈ ℕ` is topologically conjugate to `D_{|\mathfrak{W}|}`. -/
theorem isTopologicallyConjugate_diagonalOp_absSeq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℂ) (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (hw1 : ∀ n, ‖w n‖ ≠ 1) :
    IsTopologicallyConjugate (diagonalOp p w hw)
      (diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw)) := by
  refine IsTopologicallyConjugate.symm ⟨rotationHomeomorph p hp w hw1, fun x ↦ ?_⟩
  ext n
  simp only [rotationHomeomorph_apply, diagonalOp_apply, absSeq_apply]
  exact radialPhaseTwist_norm_mul (hw1 n) (x n)

/-- **Section 3 Remark** (`arXiv:2505.00577`, Section 3): the condition `|w_n| ≠ 1` in Lemma
`rotation` cannot be removed. For the constant sequence `w_n = -1` (`|w_n| = 1`),
`D_{\mathfrak{W}} = -I` and `D_{|\mathfrak{W}|} = I` are not topologically conjugate on
`\ell^p`, because `I` fixes every point of `\ell^p` (in particular both `0` and
`lp.single p 0 1`) whereas `-I` fixes only `0`. -/
theorem not_isTopologicallyConjugate_neg_one_smul_id (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let w : ℕ → ℂ := fun _ ↦ -1
    have hw : BddAbove (Set.range fun n ↦ ‖w n‖) := ⟨1, by rintro _ ⟨_, rfl⟩; simp [w]⟩
    ¬ IsTopologicallyConjugate (diagonalOp p w hw)
        (diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw)) := by
  intro w hw hconj
  rcases isTopologicallyConjugate_iff.mp hconj with ⟨h, hsemi⟩
  have hfixed_of_image_fixed :
      ∀ {y : lp (fun _ : ℕ ↦ ℂ) p},
        diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw) (h y) = h y → y = 0 := by
    intro y hy
    have hfix_w : h (diagonalOp p w hw y) = h y := by
      rw [hsemi y, hy]
    have hdy : diagonalOp p w hw y = y := h.injective hfix_w
    ext n
    have hcoord := congrFun (congrArg Subtype.val hdy) n
    simp only [diagonalOp_apply, w, neg_one_mul] at hcoord
    have htwo : (2 : ℂ) * y n = 0 := by
      calc
        (2 : ℂ) * y n = y n + y n := two_mul _
        _ = -y n + y n := by nth_rw 1 [← hcoord]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  have h_abs_id :
      ∀ z : lp (fun _ : ℕ ↦ ℂ) p,
        diagonalOp p (absSeq w) (bddAbove_norm_absSeq hw) z = z := by
    intro z
    ext n
    simp [diagonalOp_apply, absSeq_apply, w]
  let e₀ : lp (fun _ : ℕ ↦ ℂ) p := lp.single p 0 (1 : ℂ)
  have h0 : h.symm 0 = 0 :=
    hfixed_of_image_fixed (by simpa only [Homeomorph.apply_symm_apply] using h_abs_id 0)
  have he₀ : h.symm e₀ = 0 :=
    hfixed_of_image_fixed (by simpa only [Homeomorph.apply_symm_apply] using h_abs_id e₀)
  have he₀_eq_zero : e₀ = 0 := h.symm.injective (he₀.trans h0.symm)
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  have he₀_norm_rpow : ‖e₀‖ ^ p.toReal = 1 := by
    rw [lp.norm_rpow_eq_tsum hp_pos]
    have hsingle : ∀ n : ℕ, ‖e₀ n‖ ^ p.toReal = if n = 0 then 1 else 0 := by
      intro n
      by_cases hn : n = 0 <;> simp [e₀, lp.single_apply, hn, Real.zero_rpow hp_pos.ne']
    simp only [hsingle, tsum_ite_eq 0 (fun _ : ℕ ↦ (1 : ℝ))]
  rw [he₀_eq_zero, norm_zero, Real.zero_rpow hp_pos.ne'] at he₀_norm_rpow
  exact zero_ne_one he₀_norm_rpow

end LemmaRotation

end Papers.arxiv_2505_00577

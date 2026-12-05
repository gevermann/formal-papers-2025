module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2511_05727.Defs
public import Papers.arxiv_2511_05727.HarmonicCase
public import Papers.arxiv_2511_05727.RefutationAndErrata

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic Decay-Rate Spectral Refutation (`arXiv:2511.05727v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
exact action of the linearized quartic `Eq. (44)` PDE operator (with counterterm `δP`) on the
Chebyshev resolvent modes `chebyshevMode a k`, the symmetric odd-mode Jacobi Galerkin matrix
`quarticOddModeOp a M`, and the Section 5.2 quartic asymptotic asymmetry refutations:

- `quarticOddModeOp_isHermitian`: symmetric real Jacobi matrix.
- `quarticOddModeOp_quadForm_lowerBound` & `quarticOddModeOp_posDef`: uniform spectral gap
  `≥ (a^2 / 2) I`.
- `quarticOddModeOp_rayleigh_e0`: exact Rayleigh quotient `(3 / 4) a^2` on `e₀`.
- `quarticOddModeOp_linearizedPde_eigenmode_lt_decay`: genuine `Eq. (44)` Galerkin eigenmode
  with `v 0 ≠ 0` and eigenvalue in `[a^2 / 2, (3 / 4) a^2)` (`< a^2 √3`), refuting the claimed
  `a^2 √3` slowest decay rate in Section 5.2 (`Eqs. (67)–(73)`).
- `sec52_asymp_eq68_asymm` & `sec52_asymp_eq72_asymm`: concrete `z ↔ z'` symmetry violation
  of `Eq. (68)` and `Eq. (72)`.

## Source correspondence

`mainNPB.tex` (v1, lines 405, 589–642).
-/

public section

namespace Papers.arxiv_2511_05727

open Bornology Complex Filter Matrix Polynomial
open scoped BigOperators Real Topology

private lemma ofReal_ne0_q {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr

private lemma eval_quarticQ_q (a : ℝ) (w : ℂ) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval w = w ^ 2 + (a : ℂ) ^ 2 / 2 := by
  rw [quarticQ_def]; simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]

/-- `k`-th Chebyshev resolvent fluctuation mode `(u^k cutSqrt a z)⁻¹`, where
`u = joukowskyOuter (z / a)`. For `k ≥ 1` its density on `[-a, a]` is
`T_k(λ/a) / (π √(a^2 - λ^2))` with zero total mass. -/
noncomputable def chebyshevMode (a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (joukowskyOuter (z / (a : ℂ)) ^ k * cutSqrt a z)⁻¹

theorem chebyshevMode_def (a : ℝ) (k : ℕ) (z : ℂ) :
    chebyshevMode a k z = (joukowskyOuter (z / (a : ℂ)) ^ k * cutSqrt a z)⁻¹ := by
  rw [chebyshevMode]

private lemma id_add_cutSqrt_eq_mul_joukowskyOuter {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    z + cutSqrt a z = (a : ℂ) * joukowskyOuter (z / (a : ℂ)) := by
  have hj := joukowsky_joukowskyOuter (z / (a : ℂ))
  rw [Complex.joukowsky_def] at hj
  have hz : z = (a : ℂ) * ((joukowskyOuter (z / (a : ℂ)) +
      (joukowskyOuter (z / (a : ℂ)))⁻¹) / 2) := by
    rw [hj, mul_div_cancel₀ _ (ofReal_ne0_q ha)]
  rw [cutSqrt_def]
  nth_rw 1 [hz]
  ring

private lemma hasDerivAt_joukowskyOuter_div {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (fun w : ℂ ↦ joukowskyOuter (w / (a : ℂ)))
      (joukowskyOuter (z / (a : ℂ)) / cutSqrt a z) z := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne0_q ha.ne'
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hd := ((hasDerivAt_id' z).add (hasDerivAt_cutSqrt_of_notMem_Icc ha hz)).div_const (a : ℂ)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · change joukowskyOuter (w / (a : ℂ)) = (w + cutSqrt a w) / (a : ℂ)
    rw [id_add_cutSqrt_eq_mul_joukowskyOuter ha.ne' w, mul_div_cancel_left₀ _ haC]
  · have hid := id_add_cutSqrt_eq_mul_joukowskyOuter ha.ne' z
    rw [add_comm] at hid
    field_simp [haC, hcz]
    linear_combination hid

private lemma hasDerivAt_inv_pow_joukowskyOuter {a : ℝ} (ha : 0 < a) (j : ℕ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (fun w : ℂ ↦ (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ j)
      (-(j : ℂ) * chebyshevMode a j z) z := by
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hu0 : joukowskyOuter (z / (a : ℂ)) ≠ 0 := joukowskyOuter_ne_zero _
  have hd_inv : HasDerivAt (fun w : ℂ ↦ (joukowskyOuter (w / (a : ℂ)))⁻¹)
      (-(joukowskyOuter (z / (a : ℂ)) * cutSqrt a z)⁻¹) z := by
    have h1 := (hasDerivAt_joukowskyOuter_div ha hz).inv hu0
    refine h1.congr_deriv ?_
    set u := joukowskyOuter (z / (a : ℂ))
    have hu0' : u ≠ 0 := hu0
    field_simp [hu0', hcz]
  cases j with
  | zero =>
    simpa [chebyshevMode_def] using hasDerivAt_const z (1 : ℂ)
  | succ k =>
    refine (hd_inv.pow (k + 1)).congr_deriv ?_
    rw [chebyshevMode_def]
    set u := joukowskyOuter (z / (a : ℂ))
    have hu0' : u ≠ 0 := hu0
    push_cast
    rw [inv_pow, pow_succ]
    field_simp [hu0', hcz]

private lemma tendsto_inv_joukowskyOuter_div_cobounded {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ (joukowskyOuter (Z / (a : ℂ)))⁻¹) (cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono (tendsto_norm_cobounded_atTop.eventually_gt_atTop a) fun Z hZ ↦ ?_)
    (tendsto_inv_atTop_zero.comp (by
      simpa [sub_eq_add_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        (Tendsto.const_mul_atTop (div_pos two_pos ha)
          (tendsto_norm_cobounded_atTop (E := ℂ))).atTop_add tendsto_const_nhds :
        Tendsto (fun Z : ℂ ↦ 2 * ‖Z‖ / a - 1) (cobounded ℂ) atTop))
  set u := joukowskyOuter (Z / (a : ℂ))
  have hj : 2 * (Z / (a : ℂ)) = u + u⁻¹ := by
    have hju := joukowsky_joukowskyOuter (Z / (a : ℂ))
    rw [Complex.joukowsky_def] at hju
    linear_combination -2 * hju
  have hnorm := (norm_add_le u u⁻¹).trans
    (add_le_add_right ((norm_inv u).symm ▸ inv_le_one_of_one_le₀
      (one_le_norm_joukowskyOuter _)) ‖u‖)
  rw [← hj, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Complex.norm_ofNat, ← mul_div_assoc] at hnorm
  exact (norm_inv u).symm ▸ inv_anti₀ (by rw [sub_pos, lt_div_iff₀ ha]; linarith) (by linarith)

private lemma tendsto_div_mul_joukowskyOuter {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ Z / ((a : ℂ) * joukowskyOuter (Z / (a : ℂ))))
      (cobounded ℂ) (𝓝 (1 / 2 : ℂ)) := by
  have hinv := tendsto_inv_joukowskyOuter_div_cobounded ha
  have hlim : Tendsto (fun Z : ℂ ↦ (1 + (joukowskyOuter (Z / (a : ℂ)))⁻¹ ^ 2) / 2)
      (cobounded ℂ) (𝓝 ((1 + (0 : ℂ) ^ 2) / 2)) :=
    (tendsto_const_nhds.add (hinv.pow 2)).div_const 2
  rw [zero_pow two_ne_zero, add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun Z ↦ ?_)
  set u := joukowskyOuter (Z / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have hj := joukowsky_joukowskyOuter (Z / (a : ℂ))
  rw [Complex.joukowsky_def] at hj
  have haC : (a : ℂ) ≠ 0 := ofReal_ne0_q ha.ne'
  have hz : Z = (a : ℂ) * ((u + u⁻¹) / 2) := by rw [hj, mul_div_cancel₀ _ haC]
  have hrat : Z / ((a : ℂ) * u) = (1 + u⁻¹ ^ 2) / 2 := by
    nth_rw 1 [hz]
    field_simp [haC, hu0]
  exact hrat.symm

private lemma tendsto_cutSqrt_div_id_q {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ cutSqrt a Z / Z) (cobounded ℂ) (𝓝 1) := by
  have hinv := tendsto_inv_joukowskyOuter_div_cobounded ha
  have hrat : Tendsto (fun Z : ℂ ↦ (1 - (joukowskyOuter (Z / (a : ℂ)))⁻¹ ^ 2) /
      (1 + (joukowskyOuter (Z / (a : ℂ)))⁻¹ ^ 2)) (cobounded ℂ) (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℂ))).sub (hinv.pow 2)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hinv.pow 2)) (by norm_num) using 2
    norm_num
  refine hrat.congr' (Eventually.mono (tendsto_norm_cobounded_atTop.eventually_gt_atTop a)
    fun Z hZ ↦ ?_)
  set u := joukowskyOuter (Z / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have haC : (a : ℂ) ≠ 0 := ofReal_ne0_q ha.ne'
  have hjZ : Z = (a : ℂ) * ((u + u⁻¹) / 2) := by
    have hju := joukowsky_joukowskyOuter (Z / (a : ℂ))
    rw [Complex.joukowsky_def] at hju
    rw [hju, mul_div_cancel₀ _ haC]
  have hu_sq : u + u⁻¹ ≠ 0 := fun h0 ↦ (norm_pos_iff.mp (ha.trans hZ)) (by
    rw [hjZ, h0, zero_div, mul_zero])
  have hu2 : u ^ 2 + 1 ≠ 0 := fun h0 ↦ hu_sq (by
    rw [show u + u⁻¹ = u⁻¹ * (u ^ 2 + 1) by field_simp [hu0], h0, mul_zero])
  dsimp only
  rw [show (1 - u⁻¹ ^ 2) / (1 + u⁻¹ ^ 2) =
      ((a : ℂ) * (u - u⁻¹) / 2) / ((a : ℂ) * ((u + u⁻¹) / 2)) from by
    rw [inv_pow]; field_simp [haC, hu0, hu_sq, hu2], ← hjZ, cutSqrt_def]

/-- First-moment asymptotic of `chebyshevMode a 1`: `Z^2 φ₁(Z) → a / 2` as `Z → ∞`. -/
theorem chebyshevMode_one_tendsto_sq_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * chebyshevMode a 1 Z) (cobounded ℂ)
      (𝓝 ((a / 2 : ℝ) : ℂ)) := by
  have h1 := tendsto_div_mul_joukowskyOuter ha
  have h2 := (tendsto_cutSqrt_div_id_q ha).inv₀ one_ne_zero
  have hprod := (h1.mul h2).const_mul (a : ℂ)
  have hval : (a : ℂ) * ((1 / 2 : ℂ) * 1⁻¹) = ((a / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hval] at hprod
  refine hprod.congr' (Eventually.mono (tendsto_norm_cobounded_atTop.eventually_gt_atTop a)
    fun Z hZ ↦ ?_)
  have hZ0 : Z ≠ 0 := norm_pos_iff.mp (ha.trans hZ)
  have hnot : Z ∉ Complex.ofReal '' Set.Icc (-a) a := fun ⟨x, hx, hxeq⟩ ↦ by
    subst hxeq
    rw [Complex.norm_real, Real.norm_eq_abs] at hZ
    linarith [abs_le.mpr hx]
  have hcz := cutSqrt_ne_zero_of_notMem_Icc ha hnot
  have hu0 := joukowskyOuter_ne_zero (Z / (a : ℂ))
  dsimp only
  rw [chebyshevMode_def, pow_one]
  field_simp [ofReal_ne0_q ha.ne', hZ0, hcz, hu0]

/-- Higher Chebyshev modes (`k ≥ 2`) decay at least as `O(Z^{-3})`, so `Z^2 φ_{k+2}(Z) → 0`. -/
theorem chebyshevMode_ge_two_tendsto_sq_mul {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * chebyshevMode a (k + 2) Z) (cobounded ℂ) (𝓝 0) := by
  have h1 := chebyshevMode_one_tendsto_sq_mul ha
  have hinv := (tendsto_inv_joukowskyOuter_div_cobounded ha).pow (k + 1)
  have hprod := h1.mul hinv
  rw [zero_pow (Nat.succ_ne_zero k), mul_zero] at hprod
  refine hprod.congr' (Eventually.of_forall fun Z ↦ ?_)
  dsimp only
  rw [chebyshevMode_def, chebyshevMode_def, pow_one, mul_inv, mul_inv, inv_pow, pow_succ',
    pow_add]
  ring

private lemma quarticQ_joukowsky_identity {a : ℝ} (ha : a ≠ 0) (w : ℂ) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval w =
      ((a : ℂ) ^ 2 / 4) * (joukowskyOuter (w / (a : ℂ)) ^ 2 + 4 +
        (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ 2) := by
  set u := joukowskyOuter (w / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have hj := joukowsky_joukowskyOuter (w / (a : ℂ))
  rw [Complex.joukowsky_def] at hj
  have hw : w = (a : ℂ) * ((u + u⁻¹) / 2) := by rw [hj, mul_div_cancel₀ _ (ofReal_ne0_q ha)]
  rw [eval_quarticQ_q, hw]
  field_simp [hu0]
  ring

/-- Exact action of the `Eq. (44)` (`mainNPB.tex:405`) quartic linearized PDE operator (including
the counterterm `δP₁(w) = (a / 2) w`) on the first Chebyshev mode `chebyshevMode a 1`:
`∂_z [ Q(z) √(z^2 - a^2) φ₁(z) - (a / 2) z ] = -(3 a^2 / 4) (φ₁(z) + φ₃(z))`. -/
theorem hasDerivAt_quarticPde_chebyshevMode_one {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        chebyshevMode a 1 w - ((a / 2 : ℝ) : ℂ) * w)
      (-(3 * (a : ℂ) ^ 2 / 4) * (chebyshevMode a 1 z + chebyshevMode a 3 z)) z := by
  let f : ℂ → ℂ := fun w ↦
    ((a : ℂ) ^ 2 / 4) * (3 * (joukowskyOuter (w / (a : ℂ)))⁻¹ +
      (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ 3)
  have hd : HasDerivAt f
      (-(3 * (a : ℂ) ^ 2 / 4) * (chebyshevMode a 1 z + chebyshevMode a 3 z)) z := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ 3 * (joukowskyOuter (w / (a : ℂ)))⁻¹)
        (-(3 : ℂ) * chebyshevMode a 1 z) z := by
      have h := (hasDerivAt_inv_pow_joukowskyOuter ha 1 hz).const_mul (3 : ℂ)
      simpa only [pow_one, Nat.cast_one] using h.congr_deriv (by simp)
    have hd3 := hasDerivAt_inv_pow_joukowskyOuter ha 3 hz
    have hsum : HasDerivAt (fun w : ℂ ↦ ((a : ℂ) ^ 2 / 4) *
        (3 * (joukowskyOuter (w / (a : ℂ)))⁻¹ + (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ 3))
        (-(3 * (a : ℂ) ^ 2 / 4) * (chebyshevMode a 1 z + chebyshevMode a 3 z)) z := by
      refine ((hd1.add hd3).const_mul ((a : ℂ) ^ 2 / 4)).congr_deriv ?_
      push_cast; ring
    exact hsum
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_ofReal_Icc_cut a).isOpen_compl.mem_nhds hz] with w hw
  have haC : (a : ℂ) ≠ 0 := ofReal_ne0_q ha.ne'
  have hcw : cutSqrt a w ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hw
  set u := joukowskyOuter (w / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have hj := joukowsky_joukowskyOuter (w / (a : ℂ))
  rw [Complex.joukowsky_def] at hj
  have hw_eq : w = (a : ℂ) * ((u + u⁻¹) / 2) := by rw [hj, mul_div_cancel₀ _ haC]
  rw [chebyshevMode_def, pow_one, quarticQ_joukowsky_identity ha.ne' w,
    show ((a / 2 : ℝ) : ℂ) * w = ((a : ℂ) ^ 2 / 4) * (u + u⁻¹) by
      rw [hw_eq]; push_cast; ring]
  dsimp only [f]
  change ((a : ℂ) ^ 2 / 4 * (u ^ 2 + 4 + u⁻¹ ^ 2)) * cutSqrt a w * (u * cutSqrt a w)⁻¹ -
      ((a : ℂ) ^ 2 / 4) * (u + u⁻¹) =
    ((a : ℂ) ^ 2 / 4) * (3 * u⁻¹ + u⁻¹ ^ 3)
  field_simp [hcw, hu0]
  ring

/-- Exact action of the `Eq. (44)` (`mainNPB.tex:405`) quartic linearized PDE operator on
`chebyshevMode a k` for `k ≥ 3` (where `δm₁ = δm₂ = 0`):
`∂_z [ Q(z) √(z^2 - a^2) φ_k(z) ] = -(a^2 / 4) ((k-2) φ_{k-2}(z) + 4 k φ_k(z) + (k+2) φ_{k+2}(z))`.
-/
theorem hasDerivAt_quarticPde_chebyshevMode_ge_three {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 3 ≤ k)
    {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    HasDerivAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        chebyshevMode a k w)
      (-((a : ℂ) ^ 2 / 4) * (((k - 2 : ℕ) : ℂ) * chebyshevMode a (k - 2) z +
        4 * (k : ℂ) * chebyshevMode a k z + ((k + 2 : ℕ) : ℂ) * chebyshevMode a (k + 2) z))
      z := by
  let f : ℂ → ℂ := fun w ↦
    ((a : ℂ) ^ 2 / 4) * ((joukowskyOuter (w / (a : ℂ)))⁻¹ ^ (k - 2) +
      4 * (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ k +
      (joukowskyOuter (w / (a : ℂ)))⁻¹ ^ (k + 2))
  have hd : HasDerivAt f
      (-((a : ℂ) ^ 2 / 4) * (((k - 2 : ℕ) : ℂ) * chebyshevMode a (k - 2) z +
        4 * (k : ℂ) * chebyshevMode a k z + ((k + 2 : ℕ) : ℂ) * chebyshevMode a (k + 2) z))
      z := by
    have ha1 := hasDerivAt_inv_pow_joukowskyOuter ha (k - 2) hz
    have ha2 := (hasDerivAt_inv_pow_joukowskyOuter ha k hz).const_mul (4 : ℂ)
    have ha3 := hasDerivAt_inv_pow_joukowskyOuter ha (k + 2) hz
    refine (((ha1.add ha2).add ha3).const_mul ((a : ℂ) ^ 2 / 4)).congr_deriv ?_
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_ofReal_Icc_cut a).isOpen_compl.mem_nhds hz] with w hw
  have hcw : cutSqrt a w ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hw
  set u := joukowskyOuter (w / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  rw [chebyshevMode_def, quarticQ_joukowsky_identity ha.ne' w]
  dsimp only [f]
  have hkm : (u ^ 2 + 4 + u⁻¹ ^ 2) * (u ^ k)⁻¹ =
      u⁻¹ ^ (k - 2) + 4 * u⁻¹ ^ k + u⁻¹ ^ (k + 2) := by
    have hk1 : u⁻¹ ^ k = u⁻¹ ^ (k - 2) * u⁻¹ ^ 2 := by
      rw [← pow_add, show k - 2 + 2 = k by omega]
    have hk2 : u⁻¹ ^ (k + 2) = u⁻¹ ^ (k - 2) * u⁻¹ ^ 4 := by
      rw [← pow_add, show k - 2 + 4 = k + 2 by omega]
    have hinv_k : (u ^ k)⁻¹ = u⁻¹ ^ (k - 2) * u⁻¹ ^ 2 := by
      rw [← inv_pow, hk1]
    rw [hinv_k, hk1, hk2]
    field_simp [hu0]
  calc ((a : ℂ) ^ 2 / 4 * (u ^ 2 + 4 + u⁻¹ ^ 2)) * cutSqrt a w * (u ^ k * cutSqrt a w)⁻¹
      = (a : ℂ) ^ 2 / 4 * ((u ^ 2 + 4 + u⁻¹ ^ 2) * (u ^ k)⁻¹) := by
          field_simp [hcw, pow_ne_zero k hu0]
    _ = (a : ℂ) ^ 2 / 4 * (u⁻¹ ^ (k - 2) + 4 * u⁻¹ ^ k + u⁻¹ ^ (k + 2)) := by rw [hkm]

/-- Symmetrized `(M + 1) × (M + 1)` odd-mode Jacobi Galerkin matrix representation of the
linearized quartic PDE operator (`Eq. (44)` with counterterm) in the `H^{-1/2}` Chebyshev basis
`ψ_i = √(2i + 1) φ_{2i + 1}` (`i = 0, ..., M`). -/
noncomputable def quarticOddModeOp (a : ℝ) (M : ℕ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      a ^ 2 * (if (i : ℕ) = 0 then (3 / 4 : ℝ) else (2 * (i : ℕ) + 1 : ℝ))
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then
      (a ^ 2 / 4) *
        Real.sqrt ((2 * min (i : ℕ) (j : ℕ) + 1 : ℝ) * (2 * min (i : ℕ) (j : ℕ) + 3))
    else 0

theorem quarticOddModeOp_isHermitian (a : ℝ) (M : ℕ) :
    (quarticOddModeOp a M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, quarticOddModeOp, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm, min_comm]
    · rw [ite_eq_right hadj, ite_eq_right fun h ↦ hadj h.symm]

private lemma quarticOddModeOp_succ_castSucc (a : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    quarticOddModeOp a (M + 1) i.castSucc j.castSucc = quarticOddModeOp a M i j := by
  simp only [quarticOddModeOp, Matrix.of_apply, Fin.val_castSucc, Fin.ext_iff]

private lemma quarticOddModeOp_last (a : ℝ) (M : ℕ) :
    quarticOddModeOp a (M + 1) (Fin.last (M + 1)) (Fin.last (M + 1)) =
      a ^ 2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) := by
  simp [quarticOddModeOp, Fin.last]

private lemma quarticOddModeOp_castSucc_last (a : ℝ) (M : ℕ) (i : Fin (M + 1)) :
    quarticOddModeOp a (M + 1) i.castSucc (Fin.last (M + 1)) =
      if i = Fin.last M then
        (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3))
      else 0 := by
  simp only [quarticOddModeOp, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
  have hi : (i : ℕ) < M + 1 := i.2
  by_cases him : (i : ℕ) = M
  · have hne : ¬(i : ℕ) = M + 1 := by omega
    have hadj : (i : ℕ) + 1 = M + 1 ∨ M + 1 + 1 = (i : ℕ) := Or.inl (by omega)
    rw [ite_eq_right hne, ite_eq_left hadj, ite_eq_left him,
      min_eq_left (by omega : (i : ℕ) ≤ M + 1), him]
  · have hne : ¬(i : ℕ) = M + 1 := by omega
    have hnadj : ¬((i : ℕ) + 1 = M + 1 ∨ M + 1 + 1 = (i : ℕ)) := by omega
    rw [ite_eq_right hne, ite_eq_right hnadj, ite_eq_right him]

private lemma quarticOddModeOp_last_castSucc (a : ℝ) (M : ℕ) (j : Fin (M + 1)) :
    quarticOddModeOp a (M + 1) (Fin.last (M + 1)) j.castSucc =
      if j = Fin.last M then
        (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3))
      else 0 := by
  have hsym := (quarticOddModeOp_isHermitian a (M + 1)).apply j.castSucc (Fin.last (M + 1))
  simp only [star_trivial] at hsym
  rw [hsym, quarticOddModeOp_castSucc_last]

private noncomputable def quarticOddLyapunov (a : ℝ) (M : ℕ) (x : Fin (M + 1) → ℝ) : ℝ :=
  (a ^ 2 / 4) * (2 * x 0 ^ 2 +
    (∑ i : Fin M, 2 * (2 * (i.succ : ℕ) + 1 : ℝ) * x i.succ ^ 2) +
    (2 * (M : ℝ) + 1) * x (Fin.last M) ^ 2 +
    ∑ i : Fin M, (Real.sqrt (2 * (i : ℕ) + 1) * x i.castSucc +
      Real.sqrt (2 * (i : ℕ) + 3) * x i.succ) ^ 2)

private lemma quarticOddQuadForm_eq_lyapunov (a : ℝ) (M : ℕ) (x : Fin (M + 1) → ℝ) :
    x ⬝ᵥ (quarticOddModeOp a M) *ᵥ x = quarticOddLyapunov a M x := by
  induction M with
  | zero =>
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.val_zero, quarticOddModeOp, Matrix.of_apply, ↓reduceIte,
      quarticOddLyapunov, Fin.last_zero]
    ring
  | succ M ih =>
    let x' : Fin (M + 1) → ℝ := fun i ↦ x i.castSucc
    have hquad_lhs : x ⬝ᵥ (quarticOddModeOp a (M + 1)) *ᵥ x =
        x' ⬝ᵥ (quarticOddModeOp a M) *ᵥ x' +
        2 * (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
          x (Fin.last M).castSucc * x (Fin.last (M + 1)) +
        a ^ 2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) * x (Fin.last (M + 1)) ^ 2 := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      have hrow (i : Fin (M + 2)) :
          ((quarticOddModeOp a (M + 1)) *ᵥ x) i =
            (∑ j : Fin (M + 1), quarticOddModeOp a (M + 1) i j.castSucc * x j.castSucc) +
              quarticOddModeOp a (M + 1) i (Fin.last (M + 1)) * x (Fin.last (M + 1)) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp_rw [hrow]
      have h1 : ∑ i : Fin (M + 1), x i.castSucc *
          ((∑ j : Fin (M + 1), quarticOddModeOp a (M + 1) i.castSucc j.castSucc *
            x j.castSucc) +
            quarticOddModeOp a (M + 1) i.castSucc (Fin.last (M + 1)) * x (Fin.last (M + 1))) =
          x' ⬝ᵥ (quarticOddModeOp a M) *ᵥ x' +
            (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
              x (Fin.last M).castSucc * x (Fin.last (M + 1)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, quarticOddModeOp_succ_castSucc,
          quarticOddModeOp_castSucc_last]
        congr 1
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
      have h2 : ∑ i : Fin (M + 1),
          quarticOddModeOp a (M + 1) (Fin.last (M + 1)) i.castSucc * x i.castSucc =
          (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
            x (Fin.last M).castSucc := by
        simp_rw [quarticOddModeOp_last_castSucc]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2, quarticOddModeOp_last]
      ring
    have hlyap_diff : quarticOddLyapunov a (M + 1) x = quarticOddLyapunov a M x' +
        2 * (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
          x (Fin.last M).castSucc * x (Fin.last (M + 1)) +
        a ^ 2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) * x (Fin.last (M + 1)) ^ 2 := by
      dsimp only [quarticOddLyapunov, x']
      have hs1 : ∑ i : Fin (M + 1), 2 * (2 * (i.succ : ℕ) + 1 : ℝ) * x i.succ ^ 2 =
          (∑ i : Fin M, 2 * (2 * (i.succ : ℕ) + 1 : ℝ) * x i.succ.castSucc ^ 2) +
            2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) * x (Fin.last (M + 1)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.succ_castSucc, Fin.succ_last, Fin.val_castSucc, Fin.val_last]
      have hs2 : ∑ i : Fin (M + 1), (Real.sqrt (2 * (i : ℕ) + 1) * x i.castSucc +
            Real.sqrt (2 * (i : ℕ) + 3) * x i.succ) ^ 2 =
          (∑ i : Fin M, (Real.sqrt (2 * (i : ℕ) + 1) * x i.castSucc.castSucc +
            Real.sqrt (2 * (i : ℕ) + 3) * x i.succ.castSucc) ^ 2) +
            (Real.sqrt (2 * (M : ℝ) + 1) * x (Fin.last M).castSucc +
              Real.sqrt (2 * (M : ℝ) + 3) * x (Fin.last (M + 1))) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.succ_castSucc, Fin.succ_last, Fin.val_castSucc, Fin.val_last]
      have h0_eq : x (0 : Fin (M + 1)).castSucc = x 0 := rfl
      have hsq1 : Real.sqrt (2 * (M : ℝ) + 1) ^ 2 = 2 * (M : ℝ) + 1 :=
        Real.sq_sqrt (by positivity)
      have hsq3 : Real.sqrt (2 * (M : ℝ) + 3) ^ 2 = 2 * (M : ℝ) + 3 :=
        Real.sq_sqrt (by positivity)
      have hmul_sq : Real.sqrt (2 * (M : ℝ) + 1) * Real.sqrt (2 * (M : ℝ) + 3) =
          Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) :=
        (Real.sqrt_mul (by positivity) _).symm
      rw [hs1, hs2, h0_eq]
      rw [show (Real.sqrt (2 * (M : ℝ) + 1) * x (Fin.last M).castSucc +
            Real.sqrt (2 * (M : ℝ) + 3) * x (Fin.last (M + 1))) ^ 2 =
          (2 * (M : ℝ) + 1) * x (Fin.last M).castSucc ^ 2 +
          2 * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
            x (Fin.last M).castSucc * x (Fin.last (M + 1)) +
          (2 * (M : ℝ) + 3) * x (Fin.last (M + 1)) ^ 2 by
        linear_combination x (Fin.last M).castSucc ^ 2 * hsq1 +
          x (Fin.last (M + 1)) ^ 2 * hsq3 +
          2 * x (Fin.last M).castSucc * x (Fin.last (M + 1)) * hmul_sq]
      push_cast
      ring
    rw [hquad_lhs, hlyap_diff, ih x']

/-- Uniform spectral lower bound `(a^2 / 2) ‖x‖^2 ≤ ⟨x, H_M x⟩` for every truncation size `M`. -/
theorem quarticOddModeOp_quadForm_lowerBound (a : ℝ) (M : ℕ) (x : Fin (M + 1) → ℝ) :
    (a ^ 2 / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (quarticOddModeOp a M) *ᵥ x := by
  rw [quarticOddQuadForm_eq_lyapunov]
  dsimp only [quarticOddLyapunov]
  have h1 : 0 ≤ (2 * (M : ℝ) + 1) * x (Fin.last M) ^ 2 := by positivity
  have h2 : 0 ≤ ∑ i : Fin M, (Real.sqrt (2 * (i : ℕ) + 1) * x i.castSucc +
      Real.sqrt (2 * (i : ℕ) + 3) * x i.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_ge : 2 * (x ⬝ᵥ x) ≤ 2 * x 0 ^ 2 +
      ∑ i : Fin M, 2 * (2 * (i.succ : ℕ) + 1 : ℝ) * x i.succ ^ 2 := by
    rw [dotProduct, Fin.sum_univ_succ, mul_add]
    have hle : 2 * ∑ i : Fin M, x i.succ * x i.succ ≤
        ∑ i : Fin M, 2 * (2 * (i.succ : ℕ) + 1 : ℝ) * x i.succ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hge1 : (1 : ℝ) ≤ 2 * (i.succ : ℕ) + 1 := by
        have : (0 : ℝ) ≤ (i.succ : ℕ) := Nat.cast_nonneg _
        linarith
      rw [← sq]
      nlinarith [sq_nonneg (x i.succ)]
    linarith [show x 0 * x 0 = x 0 ^ 2 from (sq (x 0)).symm]
  nlinarith [sq_nonneg a]

/-- `quarticOddModeOp a M` is strictly positive definite for all `a ≠ 0` and all `M`. -/
theorem quarticOddModeOp_posDef {a : ℝ} (ha : a ≠ 0) (M : ℕ) :
    (quarticOddModeOp a M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (quarticOddModeOp_isHermitian a M) fun x hx ↦ ?_
  simp only [star_trivial]
  have hxx : 0 < x ⬝ᵥ x := by
    rw [dotProduct]
    by_contra! hle
    have h0 : ∀ i, x i * x i = 0 := fun i ↦ le_antisymm (le_trans (Finset.single_le_sum
      (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)) hle) (mul_self_nonneg _)
    exact hx (funext fun i ↦ mul_self_eq_zero.mp (h0 i))
  exact (mul_pos (div_pos (sq_pos_of_ne_zero ha) two_pos) hxx).trans_le
    (quarticOddModeOp_quadForm_lowerBound a M x)

/-- Exact Rayleigh quotient of the first odd Chebyshev vector `e₀`: `⟨e₀, H_M e₀⟩ = (3 / 4) a^2`. -/
theorem quarticOddModeOp_rayleigh_e0 (a : ℝ) (M : ℕ) :
    let e₀ : Fin (M + 1) → ℝ := Pi.single 0 1
    e₀ ⬝ᵥ (quarticOddModeOp a M) *ᵥ e₀ = (3 / 4 : ℝ) * a ^ 2 := by
  intro e₀
  simp only [dotProduct, Matrix.mulVec, e₀, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  simp [quarticOddModeOp]
  ring

private lemma unitary_eig_expand {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let v : n → ℝ := (star (hA.eigenvectorUnitary : Matrix n n ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i : n, v i ^ 2 ∧ x ⬝ᵥ A *ᵥ x = ∑ i : n, hA.eigenvalues i * v i ^ 2 := by
  intro v
  set U : Matrix n n ℝ := ↑hA.eigenvectorUnitary
  have hU_star : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hstar_tr : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hv_sq : x ⬝ᵥ x = ∑ i : n, v i ^ 2 := by
    have hv_norm : v ⬝ᵥ v = x ⬝ᵥ x := by
      dsimp only [v]
      calc (star U *ᵥ x) ⬝ᵥ (star U *ᵥ x)
          = x ⬝ᵥ ((star U)ᵀ *ᵥ (star U *ᵥ x)) := by
              symm
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = x ⬝ᵥ ((U * star U) *ᵥ x) := by rw [hstar_tr, Matrix.transpose_transpose,
              ← hstar_tr, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hU_star, Matrix.one_mulVec]
    rw [← hv_norm, dotProduct]
    simp_rw [sq]
  have hquad : x ⬝ᵥ A *ᵥ x = ∑ i : n, hA.eigenvalues i * v i ^ 2 := by
    have hxA : x ⬝ᵥ A *ᵥ x = v ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ v) := by
      conv_lhs => rw [hspec]
      dsimp only [v]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.transpose_transpose U, ← hstar_tr, Matrix.vecMul_transpose]
      rfl
    rw [hxA, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_diagonal]
    ring
  exact ⟨hv_sq, hquad⟩

/-- Spectral refutation of the Section 5.2 quartic decay rate `a^2 √3` (`Eqs. (67)–(73)`,
`mainNPB.tex:589–642`): for every `a > 0` and every finite truncation size `M`, the symmetric
odd-mode Jacobi operator `quarticOddModeOp a M` has a genuine eigenvalue `λ ≤ (3 / 4) a^2 < a^2 √3`
(and strictly `< (3 / 4) a^2` whenever `1 ≤ M`), bounded below by `a^2 / 2`. -/
theorem quarticOddModeOp_exists_eigenvalue_lt_decay {a : ℝ} (ha : 0 < a) (M : ℕ) :
    let hH := quarticOddModeOp_isHermitian a M
    ∃ j : Fin (M + 1),
      a ^ 2 / 2 ≤ hH.eigenvalues j ∧
      hH.eigenvalues j ≤ (3 / 4 : ℝ) * a ^ 2 ∧
      (1 ≤ M → hH.eigenvalues j < (3 / 4 : ℝ) * a ^ 2) ∧
      hH.eigenvalues j < a ^ 2 * Real.sqrt 3 := by
  intro hH
  let e₀ : Fin (M + 1) → ℝ := Pi.single 0 1
  obtain ⟨hv_sq, hquad⟩ := unitary_eig_expand hH e₀
  set v : Fin (M + 1) → ℝ := (star (hH.eigenvectorUnitary : Matrix _ _ ℝ)) *ᵥ e₀
  have he0_dot : e₀ ⬝ᵥ e₀ = 1 := by
    simp only [dotProduct, e₀, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  rw [he0_dot] at hv_sq
  rw [quarticOddModeOp_rayleigh_e0] at hquad
  have h3_gt : (3 / 4 : ℝ) * a ^ 2 < a ^ 2 * Real.sqrt 3 := by
    have hrt : (3 / 4 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [sq_pos_of_pos ha]
  have hpos_ev : ∀ j : Fin (M + 1), a ^ 2 / 2 ≤ hH.eigenvalues j := fun j ↦ by
    have hlb := quarticOddModeOp_quadForm_lowerBound a M (hH.eigenvectorBasis j).ofLp
    have heig := hH.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heig
    have hnorm : (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 1 := by
      have hn : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one j
      have hn2 : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn2
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hn2
    rw [← heig, hnorm, mul_one] at hlb
    exact hlb
  by_cases hM : 1 ≤ M
  · by_contra! hforall
    have hge : ∀ j, (3 / 4 : ℝ) * a ^ 2 ≤ hH.eigenvalues j := fun j ↦ by
      by_contra! hlt
      exact not_lt_of_ge (hforall j (hpos_ev j) hlt.le (fun _ ↦ hlt)) (hlt.trans h3_gt)
    have hdiff_sum : ∑ j : Fin (M + 1), (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v j ^ 2 = 0 := by
      calc ∑ j, (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v j ^ 2
          = (∑ j, hH.eigenvalues j * v j ^ 2) - (3 / 4 : ℝ) * a ^ 2 * ∑ j, v j ^ 2 := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        _ = 0 := by rw [← hquad, ← hv_sq]; ring
    have hzero_term : ∀ j, (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v j ^ 2 = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (sub_nonneg.mpr (hge k)) (sq_nonneg _)).mp hdiff_sum j (Finset.mem_univ j)
    have hdiag : Matrix.diagonal hH.eigenvalues *ᵥ v = ((3 / 4 : ℝ) * a ^ 2) • v := by
      ext j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      rcases mul_eq_zero.mp (hzero_term j) with hd | hv2
      · rw [sub_eq_zero.mp hd]
      · simp [sq_eq_zero_iff.mp hv2]
    set U : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := ↑hH.eigenvectorUnitary
    have hspec : quarticOddModeOp a M = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have he0_eig : (quarticOddModeOp a M) *ᵥ e₀ = ((3 / 4 : ℝ) * a ^ 2) • e₀ := by
      have hU_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      calc (quarticOddModeOp a M) *ᵥ e₀
          = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ v) := by
              conv_lhs => rw [hspec]
              simp only [v, Matrix.mulVec_mulVec]
              rw [Matrix.mul_assoc]
        _ = ((3 / 4 : ℝ) * a ^ 2) • (U *ᵥ v) := by rw [hdiag, Matrix.mulVec_smul]
        _ = ((3 / 4 : ℝ) * a ^ 2) • e₀ := by
              dsimp only [v]; rw [Matrix.mulVec_mulVec, hU_star, Matrix.one_mulVec]
    have h1_idx : (⟨1, by omega⟩ : Fin (M + 1)) ≠ 0 := by simp [Fin.ext_iff]
    have h1_eval := congrFun he0_eig ⟨1, by omega⟩
    have h_lhs : ((quarticOddModeOp a M) *ᵥ e₀) ⟨1, by omega⟩ =
        (a ^ 2 / 4) * Real.sqrt 3 := by
      rw [Matrix.mulVec, dotProduct]
      simp only [e₀, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [quarticOddModeOp, Matrix.of_apply, ite_eq_right h1_idx]
      simp only [Fin.val_zero]
      norm_num
    have h_rhs : (((3 / 4 : ℝ) * a ^ 2) • e₀) ⟨1, by omega⟩ = 0 := by
      simp [e₀, h1_idx]
    rw [h_lhs, h_rhs] at h1_eval
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos (div_pos (sq_pos_of_pos ha) (by norm_num : (0 : ℝ) < 4)) hsqrt3_pos]
  · have hM0 : M = 0 := by omega
    subst hM0
    have hev0 : hH.eigenvalues 0 = (3 / 4 : ℝ) * a ^ 2 := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hv_sq hquad
      rw [← hv_sq, mul_one] at hquad
      exact hquad.symm
    exact ⟨0, hpos_ev 0, hev0.le, fun h ↦ absurd h hM, hev0.symm ▸ h3_gt⟩

/-- Symmetrized odd Chebyshev resolvent basis `ψ_i(z) = √(2i + 1) * chebyshevMode a (2i + 1) z`. -/
noncomputable def chebyshevOddBasis (a : ℝ) (i : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * (i : ℝ) + 1) : ℝ) : ℂ) * chebyshevMode a (2 * i + 1) z

theorem chebyshevOddBasis_def (a : ℝ) (i : ℕ) (z : ℂ) :
    chebyshevOddBasis a i z =
      ((Real.sqrt (2 * (i : ℝ) + 1) : ℝ) : ℂ) * chebyshevMode a (2 * i + 1) z :=
  (rfl)

/-- Leading `Z^2` asymptotic of `ψ₀ = chebyshevMode a 1`: `Z^2 ψ₀(Z) → a / 2`. -/
theorem chebyshevOddBasis_zero_tendsto_sq_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * chebyshevOddBasis a 0 Z) (cobounded ℂ)
      (𝓝 ((a / 2 : ℝ) : ℂ)) := by
  simpa [chebyshevOddBasis_def] using chebyshevMode_one_tendsto_sq_mul ha

/-- Higher odd basis modes (`i ≥ 1`) decay at least as `O(Z^{-4})`, so `Z^2 ψ_{i+1}(Z) → 0`. -/
theorem chebyshevOddBasis_succ_tendsto_sq_mul {a : ℝ} (ha : 0 < a) (i : ℕ) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * chebyshevOddBasis a (i + 1) Z) (cobounded ℂ) (𝓝 0) := by
  have h0 := (chebyshevMode_ge_two_tendsto_sq_mul ha (2 * i + 1)).const_mul
    ((Real.sqrt (2 * ((i + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)
  rw [mul_zero] at h0
  refine h0.congr' (Eventually.of_forall fun Z ↦ ?_)
  simp only [chebyshevOddBasis_def, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma tendsto_fin_sum_zero {M : ℕ} (f : Fin M → ℂ → ℂ)
    (hf : ∀ i : Fin M, Tendsto (f i) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun Z : ℂ ↦ ∑ i : Fin M, f i Z) (cobounded ℂ) (𝓝 0) := by
  induction M with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact tendsto_const_nhds
  | succ M ih =>
    simpa [Fin.sum_univ_castSucc, add_zero] using
      (ih (fun i ↦ f i.castSucc) fun i ↦ hf i.castSucc).add (hf (Fin.last M))

/-- Mode-1 projection of the equal-time initial condition `Γ_eq(Z, z')` (`Eq. (54)`):
`c₀ = (2 / a) (β N^2)⁻¹ (z' / √(z'^2 - a^2) - 1) ≠ 0` is the unique `chebyshevMode a 1`
coefficient matching the `Z⁻²` asymptotic `lim_{Z→∞} Z^2 (Γ_eq(Z, z') - c₀ ψ₀(Z)) = 0`. -/
theorem eqResolventCorr_chebyshevMode_one_coeff_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z' : ℂ} (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) :
    let c₀ : ℂ := (2 / (a : ℂ)) * (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1))
    c₀ ≠ 0 ∧
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * (eqResolventCorr β N a Z z' - c₀ * chebyshevMode a 1 Z))
      (cobounded ℂ) (𝓝 0) ∧
    ∀ (M : ℕ) (c : Fin (M + 1) → ℂ),
      Tendsto (fun Z : ℂ ↦
          Z ^ 2 * (eqResolventCorr β N a Z z' - ∑ i : Fin (M + 1), c i * chebyshevOddBasis a i Z))
        (cobounded ℂ) (𝓝 0) →
      c 0 = c₀ ∧ c 0 ≠ 0 := by
  intro c₀
  have hmom := eqResolventCorr_firstMoment_ne_zero hβ hN ha hz'
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero (ofReal_ne0_q ha.ne')) hmom
  have hlim_eq := tendsto_sq_mul_eqResolventCorr_cobounded β N ha hz'
  have hlim_φ1 := chebyshevMode_one_tendsto_sq_mul ha
  have hdiff0 : Tendsto (fun Z : ℂ ↦
      Z ^ 2 * (eqResolventCorr β N a Z z' - c₀ * chebyshevMode a 1 Z)) (cobounded ℂ) (𝓝 0) := by
    have hc_val : ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) - c₀ * ((a / 2 : ℝ) : ℂ) =
        0 := by
      dsimp only [c₀]
      push_cast
      field_simp [ofReal_ne0_q ha.ne']
      ring
    rw [← hc_val]
    refine (hlim_eq.sub (hlim_φ1.const_mul c₀)).congr' (Eventually.of_forall fun Z ↦ ?_)
    dsimp only
    ring
  refine ⟨hc₀_ne, hdiff0, fun M c hsub ↦ ?_⟩
  have hsum_lim : Tendsto (fun Z : ℂ ↦
      Z ^ 2 * ∑ i : Fin (M + 1), c i * chebyshevOddBasis a i Z) (cobounded ℂ)
      (𝓝 (c 0 * ((a / 2 : ℝ) : ℂ))) := by
    have h0 := (chebyshevOddBasis_zero_tendsto_sq_mul ha).const_mul (c 0)
    have hrest : Tendsto (fun Z : ℂ ↦
        ∑ i : Fin M, c i.succ * (Z ^ 2 * chebyshevOddBasis a i.succ Z)) (cobounded ℂ) (𝓝 0) :=
      tendsto_fin_sum_zero _ fun i ↦ by
        simpa [Fin.val_succ] using
          (chebyshevOddBasis_succ_tendsto_sq_mul ha (i : ℕ)).const_mul (c i.succ)
    have htot := h0.add hrest
    rw [add_zero] at htot
    refine htot.congr' (Eventually.of_forall fun Z ↦ ?_)
    dsimp only
    conv_rhs => rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · simp only [Fin.val_zero]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have h_eq_lim : ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) -
      c 0 * ((a / 2 : ℝ) : ℂ) = 0 :=
    tendsto_nhds_unique ((hlim_eq.sub hsum_lim).congr' (Eventually.of_forall fun Z ↦ by ring)) hsub
  have hc0_eq : c 0 = c₀ := by
    have haC : ((a / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne0_q (half_pos ha).ne'
    dsimp only [c₀]
    have hmul : c 0 * ((a / 2 : ℝ) : ℂ) =
        ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) := (sub_eq_zero.mp h_eq_lim).symm
    rw [← hmul]
    push_cast
    field_simp [ofReal_ne0_q ha.ne']
  exact ⟨hc0_eq, hc0_eq ▸ hc₀_ne⟩

private lemma quartic_odd_basis_algebra (a : ℝ) (z : ℂ) :
    ∀ (M : ℕ) (x : Fin (M + 1) → ℝ),
      (3 * (a : ℂ) ^ 2 / 4) * (x 0 : ℂ) * (chebyshevMode a 1 z + chebyshevMode a 3 z) +
        ∑ j : Fin M,
          ((a : ℂ) ^ 2 / 4) * (x j.succ : ℂ) *
            ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
              (((2 * (j : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j : ℕ) + 1) z +
                4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
                ((2 * (j.succ : ℕ) + 3 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 3) z) =
      (∑ i : Fin (M + 1),
          (((quarticOddModeOp a M *ᵥ x) i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
        ((a ^ 2 / 4 * (2 * (M : ℝ) + 3) * Real.sqrt (2 * (M : ℝ) + 1) * x (Fin.last M) : ℝ) : ℂ) *
          chebyshevMode a (2 * M + 3) z := by
  intro M
  induction M with
  | zero =>
    intro x
    rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [quarticOddModeOp, Matrix.of_apply, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero,
      mul_zero, zero_add, chebyshevOddBasis_def, Real.sqrt_one, Fin.last_zero]
    push_cast
    ring
  | succ M ih =>
    intro x
    let x' : Fin (M + 1) → ℝ := fun i ↦ x i.castSucc
    have ihx := ih x'
    have hsplit_lhs :
        ∑ j : Fin (M + 1),
          ((a : ℂ) ^ 2 / 4) * (x j.succ : ℂ) *
            ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
              (((2 * (j : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j : ℕ) + 1) z +
                4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
                ((2 * (j.succ : ℕ) + 3 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 3) z) =
        (∑ j : Fin M,
          ((a : ℂ) ^ 2 / 4) * (x' j.succ : ℂ) *
            ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
              (((2 * (j : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j : ℕ) + 1) z +
                4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
                ((2 * (j.succ : ℕ) + 3 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 3) z)) +
          ((a : ℂ) ^ 2 / 4) * (x (Fin.last (M + 1)) : ℂ) *
            ((Real.sqrt (2 * (M + 1 : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
              (((2 * M + 1 : ℕ) : ℂ) * chebyshevMode a (2 * M + 1) z +
                4 * ((2 * (M + 1 : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (M + 1 : ℕ) + 1) z +
                ((2 * (M + 1 : ℕ) + 3 : ℕ) : ℂ) * chebyshevMode a (2 * (M + 1 : ℕ) + 3) z) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.val_last, x']
    have hsplit_rhs :
        ∑ i : Fin (M + 2),
          (((quarticOddModeOp a (M + 1) *ᵥ x) i : ℝ) : ℂ) * chebyshevOddBasis a i z =
        (∑ i : Fin (M + 1),
            (((quarticOddModeOp a M *ᵥ x') i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
          ((a ^ 2 / 4 * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
              x (Fin.last (M + 1)) : ℝ) : ℂ) *
            chebyshevOddBasis a (Fin.last M) z +
          (((a ^ 2 / 4 * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) * x' (Fin.last M) +
              a ^ 2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) * x (Fin.last (M + 1)) : ℝ) : ℂ) *
            chebyshevOddBasis a (Fin.last (M + 1)) z) := by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin (M + 1),
          (quarticOddModeOp a (M + 1) *ᵥ x) i.castSucc =
            (quarticOddModeOp a M *ᵥ x') i +
              (if i = Fin.last M then
                (a ^ 2 / 4) * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
                  x (Fin.last (M + 1))
              else 0) := fun i ↦ by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp_rw [quarticOddModeOp_succ_castSucc, quarticOddModeOp_castSucc_last]
        rw [Matrix.mulVec, dotProduct]
        split_ifs <;> simp [x']
      have hlast : (quarticOddModeOp a (M + 1) *ᵥ x) (Fin.last (M + 1)) =
          a ^ 2 / 4 * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) * x' (Fin.last M) +
            a ^ 2 * (2 * ((M + 1 : ℕ) : ℝ) + 1) * x (Fin.last (M + 1)) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp_rw [quarticOddModeOp_last_castSucc]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          quarticOddModeOp_last]
        rfl
      have hsum_cast :
          ∑ i : Fin (M + 1),
              (((quarticOddModeOp a (M + 1) *ᵥ x) i.castSucc : ℝ) : ℂ) *
                chebyshevOddBasis a i.castSucc z =
            (∑ i : Fin (M + 1),
                (((quarticOddModeOp a M *ᵥ x') i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
              ((a ^ 2 / 4 * Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) *
                  x (Fin.last (M + 1)) : ℝ) : ℂ) *
                chebyshevOddBasis a (Fin.last M) z := by
        simp_rw [hcast, Fin.val_castSucc, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
        congr 1
        simp only [apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_last]
      rw [hsum_cast, hlast]
    have hx0_eq : x 0 = x' 0 := rfl
    rw [hsplit_lhs, hsplit_rhs, hx0_eq, ← add_assoc, ihx]
    have hsq1 : (Real.sqrt (2 * (M : ℝ) + 1) : ℂ) ^ 2 = (2 * (M : ℂ) + 1) := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hsq3 : (Real.sqrt (2 * (M : ℝ) + 3) : ℂ) ^ 2 = (2 * (M : ℂ) + 3) := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hmul_sq : Real.sqrt ((2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 3)) =
        Real.sqrt (2 * (M : ℝ) + 1) * Real.sqrt (2 * (M : ℝ) + 3) :=
      Real.sqrt_mul (by positivity) _
    simp only [chebyshevOddBasis_def, Fin.val_last, hmul_sq]
    rw [show 2 * (M + 1) + 1 = 2 * M + 3 by omega, show 2 * (M + 1) + 3 = 2 * M + 5 by omega]
    push_cast
    rw [show (2 * ((M : ℝ) + 1) + 1 : ℝ) = 2 * (M : ℝ) + 3 by ring]
    linear_combination
      -(((a : ℂ) ^ 2 / 4 * (x (Fin.last (M + 1)) : ℂ) * (Real.sqrt (2 * (M : ℝ) + 3) : ℂ) *
        chebyshevMode a (2 * M + 1) z) * hsq1) -
      ((a : ℂ) ^ 2 / 4 * (x' (Fin.last M) : ℂ) * (Real.sqrt (2 * (M : ℝ) + 1) : ℂ) *
        chebyshevMode a (2 * M + 3) z) * hsq3

/-- Exact wiring of `quarticOddModeOp a M` to the linearized quartic `Eq. (44)` PDE operator
(`mainNPB.tex:405`):
1. `Z^2 (∑ i, x_i ψ_i(Z)) → (a / 2) x_0` as `Z → ∞`, so the `Eq. (44)` counterterm is
   `δP(w) = (a / 2) x_0 * w`.
2. `-∂_z [Q(z) √(z^2 - a^2) (∑ i, x_i ψ_i(z)) - (a / 2) x_0 * z] = ∑ i, (H_M x)_i ψ_i(z) + leak`,
   where the boundary leak is `(a^2 / 4)(2M + 3) √(2M + 1) x_M chebyshevMode a (2M + 3) z`. -/
theorem hasDerivAt_quarticPde_chebyshevOddBasis {a : ℝ} (ha : 0 < a) (M : ℕ)
    (x : Fin (M + 1) → ℝ) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * ∑ i : Fin (M + 1), (x i : ℂ) * chebyshevOddBasis a i Z)
      (cobounded ℂ) (𝓝 (((a / 2 : ℝ) : ℂ) * (x 0 : ℂ))) ∧
    HasDerivAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        (∑ i : Fin (M + 1), (x i : ℂ) * chebyshevOddBasis a i w) -
        ((a / 2 : ℝ) : ℂ) * (x 0 : ℂ) * w)
      (-((∑ i : Fin (M + 1),
          (((quarticOddModeOp a M *ᵥ x) i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
        ((a ^ 2 / 4 * (2 * (M : ℝ) + 3) * Real.sqrt (2 * (M : ℝ) + 1) * x (Fin.last M) : ℝ) : ℂ) *
          chebyshevMode a (2 * M + 3) z)) z := by
  have hlim : Tendsto (fun Z : ℂ ↦
      Z ^ 2 * ∑ i : Fin (M + 1), (x i : ℂ) * chebyshevOddBasis a i Z)
      (cobounded ℂ) (𝓝 (((a / 2 : ℝ) : ℂ) * (x 0 : ℂ))) := by
    have h0 := (chebyshevOddBasis_zero_tendsto_sq_mul ha).const_mul (x 0 : ℂ)
    have hrest : Tendsto (fun Z : ℂ ↦
        ∑ i : Fin M, (x i.succ : ℂ) * (Z ^ 2 * chebyshevOddBasis a i.succ Z))
        (cobounded ℂ) (𝓝 0) :=
      tendsto_fin_sum_zero _ fun i ↦ by
        simpa [Fin.val_succ] using
          (chebyshevOddBasis_succ_tendsto_sq_mul ha (i : ℕ)).const_mul (x i.succ : ℂ)
    have htot := h0.add hrest
    rw [add_zero, mul_comm] at htot
    refine htot.congr' (Eventually.of_forall fun Z ↦ ?_)
    dsimp only
    conv_rhs => rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · simp only [Fin.val_zero]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hd0 := (hasDerivAt_quarticPde_chebyshevMode_one ha hz).const_mul (x 0 : ℂ)
  have hd_rest : HasDerivAt (fun w : ℂ ↦ ∑ j : Fin M,
      ((x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *
        (((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          chebyshevMode a (2 * (j.succ : ℕ) + 1) w))
      (∑ j : Fin M, ((x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *
        (-((a : ℂ) ^ 2 / 4) * (((2 * (j.succ : ℕ) + 1 - 2 : ℕ) : ℂ) *
            chebyshevMode a (2 * (j.succ : ℕ) + 1 - 2) z +
          4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
          ((2 * (j.succ : ℕ) + 1 + 2 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1 + 2) z)))
      z := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_quarticPde_chebyshevMode_ge_three ha
      (by simp only [Fin.val_succ]; omega) hz).const_mul _
  have hsum_deriv := hd0.fun_add hd_rest
  have hfunc_eq : (fun w : ℂ ↦
      (x 0 : ℂ) * (((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          chebyshevMode a 1 w - ((a / 2 : ℝ) : ℂ) * w) +
        ∑ j : Fin M, ((x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *
          (((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
            chebyshevMode a (2 * (j.succ : ℕ) + 1) w)) =
      fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        (∑ i : Fin (M + 1), (x i : ℂ) * chebyshevOddBasis a i w) -
        ((a / 2 : ℝ) : ℂ) * (x 0 : ℂ) * w := by
    ext w
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    simp only [Fin.val_zero, mul_zero, zero_add, chebyshevOddBasis_def, Nat.cast_zero,
      Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ (by ring :
      (x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
        (((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          chebyshevMode a (2 * (j.succ : ℕ) + 1) w) =
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        ((x j.succ : ℂ) * (((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
          chebyshevMode a (2 * (j.succ : ℕ) + 1) w)))]
    ring
  rw [hfunc_eq] at hsum_deriv
  have halg := quartic_odd_basis_algebra a z M x
  have hderiv_eq :
      (x 0 : ℂ) * (-(3 * (a : ℂ) ^ 2 / 4) * (chebyshevMode a 1 z + chebyshevMode a 3 z)) +
        ∑ j : Fin M, ((x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *
          (-((a : ℂ) ^ 2 / 4) * (((2 * (j.succ : ℕ) + 1 - 2 : ℕ) : ℂ) *
              chebyshevMode a (2 * (j.succ : ℕ) + 1 - 2) z +
            4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
            ((2 * (j.succ : ℕ) + 1 + 2 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1 + 2) z)) =
      -((∑ i : Fin (M + 1),
            (((quarticOddModeOp a M *ᵥ x) i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
          ((a ^ 2 / 4 * (2 * (M : ℝ) + 3) * Real.sqrt (2 * (M : ℝ) + 1) * x (Fin.last M) : ℝ) : ℂ) *
            chebyshevMode a (2 * M + 3) z) := by
    rw [← halg]
    have hsum_neg :
        ∑ j : Fin M, ((x j.succ : ℂ) * ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ)) *
          (-((a : ℂ) ^ 2 / 4) * (((2 * (j.succ : ℕ) + 1 - 2 : ℕ) : ℂ) *
              chebyshevMode a (2 * (j.succ : ℕ) + 1 - 2) z +
            4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
            ((2 * (j.succ : ℕ) + 1 + 2 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1 + 2) z)) =
        -∑ j : Fin M,
          ((a : ℂ) ^ 2 / 4) * (x j.succ : ℂ) *
            ((Real.sqrt (2 * (j.succ : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
              (((2 * (j : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j : ℕ) + 1) z +
                4 * ((2 * (j.succ : ℕ) + 1 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 1) z +
                ((2 * (j.succ : ℕ) + 3 : ℕ) : ℂ) * chebyshevMode a (2 * (j.succ : ℕ) + 3) z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * (j.succ : ℕ) + 1 - 2 = 2 * (j : ℕ) + 1 by simp [Fin.val_succ]; omega,
        show 2 * (j.succ : ℕ) + 1 + 2 = 2 * (j.succ : ℕ) + 3 by omega]
      ring
    rw [hsum_neg]
    ring
  exact ⟨hlim, hsum_deriv.congr_deriv hderiv_eq⟩

/-- End-to-end spectral and PDE refutation of the Section 5.2 quartic decay rate `a^2 √3`
(`Eqs. (67)–(73)`, `mainNPB.tex:589–642`): for every `0 < a` and `M ≥ 1`, there is a normalized
eigenmode `v` of `quarticOddModeOp a M` with eigenvalue `μ ∈ [a^2 / 2, (3 / 4) a^2)` (`< a^2 √3`)
such that:
1. `v 0 ≠ 0` (nonzero overlap with `ψ₀ = chebyshevMode a 1`, the unique mode carrying the
   nonzero `Z^{-2}` residue of `eqResolventCorr`);
2. `u_v(t, z) := e^{-μ t} ∑ i, v_i ψ_i(z)` satisfies the exact `Eq. (44)` linearized PDE with
   counterterm `δm₁(t) = (a / 2) v₀ e^{-μ t}` up to the single boundary truncation tail
   `chebyshevMode a (2M + 3) z` (`O(Z^{-(2M + 4)})`), decaying strictly slower than `e^{-a^2 √3 t}`.
-/
theorem quarticOddModeOp_linearizedPde_eigenmode_lt_decay {a : ℝ} (ha : 0 < a) {M : ℕ}
    (hM : 1 ≤ M) :
    let hH := quarticOddModeOp_isHermitian a M
    ∃ j : Fin (M + 1),
      let μ : ℝ := hH.eigenvalues j
      let v : Fin (M + 1) → ℝ := (hH.eigenvectorBasis j).ofLp
      a ^ 2 / 2 ≤ μ ∧
      μ < (3 / 4 : ℝ) * a ^ 2 ∧
      μ < a ^ 2 * Real.sqrt 3 ∧
      v 0 ≠ 0 ∧
      (∀ t : ℝ, ∀ {z : ℂ}, z ∉ Complex.ofReal '' Set.Icc (-a) a →
        let Γ_v : ℝ → ℂ → ℂ := fun s w ↦
          (Real.exp (-μ * s) : ℂ) * ∑ i : Fin (M + 1), (v i : ℂ) * chebyshevOddBasis a i w
        let PΓ_v : ℝ → ℂ → ℂ := fun s w ↦
          w * ((Real.exp (-μ * s) * ((a / 2) * v 0) : ℝ) : ℂ)
        linearizedResolventPdeResidual (quarticQ a) a PΓ_v Γ_v t z =
          ((Real.exp (-μ * t) * (a ^ 2 / 4 * (2 * (M : ℝ) + 3) * Real.sqrt (2 * (M : ℝ) + 1) *
            v (Fin.last M)) : ℝ) : ℂ) * chebyshevMode a (2 * M + 3) z) := by
  intro hH
  let e₀ : Fin (M + 1) → ℝ := Pi.single 0 1
  obtain ⟨hv_sq, hquad⟩ := unitary_eig_expand hH e₀
  set v_coord : Fin (M + 1) → ℝ := (star (hH.eigenvectorUnitary : Matrix _ _ ℝ)) *ᵥ e₀
  have hv_apply (j : Fin (M + 1)) : v_coord j = (hH.eigenvectorBasis j).ofLp 0 := by
    dsimp only [v_coord, e₀]
    rw [Matrix.mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have he0_dot : e₀ ⬝ᵥ e₀ = 1 := by
    simp only [dotProduct, e₀, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  rw [he0_dot] at hv_sq
  rw [quarticOddModeOp_rayleigh_e0] at hquad
  have h3_gt : (3 / 4 : ℝ) * a ^ 2 < a ^ 2 * Real.sqrt 3 := by
    have hrt : (3 / 4 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [sq_pos_of_pos ha]
  have hpos_ev : ∀ j : Fin (M + 1), a ^ 2 / 2 ≤ hH.eigenvalues j := fun j ↦ by
    have hlb := quarticOddModeOp_quadForm_lowerBound a M (hH.eigenvectorBasis j).ofLp
    have heig := hH.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heig
    have hnorm : (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 1 := by
      have hn : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one j
      have hn2 : ‖hH.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn2
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hn2
    rw [← heig, hnorm, mul_one] at hlb
    exact hlb
  have hex : ∃ j : Fin (M + 1),
      hH.eigenvalues j < (3 / 4 : ℝ) * a ^ 2 ∧ (hH.eigenvectorBasis j).ofLp 0 ≠ 0 := by
    by_contra! hforall
    have hge_term : ∀ j : Fin (M + 1),
        0 ≤ (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v_coord j ^ 2 := fun j ↦ by
      by_cases hlt : hH.eigenvalues j < (3 / 4 : ℝ) * a ^ 2
      · have hv0 : v_coord j = 0 := by rw [hv_apply]; exact hforall j hlt
        simp [hv0]
      · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hlt)) (sq_nonneg _)
    have hdiff_sum :
        ∑ j : Fin (M + 1), (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v_coord j ^ 2 = 0 := by
      calc ∑ j, (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v_coord j ^ 2
          = (∑ j, hH.eigenvalues j * v_coord j ^ 2) - (3 / 4 : ℝ) * a ^ 2 * ∑ j, v_coord j ^ 2 :=
              by simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        _ = 0 := by rw [← hquad, ← hv_sq]; ring
    have hzero_term : ∀ j, (hH.eigenvalues j - (3 / 4 : ℝ) * a ^ 2) * v_coord j ^ 2 = 0 :=
      fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hge_term k).mp hdiff_sum j
        (Finset.mem_univ j)
    have hdiag : Matrix.diagonal hH.eigenvalues *ᵥ v_coord = ((3 / 4 : ℝ) * a ^ 2) • v_coord := by
      ext j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      rcases mul_eq_zero.mp (hzero_term j) with hd | hv2
      · rw [sub_eq_zero.mp hd]
      · simp [sq_eq_zero_iff.mp hv2]
    set U : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := ↑hH.eigenvectorUnitary
    have hspec : quarticOddModeOp a M = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have he0_eig : (quarticOddModeOp a M) *ᵥ e₀ = ((3 / 4 : ℝ) * a ^ 2) • e₀ := by
      have hU_star : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      calc (quarticOddModeOp a M) *ᵥ e₀
          = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ v_coord) := by
              conv_lhs => rw [hspec]
              simp only [v_coord, Matrix.mulVec_mulVec]
              rw [Matrix.mul_assoc]
        _ = ((3 / 4 : ℝ) * a ^ 2) • (U *ᵥ v_coord) := by rw [hdiag, Matrix.mulVec_smul]
        _ = ((3 / 4 : ℝ) * a ^ 2) • e₀ := by
              dsimp only [v_coord]; rw [Matrix.mulVec_mulVec, hU_star, Matrix.one_mulVec]
    have h1_idx : (⟨1, by omega⟩ : Fin (M + 1)) ≠ 0 := by simp [Fin.ext_iff]
    have h1_eval := congrFun he0_eig ⟨1, by omega⟩
    have h_lhs : ((quarticOddModeOp a M) *ᵥ e₀) ⟨1, by omega⟩ =
        (a ^ 2 / 4) * Real.sqrt 3 := by
      rw [Matrix.mulVec, dotProduct]
      simp only [e₀, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [quarticOddModeOp, Matrix.of_apply, ite_eq_right h1_idx]
      simp only [Fin.val_zero]
      norm_num
    have h_rhs : (((3 / 4 : ℝ) * a ^ 2) • e₀) ⟨1, by omega⟩ = 0 := by
      simp [e₀, h1_idx]
    rw [h_lhs, h_rhs] at h1_eval
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [mul_pos (div_pos (sq_pos_of_pos ha) (by norm_num : (0 : ℝ) < 4)) hsqrt3_pos]
  obtain ⟨j, hj_lt, hj0⟩ := hex
  refine ⟨j, hpos_ev j, hj_lt, hj_lt.trans h3_gt, hj0, fun t {z} hz ↦ ?_⟩
  dsimp only
  set μ : ℝ := hH.eigenvalues j
  set v : Fin (M + 1) → ℝ := (hH.eigenvectorBasis j).ofLp
  set U : ℂ → ℂ := fun w ↦ ∑ i : Fin (M + 1), (v i : ℂ) * chebyshevOddBasis a i w
  have heig : quarticOddModeOp a M *ᵥ v = μ • v := by
    simpa [μ, v] using hH.mulVec_eigenvectorBasis j
  have hdt : HasDerivAt (fun s : ℝ ↦ (Real.exp (-μ * s) : ℂ) * U z)
      (((-μ * Real.exp (-μ * t) : ℝ) : ℂ) * U z) t := by
    have hre : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
      have hd := ((hasDerivAt_id' t).const_mul (-μ)).exp
      simpa [one_mul, mul_one] using hd.congr_deriv (mul_comm _ _)
    exact (hre.ofReal_comp).mul_const (U z)
  have hdx := (hasDerivAt_quarticPde_chebyshevOddBasis ha M v hz).2
  have hdx_scaled : HasDerivAt (fun w : ℂ ↦
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          ((Real.exp (-μ * t) : ℂ) * U w) -
        w * ((Real.exp (-μ * t) * ((a / 2) * v 0) : ℝ) : ℂ))
      ((Real.exp (-μ * t) : ℂ) *
        (-((∑ i : Fin (M + 1),
            (((quarticOddModeOp a M *ᵥ v) i : ℝ) : ℂ) * chebyshevOddBasis a i z) +
          ((a ^ 2 / 4 * (2 * (M : ℝ) + 3) * Real.sqrt (2 * (M : ℝ) + 1) *
            v (Fin.last M) : ℝ) : ℂ) * chebyshevMode a (2 * M + 3) z))) z := by
    refine (hdx.const_mul (Real.exp (-μ * t) : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [U]
    push_cast
    ring
  have hmul_sum : ∑ i : Fin (M + 1),
      (((quarticOddModeOp a M *ᵥ v) i : ℝ) : ℂ) * chebyshevOddBasis a i z =
      (μ : ℂ) * U z := by
    have hterm : ∀ i : Fin (M + 1),
        (((quarticOddModeOp a M *ᵥ v) i : ℝ) : ℂ) * chebyshevOddBasis a i z =
        (μ : ℂ) * ((v i : ℂ) * chebyshevOddBasis a i z) := fun i ↦ by
      rw [heig, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp only [U]
  rw [linearizedResolventPdeResidual_def, hdt.deriv, hdx_scaled.deriv, hmul_sum]
  push_cast
  ring

/-- Paper's Section 5.2 large-`t` quartic resolvent formula (`Eq. (68)`, `mainNPB.tex:595`). -/
noncomputable def sec52AsympQuarticResolvent (β N a t : ℝ) (χ χ' : ℂ) : ℂ :=
  let χ₁ : ℂ := (Real.log ((1 + Real.sqrt 3) / Real.sqrt 2) : ℂ) - (Real.pi / 2 : ℂ) * I
  3 * Complex.exp (-(a ^ 2 * Real.sqrt 3 * t : ℂ)) / ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ) *
    (Complex.sinh (χ + χ₁) ^ 2 * Complex.sinh χ * Complex.sinh χ' *
      Complex.sinh ((χ₁ + χ') / 2) ^ 2)⁻¹

/-- Paper's Section 5.2 large-`t` quartic density formula (`Eq. (72)`, `mainNPB.tex:633`). -/
noncomputable def sec52AsympQuarticDensityTrig (β N a t θ θ' : ℝ) : ℝ :=
  12 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) / (Real.pi ^ 2 * β * N ^ 2 * a ^ 2) /
    (Real.sin θ * Real.sin θ') *
    ((1 + 2 * Real.cos (2 * θ) + 2 * Real.cos (2 * θ') + 4 * Real.cos (2 * θ) * Real.cos (2 * θ') -
      Real.sqrt 6 * Real.cos θ * Real.sin θ * Real.cos θ' * (-5 + 2 * Real.cos θ' ^ 2)) /
      ((2 + Real.cos (2 * θ)) ^ 2 * (2 + Real.cos (2 * θ')) ^ 2))

theorem sec52AsympQuarticDensityTrig_def (β N a t θ θ' : ℝ) :
    sec52AsympQuarticDensityTrig β N a t θ θ' =
      12 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) / (Real.pi ^ 2 * β * N ^ 2 * a ^ 2) /
        (Real.sin θ * Real.sin θ') *
        ((1 + 2 * Real.cos (2 * θ) + 2 * Real.cos (2 * θ') +
            4 * Real.cos (2 * θ) * Real.cos (2 * θ') -
          Real.sqrt 6 * Real.cos θ * Real.sin θ * Real.cos θ' * (-5 + 2 * Real.cos θ' ^ 2)) /
          ((2 + Real.cos (2 * θ)) ^ 2 * (2 + Real.cos (2 * θ')) ^ 2)) := by
  rw [sec52AsympQuarticDensityTrig]

/-- Concrete asymmetry of `Eq. (72)` (`mainNPB.tex:633`) at `θ = π/6, θ' = π/3`
(`λ = a √3 / 2, λ' = a / 2`), for any `0 < β`, `0 < N`, `0 < a`, `t : ℝ`. -/
theorem sec52_asymp_eq72_asymm {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a) (t : ℝ) :
    sec52AsympQuarticDensityTrig β N a t (Real.pi / 6) (Real.pi / 3) ≠
      sec52AsympQuarticDensityTrig β N a t (Real.pi / 3) (Real.pi / 6) := by
  dsimp only [sec52AsympQuarticDensityTrig]
  let P : ℝ := 12 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) / (Real.pi ^ 2 * β * N ^ 2 * a ^ 2)
  have hpref : P ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') (by positivity)
  have h21 : Real.cos (2 * (Real.pi / 6)) = 1 / 2 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have h22 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three,
    h21, h22]
  intro heq
  dsimp only [P] at hpref
  have heq' :
      (12 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) / (Real.pi ^ 2 * β * N ^ 2 * a ^ 2)) *
      (((1 + 2 * (1 / 2) + 2 * -(1 / 2) + 4 * (1 / 2) * -(1 / 2) -
        Real.sqrt 6 * (Real.sqrt 3 / 2) * (1 / 2) * (1 / 2) * (-5 + 2 * (1 / 2) ^ 2)) /
        ((2 + 1 / 2) ^ 2 * (2 + -(1 / 2)) ^ 2)) / (1 / 2 * (Real.sqrt 3 / 2))) =
      (12 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) / (Real.pi ^ 2 * β * N ^ 2 * a ^ 2)) *
      (((1 + 2 * -(1 / 2) + 2 * (1 / 2) + 4 * -(1 / 2) * (1 / 2) -
        Real.sqrt 6 * (1 / 2) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) *
          (-5 + 2 * (Real.sqrt 3 / 2) ^ 2)) /
        ((2 + -(1 / 2)) ^ 2 * (2 + 1 / 2) ^ 2)) / (Real.sqrt 3 / 2 * (1 / 2))) := by
    linear_combination heq
  have hcan := mul_left_cancel₀ hpref heq'
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden1 : (1 / 2 : ℝ) * (Real.sqrt 3 / 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero h3pos.ne' (by norm_num))
  have hden2 : (2 + (1 / 2 : ℝ)) ^ 2 * (2 + -(1 / 2 : ℝ)) ^ 2 ≠ 0 := by norm_num
  rw [show Real.sqrt 3 / 2 * (1 / 2 : ℝ) = (1 / 2) * (Real.sqrt 3 / 2) by ring,
    show (2 + -(1 / 2 : ℝ)) ^ 2 * (2 + 1 / 2) ^ 2 =
      (2 + 1 / 2) ^ 2 * (2 + -(1 / 2)) ^ 2 by ring, div_div, div_div] at hcan
  have hnum := (div_eq_div_iff (mul_ne_zero hden2 hden1) (mul_ne_zero hden2 hden1)).mp hcan
  have hcan' : (1 + 2 * (1 / 2) + 2 * -(1 / 2) + 4 * (1 / 2) * -(1 / 2) -
      Real.sqrt 6 * (Real.sqrt 3 / 2) * (1 / 2) * (1 / 2) * (-5 + 2 * (1 / 2) ^ 2)) =
      (1 + 2 * -(1 / 2) + 2 * (1 / 2) + 4 * -(1 / 2) * (1 / 2) -
      Real.sqrt 6 * (1 / 2) * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) *
        (-5 + 2 * (Real.sqrt 3 / 2) ^ 2)) :=
    mul_right_cancel₀ (mul_ne_zero hden2 hden1) hnum
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
  have hdiff : Real.sqrt 6 * (3 * Real.sqrt 3 - 7) = 0 := by
    ring_nf at hcan' ⊢
    rw [hsq3, hsq3_4] at hcan'
    linear_combination (16 / 3) * hcan'
  rcases mul_eq_zero.mp hdiff with h0 | h1
  · exact (Real.sqrt_pos.mpr (by norm_num)).ne' h0
  · nlinarith [show Real.sqrt 3 < 7 / 3 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]

/-- Concrete asymmetry of `Eq. (68)` (`mainNPB.tex:595`) at `χ = log 2, χ' = log 3`. -/
theorem sec52_asymp_eq68_asymm {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a) (t : ℝ) :
    sec52AsympQuarticResolvent β N a t (Real.log 2 : ℂ) (Real.log 3 : ℂ) ≠
      sec52AsympQuarticResolvent β N a t (Real.log 3 : ℂ) (Real.log 2 : ℂ) := by
  dsimp only [sec52AsympQuarticResolvent]
  set χ₁ : ℂ := (Real.log ((1 + Real.sqrt 3) / Real.sqrt 2) : ℂ) - (Real.pi / 2 : ℂ) * I
  have hpref : 3 * Complex.exp (-(a ^ 2 * Real.sqrt 3 * t : ℂ)) /
      ((2 * β * N ^ 2 * a ^ 2 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) (ofReal_ne0_q (by positivity))
  have hexp1 : Complex.exp χ₁ = -I * (((1 + Real.sqrt 3) / Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [χ₁]
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (by positivity),
      show (Real.pi : ℂ) / 2 * I = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp; ring
  have h13 : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + Real.sqrt 3).ne'
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne0_q (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hexp_inv : Complex.exp (-χ₁) = I * ((Real.sqrt 2 / (1 + Real.sqrt 3) : ℝ) : ℂ) := by
    rw [Complex.exp_neg, hexp1]; push_cast; field_simp [h13, h2ne, I_ne_zero]; rw [I_sq]
  have hcosh_eq (w : ℂ) : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 := by
    linear_combination Complex.two_cosh w / 2
  have hsinh_eq (w : ℂ) : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 := by
    linear_combination Complex.two_sinh w / 2
  have hhalf_sq (w : ℂ) : Complex.sinh (w / 2) ^ 2 = (Complex.cosh w - 1) / 2 := by
    have h1 := Complex.cosh_two_mul (w / 2)
    have h2 := Complex.cosh_sq_sub_sinh_sq (w / 2)
    rw [show 2 * (w / 2) = w by ring] at h1
    linear_combination -(h1 + h2) / 2
  have hcosh1 : Complex.cosh χ₁ = -I / (Real.sqrt 2 : ℂ) := by
    rw [hcosh_eq, hexp1, hexp_inv]; push_cast; field_simp [h13, h2ne]
    ring_nf; rw [hsq2, hsq3]; ring
  have hsinh1 : Complex.sinh χ₁ = -I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)) := by
    rw [hsinh_eq, hexp1, hexp_inv]; push_cast; field_simp [h13, h2ne]
    ring_nf; rw [hsq2, hsq3]; ring
  have hc2 : Complex.cosh (Real.log 2 : ℂ) = 5 / 4 := by
    rw [hcosh_eq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hs2 : Complex.sinh (Real.log 2 : ℂ) = 3 / 4 := by
    rw [hsinh_eq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hc3 : Complex.cosh (Real.log 3 : ℂ) = 5 / 3 := by
    rw [hcosh_eq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hs3 : Complex.sinh (Real.log 3 : ℂ) = 4 / 3 := by
    rw [hsinh_eq, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  intro heq
  have hcan := inv_injective (mul_left_cancel₀ hpref heq)
  rw [Complex.sinh_add, Complex.sinh_add, hhalf_sq, hhalf_sq, Complex.cosh_add, Complex.cosh_add,
    hc2, hs2, hc3, hs3, hcosh1, hsinh1] at hcan
  have hd_diff : ((3 / 4 : ℂ) * (-I / (Real.sqrt 2 : ℂ)) +
        (5 / 4 : ℂ) * (-I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)))) ^ 2 * (3 / 4) * (4 / 3) *
        (((-I / (Real.sqrt 2 : ℂ)) * (5 / 3) +
          (-I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ))) * (4 / 3) - 1) / 2) -
      ((4 / 3 : ℂ) * (-I / (Real.sqrt 2 : ℂ)) +
        (5 / 3 : ℂ) * (-I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)))) ^ 2 * (4 / 3) * (3 / 4) *
        (((-I / (Real.sqrt 2 : ℂ)) * (5 / 4) +
          (-I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ))) * (3 / 4) - 1) / 2) =
      -((175 / 144 + 185 * Real.sqrt 3 / 288 : ℝ) : ℂ) -
        ((115 * Real.sqrt 2 / 144 + 217 * Real.sqrt 2 * Real.sqrt 3 / 576 : ℝ) : ℂ) * I := by
    push_cast
    field_simp [h2ne]
    ring_nf
    rw [show (Real.sqrt 2 : ℂ) ^ 3 = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) ^ 2 by ring,
      show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hsq2, hsq3, I_sq,
      show I ^ 3 = -I by rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring]
    ring
  have h0 : (-((175 / 144 + 185 * Real.sqrt 3 / 288 : ℝ) : ℂ) -
      ((115 * Real.sqrt 2 / 144 + 217 * Real.sqrt 2 * Real.sqrt 3 / 576 : ℝ) : ℂ) * I) = 0 := by
    rw [← hd_diff, sub_eq_zero]
    exact hcan
  have hre := congrArg Complex.re h0
  simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, zero_re] at hre
  have hpos : 0 < 175 / 144 + 185 * Real.sqrt 3 / 288 := by positivity
  linarith

end Papers.arxiv_2511_05727

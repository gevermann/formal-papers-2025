module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09603.JaffardSpace

import Mathlib.Analysis.PSeries

/-!
# Counterexample to the Printed Weight Inequality for Weighted Jaffard Operators

This module constructs an explicit counterexample on genuine canonical carriers under standard
Lean axioms showing that the printed weight inequality $m(x + y) \le C m(y) \nu_r(y)$ does not
imply boundedness (or even well-definedness into $\ell^p_m(X; \mathcal{H})$) of Jaffard-class
matrices on dimension $d = 1$, $X = \mathbb{Z} \subseteq \mathbb{R}^1$ (`intLattice 1`),
$\mathcal{H} = \mathbb{C}$, $r = 3 \ge 0$, and $s = 5 > d + r$ ($\frac{d}{s - r} = \frac{1}{2}$).

## Main declarations

* **Oscillating weight satisfying the printed inequality**:
  - `errataOscillatingWeight`, `errataOscillatingWeight_of_even`,
    `errataOscillatingWeight_of_not_even`, `errataOscillatingWeight_pos`,
    `errataOscillatingWeight_nonneg`: strictly positive weight equal to $1$ on even integers and
    $\nu_3(x)^{-1} = (1 + \|x\|)^{-3}$ elsewhere.
  - `errataOscillatingWeight_printed_bound`, `not_isModerateWeight_errataOscillatingWeight`:
    verification of $m(x + y) \le 1 \cdot m(y) \nu_3(y)$ everywhere together with failure of
    `IsModerateWeight 3`.
* **Unit-shift Jaffard matrix and unboundedness / non-membership refutations**:
  - `errataShiftJaffard`, `errataShiftJaffard_apply_of_eq`, `errataShiftJaffard_apply_of_ne`,
    `summable_norm_errataShiftJaffard_apply`, `summable_errataShiftJaffard_apply`: unit-shift
    operator matrix in `JaffardSpace (intLattice 1) ℂ 5` with unconditionally summable rows.
  - `exists_single_norm_errataShiftJaffard_eq_one`, `not_exists_norm_errataShiftJaffard_le`,
    `not_exists_clm_errataShiftJaffard`: unbounded norm ratios on single-coordinate vectors for
    all $0 < p \le \infty$, ruling out any bounded linear operator realization for $1 \le p \le
    \infty$.
  - `errataUnboundedSeq`, `errataUnboundedSeq_odd_apply`,
    `not_memℓp_errataShiftJaffard_errataUnboundedSeq`,
    `not_prop_bounded_on_weightedLp_of_printed_hypothesis`: explicit input in
    $\ell^p_m(\mathbb{Z}; \mathbb{C})$ whose shifted output leaves $\ell^p_m(\mathbb{Z};
    \mathbb{C})$ for every $\frac{1}{2} < p \le \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 2.1, Proposition 2.3 (`lines 176–189`): refutes the printed weight
  condition $m(x + y) \le C m(y) \nu_r(y)$ (`line 177`) in favor of the $\nu_r$-moderate weight
  condition $m(x + y) \le C m(y) \nu_r(x)$ (`IsModerateWeight`) applied in `line 185`.
  See `README.md#formalization-notes` for the full discrepancy note regarding `main.tex:177`.
-/

public section

namespace Papers.arxiv_2501_09603

open scoped ENNReal BigOperators

/-! ### Section 1: One-dimensional lattice and norm helpers -/

private def realVec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma euclidean_fin_one_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) :
    x = y := by
  ext i; fin_cases i; exact h

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private def intPoint (z : ℤ) : intLattice 1 :=
  ⟨realVec1 (z : ℝ), by rw [intLattice_def]; exact ⟨fun _ ↦ z, rfl⟩⟩

private lemma intPoint_coord (z : ℤ) : (intPoint z).1 0 = (z : ℝ) := rfl

private lemma intPoint_injective : Function.Injective intPoint := fun _ _ h ↦
  Int.cast_injective (congr_arg (fun k : intLattice 1 ↦ k.1 0) h)

private lemma sub_realVec1_mem_intLattice {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ intLattice 1) : v - realVec1 1 ∈ intLattice 1 := by
  rw [intLattice_def] at hv ⊢
  rcases hv with ⟨m, hm⟩
  exact ⟨fun i ↦ m i - 1, by ext i; simp [← hm, realVec1, Int.cast_sub]⟩

private def predLattice (k : intLattice 1) : intLattice 1 :=
  ⟨k.1 - realVec1 1, sub_realVec1_mem_intLattice k.2⟩

private lemma predLattice_coord (k : intLattice 1) : (predLattice k).1 0 = k.1 0 - 1 := by
  simp [predLattice, realVec1]

private lemma eq_predLattice_iff (k l : intLattice 1) :
    k.1 0 = l.1 0 + 1 ↔ l = predLattice k :=
  ⟨fun h ↦ Subtype.ext (euclidean_fin_one_ext (by rw [predLattice_coord]; linarith)),
   by rintro rfl; rw [predLattice_coord]; ring⟩

private lemma odd_not_even (z : ℤ) : ¬ ∃ m : ℤ, (2 * z - 1 : ℝ) = 2 * (m : ℝ) := by
  rintro ⟨m, hm⟩
  have hz : 2 * z - 1 = 2 * m := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-! ### Section 2: Oscillating weight satisfying the printed inequality -/

/-- Strictly positive oscillating weight on `ℝ¹` equal to `1` at even integers and
`(polyWeight 3 x)⁻¹ = (1 + ‖x‖)^(-3)` elsewhere. -/
noncomputable def errataOscillatingWeight (x : EuclideanSpace ℝ (Fin 1)) : ℝ := by
  classical
  exact if ∃ n : ℤ, x 0 = 2 * (n : ℝ) then 1 else (polyWeight 3 x)⁻¹

/-- At points whose coordinate is an even integer `2n`, `errataOscillatingWeight` equals `1`. -/
theorem errataOscillatingWeight_of_even {x : EuclideanSpace ℝ (Fin 1)}
    (h : ∃ n : ℤ, x 0 = 2 * (n : ℝ)) : errataOscillatingWeight x = 1 := by
  dsimp [errataOscillatingWeight]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- Away from even integers, `errataOscillatingWeight x` equals `(polyWeight 3 x)⁻¹`. -/
theorem errataOscillatingWeight_of_not_even {x : EuclideanSpace ℝ (Fin 1)}
    (h : ¬ ∃ n : ℤ, x 0 = 2 * (n : ℝ)) : errataOscillatingWeight x = (polyWeight 3 x)⁻¹ := by
  dsimp [errataOscillatingWeight]
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- `errataOscillatingWeight` is strictly positive everywhere on `ℝ¹`. -/
theorem errataOscillatingWeight_pos (x : EuclideanSpace ℝ (Fin 1)) :
    0 < errataOscillatingWeight x := by
  by_cases h : ∃ n : ℤ, x 0 = 2 * (n : ℝ)
  · rw [errataOscillatingWeight_of_even h]; exact zero_lt_one
  · rw [errataOscillatingWeight_of_not_even h]; exact inv_pos.mpr (polyWeight_pos 3 x)

/-- `errataOscillatingWeight` is nonnegative everywhere on `ℝ¹`. -/
theorem errataOscillatingWeight_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ errataOscillatingWeight x :=
  (errataOscillatingWeight_pos x).le

/-- `errataOscillatingWeight` satisfies the printed weight inequality
`m(x + y) ≤ C * m(y) * ν_3(y)` for all `x, y ∈ ℝ¹` with constant `C = 1 > 0`. -/
theorem errataOscillatingWeight_printed_bound (x y : EuclideanSpace ℝ (Fin 1)) :
    errataOscillatingWeight (x + y) ≤ 1 * errataOscillatingWeight y * polyWeight 3 y := by
  have hle : errataOscillatingWeight (x + y) ≤ 1 := by
    by_cases hx : ∃ n : ℤ, (x + y) 0 = 2 * (n : ℝ)
    · rw [errataOscillatingWeight_of_even hx]
    · rw [errataOscillatingWeight_of_not_even hx]
      exact inv_le_one_of_one_le₀ (one_le_polyWeight (by norm_num) (x + y))
  have hge : 1 ≤ errataOscillatingWeight y * polyWeight 3 y := by
    by_cases hy : ∃ n : ℤ, y 0 = 2 * (n : ℝ)
    · rw [errataOscillatingWeight_of_even hy, one_mul]
      exact one_le_polyWeight (by norm_num) y
    · rw [errataOscillatingWeight_of_not_even hy, inv_mul_cancel₀ (polyWeight_pos 3 y).ne']
  simpa only [one_mul] using hle.trans hge

private lemma errataOscillatingWeight_even (n : ℤ) :
    errataOscillatingWeight (intPoint (2 * n)).1 = 1 :=
  errataOscillatingWeight_of_even ⟨n, by simp [intPoint_coord]⟩

private lemma errataOscillatingWeight_odd_nat {n : ℕ} (hn : 1 ≤ n) :
    errataOscillatingWeight (intPoint (2 * (n : ℤ) - 1)).1 = (2 * (n : ℝ)) ^ (-3 : ℝ) := by
  have hcoord : (intPoint (2 * (n : ℤ) - 1)).1 0 = 2 * (n : ℝ) - 1 := by simp [intPoint_coord]
  rw [errataOscillatingWeight_of_not_even (fun h ↦ odd_not_even (n : ℤ) (hcoord ▸ h)),
    inv_polyWeight, norm_fin_one, hcoord,
    abs_of_nonneg (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])]
  ring_nf

/-- `errataOscillatingWeight` is not `ν_3`-moderate, separating the printed weight inequality
from `IsModerateWeight 3`. -/
theorem not_isModerateWeight_errataOscillatingWeight :
    ¬ IsModerateWeight 3 errataOscillatingWeight := by
  rw [isModerateWeight_iff]
  rintro ⟨C, _, hC⟩
  let n : ℕ := ⌈C⌉₊ + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_gt : C < (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil C]
  let x : EuclideanSpace ℝ (Fin 1) := realVec1 1
  let y : EuclideanSpace ℝ (Fin 1) := (intPoint (2 * (n : ℤ) - 1)).1
  have hxy : x + y = (intPoint (2 * (n : ℤ))).1 := by
    apply euclidean_fin_one_ext
    simp only [x, y, PiLp.add_apply, realVec1, intPoint_coord, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
    ring
  have hpx : polyWeight 3 x = 8 := by rw [polyWeight_def, norm_fin_one]; norm_num [x, realVec1]
  have hmy : errataOscillatingWeight y = (8 * (n : ℝ) ^ (3 : ℕ))⁻¹ := by
    rw [errataOscillatingWeight_odd_nat hn1, Real.rpow_neg (by positivity),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  have hle := hC x y
  rw [hxy, errataOscillatingWeight_even, hmy, hpx] at hle
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by nlinarith
  have hmul : 1 * (8 * (n : ℝ) ^ (3 : ℕ)) ≤
      (C * (8 * (n : ℝ) ^ (3 : ℕ))⁻¹ * 8) * (8 * (n : ℝ) ^ (3 : ℕ)) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  have hne : (8 * (n : ℝ) ^ (3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsimp : (C * (8 * (n : ℝ) ^ (3 : ℕ))⁻¹ * 8) * (8 * (n : ℝ) ^ (3 : ℕ)) = 8 * C := by
    field_simp [hne]
  linarith

/-! ### Section 3: Unit-shift Jaffard matrix and single-coordinate norm blow-up -/

private noncomputable def errataShiftEntry (k l : intLattice 1) : ℂ →L[ℂ] ℂ := by
  classical
  exact if k.1 0 = l.1 0 + 1 then ContinuousLinearMap.id ℂ ℂ else 0

private lemma errataShiftEntry_bound (k l : intLattice 1) :
    ‖errataShiftEntry k l‖ * polyWeight 5 (k.1 - l.1) ≤ (2 : ℝ) ^ (5 : ℝ) := by
  dsimp [errataShiftEntry]
  split_ifs with h
  · have hpw : polyWeight 5 (k.1 - l.1) = (2 : ℝ) ^ (5 : ℝ) := by
      rw [polyWeight_def, norm_fin_one, PiLp.sub_apply, h]; norm_num
    rw [hpw]
    exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.norm_id_le
  · rw [norm_zero, zero_mul]; positivity

/-- Unit-shift operator matrix on `intLattice 1` belonging to `JaffardSpace (intLattice 1) ℂ 5`,
with entry `ContinuousLinearMap.id ℂ ℂ` when `k = l + 1` and `0` otherwise. -/
noncomputable def errataShiftJaffard : JaffardSpace (intLattice 1) ℂ 5 :=
  JaffardSpace.ofBound errataShiftEntry errataShiftEntry_bound

/-- When `k.1 0 = l.1 0 + 1`, `errataShiftJaffard k l` is the identity operator on `ℂ`. -/
theorem errataShiftJaffard_apply_of_eq {k l : intLattice 1} (h : k.1 0 = l.1 0 + 1) :
    errataShiftJaffard k l = ContinuousLinearMap.id ℂ ℂ := by
  rw [show errataShiftJaffard k l = errataShiftEntry k l from
    JaffardSpace.ofBound_apply errataShiftEntry errataShiftEntry_bound k l]
  dsimp [errataShiftEntry]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- When `k.1 0 ≠ l.1 0 + 1`, `errataShiftJaffard k l` is `0`. -/
theorem errataShiftJaffard_apply_of_ne {k l : intLattice 1} (h : k.1 0 ≠ l.1 0 + 1) :
    errataShiftJaffard k l = 0 := by
  rw [show errataShiftJaffard k l = errataShiftEntry k l from
    JaffardSpace.ofBound_apply errataShiftEntry errataShiftEntry_bound k l]
  dsimp [errataShiftEntry]
  split_ifs with h'
  · exact absurd h' h
  · rfl

private lemma errataShiftJaffard_apply_pred (f : intLattice 1 → ℂ) (k : intLattice 1) :
    errataShiftJaffard k (predLattice k) (f (predLattice k)) = f (predLattice k) := by
  rw [errataShiftJaffard_apply_of_eq ((eq_predLattice_iff k (predLattice k)).mpr rfl)]
  rfl

private lemma errataShiftJaffard_apply_ne_pred (f : intLattice 1 → ℂ) {k l : intLattice 1}
    (hl : l ≠ predLattice k) : errataShiftJaffard k l (f l) = 0 := by
  rw [errataShiftJaffard_apply_of_ne (mt (eq_predLattice_iff k l).mp hl)]
  rfl

/-- For every sequence `f : intLattice 1 → ℂ` and index `k : intLattice 1`, the row norms
`l ↦ ‖errataShiftJaffard k l (f l)‖` are unconditionally summable. -/
theorem summable_norm_errataShiftJaffard_apply (f : intLattice 1 → ℂ) (k : intLattice 1) :
    Summable fun l : intLattice 1 ↦ ‖errataShiftJaffard k l (f l)‖ :=
  summable_of_ne_finset_zero (s := {predLattice k}) fun l hl ↦ by
    rw [Finset.mem_singleton] at hl
    rw [errataShiftJaffard_apply_ne_pred f hl, norm_zero]

/-- For every sequence `f : intLattice 1 → ℂ` and index `k : intLattice 1`, the row series
`l ↦ errataShiftJaffard k l (f l)` is unconditionally summable. -/
theorem summable_errataShiftJaffard_apply (f : intLattice 1 → ℂ) (k : intLattice 1) :
    Summable fun l : intLattice 1 ↦ errataShiftJaffard k l (f l) :=
  (summable_norm_errataShiftJaffard_apply f k).of_norm

private lemma tsum_errataShiftJaffard_apply (f : intLattice 1 → ℂ) (k : intLattice 1) :
    (∑' l : intLattice 1, errataShiftJaffard k l (f l)) = f (predLattice k) := by
  rw [tsum_eq_single (predLattice k) fun l hl ↦ errataShiftJaffard_apply_ne_pred f hl,
    errataShiftJaffard_apply_pred]

/-- For every `0 < p ≤ ∞` and `n ≥ 1`, there exists a single-coordinate vector `g` in
`WeightedLp p (fun k : intLattice 1 ↦ errataOscillatingWeight k.1) ... ℂ` with
`‖g‖ = (2 * (n : ℝ)) ^ (-3 : ℝ)` whose row-by-row image under `errataShiftJaffard` also belongs
to `WeightedLp p` and has norm `1`. -/
theorem exists_single_norm_errataShiftJaffard_eq_one {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ (g : SequenceSpace.WeightedLp p
        (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
        (fun k ↦ errataOscillatingWeight_pos k.1) ℂ)
      (hmem : Memℓp (fun k : intLattice 1 ↦
        errataOscillatingWeight k.1 * ‖∑' l : intLattice 1, errataShiftJaffard k l (g l)‖) p),
      ‖g‖ = (2 * (n : ℝ)) ^ (-3 : ℝ) ∧
      ‖SequenceSpace.WeightedLp.ofMemℓp
        (hw := fun k : intLattice 1 ↦ errataOscillatingWeight_pos k.1)
        (fun k : intLattice 1 ↦ ∑' l : intLattice 1, errataShiftJaffard k l (g l))
        hmem‖ = 1 := by
  classical
  let l₀ : intLattice 1 := intPoint (2 * (n : ℤ) - 1)
  let k₀ : intLattice 1 := intPoint (2 * (n : ℤ))
  let g : SequenceSpace.WeightedLp p (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
      (fun k ↦ errataOscillatingWeight_pos k.1) ℂ := SequenceSpace.WeightedLp.single p l₀ 1
  let h₀ : SequenceSpace.WeightedLp p (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
      (fun k ↦ errataOscillatingWeight_pos k.1) ℂ := SequenceSpace.WeightedLp.single p k₀ 1
  have hpred_iff : ∀ k : intLattice 1, predLattice k = l₀ ↔ k = k₀ := fun k ↦ by
    refine ⟨fun hk ↦ Subtype.ext (euclidean_fin_one_ext ?_), ?_⟩
    · have hc : (predLattice k).1 0 = l₀.1 0 := congr_arg (fun u : intLattice 1 ↦ u.1 0) hk
      rw [predLattice_coord] at hc
      simp only [l₀, k₀, intPoint_coord, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one] at hc ⊢
      linarith
    · rintro rfl
      refine Subtype.ext (euclidean_fin_one_ext ?_)
      rw [predLattice_coord]
      simp [l₀, k₀, intPoint_coord]
  have hout_eq : ∀ k : intLattice 1,
      (∑' l : intLattice 1, errataShiftJaffard k l (g l)) = h₀ k := fun k ↦ by
    rw [tsum_errataShiftJaffard_apply]
    by_cases hk : k = k₀
    · subst hk
      rw [(hpred_iff k₀).mpr rfl]
      dsimp only [g, h₀]
      rw [SequenceSpace.WeightedLp.single_apply_self,
        SequenceSpace.WeightedLp.single_apply_self]
    · dsimp only [g, h₀]
      rw [SequenceSpace.WeightedLp.single_apply_ne l₀ (1 : ℂ) (mt (hpred_iff k).mp hk),
        SequenceSpace.WeightedLp.single_apply_ne k₀ (1 : ℂ) hk]
  have hmem : Memℓp (fun k : intLattice 1 ↦
      errataOscillatingWeight k.1 * ‖∑' l : intLattice 1, errataShiftJaffard k l (g l)‖) p := by
    simp_rw [hout_eq]
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memℓp_infty ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (errataOscillatingWeight_nonneg k.1) (norm_nonneg _))]
      by_cases hk : k = k₀
      · subst hk; dsimp only [h₀]
        rw [SequenceSpace.WeightedLp.single_apply_self, norm_one, mul_one,
          errataOscillatingWeight_even]
      · dsimp only [h₀]
        rw [SequenceSpace.WeightedLp.single_apply_ne k₀ (1 : ℂ) hk, norm_zero, mul_zero]
        exact zero_le_one
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      refine (memℓp_gen_iff hp_pos).mpr <| summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      dsimp only [h₀]
      rw [SequenceSpace.WeightedLp.single_apply_ne k₀ (1 : ℂ) hk,
        norm_zero, mul_zero, norm_zero, Real.zero_rpow hp_pos.ne']
  have hg_norm : ‖g‖ = (2 * (n : ℝ)) ^ (-3 : ℝ) := by
    rw [SequenceSpace.WeightedLp.norm_single hp l₀ (1 : ℂ), norm_one, mul_one]
    exact errataOscillatingWeight_odd_nat hn
  have hh_eq : SequenceSpace.WeightedLp.ofMemℓp
      (hw := fun k : intLattice 1 ↦ errataOscillatingWeight_pos k.1)
      (fun k : intLattice 1 ↦ ∑' l : intLattice 1, errataShiftJaffard k l (g l)) hmem = h₀ := by
    ext k; rw [SequenceSpace.WeightedLp.ofMemℓp_apply, hout_eq k]
  have hh_norm : ‖h₀‖ = 1 := by
    rw [SequenceSpace.WeightedLp.norm_single hp k₀ (1 : ℂ), norm_one, mul_one]
    exact errataOscillatingWeight_even (n : ℤ)
  exact ⟨g, hmem, hg_norm, by rw [hh_eq, hh_norm]⟩

/-- For every `0 < p ≤ ∞`, no constant `K` can bound the `WeightedLp p` norm of the row-by-row
action of `errataShiftJaffard`, even on inputs whose image belongs to `WeightedLp p`. -/
theorem not_exists_norm_errataShiftJaffard_le {p : ℝ≥0∞} (hp : 0 < p) :
    ¬ ∃ K : ℝ, ∀ (g : SequenceSpace.WeightedLp p
        (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
        (fun k ↦ errataOscillatingWeight_pos k.1) ℂ)
      (hmem : Memℓp (fun k : intLattice 1 ↦
        errataOscillatingWeight k.1 * ‖∑' l : intLattice 1, errataShiftJaffard k l (g l)‖) p),
      ‖SequenceSpace.WeightedLp.ofMemℓp
        (hw := fun k : intLattice 1 ↦ errataOscillatingWeight_pos k.1)
        (fun k : intLattice 1 ↦ ∑' l : intLattice 1, errataShiftJaffard k l (g l)) hmem‖ ≤
        K * ‖g‖ := by
  rintro ⟨K, hK⟩
  let n : ℕ := ⌈max K 0⌉₊ + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨g, hmem, hg_norm, hh_norm⟩ := exists_single_norm_errataShiftJaffard_eq_one hp hn1
  have hle := hK g hmem
  rw [hh_norm, hg_norm] at hle
  have hmul : 1 * (2 * (n : ℝ)) ^ (3 : ℝ) ≤
      (K * (2 * (n : ℝ)) ^ (-3 : ℝ)) * (2 * (n : ℝ)) ^ (3 : ℝ) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  have hcancel : (K * (2 * (n : ℝ)) ^ (-3 : ℝ)) * (2 * (n : ℝ)) ^ (3 : ℝ) = K := by
    rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * (n : ℝ))]; norm_num
  have hp3 : (2 * (n : ℝ)) ^ (3 : ℝ) = 8 * (n : ℝ) ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [one_mul, hcancel, hp3] at hmul
  have hK_lt_n : K < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left K 0) (by dsimp [n]; push_cast; linarith [Nat.le_ceil (max K 0)])
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by nlinarith
  linarith

/-- For every `1 ≤ p ≤ ∞`, there is no continuous linear operator on
`WeightedLp p (fun k : intLattice 1 ↦ errataOscillatingWeight k.1) ... ℂ` representing the
matrix-vector product with `errataShiftJaffard`. -/
theorem not_exists_clm_errataShiftJaffard (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ T :
        SequenceSpace.WeightedLp p
          (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
          (fun k ↦ errataOscillatingWeight_pos k.1) ℂ →L[ℂ]
        SequenceSpace.WeightedLp p
          (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
          (fun k ↦ errataOscillatingWeight_pos k.1) ℂ,
      ∀ g k, T g k = ∑' l : intLattice 1, errataShiftJaffard k l (g l) := by
  rintro ⟨T, hT⟩
  apply not_exists_norm_errataShiftJaffard_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  refine ⟨‖T‖, fun g hmem ↦ ?_⟩
  have heq : SequenceSpace.WeightedLp.ofMemℓp
      (hw := fun k : intLattice 1 ↦ errataOscillatingWeight_pos k.1)
      (fun k : intLattice 1 ↦ ∑' l : intLattice 1, errataShiftJaffard k l (g l))
      hmem = T g := by
    ext k; rw [SequenceSpace.WeightedLp.ofMemℓp_apply, hT g k]
  rw [heq]
  exact T.le_opNorm g

/-! ### Section 4: Explicit input whose shifted image leaves weighted `ℓ^p` -/

private noncomputable def errataUnboundedRaw (l : intLattice 1) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ l.1 0 = 2 * (n : ℝ) - 1 then (h.choose : ℂ) else 0

private lemma errataUnboundedRaw_odd {n : ℕ} (hn : 1 ≤ n) :
    errataUnboundedRaw (intPoint (2 * (n : ℤ) - 1)) = (n : ℂ) := by
  dsimp [errataUnboundedRaw]
  split_ifs with hex
  · let m : ℕ := hex.choose
    have hm : (intPoint (2 * (n : ℤ) - 1)).1 0 = 2 * (m : ℝ) - 1 := hex.choose_spec.2
    simp only [intPoint_coord, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_one] at hm
    have hmn : m = n := Nat.cast_injective (R := ℝ) (by linarith)
    exact congr_arg Nat.cast hmn
  · exact absurd ⟨n, hn, by simp [intPoint_coord]⟩ hex

private lemma memℓp_errataUnboundedRaw {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < p) :
    Memℓp (fun l : intLattice 1 ↦ errataOscillatingWeight l.1 * ‖errataUnboundedRaw l‖) p := by
  let idx : ℕ → intLattice 1 := fun n ↦ intPoint (2 * (n : ℤ) - 1)
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    have hz := intPoint_injective hab; omega
  have hzero_outside : ∀ l : intLattice 1, l ∉ Set.range idx → errataUnboundedRaw l = 0 := by
    intro l hl
    dsimp [errataUnboundedRaw]
    split_ifs with hex
    · obtain ⟨n, _, hn⟩ := hex
      refine absurd ⟨n, Subtype.ext (euclidean_fin_one_ext ?_)⟩ hl
      simp [idx, intPoint_coord, hn]
    · rfl
  have hval_pos : ∀ {n : ℕ}, 1 ≤ n →
      errataOscillatingWeight (idx n).1 * ‖errataUnboundedRaw (idx n)‖ =
        (1 / 8 : ℝ) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro n hn
    rw [errataOscillatingWeight_odd_nat hn, errataUnboundedRaw_odd hn, Complex.norm_natCast,
      Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]; ring
  have hval_zero : errataOscillatingWeight (idx 0).1 * ‖errataUnboundedRaw (idx 0)‖ = 0 := by
    have h0 : errataUnboundedRaw (idx 0) = 0 := by
      dsimp [errataUnboundedRaw]
      split_ifs with hex
      · obtain ⟨m, hm1, hm⟩ := hex
        simp only [idx, intPoint_coord] at hm; push_cast at hm
        linarith [Nat.one_le_cast (α := ℝ).mpr hm1]
      · rfl
    simp [h0]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨1 / 8, ?_⟩
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (errataOscillatingWeight_nonneg l.1) (norm_nonneg _))]
    by_cases hl : l ∈ Set.range idx
    · rcases hl with ⟨n, rfl⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hval_zero]; norm_num
      · rw [hval_pos hn]
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have hinv : ((n : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        linarith
    · simp [hzero_outside l hl]
  · have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hp_gt : (1 / 2 : ℝ) < p.toReal := by
      have hlt : ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < ENNReal.ofReal p.toReal := by
        rwa [ENNReal.ofReal_toReal hp_top]
      have hlt' := (ENNReal.ofReal_lt_ofReal_iff hp_pos).mp hlt
      norm_num at hlt'; exact hlt'
    refine (memℓp_gen_iff hp_pos).mpr ?_
    let F : intLattice 1 → ℝ := fun l ↦
      ‖errataOscillatingWeight l.1 * ‖errataUnboundedRaw l‖‖ ^ p.toReal
    rw [← hidx_inj.summable_iff (f := F) fun l hl ↦ by
      simp [F, hzero_outside l hl, Real.zero_rpow hp_pos.ne']]
    have hpseries : Summable fun n : ℕ ↦
        ((1 / 8 : ℝ) ^ p.toReal) * ((n : ℝ) ^ (2 * p.toReal))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left ((1 / 8 : ℝ) ^ p.toReal)
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦ ?_) hpseries
    change ‖errataOscillatingWeight (idx n).1 * ‖errataUnboundedRaw (idx n)‖‖ ^ p.toReal ≤
      (1 / 8 : ℝ) ^ p.toReal * ((n : ℝ) ^ (2 * p.toReal))⁻¹
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hval_zero, norm_zero, Real.zero_rpow hp_pos.ne']; positivity
    · have hnn : 0 ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by positivity
      rw [hval_pos hn, Real.norm_of_nonneg hnn, Real.mul_rpow (by norm_num) (by positivity),
        Real.inv_rpow (by positivity),
        show ((n : ℝ) ^ (2 : ℕ)) = (n : ℝ) ^ (2 : ℝ) by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_mul (Nat.cast_nonneg n)]

/-- Explicit sequence in
`WeightedLp p (fun k : intLattice 1 ↦ errataOscillatingWeight k.1) ... ℂ` for any
`1 / 2 < p ≤ ∞`, taking value `(n : ℂ)` at `2n - 1` (`n ≥ 1`) and `0` elsewhere. -/
noncomputable def errataUnboundedSeq {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < p) :
    SequenceSpace.WeightedLp p
      (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
      (fun k ↦ errataOscillatingWeight_pos k.1) ℂ :=
  SequenceSpace.WeightedLp.ofMemℓp errataUnboundedRaw (memℓp_errataUnboundedRaw hp)

/-- Coordinate evaluation of `errataUnboundedSeq` at positive odd lattice points `2n - 1`
(`n ≥ 1`) equals `(n : ℂ)`. -/
theorem errataUnboundedSeq_odd_apply {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < p) {n : ℕ} (hn : 1 ≤ n)
    (l : intLattice 1) (hl : l.1 0 = 2 * (n : ℝ) - 1) :
    errataUnboundedSeq hp l = (n : ℂ) := by
  have hl_eq : l = intPoint (2 * (n : ℤ) - 1) :=
    Subtype.ext (euclidean_fin_one_ext (by simp [intPoint_coord, hl]))
  rw [hl_eq, errataUnboundedSeq, SequenceSpace.WeightedLp.ofMemℓp_apply,
    errataUnboundedRaw_odd hn]

/-- For every `p : ℝ≥0∞` with `1 / 2 < p ≤ ∞`, the coordinatewise shifted output of
`errataUnboundedSeq hp` under `errataShiftJaffard` fails to belong to weighted `ℓ^p`. -/
theorem not_memℓp_errataShiftJaffard_errataUnboundedSeq {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < p) :
    ¬ Memℓp (fun k : intLattice 1 ↦
      errataOscillatingWeight k.1 *
        ‖∑' l : intLattice 1, errataShiftJaffard k l (errataUnboundedSeq hp l)‖) p := by
  intro hout
  have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
  let outSeq : SequenceSpace.WeightedLp p
      (fun k : intLattice 1 ↦ errataOscillatingWeight k.1)
      (fun k ↦ errataOscillatingWeight_pos k.1) ℂ :=
    SequenceSpace.WeightedLp.ofMemℓp
      (fun k : intLattice 1 ↦
        ∑' l : intLattice 1, errataShiftJaffard k l (errataUnboundedSeq hp l))
      hout
  let n : ℕ := ⌈‖outSeq‖⌉₊ + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let kₙ : intLattice 1 := intPoint (2 * (n : ℤ))
  have hle := SequenceSpace.WeightedLp.norm_mul_apply_le_norm hp0 outSeq kₙ
  have hk_val : outSeq kₙ = (n : ℂ) := by
    rw [show outSeq kₙ = ∑' l : intLattice 1, errataShiftJaffard kₙ l (errataUnboundedSeq hp l)
      from SequenceSpace.WeightedLp.ofMemℓp_apply _ hout kₙ, tsum_errataShiftJaffard_apply]
    refine errataUnboundedSeq_odd_apply hp hn1 (predLattice kₙ) ?_
    rw [predLattice_coord]; simp [kₙ, intPoint_coord]
  rw [hk_val, Complex.norm_natCast, errataOscillatingWeight_even (n : ℤ), one_mul] at hle
  have hn_gt : ‖outSeq‖ < (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil ‖outSeq‖]
  linarith

/-- Packaged genuine-carrier counterexample showing that on `d = 1`, `X = intLattice 1`,
`H = ℂ`, `r = 3 ≥ 0`, and `s = 5 > 1 + 3`, there exist a strictly positive weight `m`
satisfying the printed inequality `m(x + y) ≤ C * m(y) * ν_3(y)` (`C > 0`) and a Jaffard
matrix `A : JaffardSpace (intLattice 1) ℂ 5` such that for every `p` with
`d / (s - r) < p ≤ ∞`, there is an input `g ∈ ℓ^p_m(X; ℂ)` with unconditionally summable rows
whose matrix-vector product fails to belong to `ℓ^p_m(X; ℂ)`. -/
theorem not_prop_bounded_on_weightedLp_of_printed_hypothesis :
    IsRelativelySeparated (intLattice 1) ∧
    (0 : ℝ) ≤ 3 ∧
    ((1 : ℕ) : ℝ) + 3 < 5 ∧
    ∃ (m : EuclideanSpace ℝ (Fin 1) → ℝ) (hm_pos : ∀ x, 0 < m x) (C : ℝ)
      (A : JaffardSpace (intLattice 1) ℂ 5),
      0 < C ∧
      (∀ x y : EuclideanSpace ℝ (Fin 1), m (x + y) ≤ C * m y * polyWeight 3 y) ∧
      ∀ p : ℝ≥0∞, ENNReal.ofReal (((1 : ℕ) : ℝ) / (5 - 3)) < p →
        ∃ g : SequenceSpace.WeightedLp p (fun k : intLattice 1 ↦ m k.1)
            (fun k ↦ hm_pos k.1) ℂ,
          (∀ k : intLattice 1, Summable fun l : intLattice 1 ↦ A k l (g l)) ∧
          ¬ Memℓp (fun k : intLattice 1 ↦ m k.1 * ‖∑' l : intLattice 1, A k l (g l)‖) p :=
  ⟨isRelativelySeparated_intLattice 1, by norm_num, by norm_num,
    errataOscillatingWeight, errataOscillatingWeight_pos, 1, errataShiftJaffard, zero_lt_one,
    errataOscillatingWeight_printed_bound, fun _ hp ↦
      ⟨errataUnboundedSeq hp, summable_errataShiftJaffard_apply _,
        not_memℓp_errataShiftJaffard_errataUnboundedSeq hp⟩⟩

end Papers.arxiv_2501_09603

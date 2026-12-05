module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import Papers.arxiv_2510_17029.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Geometry, Concurrency, and $D_6$-Symmetry of the Böröczky Configuration

This module formalizes the geometric foundations, concurrency criterion, and $D_6$-symmetry of
Section 3 (`\label{sec: borocky construction}`) of `arXiv:2510.17029`:

* Geometric incidence and tangency properties of `boroczkyLineForm` and `boroczkyLine`, pairwise
  linear independence, and explicit Cramer's rule coordinates for the unique intersection point
  `lineInterPoint n i j` of any two distinct lines $L_i, L_j$.
* The $3 \times 3$ trigonometric determinant factorization `boroczkyDet_eq`, concurrency criterion
  `lines_concurrent_iff` (`prop: lines meet`), absence of quadruple points, containment in the
  affine chart $U_2$ (`boroczkyTriplePoints_subset_affineChartU2`), explicit bijection
  `boroczkyTriplePointsEquiv : boroczkyTriplePoints n ≃ zeroSumTriples n`, and the exact triple
  point count $|\mathcal{B}_n| = \lfloor n(n - 3)/6 \rfloor + 1$.
* The induced $D_6$-action on $\mathcal{L}_n$ (`d6LinePerm`), $\mathcal{B}_n$
  (`prop: D6 action on triple pts`), and `zeroSumTriples n`, plus skew-invariance of $\prod L_j$
  (`isSkewInvariant_boroczkyLineProduct`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

private lemma fin2_eq : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
private lemma fin3_eq : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
private lemma zmod3_eq : ∀ m : ZMod 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide

private lemma d6PolyEquiv_C (g : DihedralGroup 3) (c : ℂ) :
    d6PolyEquiv g (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

private lemma perm_apply_inv_self {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma d6_forall_of_gens (P : DihedralGroup 3 → Prop) (h1 : P 1)
    (hr1 : P (DihedralGroup.r 1)) (hsr0 : P (DihedralGroup.sr 0))
    (hmul : ∀ g h, P g → P h → P (g * h)) : ∀ g, P g := by
  have hr2 : P (DihedralGroup.r 2) := by
    rw [show DihedralGroup.r (2 : ZMod 3) = DihedralGroup.r 1 * DihedralGroup.r 1 by decide]
    exact hmul _ _ hr1 hr1
  intro g; cases g with
  | r m => rcases zmod3_eq m with rfl | rfl | rfl <;> assumption
  | sr m =>
    rcases zmod3_eq m with rfl | rfl | rfl
    · exact hsr0
    · rw [show DihedralGroup.sr (1 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 1 by decide]
      exact hmul _ _ hsr0 hr1
    · rw [show DihedralGroup.sr (2 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 2 by decide]
      exact hmul _ _ hsr0 hr2

/-- Canonical equivalence between `Fin n` and `ZMod n` for $n \neq 0$. -/
def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun j := (j.val : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv x := ZMod.natCast_zmod_val x

lemma finEquivZMod_apply {n : ℕ} [NeZero n] (j : Fin n) :
    finEquivZMod n j = (j.val : ZMod n) := by
  unfold finEquivZMod; rfl

private lemma nat_div_three_cast {n : ℕ} (h3 : 3 ∣ n) : ((n / 3 : ℕ) : ℝ) = (n : ℝ) / 3 := by
  rcases h3 with ⟨k, rfl⟩
  simp only [Nat.mul_div_right _ (by omega : 0 < 3), Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma three_mul_div_three_zmod {n : ℕ} (h3 : 3 ∣ n) :
    (3 : ZMod n) * ((n / 3 : ℕ) : ZMod n) = 0 := by
  rw [show (3 : ZMod n) * ((n / 3 : ℕ) : ZMod n) = ((3 * (n / 3) : ℕ) : ZMod n) by
    push_cast; rfl, Nat.mul_div_cancel' h3, ZMod.natCast_self]

/-! ### 1. Geometric properties of Böröczky lines and pairwise intersections -/

private lemma vanishesAt_boroczkyLineForm_affineEmbed (α x y : ℝ) :
    vanishesAt (affineEmbed ![(x : ℂ), (y : ℂ)]) (boroczkyLineForm α) ↔
      Real.sin (α / 2) * x + Real.cos (α / 2) * y - Real.sin (3 * α / 2) = 0 := by
  rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLineForm α)]
  simp only [eval_boroczkyLineForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one]
  exact_mod_cast Iff.rfl

/-- Two angles define the same point on the unit circle iff they differ by a multiple of $2\pi$. -/
theorem circlePoint_eq_iff (α β : ℝ) :
    circlePoint α = circlePoint β ↔ ∃ k : ℤ, α - β = 2 * k * Real.pi := by
  constructor
  · intro h
    have hc : Real.cos α = Real.cos β := by simpa [circlePoint_zero] using congr_fun h 0
    have hs : Real.sin α = Real.sin β := by simpa [circlePoint_one] using congr_fun h 1
    have hcos : Real.cos (α - β) = 1 := by
      rw [Real.cos_sub, hc, hs]; linarith [Real.sin_sq_add_cos_sq β]
    rcases (Real.cos_eq_one_iff (α - β)).mp hcos with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hα : α = β + ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; linarith
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [zpow_mul]; norm_num
    ext i; rcases fin2_eq i with rfl | rfl
    · rw [circlePoint_zero, circlePoint_zero, hα, Real.cos_add_int_mul_pi, hpow, one_mul]
    · rw [circlePoint_one, circlePoint_one, hα, Real.sin_add_int_mul_pi, hpow, one_mul]

/-- The Böröczky linear form $L_\alpha$ vanishes at both $P_\alpha$ and $P_{\pi - 2\alpha}$. -/
theorem boroczkyLineForm_vanishes_circlePoint (α : ℝ) :
    vanishesAt (affineEmbed ![(Real.cos α : ℂ), (Real.sin α : ℂ)]) (boroczkyLineForm α) ∧
      vanishesAt
        (affineEmbed ![(Real.cos (Real.pi - 2 * α) : ℂ), (Real.sin (Real.pi - 2 * α) : ℂ)])
        (boroczkyLineForm α) := by
  rw [vanishesAt_boroczkyLineForm_affineEmbed, vanishesAt_boroczkyLineForm_affineEmbed]
  refine ⟨by linarith [(show α / 2 + α = 3 * α / 2 by ring) ▸ Real.sin_add (α / 2) α], ?_⟩
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  linarith [(show 2 * α - α / 2 = 3 * α / 2 by ring) ▸ Real.sin_sub (2 * α) (α / 2)]

/-- When $P_\alpha = P_{\pi - 2\alpha}$ ($3\alpha = \pi + 2k\pi$), $L_\alpha$ equals
$(-1)^k$ times the tangent line $\cos(\alpha) x + \sin(\alpha) y - z$ to the unit circle. -/
theorem boroczkyLineForm_tangent_of_eq (α : ℝ) {k : ℤ} (hk : 3 * α = Real.pi + 2 * k * Real.pi) :
    boroczkyLineForm α =
      ((-1 : ℂ) ^ k) • (MvPolynomial.C (Real.cos α : ℂ) * xPoly +
        MvPolynomial.C (Real.sin α : ℂ) * yPoly - zPoly) := by
  have h1 : α / 2 = (Real.pi / 2 - α) + (k : ℝ) * Real.pi := by linarith
  have h3 : 3 * α / 2 = Real.pi / 2 + (k : ℝ) * Real.pi := by linarith
  rw [boroczkyLineForm_def,
    show Real.sin (α / 2) = (-1 : ℝ) ^ k * Real.cos α by
      rw [h1, Real.sin_add_int_mul_pi, Real.sin_pi_div_two_sub],
    show Real.cos (α / 2) = (-1 : ℝ) ^ k * Real.sin α by
      rw [h1, Real.cos_add_int_mul_pi, Real.cos_pi_div_two_sub],
    show Real.sin (3 * α / 2) = (-1 : ℝ) ^ k by
      rw [h3, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one],
    MvPolynomial.smul_eq_C_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
    map_mul]; ring

/-- For distinct $i, j \in \mathrm{Fin}\ n$, $\sin(\pi(i - j)/n) \neq 0$. -/
theorem sin_boroczkyAngle_sub_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / n) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi : (i : ℝ) < n := Nat.cast_lt.mpr i.isLt
  have hj : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
  have hne : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij))
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt
    (by rw [lt_div_iff₀ hn_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val])
    (by rw [div_lt_iff₀ hn_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val])]
  exact div_ne_zero (mul_ne_zero hpi.ne' hne) hn_pos.ne'

private lemma boroczky_half_angle {n : ℕ} (i : Fin n) :
    2 * Real.pi * (i : ℝ) / (n : ℝ) / 2 = Real.pi * (i : ℝ) / n := by ring

private lemma boroczky_three_half_angle {n : ℕ} (i : Fin n) :
    3 * (2 * Real.pi * (i : ℝ) / (n : ℝ)) / 2 = 3 * (Real.pi * (i : ℝ) / n) := by ring

/-- Any two distinct lines $L_i, L_j \in \mathcal{L}_n$ are linearly independent over $\mathbb{C}$
(in particular, distinct and non-parallel). -/
theorem boroczkyLine_linearIndependent {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    LinearIndependent ℂ ![boroczkyLine n i, boroczkyLine n j] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congr_arg (MvPolynomial.eval ![1, 0, 0]) hg
  have h1 := congr_arg (MvPolynomial.eval ![0, 1, 0]) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, boroczkyLine_def,
    eval_boroczkyLineForm, boroczky_half_angle, Matrix.cons_val, mul_one, mul_zero,
    add_zero, zero_add, sub_zero, map_zero] at h0 h1
  set a : ℝ := Real.pi * (i : ℝ) / n; set b : ℝ := Real.pi * (j : ℝ) / n
  have hdet : ((Real.sin (a - b) : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero,
      show a - b = Real.pi * ((i : ℝ) - (j : ℝ)) / n by simp only [a, b]; ring]
    exact sin_boroczkyAngle_sub_ne_zero hij
  have hsin : (Real.sin (a - b) : ℂ) =
      (Real.sin a : ℂ) * (Real.cos b : ℂ) - (Real.cos a : ℂ) * (Real.sin b : ℂ) := by
    exact_mod_cast Real.sin_sub a b
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (Real.sin (a - b) : ℂ) * g 0 = 0 by
    rw [hsin]; linear_combination (Real.cos b : ℂ) * h0 - (Real.sin b : ℂ) * h1)).resolve_left hdet
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (Real.sin (a - b) : ℂ) * g 1 = 0 by
    rw [hsin]; linear_combination -(Real.cos a : ℂ) * h0 + (Real.sin a : ℂ) * h1)).resolve_left hdet
  intro k; rcases fin2_eq k with rfl | rfl <;> assumption

/-- Distinct indices produce distinct Böröczky linear forms. -/
theorem boroczkyLine_ne_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    boroczkyLine n i ≠ boroczkyLine n j := fun heq ↦
  Fin.zero_ne_one ((boroczkyLine_linearIndependent hij).injective
    (show (![boroczkyLine n i, boroczkyLine n j] : Fin 2 → CoordRing) 0 =
      ![boroczkyLine n i, boroczkyLine n j] 1 from heq))

/-- Explicit real affine coordinates of $L_i \cap L_j$ via Cramer's rule. -/
noncomputable def lineInterReal (n : ℕ) (i j : Fin n) : Fin 2 → ℝ :=
  let a : ℝ := Real.pi * (i : ℝ) / n
  let b : ℝ := Real.pi * (j : ℝ) / n
  ![(Real.sin (3 * a) * Real.cos b - Real.cos a * Real.sin (3 * b)) / Real.sin (a - b),
    (Real.sin a * Real.sin (3 * b) - Real.sin (3 * a) * Real.sin b) / Real.sin (a - b)]

lemma lineInterReal_zero (n : ℕ) (i j : Fin n) :
    lineInterReal n i j 0 =
      (Real.sin (3 * (Real.pi * (i : ℝ) / n)) * Real.cos (Real.pi * (j : ℝ) / n) -
        Real.cos (Real.pi * (i : ℝ) / n) * Real.sin (3 * (Real.pi * (j : ℝ) / n))) /
      Real.sin (Real.pi * (i : ℝ) / n - Real.pi * (j : ℝ) / n) := by unfold lineInterReal; rfl

lemma lineInterReal_one (n : ℕ) (i j : Fin n) :
    lineInterReal n i j 1 =
      (Real.sin (Real.pi * (i : ℝ) / n) * Real.sin (3 * (Real.pi * (j : ℝ) / n)) -
        Real.sin (3 * (Real.pi * (i : ℝ) / n)) * Real.sin (Real.pi * (j : ℝ) / n)) /
      Real.sin (Real.pi * (i : ℝ) / n - Real.pi * (j : ℝ) / n) := by unfold lineInterReal; rfl

lemma lineInterReal_symm (n : ℕ) (i j : Fin n) : lineInterReal n i j = lineInterReal n j i := by
  have hneg : Real.sin (Real.pi * (j : ℝ) / n - Real.pi * (i : ℝ) / n) =
      -Real.sin (Real.pi * (i : ℝ) / n - Real.pi * (j : ℝ) / n) := by rw [← Real.sin_neg]; ring_nf
  ext k; rcases fin2_eq k with rfl | rfl
  · rw [lineInterReal_zero, lineInterReal_zero, hneg, div_neg]; ring
  · rw [lineInterReal_one, lineInterReal_one, hneg, div_neg]; ring

/-- The unique projective intersection point of $L_i$ and $L_j$ ($i \neq j$), lying in
`affineChartU2` with real coordinates `lineInterReal n i j`. -/
noncomputable def lineInterPoint (n : ℕ) (i j : Fin n) : ProjPlane :=
  affineEmbed ![(lineInterReal n i j 0 : ℂ), (lineInterReal n i j 1 : ℂ)]

lemma lineInterPoint_def (n : ℕ) (i j : Fin n) :
    lineInterPoint n i j =
      affineEmbed ![(lineInterReal n i j 0 : ℂ), (lineInterReal n i j 1 : ℂ)] := by
  unfold lineInterPoint; rfl

lemma lineInterPoint_mem_affineChartU2 (n : ℕ) (i j : Fin n) :
    lineInterPoint n i j ∈ affineChartU2 := by
  rw [lineInterPoint_def, mem_affineChartU2_iff]; exact ⟨_, rfl⟩

lemma lineInterPoint_symm (n : ℕ) (i j : Fin n) :
    lineInterPoint n i j = lineInterPoint n j i := by
  rw [lineInterPoint_def, lineInterPoint_def, lineInterReal_symm]

private lemma sin_three_mul (x : ℝ) :
    Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
  rw [show 3 * x = x + (x + x) by ring, Real.sin_add, Real.sin_add, Real.cos_add]
  linear_combination (3 * Real.sin x) * Real.cos_sq' x

/-- Exact trigonometric $3 \times 3$ determinant factorization governing concurrency of three
Böröczky lines. -/
theorem boroczkyDet_eq (a b c : ℝ) :
    (Matrix.of fun r s : Fin 3 ↦
      match r, s with
      | 0, 0 => Real.sin a
      | 0, 1 => Real.cos a
      | 0, 2 => -Real.sin (3 * a)
      | 1, 0 => Real.sin b
      | 1, 1 => Real.cos b
      | 1, 2 => -Real.sin (3 * b)
      | 2, 0 => Real.sin c
      | 2, 1 => Real.cos c
      | 2, 2 => -Real.sin (3 * c)).det =
      -4 * Real.sin (a - b) * Real.sin (b - c) * Real.sin (c - a) * Real.sin (a + b + c) := by
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]
  rw [sin_three_mul a, sin_three_mul b, sin_three_mul c,
    Real.sin_sub, Real.sin_sub, Real.sin_sub, Real.sin_add, Real.sin_add, Real.cos_add]
  have ha := Real.cos_sq' a; have hb := Real.cos_sq' b; have hc := Real.cos_sq' c
  have ha3 : Real.cos a ^ 3 = Real.cos a * (1 - Real.sin a ^ 2) := by rw [pow_succ, ha]; ring
  have hb3 : Real.cos b ^ 3 = Real.cos b * (1 - Real.sin b ^ 2) := by rw [pow_succ, hb]; ring
  have hc3 : Real.cos c ^ 3 = Real.cos c * (1 - Real.sin c ^ 2) := by rw [pow_succ, hc]; ring
  ring_nf; simp only [ha3, hb3, hc3, ha, hb, hc]; ring

private lemma cramer_det_mul (a b c : ℝ) (h : Real.sin (a - b) ≠ 0) :
    Real.sin (a - b) *
      (Real.sin c * ((Real.sin (3 * a) * Real.cos b - Real.cos a * Real.sin (3 * b)) /
          Real.sin (a - b)) +
        Real.cos c * ((Real.sin a * Real.sin (3 * b) - Real.sin (3 * a) * Real.sin b) /
          Real.sin (a - b)) - Real.sin (3 * c)) =
      -4 * Real.sin (a - b) * Real.sin (b - c) * Real.sin (c - a) * Real.sin (a + b + c) := by
  rw [← boroczkyDet_eq a b c, Matrix.det_fin_three]; simp only [Matrix.of_apply]
  have h1 := mul_div_cancel₀ (Real.sin (3 * a) * Real.cos b - Real.cos a * Real.sin (3 * b)) h
  have h2 := mul_div_cancel₀ (Real.sin a * Real.sin (3 * b) - Real.sin (3 * a) * Real.sin b) h
  linear_combination Real.sin c * h1 + Real.cos c * h2 - Real.sin (3 * c) * Real.sin_sub a b

/-- Any two distinct lines $L_i, L_j \in \mathcal{L}_n$ meet at the unique projective point
`lineInterPoint n i j`. -/
theorem vanishesAt_lineInterPoint_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (P : ProjPlane) :
    (vanishesAt P (boroczkyLine n i) ∧ vanishesAt P (boroczkyLine n j)) ↔
      P = lineInterPoint n i j := by
  set a : ℝ := Real.pi * (i : ℝ) / n; set b : ℝ := Real.pi * (j : ℝ) / n
  have hdet_r : Real.sin (a - b) ≠ 0 := by
    rw [show a - b = Real.pi * ((i : ℝ) - (j : ℝ)) / n by simp only [a, b]; ring]
    exact sin_boroczkyAngle_sub_ne_zero hij
  have hdet_c : (Real.sin (a - b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet_r
  have hsin_c : (Real.sin (a - b) : ℂ) =
      (Real.sin a : ℂ) * (Real.cos b : ℂ) - (Real.cos a : ℂ) * (Real.sin b : ℂ) := by
    exact_mod_cast Real.sin_sub a b
  constructor
  · rintro ⟨hi, hj⟩
    induction P using Projectivization.ind with | h v hv =>
    rw [vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n i)] at hi
    rw [vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n j)] at hj
    simp only [boroczkyLine_def, eval_boroczkyLineForm, boroczky_half_angle,
      boroczky_three_half_angle] at hi hj
    have hv0 : v 0 = (lineInterReal n i j 0 : ℂ) * v 2 := by
      have h0c : (Real.sin (a - b) : ℂ) * (lineInterReal n i j 0 : ℂ) =
          (Real.sin (3 * a) : ℂ) * (Real.cos b : ℂ) -
            (Real.cos a : ℂ) * (Real.sin (3 * b) : ℂ) := by
        exact_mod_cast (by rw [lineInterReal_zero]; exact mul_div_cancel₀ _ hdet_r)
      apply mul_left_cancel₀ hdet_c; rw [← mul_assoc, h0c, hsin_c]
      linear_combination (Real.cos b : ℂ) * hi - (Real.cos a : ℂ) * hj
    have hv1 : v 1 = (lineInterReal n i j 1 : ℂ) * v 2 := by
      have h1c : (Real.sin (a - b) : ℂ) * (lineInterReal n i j 1 : ℂ) =
          (Real.sin a : ℂ) * (Real.sin (3 * b) : ℂ) -
            (Real.sin (3 * a) : ℂ) * (Real.sin b : ℂ) := by
        exact_mod_cast (by rw [lineInterReal_one]; exact mul_div_cancel₀ _ hdet_r)
      apply mul_left_cancel₀ hdet_c; rw [← mul_assoc, h1c, hsin_c]
      linear_combination -(Real.sin b : ℂ) * hi + (Real.sin a : ℂ) * hj
    have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (by
      ext k; rcases fin3_eq k with rfl | rfl | rfl <;> simp [hv0, hv1, h2])
    rw [lineInterPoint_def, affineEmbed_def, Projectivization.mk_eq_mk_iff']
    exact ⟨v 2, by ext k; rcases fin3_eq k with rfl | rfl | rfl <;> simp [hv0, hv1, mul_comm]⟩
  · rintro rfl
    rw [lineInterPoint_def, boroczkyLine_def, boroczkyLine_def,
      vanishesAt_boroczkyLineForm_affineEmbed, vanishesAt_boroczkyLineForm_affineEmbed,
      boroczky_half_angle, boroczky_three_half_angle, boroczky_half_angle,
      boroczky_three_half_angle]
    refine ⟨?_, ?_⟩
    · have h := cramer_det_mul a b a hdet_r
      simp only [sub_self, Real.sin_zero, mul_zero, zero_mul] at h
      rw [← lineInterReal_zero n i j, ← lineInterReal_one n i j] at h
      exact (mul_eq_zero.mp h).resolve_left hdet_r
    · have h := cramer_det_mul a b b hdet_r
      simp only [sub_self, Real.sin_zero, mul_zero, zero_mul] at h
      rw [← lineInterReal_zero n i j, ← lineInterReal_one n i j] at h
      exact (mul_eq_zero.mp h).resolve_left hdet_r

/-! ### 2. Concurrency criterion and triple point count (`prop: lines meet`) -/

/-- A third Böröczky line $L_k$ passes through $L_i \cap L_j$ ($i, j, k$ pairwise distinct) if
and only if $n \mid (i + j + k)$. -/
theorem vanishesAt_lineInterPoint_third_iff {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    vanishesAt (lineInterPoint n i j) (boroczkyLine n k) ↔ n ∣ (i.val + j.val + k.val) := by
  set a : ℝ := Real.pi * (i : ℝ) / n; set b : ℝ := Real.pi * (j : ℝ) / n
  set c : ℝ := Real.pi * (k : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hne_ab : Real.sin (a - b) ≠ 0 := by
    rw [show a - b = Real.pi * ((i : ℝ) - (j : ℝ)) / n by simp only [a, b]; ring]
    exact sin_boroczkyAngle_sub_ne_zero hij
  have hne_bc : Real.sin (b - c) ≠ 0 := by
    rw [show b - c = Real.pi * ((j : ℝ) - (k : ℝ)) / n by simp only [b, c]; ring]
    exact sin_boroczkyAngle_sub_ne_zero hjk
  have hne_ca : Real.sin (c - a) ≠ 0 := by
    rw [show c - a = Real.pi * ((k : ℝ) - (i : ℝ)) / n by simp only [c, a]; ring]
    exact sin_boroczkyAngle_sub_ne_zero hki
  rw [lineInterPoint_def, boroczkyLine_def, vanishesAt_boroczkyLineForm_affineEmbed,
    boroczky_half_angle, boroczky_three_half_angle]
  have hmul := cramer_det_mul a b c hne_ab
  rw [← lineInterReal_zero n i j, ← lineInterReal_one n i j] at hmul
  have hiff1 : (Real.sin c * lineInterReal n i j 0 + Real.cos c * lineInterReal n i j 1 -
      Real.sin (3 * c) = 0) ↔ Real.sin (a + b + c) = 0 :=
    ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [h0, mul_zero] at hmul; exact hmul.symm)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hne_ab) hne_bc) hne_ca),
      fun h0 ↦ (mul_eq_zero.mp (by rw [h0, mul_zero] at hmul; exact hmul)).resolve_left hne_ab⟩
  rw [hiff1, Real.sin_eq_zero_iff,
    show a + b + c = ((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi / n by
      simp only [a, b, c]; push_cast; ring]
  constructor
  · rintro ⟨m, hm⟩
    have hm_int : m * (n : ℤ) = (i.val + j.val + k.val : ℕ) := by
      exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' (show (m : ℝ) * n * Real.pi =
        ((i.val + j.val + k.val : ℕ) : ℝ) * Real.pi by
          rw [mul_right_comm, hm, div_mul_cancel₀ _ hn_pos.ne'])
    have hm_nn : 0 ≤ m := nonneg_of_mul_nonneg_left (by rw [hm_int]; exact Nat.cast_nonneg _)
      (by exact_mod_cast (Fin.pos i))
    refine ⟨m.toNat, ?_⟩
    exact_mod_cast (show (n : ℤ) * (m.toNat : ℤ) = (i.val + j.val + k.val : ℕ) by
      rw [Int.toNat_of_nonneg hm_nn, mul_comm]; exact hm_int).symm
  · rintro ⟨m, hm⟩; refine ⟨(m : ℤ), ?_⟩
    rw [show ((i.val + j.val + k.val : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) by exact_mod_cast hm,
      Int.cast_natCast]; field_simp [hn_pos.ne']

/-- Proposition (`prop: lines meet`, part 1): Three distinct lines $L_i, L_j, L_k \in \mathcal{L}_n$
are concurrent if and only if $n \mid (i + j + k)$. -/
theorem lines_concurrent_iff {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (∃ P : ProjPlane, vanishesAt P (boroczkyLine n i) ∧
      vanishesAt P (boroczkyLine n j) ∧ vanishesAt P (boroczkyLine n k)) ↔
      n ∣ (i.val + j.val + k.val) := by
  rw [← vanishesAt_lineInterPoint_third_iff hij hjk hki]
  exact ⟨fun ⟨P, hi, hj, hk⟩ ↦ (vanishesAt_lineInterPoint_iff hij P).mp ⟨hi, hj⟩ ▸ hk,
    fun hk ↦ let h := (vanishesAt_lineInterPoint_iff hij (lineInterPoint n i j)).mpr rfl
      ⟨lineInterPoint n i j, h.1, h.2, hk⟩⟩

/-- The Böröczky configuration has no quadruple intersection points: every point in
$\mathcal{B}_n$ lies on exactly $3$ lines of $\mathcal{L}_n$. -/
theorem lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints {n : ℕ} {P : ProjPlane}
    (hP : P ∈ boroczkyTriplePoints n) :
    lineMultiplicity n P = 3 := by
  rw [mem_boroczkyTriplePoints_iff, lineMultiplicity_def] at hP; rw [lineMultiplicity_def]
  set S : Set (Fin n) := {j : Fin n | vanishesAt P (boroczkyLine n j)}
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨t, htS, ht3⟩ := Finset.exists_subset_card_eq
    (by rwa [← Set.ncard_eq_toFinset_card S hSfin] : 3 ≤ hSfin.toFinset.card)
  rcases Finset.card_eq_three.mp ht3 with ⟨i, j, k, hij, hik, hjk, rfl⟩
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  have hv : ∀ x ∈ ({i, j, k} : Finset (Fin n)), vanishesAt P (boroczkyLine n x) :=
    fun x hx ↦ by simpa [S] using htS hx
  have hSeq : hSfin.toFinset = {i, j, k} := by
    apply Finset.Subset.antisymm _ htS; intro m hm
    have hmP : vanishesAt P (boroczkyLine n m) := by simpa [S] using hm
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hmi, hmj, hmk⟩
    have hd1 : ((i.val + j.val + k.val : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr ((lines_concurrent_iff hij hjk hik.symm).mp
        ⟨P, hv i (by simp), hv j (by simp), hv k (by simp)⟩)
    have hd2 : ((i.val + j.val + m.val : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr ((lines_concurrent_iff hij (Ne.symm hmj) hmi).mp
        ⟨P, hv i (by simp), hv j (by simp), hmP⟩)
    have hkm : (k.val : ZMod n) = (m.val : ZMod n) := by
      push_cast at hd1 hd2; linear_combination hd1 - hd2
    exact hmk ((finEquivZMod n).injective hkm).symm
  rw [Set.ncard_eq_toFinset_card S hSfin, hSeq, Finset.card_eq_three]
  exact ⟨i, j, k, hij, hik, hjk, rfl⟩

/-- The finite set of $3$-element subsets $\{i, j, k\} \subseteq \mathrm{Fin}\ n$ with
$n \mid (i + j + k)$. -/
def zeroSumTriples (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun t : Finset (Fin n) ↦ t.card = 3 ∧ n ∣ ∑ i ∈ t, i.val

lemma zeroSumTriples_def (n : ℕ) :
    zeroSumTriples n =
      Finset.univ.filter fun t : Finset (Fin n) ↦ t.card = 3 ∧ n ∣ ∑ i ∈ t, i.val := by
  unfold zeroSumTriples; rfl

@[simp]
lemma mem_zeroSumTriples_iff {n : ℕ} {t : Finset (Fin n)} :
    t ∈ zeroSumTriples n ↔ t.card = 3 ∧ n ∣ ∑ i ∈ t, i.val := by
  rw [zeroSumTriples_def, Finset.mem_filter]; simp

private noncomputable def linesThroughFinset (n : ℕ) (P : ProjPlane) : Finset (Fin n) :=
  (Set.toFinite {j : Fin n | vanishesAt P (boroczkyLine n j)}).toFinset

private lemma mem_linesThroughFinset {n : ℕ} {P : ProjPlane} {j : Fin n} :
    j ∈ linesThroughFinset n P ↔ vanishesAt P (boroczkyLine n j) := by simp [linesThroughFinset]

private lemma linesThroughFinset_mem_zeroSumTriples {n : ℕ} {P : ProjPlane}
    (hP : P ∈ boroczkyTriplePoints n) :
    linesThroughFinset n P ∈ zeroSumTriples n := by
  have hmult : (linesThroughFinset n P).card = 3 := by
    have h := lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints hP
    rwa [lineMultiplicity_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h
  rw [mem_zeroSumTriples_iff]; refine ⟨hmult, ?_⟩
  rcases Finset.card_eq_three.mp hmult with ⟨i, j, k, hij, hik, hjk, ht⟩
  rw [ht, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton]
  convert (lines_concurrent_iff hij hjk hik.symm).mp ⟨P,
    mem_linesThroughFinset.mp (by rw [ht]; simp), mem_linesThroughFinset.mp (by rw [ht]; simp),
    mem_linesThroughFinset.mp (by rw [ht]; simp)⟩ using 1; ring

private lemma exists_point_of_zeroSumTriple {n : ℕ} (t : zeroSumTriples n) :
    ∃ P : ProjPlane, ∀ j ∈ t.1, vanishesAt P (boroczkyLine n j) := by
  have ht := mem_zeroSumTriples_iff.mp t.2
  rcases Finset.card_eq_three.mp ht.1 with ⟨a, b, c, hab, hac, hbc, hteq⟩
  have hsum : ∑ x ∈ t.1, x.val = a.val + b.val + c.val := by
    rw [hteq, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  have hab_v := (vanishesAt_lineInterPoint_iff hab (lineInterPoint n a b)).mpr rfl
  have hc_v := (vanishesAt_lineInterPoint_third_iff hab hbc hac.symm).mpr (hsum ▸ ht.2)
  refine ⟨lineInterPoint n a b, fun x hx ↦ ?_⟩
  rw [hteq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> [exact hab_v.1; exact hab_v.2; exact hc_v]

private noncomputable def pointOfZeroSumTriple {n : ℕ} (t : zeroSumTriples n) : ProjPlane :=
  (exists_point_of_zeroSumTriple t).choose

private lemma pointOfZeroSumTriple_vanishes {n : ℕ} (t : zeroSumTriples n) {j : Fin n}
    (hj : j ∈ t.1) : vanishesAt (pointOfZeroSumTriple t) (boroczkyLine n j) :=
  (exists_point_of_zeroSumTriple t).choose_spec j hj

private lemma pointOfZeroSumTriple_eq {n : ℕ} (t : zeroSumTriples n) {i j : Fin n}
    (hi : i ∈ t.1) (hj : j ∈ t.1) (hij : i ≠ j) :
    pointOfZeroSumTriple t = lineInterPoint n i j :=
  (vanishesAt_lineInterPoint_iff hij _).mp
    ⟨pointOfZeroSumTriple_vanishes t hi, pointOfZeroSumTriple_vanishes t hj⟩

private lemma pointOfZeroSumTriple_mem {n : ℕ} (t : zeroSumTriples n) :
    pointOfZeroSumTriple t ∈ boroczkyTriplePoints n := by
  rw [mem_boroczkyTriplePoints_iff, lineMultiplicity_def,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  exact (mem_zeroSumTriples_iff.mp t.2).1 ▸ Finset.card_le_card fun x hx ↦
    mem_linesThroughFinset.mpr (pointOfZeroSumTriple_vanishes t hx)

/-- Explicit bijection between the triple points $\mathcal{B}_n$ and `zeroSumTriples n`. -/
noncomputable def boroczkyTriplePointsEquiv (n : ℕ) :
    boroczkyTriplePoints n ≃ zeroSumTriples n where
  toFun P := ⟨linesThroughFinset n P.1, linesThroughFinset_mem_zeroSumTriples P.2⟩
  invFun t := ⟨pointOfZeroSumTriple t, pointOfZeroSumTriple_mem t⟩
  left_inv P := by
    ext1; dsimp only
    have hmem := linesThroughFinset_mem_zeroSumTriples P.2
    rcases Finset.card_eq_three.mp (mem_zeroSumTriples_iff.mp hmem).1 with
      ⟨i, j, _, hij, _, _, ht⟩
    rw [pointOfZeroSumTriple_eq ⟨linesThroughFinset n P.1, hmem⟩
      (by dsimp; rw [ht]; simp) (by dsimp; rw [ht]; simp) hij]
    exact ((vanishesAt_lineInterPoint_iff hij P.1).mp
      ⟨mem_linesThroughFinset.mp (by rw [ht]; simp),
        mem_linesThroughFinset.mp (by rw [ht]; simp)⟩).symm
  right_inv t := by
    ext1; dsimp only
    have hcard_l : (linesThroughFinset n (pointOfZeroSumTriple t)).card = 3 := by
      have hm := lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints (pointOfZeroSumTriple_mem t)
      rwa [lineMultiplicity_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hm
    exact (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ mem_linesThroughFinset.mpr (pointOfZeroSumTriple_vanishes t hx))
      (by rw [hcard_l, (mem_zeroSumTriples_iff.mp t.2).1])).symm

lemma mem_boroczkyTriplePointsEquiv_iff {n : ℕ} (P : boroczkyTriplePoints n)
    (j : Fin n) :
    j ∈ (boroczkyTriplePointsEquiv n P).1 ↔ vanishesAt P.1 (boroczkyLine n j) := by
  unfold boroczkyTriplePointsEquiv; exact mem_linesThroughFinset

lemma boroczkyTriplePointsEquiv_symm_eq {n : ℕ} (t : zeroSumTriples n)
    {i j : Fin n} (hi : i ∈ t.1) (hj : j ∈ t.1) (hij : i ≠ j) :
    ((boroczkyTriplePointsEquiv n).symm t).1 = lineInterPoint n i j := by
  unfold boroczkyTriplePointsEquiv; exact pointOfZeroSumTriple_eq t hi hj hij

/-- The set of triple points $\mathcal{B}_n$ is finite for every $n \in \mathbb{N}$. -/
theorem boroczkyTriplePoints_finite (n : ℕ) : (boroczkyTriplePoints n).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (boroczkyTriplePointsEquiv n).symm)

/-- Every triple intersection point of $\mathcal{B}_n$ lies in the affine chart $U_2$ ($z \neq 0$).
-/
theorem boroczkyTriplePoints_subset_affineChartU2 (n : ℕ) :
    boroczkyTriplePoints n ⊆ affineChartU2 := by
  intro P hP
  have hmult : (linesThroughFinset n P).card = 3 := by
    have h := lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints hP
    rwa [lineMultiplicity_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h
  rcases Finset.card_eq_three.mp hmult with ⟨i, j, _, hij, _, _, ht⟩
  have hPeq : P = lineInterPoint n i j := (vanishesAt_lineInterPoint_iff hij P).mp
    ⟨mem_linesThroughFinset.mp (by rw [ht]; simp),
      mem_linesThroughFinset.mp (by rw [ht]; simp)⟩
  rw [hPeq]; exact lineInterPoint_mem_affineChartU2 n i j

/-- The finite set of $3$-element subsets of $\mathbb{Z}/n\mathbb{Z}$ whose elements sum to $0$. -/
def zmodTriples (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  Finset.univ.filter fun t ↦ t.card = 3 ∧ ∑ x ∈ t, x = 0

lemma zmodTriples_def (n : ℕ) [NeZero n] :
    zmodTriples n = Finset.univ.filter fun t ↦ t.card = 3 ∧ ∑ x ∈ t, x = 0 := by
  unfold zmodTriples; rfl

@[simp]
lemma mem_zmodTriples_iff {n : ℕ} [NeZero n] {t : Finset (ZMod n)} :
    t ∈ zmodTriples n ↔ t.card = 3 ∧ ∑ x ∈ t, x = 0 := by
  rw [zmodTriples_def, Finset.mem_filter]; simp

/-- Image of a subset of `Fin n` under `finEquivZMod n` lies in `zmodTriples n` iff the subset
lies in `zeroSumTriples n`. -/
lemma image_mem_zmodTriples_iff {n : ℕ} [NeZero n] (t : Finset (Fin n)) :
    t.image (finEquivZMod n) ∈ zmodTriples n ↔ t ∈ zeroSumTriples n := by
  simp only [mem_zmodTriples_iff, mem_zeroSumTriples_iff,
    Finset.card_image_of_injective _ (finEquivZMod n).injective,
    Finset.sum_image (fun _ _ _ _ h ↦ (finEquivZMod n).injective h)]
  simp_rw [finEquivZMod_apply]
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]

/-- Any two distinct elements $u, v$ of a zero-sum triple in $\mathbb{Z}/n\mathbb{Z}$ determine
the third element as $-u - v$. -/
lemma zmodTriple_third_eq {n : ℕ} {t : Finset (ZMod n)}
    (hcard : t.card = 3) (hsum : ∑ x ∈ t, x = 0) {u v : ZMod n}
    (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    t = {u, v, -u - v} ∧ u ≠ -u - v ∧ v ≠ -u - v := by
  have h1 : ((t.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu, hcard]
  rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hw]; simp)).2).1
  have hwv : w ≠ v := (Finset.mem_erase.mp (by rw [hw]; simp)).1
  have hteq : t = {u, v, w} := by
    rw [← Finset.insert_erase hu, ← Finset.insert_erase
      (Finset.mem_erase.mpr ⟨huv.symm, hv⟩), hw]
  rw [hteq, Finset.sum_insert (by simp [huv, hwu.symm]),
    Finset.sum_insert (by simp [hwv.symm]), Finset.sum_singleton] at hsum
  have hw_eq : w = -u - v := by linear_combination hsum
  exact ⟨hw_eq ▸ hteq, hw_eq ▸ hwu.symm, hw_eq ▸ hwv.symm⟩

/-- Characterization of $3$-torsion elements in $\mathbb{Z}/n\mathbb{Z}$. -/
lemma zmod_three_mul_eq_zero_iff {n : ℕ} [NeZero n] (a : ZMod n) :
    3 * a = 0 ↔ a.val = 0 ∨ 3 * a.val = n ∨ 3 * a.val = 2 * n := by
  rw [show 3 * a = ((3 * a.val : ℕ) : ZMod n) by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val], ZMod.natCast_eq_zero_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by
    rcases h with h | h | h <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩; exact ⟨2, by omega⟩]⟩
  have ha : a.val < n := ZMod.val_lt a
  have hq3 : q < 3 := by nlinarith
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> omega

private lemma card_zmod_three_mul_eq_zero (n : ℕ) [NeZero n] :
    (Finset.univ.filter fun a : ZMod n ↦ 3 * a = 0).card = if 3 ∣ n then 3 else 1 := by
  have hn0 : 0 < n := NeZero.pos n
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have heq : (Finset.univ.filter fun a : ZMod (3 * k) ↦ 3 * a = 0) =
        {0, (k : ZMod (3 * k)), ((2 * k : ℕ) : ZMod (3 * k))} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_three_mul_eq_zero_iff,
        Finset.mem_insert, Finset.mem_singleton]
      rw [← ZMod.val_injective (3 * k) |>.eq_iff, ← ZMod.val_injective (3 * k) |>.eq_iff,
        ← ZMod.val_injective (3 * k) |>.eq_iff, ZMod.val_zero,
        ZMod.val_natCast_of_lt (by omega : k < 3 * k),
        ZMod.val_natCast_of_lt (by omega : 2 * k < 3 * k)]; omega
    rw [heq, Finset.card_eq_three]
    refine ⟨0, (k : ZMod (3 * k)), ((2 * k : ℕ) : ZMod (3 * k)), ?_, ?_, ?_, rfl⟩ <;>
      intro h <;> have hv := congr_arg ZMod.val h <;>
      simp only [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : k < 3 * k),
        ZMod.val_natCast_of_lt (by omega : 2 * k < 3 * k)] at hv <;> omega
  · have heq : (Finset.univ.filter fun a : ZMod n ↦ 3 * a = 0) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [zmod_three_mul_eq_zero_iff, ← (ZMod.val_injective n).eq_iff, ZMod.val_zero]
      refine ⟨fun h ↦ ?_, Or.inl⟩
      rcases h with h | h | h
      · exact h
      · exact absurd ⟨a.val, by omega⟩ h3
      · exact absurd ⟨n - a.val, by omega⟩ h3
    rw [heq, Finset.card_singleton]

/-- Exact cardinality of `zeroSumTriples n` for all $n \ge 3$. -/
theorem card_zeroSumTriples {n : ℕ} (hn : 3 ≤ n) :
    (zeroSumTriples n).card = n * (n - 3) / 6 + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hZT : (zeroSumTriples n).card = (zmodTriples n).card :=
    Finset.card_bij (fun t _ ↦ t.image (finEquivZMod n))
      (fun _ ht ↦ (image_mem_zmodTriples_iff _).mpr ht)
      (fun _ _ _ _ h ↦ by
        ext j; simpa [(finEquivZMod n).injective.eq_iff] using
          Finset.ext_iff.mp h (finEquivZMod n j))
      (fun s hs ↦ ⟨s.image (finEquivZMod n).symm, (image_mem_zmodTriples_iff _).mp
        (by convert hs using 1; ext x; simp), by ext x; simp⟩)
  rw [hZT]
  set B1 : Finset (ZMod n × ZMod n) := Finset.univ.image fun a ↦ (a, a)
  set B2 : Finset (ZMod n × ZMod n) := Finset.univ.image fun a ↦ (a, -2 * a)
  set B3 : Finset (ZMod n × ZMod n) := Finset.univ.image fun a ↦ (-2 * a, a)
  set B0 : Finset (ZMod n × ZMod n) :=
    (Finset.univ.filter fun a : ZMod n ↦ 3 * a = 0).image fun a ↦ (a, a)
  have hB1 : B1.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]
  have hB2 : B2.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]
  have hB3 : B3.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  have hB0 : B0.card = if 3 ∣ n then 3 else 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      card_zmod_three_mul_eq_zero]
  have h12 : B1 ∩ B2 = B0 := by
    ext ⟨u, v⟩; simp only [B1, B2, B0, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩⟩ ↦ ⟨b, by linear_combination h3 - h4 - h1 + h2, h3,
        by linear_combination -h1 + h2 + h3⟩,
      fun ⟨a, ha, h1, h2⟩ ↦ ⟨⟨a, h1, h2⟩, ⟨a, h1, by linear_combination h2 - ha⟩⟩⟩
  have h123 : (B1 ∪ B2) ∩ B3 = B0 := by
    ext ⟨u, v⟩; simp only [B1, B2, B3, B0, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩, ⟨b, hb1, hb2⟩⟩
      · exact ⟨a, by linear_combination -hb1 - 2 * hb2, rfl, rfl⟩
      · have h3b : 3 * b = 0 := by linear_combination -2 * hb1 - hb2
        exact ⟨b, h3b, by linear_combination hb1 + h3b, hb2⟩
    · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨Or.inl ⟨a, rfl, rfl⟩, ⟨a, by linear_combination -ha, rfl⟩⟩
  have hU_card : (B1 ∪ B2 ∪ B3).card + 2 * B0.card = 3 * n := by
    have h1 := Finset.card_union_add_card_inter B1 B2
    have h2 := Finset.card_union_add_card_inter (B1 ∪ B2) B3
    rw [h12, hB1, hB2] at h1; rw [h123, hB3] at h2; omega
  set T_dist : Finset (ZMod n × ZMod n) := Finset.univ \ (B1 ∪ B2 ∪ B3)
  have hmem_dist : ∀ p : ZMod n × ZMod n,
      p ∈ T_dist ↔ p.1 ≠ p.2 ∧ p.1 ≠ -p.1 - p.2 ∧ p.2 ≠ -p.1 - p.2 := fun ⟨a, b⟩ ↦ by
    simp only [T_dist, B1, B2, B3, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq, not_or, not_exists]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦
      ⟨fun h ↦ h1 a ⟨rfl, h⟩, fun h ↦ h2 a ⟨rfl, by linear_combination -h⟩,
        fun h ↦ h3 b ⟨by linear_combination -h, rfl⟩⟩,
      fun ⟨h1, h2, h3⟩ ↦
        ⟨⟨fun x ⟨hx1, hx2⟩ ↦ h1 (hx1.symm.trans hx2),
          fun x ⟨hx1, hx2⟩ ↦ h2 (by linear_combination -2 * hx1 - hx2)⟩,
        fun x ⟨hx1, hx2⟩ ↦ h3 (by linear_combination -2 * hx2 - hx1)⟩⟩
  have hTdist_card : T_dist.card = 6 * (zmodTriples n).card := by
    have hmap : ∀ p ∈ T_dist, ({p.1, p.2, -p.1 - p.2} : Finset (ZMod n)) ∈ zmodTriples n := by
      intro ⟨a, b⟩ hp; rw [hmem_dist] at hp
      simp only [zmodTriples, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.card_eq_three.mpr ⟨_, _, _, hp.1, hp.2.1, hp.2.2, rfl⟩, ?_⟩
      rw [Finset.sum_insert (by simp [hp.1, hp.2.1]), Finset.sum_insert (by simp [hp.2.2]),
        Finset.sum_singleton]; ring
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have h6 : ∀ t ∈ zmodTriples n,
        (T_dist.filter fun p ↦ ({p.1, p.2, -p.1 - p.2} : Finset (ZMod n)) = t).card = 6 := by
      intro t ht; simp only [zmodTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hfib : (T_dist.filter fun p ↦ ({p.1, p.2, -p.1 - p.2} : Finset (ZMod n)) = t) =
          t.offDiag := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, hmem_dist, Finset.mem_offDiag]
        refine ⟨fun ⟨⟨huv, _, _⟩, hset⟩ ↦ ⟨by rw [← hset]; simp, by rw [← hset]; simp, huv⟩, ?_⟩
        rintro ⟨hu, hv, huv⟩
        obtain ⟨hteq, h1, h2⟩ := zmodTriple_third_eq ht.1 ht.2 hu hv huv
        exact ⟨⟨huv, h1, h2⟩, hteq.symm⟩
      rw [hfib, Finset.offDiag_card, ht.1]
    rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrel : 6 * (zmodTriples n).card = n * (n - 3) + 2 * (if 3 ∣ n then 3 else 1) := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B1 ∪ B2 ∪ B3))
    change T_dist.card + (B1 ∪ B2 ∪ B3).card = _ at hsd
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at hsd
    have hnn : n * (n - 3) + 3 * n = n * n := by
      have : n - 3 + 3 = n := Nat.sub_add_cancel hn; nlinarith
    omega
  have hmod6 : (n * (n - 3)) % 6 = if 3 ∣ n then 0 else 4 := by
    rw [Nat.mul_mod, show (n - 3) % 6 = (n % 6 + 3) % 6 by omega]
    have h3iff : 3 ∣ n ↔ n % 6 = 0 ∨ n % 6 = 3 := by omega
    set r := n % 6
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
      have := Nat.mod_lt n (by omega : 0 < 6); omega
    rcases hr with hr | hr | hr | hr | hr | hr <;> simp [hr, h3iff]
  split_ifs at hrel hmod6 <;> omega

/-- Proposition (`prop: lines meet`, part 2): For $n \ge 3$, $|\mathcal{B}_n| = n(n - 3)/6 + 1$. -/
theorem card_boroczkyTriplePoints {n : ℕ} (hn : 3 ≤ n) :
    (boroczkyTriplePoints n).ncard = n * (n - 3) / 6 + 1 := by
  have heq : (boroczkyTriplePoints n).ncard = (zeroSumTriples n).card := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (boroczkyTriplePointsEquiv n),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq, card_zeroSumTriples hn]

/-- Real floor form of Proposition (`prop: lines meet`, equation `eq: number triple`):
$|\mathcal{B}_n| = \lfloor n(n - 3)/6 \rfloor + 1$. -/
theorem card_boroczkyTriplePoints_floor {n : ℕ} (hn : 3 ≤ n) :
    ((boroczkyTriplePoints n).ncard : ℤ) = ⌊(n : ℝ) * ((n : ℝ) - 3) / 6⌋ + 1 := by
  rw [card_boroczkyTriplePoints hn]; push_cast; congr 1
  rw [show (n : ℝ) * ((n : ℝ) - 3) = ((n * (n - 3) : ℕ) : ℝ) by
    rw [Nat.cast_mul, Nat.cast_sub hn]; norm_num]
  symm; rw [Int.floor_eq_iff]
  have hdiv := Nat.div_add_mod (n * (n - 3)) 6
  have hmod := Nat.mod_lt (n * (n - 3)) (by omega : 0 < 6)
  exact ⟨by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
            exact_mod_cast (show (n * (n - 3) / 6) * 6 ≤ n * (n - 3) by omega),
    by rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)]
       exact_mod_cast (show n * (n - 3) < (n * (n - 3) / 6 + 1) * 6 by omega)⟩

/-! ### 3. $D_6$-action on $\mathcal{L}_n$, $\mathcal{B}_n$, and skew-invariance of $\prod L_j$ -/

lemma boroczkyLineForm_add_two_pi (α : ℝ) :
    boroczkyLineForm (α + 2 * Real.pi) = -boroczkyLineForm α := by
  rw [boroczkyLineForm_def, boroczkyLineForm_def,
    show (α + 2 * Real.pi) / 2 = α / 2 + Real.pi by ring,
    show 3 * (α + 2 * Real.pi) / 2 = 3 * α / 2 + (3 : ℤ) * Real.pi by push_cast; ring,
    Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_int_mul_pi,
    show (-1 : ℝ) ^ (3 : ℤ) = -1 by norm_num]
  simp only [neg_one_mul, Complex.ofReal_neg, map_neg]; ring

lemma boroczkyLineForm_sub_two_pi (α : ℝ) :
    boroczkyLineForm (α - 2 * Real.pi) = -boroczkyLineForm α := by
  have h := boroczkyLineForm_add_two_pi (α - 2 * Real.pi)
  rw [show α - 2 * Real.pi + 2 * Real.pi = α by ring] at h
  exact neg_eq_iff_eq_neg.mp h.symm

lemma d6PolyEquiv_sr_zero_boroczkyLineForm (α : ℝ) :
    d6PolyEquiv (DihedralGroup.sr 0) (boroczkyLineForm α) = -boroczkyLineForm (-α) := by
  rw [boroczkyLineForm_def, boroczkyLineForm_def]
  simp only [map_sub, map_add, map_mul, d6PolyEquiv_C, d6PolyEquiv_sr_zero_xPoly,
    d6PolyEquiv_sr_zero_yPoly, d6PolyEquiv_zPoly]
  rw [show (-α) / 2 = -(α / 2) by ring, show 3 * (-α) / 2 = -(3 * α / 2) by ring,
    Real.sin_neg, Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg, map_neg]; ring

lemma d6PolyEquiv_r_one_boroczkyLineForm (α : ℝ) :
    d6PolyEquiv (DihedralGroup.r 1) (boroczkyLineForm α) =
      -boroczkyLineForm (α + 2 * Real.pi / 3) := by
  rw [boroczkyLineForm_def, boroczkyLineForm_def]
  simp only [map_sub, map_add, map_mul, d6PolyEquiv_C, d6PolyEquiv_r_one_xPoly,
    d6PolyEquiv_r_one_yPoly, d6PolyEquiv_zPoly]
  rw [show (α + 2 * Real.pi / 3) / 2 = α / 2 + Real.pi / 3 by ring,
    show 3 * (α + 2 * Real.pi / 3) / 2 = 3 * α / 2 + Real.pi by ring,
    Real.sin_add, Real.cos_add, Real.sin_add_pi, Real.sin_pi_div_three, Real.cos_pi_div_three]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, map_add, map_sub, map_mul,
    map_neg, neg_div]; ring

/-- Action of the reflection `sr 0` on $L_0$: $L_0 \mapsto -L_0$. -/
theorem d6PolyEquiv_sr_zero_boroczkyLine_zero {n : ℕ} (hn : 0 < n) :
    d6PolyEquiv (DihedralGroup.sr 0) (boroczkyLine n ⟨0, hn⟩) = -boroczkyLine n ⟨0, hn⟩ := by
  simp [boroczkyLine_def, d6PolyEquiv_sr_zero_boroczkyLineForm]

/-- Action of the reflection `sr 0` on $L_j$ ($j \neq 0$): $L_j \mapsto L_{n - j}$. -/
theorem d6PolyEquiv_sr_zero_boroczkyLine_ne_zero {n : ℕ} {j : Fin n} (hj : j.val ≠ 0) :
    d6PolyEquiv (DihedralGroup.sr 0) (boroczkyLine n j) =
      boroczkyLine n ⟨n - j.val, by omega⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  rw [boroczkyLine_def, boroczkyLine_def, d6PolyEquiv_sr_zero_boroczkyLineForm,
    show -(2 * Real.pi * (j : ℝ) / (n : ℝ)) =
      2 * Real.pi * ((n - j.val : ℕ) : ℝ) / (n : ℝ) - 2 * Real.pi by
        rw [Nat.cast_sub (le_of_lt j.isLt)]; field_simp [hn_pos.ne']; ring,
    boroczkyLineForm_sub_two_pi, neg_neg]

/-- Action of the rotation `r 1` on $L_j$ when $j + n/3 < n$: $L_j \mapsto -L_{j + n/3}$. -/
theorem d6PolyEquiv_r_one_boroczkyLine_lt {n : ℕ} (h3 : 3 ∣ n) {j : Fin n}
    (hj : j.val + n / 3 < n) :
    d6PolyEquiv (DihedralGroup.r 1) (boroczkyLine n j) =
      -boroczkyLine n ⟨j.val + n / 3, hj⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  rw [boroczkyLine_def, boroczkyLine_def, d6PolyEquiv_r_one_boroczkyLineForm,
    show 2 * Real.pi * (j : ℝ) / (n : ℝ) + 2 * Real.pi / 3 =
      2 * Real.pi * ((j.val + n / 3 : ℕ) : ℝ) / (n : ℝ) by
        rw [Nat.cast_add, nat_div_three_cast h3]; field_simp [hn_pos.ne']]

/-- Action of the rotation `r 1` on $L_j$ when $n \le j + n/3$: $L_j \mapsto L_{j + n/3 - n}$. -/
theorem d6PolyEquiv_r_one_boroczkyLine_ge {n : ℕ} (h3 : 3 ∣ n) {j : Fin n}
    (hj : n ≤ j.val + n / 3) :
    d6PolyEquiv (DihedralGroup.r 1) (boroczkyLine n j) =
      boroczkyLine n ⟨j.val + n / 3 - n, by omega⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  rw [boroczkyLine_def, boroczkyLine_def, d6PolyEquiv_r_one_boroczkyLineForm,
    show 2 * Real.pi * (j : ℝ) / (n : ℝ) + 2 * Real.pi / 3 =
      2 * Real.pi * ((j.val + n / 3 - n : ℕ) : ℝ) / (n : ℝ) + 2 * Real.pi by
        rw [Nat.cast_sub hj, Nat.cast_add, nat_div_three_cast h3]; field_simp [hn_pos.ne']; ring,
    boroczkyLineForm_add_two_pi, neg_neg]

private def d6LineFun (n : ℕ) (hn : 3 ≤ n) : DihedralGroup 3 → Fin n → Fin n
  | DihedralGroup.r m, j => ⟨(j.val + m.val * (n / 3)) % n, Nat.mod_lt _ (by omega)⟩
  | DihedralGroup.sr m, j => ⟨(n - (j.val + m.val * (n / 3)) % n) % n, Nat.mod_lt _ (by omega)⟩

private lemma d6LineFun_zmod {n : ℕ} (hn : 3 ≤ n) (g : DihedralGroup 3) (j : Fin n) :
    ((d6LineFun n hn g j).val : ZMod n) =
      match g with
      | DihedralGroup.r m => (j.val : ZMod n) + (m.val : ZMod n) * ((n / 3 : ℕ) : ZMod n)
      | DihedralGroup.sr m => -((j.val : ZMod n) + (m.val : ZMod n) * ((n / 3 : ℕ) : ZMod n)) := by
  have hmod : ∀ x : ℕ, ((x % n : ℕ) : ZMod n) = (x : ZMod n) := fun x ↦ by
    calc ((x % n : ℕ) : ZMod n) = ((n * (x / n) + x % n : ℕ) : ZMod n) := by simp
      _ = (x : ZMod n) := by rw [Nat.div_add_mod]
  cases g with
  | r m => simp only [d6LineFun, hmod, Nat.cast_add, Nat.cast_mul]
  | sr m =>
    have hlt : (j.val + m.val * (n / 3)) % n ≤ n := le_of_lt (Nat.mod_lt _ (by omega))
    simp only [d6LineFun, hmod, Nat.cast_sub hlt, ZMod.natCast_self, zero_sub,
      Nat.cast_add, Nat.cast_mul]

private lemma d6LineFun_one {n : ℕ} (hn : 3 ≤ n) (j : Fin n) : d6LineFun n hn 1 j = j := by
  change d6LineFun n hn (DihedralGroup.r 0) j = j
  ext; simp [d6LineFun, Nat.mod_eq_of_lt j.isLt]

private lemma d6LineFun_mul {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (g h : DihedralGroup 3) (j : Fin n) :
    d6LineFun n hn (g * h) j = d6LineFun n hn g (d6LineFun n hn h j) := by
  have : NeZero n := ⟨by omega⟩
  have h3k := three_mul_div_three_zmod h3
  have hz_add : ∀ a b : ZMod 3,
      ((a + b).val : ZMod n) * ((n / 3 : ℕ) : ZMod n) =
        ((a.val : ZMod n) + (b.val : ZMod n)) * ((n / 3 : ℕ) : ZMod n) := fun a b ↦ by
    have hcast : ((a.val + b.val : ℕ) : ZMod n) =
        ((3 * ((a.val + b.val) / 3) + (a + b).val : ℕ) : ZMod n) := by
      rw [ZMod.val_add, Nat.div_add_mod]
    push_cast at hcast
    linear_combination -(((a.val + b.val) / 3 : ℕ) : ZMod n) * h3k -
      ((n / 3 : ℕ) : ZMod n) * hcast
  have hz_sub : ∀ a b : ZMod 3,
      ((a - b).val : ZMod n) * ((n / 3 : ℕ) : ZMod n) =
        ((a.val : ZMod n) - (b.val : ZMod n)) * ((n / 3 : ℕ) : ZMod n) := fun a b ↦ by
    have h := hz_add (a - b) b; rw [sub_add_cancel] at h; linear_combination -h
  apply (finEquivZMod n).injective; simp only [finEquivZMod_apply]
  cases g with
  | r a => cases h with
    | r b => simp only [DihedralGroup.r_mul_r, d6LineFun_zmod hn]; linear_combination hz_add a b
    | sr b => simp only [DihedralGroup.r_mul_sr, d6LineFun_zmod hn]; linear_combination -hz_sub b a
  | sr a => cases h with
    | r b => simp only [DihedralGroup.sr_mul_r, d6LineFun_zmod hn]; linear_combination -hz_add a b
    | sr b => simp only [DihedralGroup.sr_mul_sr, d6LineFun_zmod hn]; linear_combination hz_sub b a

/-- The induced $D_6$-action on line indices `Fin n` (for $n \ge 3$ with $3 \mid n$). -/
def d6LinePerm (n : ℕ) (hn : 3 ≤ n) (h3 : 3 ∣ n) : DihedralGroup 3 →* Equiv.Perm (Fin n) where
  toFun g :=
    { toFun := d6LineFun n hn g
      invFun := d6LineFun n hn g⁻¹
      left_inv j := by rw [← d6LineFun_mul hn h3, inv_mul_cancel, d6LineFun_one]
      right_inv j := by rw [← d6LineFun_mul hn h3, mul_inv_cancel, d6LineFun_one] }
  map_one' := by ext j; exact congr_arg Fin.val (d6LineFun_one hn j)
  map_mul' g h := by ext j; exact congr_arg Fin.val (d6LineFun_mul hn h3 g h j)

lemma d6LinePerm_r_one_val {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (j : Fin n) :
    (d6LinePerm n hn h3 (DihedralGroup.r 1) j).val = (j.val + n / 3) % n := by
  unfold d6LinePerm; change (d6LineFun n hn (DihedralGroup.r 1) j).val = (j.val + n / 3) % n
  have h1 : (1 : ZMod 3).val = 1 := rfl; simp [d6LineFun, h1]

lemma d6LinePerm_sr_zero_val {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (j : Fin n) :
    (d6LinePerm n hn h3 (DihedralGroup.sr 0) j).val = (n - j.val) % n := by
  unfold d6LinePerm; change (d6LineFun n hn (DihedralGroup.sr 0) j).val = (n - j.val) % n
  have h0 : (0 : ZMod 3).val = 0 := rfl; simp [d6LineFun, h0, Nat.mod_eq_of_lt j.isLt]

lemma d6LinePerm_zmod {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (g : DihedralGroup 3) (j : Fin n) :
    ((d6LinePerm n hn h3 g j).val : ZMod n) =
      match g with
      | DihedralGroup.r m => (j.val : ZMod n) + (m.val : ZMod n) * ((n / 3 : ℕ) : ZMod n)
      | DihedralGroup.sr m => -((j.val : ZMod n) + (m.val : ZMod n) * ((n / 3 : ℕ) : ZMod n)) := by
  unfold d6LinePerm; exact d6LineFun_zmod hn g j

/-- Every $g \in D_6$ maps each line form $L_j$ to $\pm L_{\sigma_g(j)}$. -/
theorem exists_sign_d6PolyEquiv_boroczkyLine {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (g : DihedralGroup 3) (j : Fin n) :
    ∃ s : ℤˣ, d6PolyEquiv g (boroczkyLine n j) =
      ((s : ℤ) : ℂ) • boroczkyLine n (d6LinePerm n hn h3 g j) := by
  revert j
  refine d6_forall_of_gens (fun g ↦ ∀ k : Fin n, ∃ s : ℤˣ,
    d6PolyEquiv g (boroczkyLine n k) = ((s : ℤ) : ℂ) • boroczkyLine n (d6LinePerm n hn h3 g k))
    (fun k ↦ ⟨1, by simp⟩) ?_ ?_ ?_ g
  · intro k; by_cases hlt : k.val + n / 3 < n
    · refine ⟨-1, ?_⟩
      rw [d6PolyEquiv_r_one_boroczkyLine_lt h3 hlt,
        show d6LinePerm n hn h3 (DihedralGroup.r 1) k = ⟨k.val + n / 3, hlt⟩ from
          Fin.ext (by rw [d6LinePerm_r_one_val, Nat.mod_eq_of_lt hlt])]; simp
    · have hge : n ≤ k.val + n / 3 := Nat.le_of_not_lt hlt
      refine ⟨1, ?_⟩
      rw [d6PolyEquiv_r_one_boroczkyLine_ge h3 hge,
        show d6LinePerm n hn h3 (DihedralGroup.r 1) k = ⟨k.val + n / 3 - n, by omega⟩ from
          Fin.ext (by
            rw [d6LinePerm_r_one_val, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)])]; simp
  · intro k; by_cases hk0 : k.val = 0
    · refine ⟨-1, ?_⟩
      rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, d6PolyEquiv_sr_zero_boroczkyLine_zero (by omega),
        show d6LinePerm n hn h3 (DihedralGroup.sr 0) ⟨0, by omega⟩ = ⟨0, by omega⟩ from
          Fin.ext (by simp [d6LinePerm_sr_zero_val])]; simp
    · refine ⟨1, ?_⟩
      rw [d6PolyEquiv_sr_zero_boroczkyLine_ne_zero hk0,
        show d6LinePerm n hn h3 (DihedralGroup.sr 0) k = ⟨n - k.val, by omega⟩ from
          Fin.ext (by rw [d6LinePerm_sr_zero_val, Nat.mod_eq_of_lt (by omega)])]; simp
  · intro g₁ g₂ h₁ h₂ k
    rcases h₂ k with ⟨s₂, hs₂⟩; rcases h₁ (d6LinePerm n hn h3 g₂ k) with ⟨s₁, hs₁⟩
    refine ⟨s₁ * s₂, ?_⟩
    rw [d6PolyEquiv_mul, hs₂, map_smul, hs₁, smul_smul, map_mul]; simp [mul_comm]

/-- $D_6$-equivariance of point-line incidence in $\mathcal{L}_n$. -/
theorem vanishesAt_d6ProjEquiv_boroczkyLine_iff {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (g : DihedralGroup 3) (P : ProjPlane) (j : Fin n) :
    vanishesAt (d6ProjEquiv g P) (boroczkyLine n (d6LinePerm n hn h3 g j)) ↔
      vanishesAt P (boroczkyLine n j) := by
  rw [vanishesAt_d6ProjEquiv_iff g P (isHomogeneous_boroczkyLine n _)]
  rcases exists_sign_d6PolyEquiv_boroczkyLine hn h3 g⁻¹ (d6LinePerm n hn h3 g j) with ⟨s, hs⟩
  rw [hs, show d6LinePerm n hn h3 g⁻¹ (d6LinePerm n hn h3 g j) = j by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]]
  have hsne : ((s : ℤ) : ℂ) ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  induction P using Projectivization.ind with | h v hv =>
  have hhom : (((s : ℤ) : ℂ) • boroczkyLine n j).IsHomogeneous 1 := by
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) ((s : ℤ) : ℂ)).mul
      (isHomogeneous_boroczkyLine n j)
  rw [vanishesAt_mk_iff_of_isHomogeneous _ _ hhom,
    vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n j),
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_eq_zero]
  simp [hsne]

/-- The $D_6$-action preserves the line multiplicity of every projective point. -/
theorem lineMultiplicity_d6ProjEquiv {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (g : DihedralGroup 3) (P : ProjPlane) :
    lineMultiplicity n (d6ProjEquiv g P) = lineMultiplicity n P := by
  rw [lineMultiplicity_def, lineMultiplicity_def]
  have himg : {j : Fin n | vanishesAt (d6ProjEquiv g P) (boroczkyLine n j)} =
      (d6LinePerm n hn h3 g) '' {j : Fin n | vanishesAt P (boroczkyLine n j)} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hk ↦ ⟨(d6LinePerm n hn h3 g)⁻¹ k,
        by rwa [← vanishesAt_d6ProjEquiv_boroczkyLine_iff hn h3 g P, perm_apply_inv_self],
        perm_apply_inv_self _ k⟩,
      fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (vanishesAt_d6ProjEquiv_boroczkyLine_iff hn h3 g P j).mpr hj⟩
  rw [himg, Set.ncard_image_of_injective _ (d6LinePerm n hn h3 g).injective]

/-- Proposition (`prop: D6 action on triple pts`): For $n \ge 3$ with $3 \mid n$, the $D_6$-action
on $\mathbb{P}^2$ preserves $\mathcal{B}_n$. -/
theorem d6ProjEquiv_mem_boroczkyTriplePoints {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (g : DihedralGroup 3) {P : ProjPlane} (hP : P ∈ boroczkyTriplePoints n) :
    d6ProjEquiv g P ∈ boroczkyTriplePoints n := by
  rw [mem_boroczkyTriplePoints_iff, lineMultiplicity_d6ProjEquiv hn h3 g P]
  exact (mem_boroczkyTriplePoints_iff n P).mp hP

/-- The induced `MulAction` of $D_6$ on $\mathcal{B}_n$ ($n \ge 3$, $3 \mid n$). -/
@[instance_reducible]
noncomputable def instMulActionD6BoroczkyTriplePoints {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    MulAction (DihedralGroup 3) (boroczkyTriplePoints n) where
  smul g P := ⟨d6ProjEquiv g P.1, d6ProjEquiv_mem_boroczkyTriplePoints hn h3 g P.2⟩
  one_smul P := Subtype.ext (d6ProjEquiv_one P.1)
  mul_smul g h P := Subtype.ext (d6ProjEquiv_mul g h P.1)

/-- The induced $D_6$-action on `zeroSumTriples n`. -/
def d6TripleAction {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (g : DihedralGroup 3)
    (t : zeroSumTriples n) : zeroSumTriples n :=
  ⟨t.1.image (d6LinePerm n hn h3 g), by
    have : NeZero n := ⟨by omega⟩
    have ht := mem_zeroSumTriples_iff.mp t.2
    rw [mem_zeroSumTriples_iff]
    refine ⟨by rw [Finset.card_image_of_injective _ (d6LinePerm n hn h3 g).injective, ht.1], ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (d6LinePerm n hn h3 g).injective h),
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    have hsum0 : ∑ i ∈ t.1, (i.val : ZMod n) = 0 := by
      rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact ht.2
    have h3k := three_mul_div_three_zmod h3
    cases g with
    | r m =>
      simp_rw [d6LinePerm_zmod hn h3 (DihedralGroup.r m)]
      rw [Finset.sum_add_distrib, hsum0, zero_add, Finset.sum_const, ht.1, nsmul_eq_mul]
      linear_combination (m.val : ZMod n) * h3k
    | sr m =>
      simp_rw [d6LinePerm_zmod hn h3 (DihedralGroup.sr m)]
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hsum0, zero_add, Finset.sum_const,
        ht.1, nsmul_eq_mul]
      linear_combination -(m.val : ZMod n) * h3k⟩

lemma d6TripleAction_val {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) (g : DihedralGroup 3)
    (t : zeroSumTriples n) :
    (d6TripleAction hn h3 g t).1 = t.1.image (d6LinePerm n hn h3 g) := by
  unfold d6TripleAction; rfl

/-- The bijection `boroczkyTriplePointsEquiv` is $D_6$-equivariant. -/
theorem boroczkyTriplePointsEquiv_d6ProjEquiv {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n)
    (g : DihedralGroup 3) (P : boroczkyTriplePoints n) :
    boroczkyTriplePointsEquiv n
        ⟨d6ProjEquiv g P.1, d6ProjEquiv_mem_boroczkyTriplePoints hn h3 g P.2⟩ =
      d6TripleAction hn h3 g (boroczkyTriplePointsEquiv n P) := by
  ext k; rw [mem_boroczkyTriplePointsEquiv_iff, d6TripleAction_val, Finset.mem_image]
  exact ⟨fun hk ↦ ⟨(d6LinePerm n hn h3 g)⁻¹ k,
      by rwa [mem_boroczkyTriplePointsEquiv_iff,
        ← vanishesAt_d6ProjEquiv_boroczkyLine_iff hn h3 g P.1, perm_apply_inv_self],
      perm_apply_inv_self _ k⟩,
    fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (vanishesAt_d6ProjEquiv_boroczkyLine_iff hn h3 g P.1 j).mpr
      ((mem_boroczkyTriplePointsEquiv_iff P j).mp hj)⟩

/-- The rotation `r 1` fixes the product of all $n$ Böröczky lines when $3 \mid n$. -/
theorem d6PolyEquiv_r_one_boroczkyLineProduct {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    d6PolyEquiv (DihedralGroup.r 1) (boroczkyLineProduct n) = boroczkyLineProduct n := by
  rw [boroczkyLineProduct_def, map_prod]
  let σ := d6LinePerm n hn h3 (DihedralGroup.r 1)
  have hterm : ∀ j : Fin n,
      d6PolyEquiv (DihedralGroup.r 1) (boroczkyLine n j) =
        (if j.val + n / 3 < n then (-1 : CoordRing) else 1) * boroczkyLine n (σ j) := fun j ↦ by
    by_cases hlt : j.val + n / 3 < n
    · simp only [hlt, ite_true]
      rw [d6PolyEquiv_r_one_boroczkyLine_lt h3 hlt,
        show σ j = ⟨j.val + n / 3, hlt⟩ from
          Fin.ext (by rw [d6LinePerm_r_one_val, Nat.mod_eq_of_lt hlt])]; ring
    · have hge : n ≤ j.val + n / 3 := Nat.le_of_not_lt hlt
      simp only [hlt, ite_false]
      rw [d6PolyEquiv_r_one_boroczkyLine_ge h3 hge,
        show σ j = ⟨j.val + n / 3 - n, by omega⟩ from
          Fin.ext (by
            rw [d6LinePerm_r_one_val, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)])]; ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.val + n / 3 < n).card = 2 * (n / 3) := by
    rw [← Finset.card_range (2 * (n / 3))]
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by simp only [Finset.mem_range] at hm; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
           omega, rfl⟩)
  have hsign : (∏ j : Fin n, if j.val + n / 3 < n then (-1 : CoordRing) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_lt, pow_mul]
    norm_num
  rw [hsign, one_mul, Equiv.prod_comp σ (fun j ↦ boroczkyLine n j)]

/-- The reflection `sr 0` negates the product of all $n$ Böröczky lines. -/
theorem d6PolyEquiv_sr_zero_boroczkyLineProduct {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    d6PolyEquiv (DihedralGroup.sr 0) (boroczkyLineProduct n) = -boroczkyLineProduct n := by
  rw [boroczkyLineProduct_def, map_prod]
  let τ := d6LinePerm n hn h3 (DihedralGroup.sr 0)
  have hterm : ∀ j : Fin n,
      d6PolyEquiv (DihedralGroup.sr 0) (boroczkyLine n j) =
        (if j.val = 0 then (-1 : CoordRing) else 1) * boroczkyLine n (τ j) := fun j ↦ by
    by_cases hj0 : j.val = 0
    · simp only [hj0, ite_true]
      rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, d6PolyEquiv_sr_zero_boroczkyLine_zero (by omega),
        show τ ⟨0, by omega⟩ = ⟨0, by omega⟩ from Fin.ext (by simp [τ, d6LinePerm_sr_zero_val])]
      ring
    · simp only [hj0, ite_false]
      rw [d6PolyEquiv_sr_zero_boroczkyLine_ne_zero hj0,
        show τ j = ⟨n - j.val, by omega⟩ from
          Fin.ext (by rw [d6LinePerm_sr_zero_val, Nat.mod_eq_of_lt (by omega)])]; ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hsign : (∏ j : Fin n, if j.val = 0 then (-1 : CoordRing) else 1) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      show (Finset.univ.filter fun j : Fin n ↦ j.val = 0) = {⟨0, by omega⟩} by
        ext j; simp [Fin.ext_iff], Finset.prod_singleton]
  rw [hsign, Equiv.prod_comp τ (fun j ↦ boroczkyLine n j)]; ring

/-- The product $\prod_{j = 0}^{n - 1} L_j$ is skew-invariant under $D_6$ whenever $n \ge 3$ and
$3 \mid n$. -/
theorem isSkewInvariant_boroczkyLineProduct {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    IsSkewInvariant (boroczkyLineProduct n) := by
  rw [isSkewInvariant_iff]
  refine d6_forall_of_gens _ (by simp)
    (by simpa using d6PolyEquiv_r_one_boroczkyLineProduct hn h3)
    (by simpa using d6PolyEquiv_sr_zero_boroczkyLineProduct hn h3) ?_
  intro g₁ g₂ h₁ h₂
  rw [d6PolyEquiv_mul, h₂, map_smul, h₁, smul_smul, map_mul]; simp [mul_comm]


end Papers.arxiv_2510_17029

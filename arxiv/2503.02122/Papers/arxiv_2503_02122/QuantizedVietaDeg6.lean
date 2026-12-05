module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.AlgebraicEquations
public import Papers.arxiv_2503_02122.QRealSymmetries
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Quantized Vieta Relations, Examples, and $D_3$ Galois Symmetry in Degree 6

Formalizes Section 5.2 (lines 1536–1663) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`) for
the reciprocal sextic family $x^6 - 3x^5 - bx^4 + (2b+5)x^3 - bx^2 - 3x + 1 = 0$ ($b \ge 1$) under
standard Lean axioms:

1. **Canonical roots, irrationality, and Fig. `\ref{galois6}`**: constructs `deg6Roots b`,
   proves distinctness, exhaustiveness, unconditional irrationality ($b \ge 1$), and $J,\Gamma$
   actions.
2. **All $12 + 3$ pairwise relations and Prop. `\ref{Vieta6}`**: defines `deg6QRoots`,
   $B_1, B_2$, and $\Sigma_1\dots\Sigma_6$, proves all 15 pairwise relations, orbit cubics, and
   Prop. `\ref{Vieta6}`.
3. **Examples $b = 2, 3$**: solves $b = 2$ via quantized quadratics, proves sharp
   $\Sigma_1 = q^2 + 2q + 3 - 2q^{-1} - q^{-2}$ and discrepancy witness vs line 1644
   ($q + 2q^2 + 3q^3 + 2q^4 + q^5$), and verifies $b = 3$ cubic splitting and $B_1 \ne B_2$.
4. **Galois $D_3$ remark**: proves `Subgroup.closure {permJ6, permGamma6} ≃* DihedralGroup 3`,
   `(poly6 b).Gal ≃* DihedralGroup 3` for irreducible `poly6 b` ($b \ge 1$), line 1661 commuting
   witness, and reducible Galois orders `2` ($b=2$) and `3` ($b=3$).

## Source correspondence
* Section 5.2 (eq. `\eqref{eq6}`, Prop. `\ref{Vieta6}`, Fig. `\ref{galois6}`, $b = 2,3$, Galois
  remark; lines 1536–1663) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).

## Formalization notes
* Line 1644 ($b = 2$): printed $\Sigma_1 = q + 2q^2 + 3q^3 + 2q^4 + q^5$ vs true
  $q^2 + 2q + 3 - 2q^{-1} - q^{-2}$ (`deg6_b_two_sigma1`, `deg6_b_two_sigma1_ne_printed`).
* Line 1661: printed $(1~3~5)(2~6~4)$ commutes with $(1~2)(3~6)(4~5)$, giving an abelian order-6
  group $\not\simeq D_3$, instead of Fig. `\ref{galois6}`'s $(1~5~3)(2~6~4)$
  (`deg6_printed_gens_commute_card_six`).
-/

public section

namespace Papers.arxiv_2503_02122

open Polynomial HahnSeries
open scoped LaurentSeries MatrixGroups OnePoint

/-! ### 1. Canonical Roots, Irrationality, and Figure `\ref{galois6}` Symmetries -/

/-- The order-3 modular element `Γ = T * S = !![1, -1; 1, 0]` in `PGL(2, ℤ)`. -/
def pglGamma : PGL(2, ℤ) := ModularGroup.pglT * ModularGroup.pglS
theorem pglGamma_def : pglGamma = ModularGroup.pglT * ModularGroup.pglS := by rfl
@[simp] theorem pglGamma_pow_three : pglGamma ^ 3 = 1 := by
  rw [pglGamma_def, ModularGroup.pglT_mul_pglS_pow_three]

/-- `(0 1)(2 5)(3 4)` (1-based `(1 2)(3 6)(4 5)`), `J`-action in Figure `\ref{galois6}`. -/
def permJ6 : Equiv.Perm (Fin 6) :=
  ⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩

@[simp, grind =] theorem permJ6_apply (i : Fin 6) :
    permJ6 i = match i with | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 := by
  fin_cases i <;> rfl

@[simp] theorem permJ6_sq : permJ6 ^ 2 = 1 := by decide

/-- `(0 4 2)(1 5 3)` (1-based `(1 5 3)(2 6 4)`), `Γ`-action in Figure `\ref{galois6}`. -/
def permGamma6 : Equiv.Perm (Fin 6) :=
  ⟨![4, 5, 0, 1, 2, 3], ![2, 3, 4, 5, 0, 1], by decide, by decide⟩

@[simp, grind =] theorem permGamma6_apply (i : Fin 6) :
    permGamma6 i = match i with | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 3 := by
  fin_cases i <;> rfl

@[simp] theorem permGamma6_cube : permGamma6 ^ 3 = 1 := by decide

/-- `(0 2 4)(1 5 3)` (1-based `(1 3 5)(2 6 4)`) printed on line 1661. -/
def permGamma6Printed : Equiv.Perm (Fin 6) :=
  ⟨![2, 5, 4, 1, 0, 3], ![4, 3, 0, 5, 2, 1], by decide, by decide⟩

@[simp, grind =] theorem permGamma6Printed_apply (i : Fin 6) :
    permGamma6Printed i =
      match i with | 0 => 2 | 1 => 5 | 2 => 4 | 3 => 1 | 4 => 0 | 5 => 3 := by
  fin_cases i <;> rfl

/-- Upper quadratic resolvent root `u₁ = (1 + √(4b - 3)) / 2`. -/
noncomputable def deg6U1 (b : ℤ) : ℝ := (1 + Real.sqrt (4 * (b : ℝ) - 3)) / 2
/-- Lower quadratic resolvent root `u₂ = (1 - √(4b - 3)) / 2`. -/
noncomputable def deg6U2 (b : ℤ) : ℝ := (1 - Real.sqrt (4 * (b : ℝ) - 3)) / 2

theorem deg6U1_def (b : ℤ) : deg6U1 b = (1 + Real.sqrt (4 * (b : ℝ) - 3)) / 2 := by rfl
theorem deg6U2_def (b : ℤ) : deg6U2 b = (1 - Real.sqrt (4 * (b : ℝ) - 3)) / 2 := by rfl

private lemma deg6U1_ne_deg6U2 {b : ℤ} (hb : 1 ≤ b) : deg6U1 b ≠ deg6U2 b := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq : 1 ≤ Real.sqrt (4 * (b : ℝ) - 3) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
  rw [deg6U1_def, deg6U2_def]; linarith

private lemma deg6U_quad {b : ℤ} (hb : 1 ≤ b) (u : ℝ) (hu : u = deg6U1 b ∨ u = deg6U2 b) :
    u ^ 2 - u - ((b : ℝ) - 1) = 0 := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq : Real.sqrt (4 * (b : ℝ) - 3) ^ 2 = 4 * (b : ℝ) - 3 := Real.sq_sqrt (by linarith)
  rcases hu with rfl | rfl <;> simp only [deg6U1_def, deg6U2_def, div_pow] <;>
    linear_combination (1 / 4 : ℝ) * hsq

private lemma exists_deg6Seed (b : ℤ) :
    ∃ d > (1 : ℝ), d ^ 3 - (deg6U1 b + 1) * d ^ 2 + (deg6U1 b - 2) * d + 1 = 0 := by
  set u := deg6U1 b; let g : ℝ → ℝ := fun x ↦ x ^ 3 - (u + 1) * x ^ 2 + (u - 2) * x + 1
  set N : ℝ := 3 + (u + 1) ^ 2 + (u - 2) ^ 2
  have hN_gt : 1 < N := by nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 2)]
  have hN_ge : 0 ≤ g N := by
    have h1 : u + 1 ≤ (u + 1) ^ 2 + 1 := by nlinarith [sq_nonneg (u + 1 - 1 / 2)]
    have hA : (1 + (u - 2) ^ 2) * N ^ 2 ≤ (N - (u + 1)) * N ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (sq_nonneg N)
    have hB : (2 - u) * N ≤ (1 + (u - 2) ^ 2) * N ^ 2 := by
      nlinarith [hN_gt, sq_nonneg (u - 2 + 1 / 2), sq_nonneg (u - 2)]
    dsimp [g]; linarith
  obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc hN_gt.le
    (by fun_prop : Continuous g).continuousOn ⟨by simp [g]; ring_nf; norm_num, hN_ge⟩
  exact ⟨d, lt_of_le_of_ne hd_mem.1 fun hd1 ↦ by
    rw [← hd1] at hd_eq; simp [g] at hd_eq; linarith, hd_eq⟩

/-- Distinguished seed root `x₁ > 1` of `x^3 - (u₁ + 1) x^2 + (u₁ - 2) x + 1 = 0` (`1 ≤ b`). -/
noncomputable def deg6Seed (b : ℤ) : ℝ :=
  if 1 ≤ b then Classical.choose (exists_deg6Seed b) else 2

theorem deg6Seed_gt_one {b : ℤ} (hb : 1 ≤ b) : 1 < deg6Seed b := by
  rw [deg6Seed, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  exact (Classical.choose_spec (exists_deg6Seed b)).1

theorem deg6Seed_cubic {b : ℤ} (hb : 1 ≤ b) :
    deg6Seed b ^ 3 - (deg6U1 b + 1) * deg6Seed b ^ 2 + (deg6U1 b - 2) * deg6Seed b + 1 = 0 := by
  rw [deg6Seed, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
  exact (Classical.choose_spec (exists_deg6Seed b)).2

private lemma deg6Seed_ne {b : ℤ} (hb : 1 ≤ b) :
    deg6Seed b ≠ 0 ∧ deg6Seed b - 1 ≠ 0 ∧ 1 - deg6Seed b ≠ 0 :=
  have h := deg6Seed_gt_one hb; ⟨by linarith, by linarith, by linarith⟩

/-- Canonical ordering `0 ↦ x₁, ..., 5 ↦ x₆` of the six real roots of `poly6 b`. -/
noncomputable def deg6Roots (b : ℤ) (i : Fin 6) : ℝ :=
  let x₁ := deg6Seed b
  match i with
  | 0 => x₁ | 1 => 1 / x₁ | 2 => -1 / (x₁ - 1)
  | 3 => x₁ / (x₁ - 1) | 4 => (x₁ - 1) / x₁ | 5 => 1 - x₁

theorem deg6Roots_def (b : ℤ) (i : Fin 6) :
    deg6Roots b i = let x₁ := deg6Seed b
      match i with
      | 0 => x₁ | 1 => 1 / x₁ | 2 => -1 / (x₁ - 1)
      | 3 => x₁ / (x₁ - 1) | 4 => (x₁ - 1) / x₁ | 5 => 1 - x₁ := by rfl

@[simp, grind =] theorem deg6Roots_zero (b : ℤ) : deg6Roots b 0 = deg6Seed b := by rfl
@[simp, grind =] theorem deg6Roots_one (b : ℤ) : deg6Roots b 1 = 1 / deg6Seed b := by rfl
@[simp, grind =] theorem deg6Roots_two (b : ℤ) : deg6Roots b 2 = -1 / (deg6Seed b - 1) := by rfl
@[simp, grind =] theorem deg6Roots_three (b : ℤ) :
    deg6Roots b 3 = deg6Seed b / (deg6Seed b - 1) := by rfl
@[simp, grind =] theorem deg6Roots_four (b : ℤ) :
    deg6Roots b 4 = (deg6Seed b - 1) / deg6Seed b := by rfl
@[simp, grind =] theorem deg6Roots_five (b : ℤ) : deg6Roots b 5 = 1 - deg6Seed b := by rfl

/-- Exact sign and interval separation: `x₃ < 0 < x₅ < 1 < x₁` and `x₆ < 0 < x₂ < 1 < x₄`. -/
theorem deg6Roots_intervals {b : ℤ} (hb : 1 ≤ b) :
    1 < deg6Roots b 0 ∧ deg6Roots b 1 ∈ Set.Ioo 0 1 ∧ deg6Roots b 2 < 0 ∧
      1 < deg6Roots b 3 ∧ deg6Roots b 4 ∈ Set.Ioo 0 1 ∧ deg6Roots b 5 < 0 := by
  have hx1 := deg6Seed_gt_one hb; have hx0 : 0 < deg6Seed b := by linarith
  have hx1m : 0 < deg6Seed b - 1 := sub_pos.mpr hx1
  exact ⟨hx1, ⟨one_div_pos.mpr hx0,
      by rw [deg6Roots_one, one_div]; exact inv_lt_one_of_one_lt₀ hx1⟩,
    div_neg_of_neg_of_pos (by norm_num) hx1m, by rw [deg6Roots_three, one_lt_div hx1m]; linarith,
    ⟨div_pos hx1m hx0, by rw [deg6Roots_four, div_lt_one hx0]; linarith⟩,
    by rw [deg6Roots_five]; linarith⟩

/-- Cubic equations satisfied by the odd- and even-index `Γ`-orbits (`1 ≤ b`). -/
theorem deg6Roots_cubic_orbit {b : ℤ} (hb : 1 ≤ b) :
    (∀ i ∈ ({0, 2, 4} : Finset (Fin 6)),
      deg6Roots b i ^ 3 - (deg6U1 b + 1) * deg6Roots b i ^ 2 +
        (deg6U1 b - 2) * deg6Roots b i + 1 = 0) ∧
    (∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      deg6Roots b i ^ 3 - (deg6U2 b + 1) * deg6Roots b i ^ 2 +
        (deg6U2 b - 2) * deg6Roots b i + 1 = 0) := by
  have hc := deg6Seed_cubic hb; obtain ⟨hx0, hx1m, _⟩ := deg6Seed_ne hb
  have hu : deg6U2 b = 1 - deg6U1 b := by rw [deg6U1_def, deg6U2_def]; ring
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;> rcases hi with rfl | rfl | rfl
  · exact hc
  · rw [deg6Roots_two]; field_simp; linear_combination hc
  · rw [deg6Roots_four]; field_simp; linear_combination -hc
  · rw [deg6Roots_one, hu]; field_simp; linear_combination hc
  · rw [deg6Roots_three, hu]; field_simp; linear_combination -hc
  · rw [deg6Roots_five, hu]; linear_combination -hc

/-- Every `deg6Roots b i` is a real root of `poly6 b` when `1 ≤ b`. -/
theorem deg6Roots_isRoot {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    ((poly6 b).map (algebraMap ℚ ℝ)).eval (deg6Roots b i) = 0 := by
  have hpol (u x : ℝ) (hu : u ^ 2 - u - ((b : ℝ) - 1) = 0)
      (hx : x ^ 3 - (u + 1) * x ^ 2 + (u - 2) * x + 1 = 0) :
      ((poly6 b).map (algebraMap ℚ ℝ)).eval x = 0 := by
    have hQ : x ^ 3 - x ^ 2 - 2 * x + 1 = u * (x * (x - 1)) := by linarith
    have hid : ((poly6 b).map (algebraMap ℚ ℝ)).eval x =
        (x ^ 3 - x ^ 2 - 2 * x + 1) ^ 2 - (x ^ 3 - x ^ 2 - 2 * x + 1) * (x * (x - 1)) -
          ((b : ℝ) - 1) * (x * (x - 1)) ^ 2 := by rw [poly6_eval_real]; push_cast; ring
    rw [hid, hQ]; linear_combination (x * (x - 1)) ^ 2 * hu
  obtain ⟨hodd, heven⟩ := deg6Roots_cubic_orbit hb
  fin_cases i <;> first
    | exact hpol (deg6U1 b) _ (deg6U_quad hb _ (Or.inl rfl)) (hodd _ (by decide))
    | exact hpol (deg6U2 b) _ (deg6U_quad hb _ (Or.inr rfl)) (heven _ (by decide))

/-- All six roots `deg6Roots b 0, ..., deg6Roots b 5` are pairwise distinct when `1 ≤ b`. -/
theorem deg6Roots_injective {b : ℤ} (hb : 1 ≤ b) : Function.Injective (deg6Roots b) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := deg6Roots_intervals hb
  obtain ⟨hodd, heven⟩ := deg6Roots_cubic_orbit hb
  have hsep : ∀ x y : ℝ, x ^ 3 - (deg6U1 b + 1) * x ^ 2 + (deg6U1 b - 2) * x + 1 = 0 →
      y ^ 3 - (deg6U2 b + 1) * y ^ 2 + (deg6U2 b - 2) * y + 1 = 0 → x ≠ y := by
    intro x y hx hy heq; subst heq
    rcases mul_eq_zero.mp (by linarith : (deg6U1 b - deg6U2 b) * (x * (x - 1)) = 0) with h | h
    · exact deg6U1_ne_deg6U2 hb (sub_eq_zero.mp h)
    · rcases mul_eq_zero.mp h with rfl | h1x
      · norm_num at hx
      · rw [sub_eq_zero.mp h1x] at hx; linarith
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij <;> try rfl
  all_goals first
    | linarith [h0, h1.1, h1.2, h2, h3, h4.1, h4.2, h5]
    | exact absurd hij (hsep _ _ (hodd _ (by decide)) (heven _ (by decide)))
    | exact absurd hij.symm (hsep _ _ (hodd _ (by decide)) (heven _ (by decide)))

private lemma poly6_map_eq_prod {K : Type*} [Field K] [Algebra ℚ K] {b : ℤ} {f : Fin 6 → K}
    (hinj : Function.Injective f) (hroot : ∀ i : Fin 6, (poly6 b).aeval (f i) = 0) :
    (poly6 b).map (algebraMap ℚ K) = ∏ i : Fin 6, (X - Polynomial.C (f i)) := by
  have hdvd : (∏ i : Fin 6, (X - Polynomial.C (f i))) ∣ (poly6 b).map (algebraMap ℚ K) :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub <|
      isUnit_iff_ne_zero.mpr <| sub_ne_zero.mpr fun h ↦ hij (hinj h))
      fun i _ ↦ dvd_iff_isRoot.mpr <| by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact hroot i
  have hdeg1 : ((poly6 b).map (algebraMap ℚ K)).natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, poly6_natDegree]
  have hdeg2 : (∏ i : Fin 6, (X - Polynomial.C (f i))).natDegree = 6 := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]; simp
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _)
    ((poly6_monic b).map _) hdvd (le_of_eq (hdeg1.trans hdeg2.symm))

/-- Over `ℝ`, `(poly6 b).map (algebraMap ℚ ℝ)` splits as `∏ i : Fin 6, (X - C (deg6Roots b i))`. -/
theorem poly6_real_eq_prod {b : ℤ} (hb : 1 ≤ b) :
    (poly6 b).map (algebraMap ℚ ℝ) = ∏ i : Fin 6, (X - Polynomial.C (deg6Roots b i)) :=
  poly6_map_eq_prod (deg6Roots_injective hb) fun i ↦ by
    rw [← Polynomial.eval_map_algebraMap]; exact deg6Roots_isRoot hb i

/-- Every real root of `poly6 b` (`1 ≤ b`) equals `deg6Roots b i` for some `i : Fin 6`. -/
theorem eq_deg6Roots_of_isRoot {b : ℤ} (hb : 1 ≤ b) {x : ℝ}
    (hx : ((poly6 b).map (algebraMap ℚ ℝ)).eval x = 0) :
    ∃ i : Fin 6, deg6Roots b i = x := by
  rw [poly6_real_eq_prod hb, eval_prod] at hx
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
  exact ⟨i, (sub_eq_zero.mp (by simpa using hi)).symm⟩

/-- `poly6 b` has no rational roots for any `b : ℤ`. -/
theorem poly6_not_rat_root (b : ℤ) (r : ℚ) : (poly6 b).eval r ≠ 0 := by
  intro hr
  have hroot : (poly6Int b).eval₂ (Int.castRingHom ℚ) r = 0 := by
    rwa [Polynomial.eval₂_eq_eval_map, poly6Int_map_rat]
  obtain ⟨z, hz⟩ := (IsIntegral.mem_range_ratCast_iff ⟨poly6Int b, poly6Int_monic b, hroot⟩).mp
    ⟨r, rfl⟩
  have hzr : r = z := by exact_mod_cast hz.symm
  subst hzr; rw [poly6_eval_rat] at hr
  have hzint : z ^ 6 - 3 * z ^ 5 - b * z ^ 4 + (2 * b + 5) * z ^ 3 - b * z ^ 2 - 3 * z + 1 =
      0 := by exact_mod_cast hr
  have hdvd : z ∣ 1 :=
    ⟨-(z ^ 5 - 3 * z ^ 4 - b * z ^ 3 + (2 * b + 5) * z ^ 2 - b * z - 3), by linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> omega

/-- Every real root of `poly6 b` is irrational. -/
theorem irrational_of_poly6_real_root (b : ℤ) {x : ℝ}
    (hx : ((poly6 b).map (algebraMap ℚ ℝ)).eval x = 0) : Irrational x := by
  rintro ⟨r, rfl⟩
  exact poly6_not_rat_root b r <| Rat.cast_injective (α := ℝ) <| by
    rw [Rat.cast_zero, ← hx, poly6_eval_real, poly6_eval_rat]; push_cast; rfl

/-- All six canonical roots `deg6Roots b i` are irrational for every `b ≥ 1`. -/
theorem deg6Roots_irrational {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) : Irrational (deg6Roots b i) :=
  irrational_of_poly6_real_root b (deg6Roots_isRoot hb i)

private lemma pglS_smul_real {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglS • (x : OnePoint ℝ) =
      ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [ModularGroup.pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [hx, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_S]; ring

private lemma pglT_smul_real (x : ℝ) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglT • (x : OnePoint ℝ) =
      ((1 + x : ℝ) : OnePoint ℝ) := by
  rw [ModularGroup.pglT_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_T, add_comm]

private lemma pglT_inv_smul_real (x : ℝ) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglT⁻¹ • (x : OnePoint ℝ) =
      ((x - 1 : ℝ) : OnePoint ℝ) := by
  rw [map_inv, inv_smul_eq_iff, pglT_smul_real]; congr 1; ring

private lemma pglN_smul_real (x : ℝ) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglN • (x : OnePoint ℝ) =
      ((-x : ℝ) : OnePoint ℝ) := by
  rw [← ModularGroup.mk_reflNegGL, ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul,
    OnePoint.smul_some_eq_ite]; simp

private lemma pglJ_smul_real {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglJ • (x : OnePoint ℝ) = ((x⁻¹ : ℝ) : OnePoint ℝ) := by
  rw [ModularGroup.pglJ_def, map_mul, mul_smul, pglS_smul_real hx, pglN_smul_real, neg_neg]

private lemma pglGamma_smul_real {x : ℝ} (hx : x ≠ 0) :
    ModularGroup.pgl2zToPGL2 ℝ pglGamma • (x : OnePoint ℝ) =
      (((x - 1) / x : ℝ) : OnePoint ℝ) := by
  rw [pglGamma_def, map_mul, mul_smul, pglS_smul_real hx, pglT_smul_real]
  congr 1; field_simp; ring

/-- Action of `ModularGroup.pglJ` on `deg6Roots b` coincides with `permJ6`. -/
theorem deg6Roots_pglJ_action {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglJ • (deg6Roots b i : OnePoint ℝ) =
      (deg6Roots b (permJ6 i) : OnePoint ℝ) := by
  obtain ⟨hx0, hx1m, h1mx⟩ := deg6Seed_ne hb
  fin_cases i <;> dsimp <;> simp only [permJ6_apply, deg6Roots_zero, deg6Roots_one,
    deg6Roots_two, deg6Roots_three, deg6Roots_four, deg6Roots_five]
  · rw [pglJ_smul_real hx0, one_div]
  · rw [pglJ_smul_real (one_div_ne_zero hx0), one_div, inv_inv]
  · rw [pglJ_smul_real (div_ne_zero (by norm_num) hx1m)]; congr 1; field_simp; ring
  · rw [pglJ_smul_real (div_ne_zero hx0 hx1m)]; congr 1; field_simp
  · rw [pglJ_smul_real (div_ne_zero hx1m hx0)]; congr 1; field_simp
  · rw [pglJ_smul_real h1mx]; congr 1; field_simp; ring

/-- Action of `pglGamma` on `deg6Roots b` coincides with `permGamma6`. -/
theorem deg6Roots_pglGamma_action {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    ModularGroup.pgl2zToPGL2 ℝ pglGamma • (deg6Roots b i : OnePoint ℝ) =
      (deg6Roots b (permGamma6 i) : OnePoint ℝ) := by
  obtain ⟨hx0, hx1m, h1mx⟩ := deg6Seed_ne hb
  fin_cases i <;> dsimp <;> simp only [permGamma6_apply, deg6Roots_zero, deg6Roots_one,
    deg6Roots_two, deg6Roots_three, deg6Roots_four, deg6Roots_five]
  · rw [pglGamma_smul_real hx0]
  · rw [pglGamma_smul_real (one_div_ne_zero hx0)]; congr 1; field_simp
  · rw [pglGamma_smul_real (div_ne_zero (by norm_num) hx1m)]; congr 1; field_simp; ring
  · rw [pglGamma_smul_real (div_ne_zero hx0 hx1m)]; congr 1; field_simp; ring
  · rw [pglGamma_smul_real (div_ne_zero hx1m hx0)]; congr 1; field_simp; ring
  · rw [pglGamma_smul_real h1mx]; congr 1; field_simp; ring

/-- All 12 individual Möbius actions of `Γ` and `J` on `x₁..x₆` matching Figure `\ref{galois6}`. -/
theorem deg6Roots_symmetries {b : ℤ} (hb : 1 ≤ b) :
    let J := ModularGroup.pgl2zToPGL2 ℝ ModularGroup.pglJ
    let Γ := ModularGroup.pgl2zToPGL2 ℝ pglGamma
    (Γ • (deg6Roots b 0 : OnePoint ℝ) = (deg6Roots b 4 : OnePoint ℝ) ∧
     Γ • (deg6Roots b 4 : OnePoint ℝ) = (deg6Roots b 2 : OnePoint ℝ) ∧
     Γ • (deg6Roots b 2 : OnePoint ℝ) = (deg6Roots b 0 : OnePoint ℝ) ∧
     Γ • (deg6Roots b 1 : OnePoint ℝ) = (deg6Roots b 5 : OnePoint ℝ) ∧
     Γ • (deg6Roots b 5 : OnePoint ℝ) = (deg6Roots b 3 : OnePoint ℝ) ∧
     Γ • (deg6Roots b 3 : OnePoint ℝ) = (deg6Roots b 1 : OnePoint ℝ)) ∧
    (J • (deg6Roots b 0 : OnePoint ℝ) = (deg6Roots b 1 : OnePoint ℝ) ∧
     J • (deg6Roots b 1 : OnePoint ℝ) = (deg6Roots b 0 : OnePoint ℝ) ∧
     J • (deg6Roots b 4 : OnePoint ℝ) = (deg6Roots b 3 : OnePoint ℝ) ∧
     J • (deg6Roots b 3 : OnePoint ℝ) = (deg6Roots b 4 : OnePoint ℝ) ∧
     J • (deg6Roots b 2 : OnePoint ℝ) = (deg6Roots b 5 : OnePoint ℝ) ∧
     J • (deg6Roots b 5 : OnePoint ℝ) = (deg6Roots b 2 : OnePoint ℝ)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | exact deg6Roots_pglGamma_action hb _ | exact deg6Roots_pglJ_action hb _

/-! ### 2. Quantized Roots, All 12 + 3 Pairwise Relations, and Proposition `\ref{Vieta6}` -/

/-- Quantized roots `X₁..X₆ : LaurentSeries ℤ` (`0 ↦ [x₁]_q, ..., 5 ↦ [x₆]_q`). -/
noncomputable def deg6QRoots (b : ℤ) (i : Fin 6) : LaurentSeries ℤ := qReal (deg6Roots b i)
theorem deg6QRoots_def (b : ℤ) (i : Fin 6) : deg6QRoots b i = qReal (deg6Roots b i) := by rfl
@[simp, grind =] theorem deg6QRoots_apply (b : ℤ) (i : Fin 6) :
    deg6QRoots b i = qReal (deg6Roots b i) := by rfl

/-- Orbit sum `B₁ = X₁ + X₃ + X₅` of the odd-index `Γ`-orbit. -/
noncomputable def deg6OrbitSum1 (b : ℤ) : LaurentSeries ℤ :=
  deg6QRoots b 0 + deg6QRoots b 2 + deg6QRoots b 4
/-- Orbit sum `B₂ = X₂ + X₄ + X₆` of the even-index `Γ`-orbit. -/
noncomputable def deg6OrbitSum2 (b : ℤ) : LaurentSeries ℤ :=
  deg6QRoots b 1 + deg6QRoots b 3 + deg6QRoots b 5

theorem deg6OrbitSum1_def (b : ℤ) :
    deg6OrbitSum1 b = deg6QRoots b 0 + deg6QRoots b 2 + deg6QRoots b 4 := by rfl
theorem deg6OrbitSum2_def (b : ℤ) :
    deg6OrbitSum2 b = deg6QRoots b 1 + deg6QRoots b 3 + deg6QRoots b 5 := by rfl

/-- The `k`-th elementary symmetric polynomial in `X₁..X₆ : LaurentSeries ℤ`. -/
noncomputable def deg6QSigma (b : ℤ) (k : ℕ) : LaurentSeries ℤ :=
  ∑ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard k, ∏ i ∈ s, deg6QRoots b i

/-- First elementary symmetric polynomial `Σ₁` of `deg6QRoots b`. -/
noncomputable def deg6QSigma1 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 1
/-- Second elementary symmetric polynomial `Σ₂` of `deg6QRoots b`. -/
noncomputable def deg6QSigma2 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 2
/-- Third elementary symmetric polynomial `Σ₃` of `deg6QRoots b`. -/
noncomputable def deg6QSigma3 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 3
/-- Fourth elementary symmetric polynomial `Σ₄` of `deg6QRoots b`. -/
noncomputable def deg6QSigma4 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 4
/-- Fifth elementary symmetric polynomial `Σ₅` of `deg6QRoots b`. -/
noncomputable def deg6QSigma5 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 5
/-- Sixth elementary symmetric polynomial `Σ₆` of `deg6QRoots b`. -/
noncomputable def deg6QSigma6 (b : ℤ) : LaurentSeries ℤ := deg6QSigma b 6
theorem deg6QSigma1_def (b : ℤ) : deg6QSigma1 b = deg6QSigma b 1 := by rfl
theorem deg6QSigma2_def (b : ℤ) : deg6QSigma2 b = deg6QSigma b 2 := by rfl
theorem deg6QSigma3_def (b : ℤ) : deg6QSigma3 b = deg6QSigma b 3 := by rfl
theorem deg6QSigma4_def (b : ℤ) : deg6QSigma4 b = deg6QSigma b 4 := by rfl
theorem deg6QSigma5_def (b : ℤ) : deg6QSigma5 b = deg6QSigma b 5 := by rfl
theorem deg6QSigma6_def (b : ℤ) : deg6QSigma6 b = deg6QSigma b 6 := by rfl

/-- Explicit sum expansion `Σ₁ = B₁ + B₂ = X₁ + X₂ + X₃ + X₄ + X₅ + X₆`. -/
theorem deg6QSigma1_eq (b : ℤ) : deg6QSigma1 b = deg6OrbitSum1 b + deg6OrbitSum2 b := by
  have hpc : (Finset.univ : Finset (Fin 6)).powersetCard 1 = {{0}, {1}, {2}, {3}, {4}, {5}} := by
    decide
  rw [deg6QSigma1_def, deg6QSigma, hpc, deg6OrbitSum1_def, deg6OrbitSum2_def]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; simp only [Finset.prod_singleton]; ring

/-- Explicit sum expansion of `Σ₂` over the 15 pairs in `Fin 6`. -/
theorem deg6QSigma2_eq (b : ℤ) :
    deg6QSigma2 b =
      deg6QRoots b 0 * deg6QRoots b 1 + deg6QRoots b 0 * deg6QRoots b 2 +
      deg6QRoots b 0 * deg6QRoots b 3 + deg6QRoots b 0 * deg6QRoots b 4 +
      deg6QRoots b 0 * deg6QRoots b 5 + deg6QRoots b 1 * deg6QRoots b 2 +
      deg6QRoots b 1 * deg6QRoots b 3 + deg6QRoots b 1 * deg6QRoots b 4 +
      deg6QRoots b 1 * deg6QRoots b 5 + deg6QRoots b 2 * deg6QRoots b 3 +
      deg6QRoots b 2 * deg6QRoots b 4 + deg6QRoots b 2 * deg6QRoots b 5 +
      deg6QRoots b 3 * deg6QRoots b 4 + deg6QRoots b 3 * deg6QRoots b 5 +
      deg6QRoots b 4 * deg6QRoots b 5 := by
  have hpc : (Finset.univ : Finset (Fin 6)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
       {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} := by decide
  rw [deg6QSigma2_def, deg6QSigma, hpc]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; repeat rw [Finset.prod_pair (by decide)]
  ring

/-- Explicit product expansion `Σ₆ = X₁ X₂ X₃ X₄ X₅ X₆`. -/
theorem deg6QSigma6_eq (b : ℤ) :
    deg6QSigma6 b = (deg6QRoots b 0 * deg6QRoots b 2 * deg6QRoots b 4) *
      (deg6QRoots b 1 * deg6QRoots b 3 * deg6QRoots b 5) := by
  have hpc : (Finset.univ : Finset (Fin 6)).powersetCard 6 = {Finset.univ} := by decide
  rw [deg6QSigma6_def, deg6QSigma, hpc, Finset.sum_singleton, Fin.prod_univ_six]; ring

private lemma single_mul_norm (a b c : ℤ) (h : a + b = c) :
    (HahnSeries.single a (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single b 1 =
      HahnSeries.single c 1 := by rw [HahnSeries.single_mul_single, mul_one, h]

private lemma single_one_sq :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single 1 1 =
      HahnSeries.single 2 1 := single_mul_norm 1 1 2 rfl

private lemma single_one_mul_neg_one :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single (-1 : ℤ) 1 = 1 :=
  (single_mul_norm 1 (-1) 0 rfl).trans HahnSeries.single_zero_one

private lemma single_one_rat_inv :
    (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ)⁻¹ =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

private lemma qReal_pgl_matrix_eq {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {a b c d : LambdaRing} (hMat : (G : Matrix (Fin 2) (Fin 2) LambdaRing) = !![a, b; c, d])
    {x y : ℝ} (hx : Irrational x) (hy : ModularGroup.pgl2zToPGL2 ℝ M • (x : OnePoint ℝ) = y) :
    (lambdaToLaurentZ c * qReal x + lambdaToLaurentZ d) * qReal y =
      lambdaToLaurentZ a * qReal x + lambdaToLaurentZ b := by
  simpa [hMat] using qReal_pgl_mul_eq hG hx hy

private lemma matGamma_val :
    ((matRq * matSq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![1, -1; 1, 0] := by
  ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matRq_apply, matSq_apply]

private lemma pgl2qHom_pglGamma :
    Matrix.ProjGenLinGroup.mk (matRq * matSq) = pgl2qHom pglGamma := by
  rw [pglGamma_def, map_mul pgl2qHom, pgl2qHom_pglT, pgl2qHom_pglS, pglRq_def, pglSq_def, ← map_mul]

private lemma qReal_pglJ_pair {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    HahnSeries.single (1 : ℤ) (1 : ℤ) * (deg6QRoots b i * deg6QRoots b (permJ6 i)) =
      (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * (deg6QRoots b i + deg6QRoots b (permJ6 i)) + 1 ∧
    deg6QRoots b i * deg6QRoots b (permJ6 i) =
      HahnSeries.single (-1 : ℤ) (1 : ℤ) * (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) *
        (deg6QRoots b i + deg6QRoots b (permJ6 i)) + HahnSeries.single (-1 : ℤ) (1 : ℤ) := by
  have hmul := qReal_pgl_mul_eq (by rw [pgl2qHom_pglJ, pglJq_def])
    (deg6Roots_irrational hb i) (deg6Roots_pglJ_action hb i)
  simp only [matJq_apply, map_sub, lambdaToLaurentZ_qElem, map_one, ← deg6QRoots_apply] at hmul
  have h1 : HahnSeries.single (1 : ℤ) (1 : ℤ) * (deg6QRoots b i * deg6QRoots b (permJ6 i)) =
      (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * (deg6QRoots b i + deg6QRoots b (permJ6 i)) + 1 :=
    by linear_combination hmul
  have h2 := congrArg (HahnSeries.single (-1 : ℤ) (1 : ℤ) * ·) h1
  rw [← mul_assoc, mul_comm (HahnSeries.single (-1 : ℤ) (1 : ℤ)),
    single_one_mul_neg_one, one_mul] at h2
  exact ⟨h1, by linear_combination h2⟩

private lemma qReal_pglGamma_pair {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    deg6QRoots b i * deg6QRoots b (permGamma6 i) = deg6QRoots b i - 1 := by
  have hmul := qReal_pgl_matrix_eq pgl2qHom_pglGamma matGamma_val (deg6Roots_irrational hb i)
    (deg6Roots_pglGamma_action hb i)
  simp only [map_one, map_zero, map_neg, ← deg6QRoots_apply] at hmul; linear_combination hmul

private lemma qReal_pglJGamma_pair {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    deg6QRoots b i * deg6QRoots b (permJ6 (permGamma6 i)) =
      HahnSeries.single (1 : ℤ) (1 : ℤ) *
          (deg6QRoots b i + deg6QRoots b (permJ6 (permGamma6 i))) +
        1 - HahnSeries.single (1 : ℤ) (1 : ℤ) := by
  have hG : Matrix.ProjGenLinGroup.mk (matJq * (matRq * matSq)) =
      pgl2qHom (ModularGroup.pglJ * pglGamma) := by
    rw [map_mul, ← pglJq_def, ← pgl2qHom_pglJ, pgl2qHom_pglGamma, ← map_mul pgl2qHom]
  have hMat : ((matJq * (matRq * matSq) : GL (Fin 2) LambdaRing) :
      Matrix (Fin 2) (Fin 2) LambdaRing) = !![qElem, 1 - qElem; 1, -qElem] := by
    ext a b; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matGamma_val]
    fin_cases a <;> fin_cases b <;> simp [matJq_apply]
  have hmul := qReal_pgl_matrix_eq hG hMat (deg6Roots_irrational hb i) <| by
    rw [map_mul, mul_smul, deg6Roots_pglGamma_action hb i, deg6Roots_pglJ_action hb]
  simp only [map_sub, map_neg, map_one, lambdaToLaurentZ_qElem, ← deg6QRoots_apply] at hmul
  linear_combination hmul

private lemma qReal_pglGammaJ_pair {b : ℤ} (hb : 1 ≤ b) (i : Fin 6) :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) *
        (deg6QRoots b i * deg6QRoots b (permGamma6 (permJ6 i))) +
      deg6QRoots b i + deg6QRoots b (permGamma6 (permJ6 i)) -
      HahnSeries.single (1 : ℤ) (1 : ℤ) = 0 := by
  have hG : Matrix.ProjGenLinGroup.mk (matRq * matSq * matJq) =
      pgl2qHom (pglGamma * ModularGroup.pglJ) := by
    rw [map_mul, pgl2qHom_pglGamma, ← pglJq_def, ← pgl2qHom_pglJ, map_mul pgl2qHom]
  have hMat : ((matRq * matSq * matJq : GL (Fin 2) LambdaRing) :
      Matrix (Fin 2) (Fin 2) LambdaRing) = !![-1, qElem; qElem - 1, 1] := by
    ext a b; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matGamma_val]
    fin_cases a <;> fin_cases b <;> simp [matJq_apply]; ring
  have hmul := qReal_pgl_matrix_eq hG hMat (deg6Roots_irrational hb i) <| by
    rw [map_mul, mul_smul, deg6Roots_pglJ_action hb i, deg6Roots_pglGamma_action hb]
  simp only [map_sub, map_neg, map_one, lambdaToLaurentZ_qElem, ← deg6QRoots_apply] at hmul
  linear_combination hmul

/-- All 3 quantized `J`-pair relations in `LaurentSeries ℤ` (first column of lines 1630–1632). -/
theorem deg6_q_J_pairs {b : ℤ} (hb : 1 ≤ b) :
    let X := deg6QRoots b; let q : LaurentSeries ℤ := HahnSeries.single 1 1
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1) 1
    (q * (X 0 * X 1) = (q - 1) * (X 0 + X 1) + 1 ∧ q * (X 3 * X 4) = (q - 1) * (X 3 + X 4) + 1 ∧
      q * (X 2 * X 5) = (q - 1) * (X 2 + X 5) + 1) ∧
    (X 0 * X 1 = qInv * (q - 1) * (X 0 + X 1) + qInv ∧
     X 3 * X 4 = qInv * (q - 1) * (X 3 + X 4) + qInv ∧
     X 2 * X 5 = qInv * (q - 1) * (X 2 + X 5) + qInv) := by
  have h0 := qReal_pglJ_pair hb 0; have h3 := qReal_pglJ_pair hb 3; have h2 := qReal_pglJ_pair hb 2
  simp only [permJ6_apply] at h0 h3 h2; exact ⟨⟨h0.1, h3.1, h2.1⟩, ⟨h0.2, h3.2, h2.2⟩⟩

/-- Rational `LaurentSeries ℚ` form of the 3 `J`-pair relations with `(HahnSeries.single 1 1)⁻¹`.
-/
theorem deg6_q_J_pairs_rat {b : ℤ} (hb : 1 ≤ b) :
    let X : Fin 6 → LaurentSeries ℚ := fun i ↦ intLaurentToRat (deg6QRoots b i)
    let q : LaurentSeries ℚ := HahnSeries.single 1 1
    X 0 * X 1 = q⁻¹ * (q - 1) * (X 0 + X 1) + q⁻¹ ∧
    X 3 * X 4 = q⁻¹ * (q - 1) * (X 3 + X 4) + q⁻¹ ∧
    X 2 * X 5 = q⁻¹ * (q - 1) * (X 2 + X 5) + q⁻¹ := by
  obtain ⟨_, h01, h34, h25⟩ := deg6_q_J_pairs hb
  exact ⟨by simpa [single_one_rat_inv] using congrArg intLaurentToRat h01,
    by simpa [single_one_rat_inv] using congrArg intLaurentToRat h34,
    by simpa [single_one_rat_inv] using congrArg intLaurentToRat h25⟩

/-- All 6 quantized `Γ`-pair relations in `LaurentSeries ℤ`
(middle columns of lines 1630–1632). -/
theorem deg6_q_gamma_pairs {b : ℤ} (hb : 1 ≤ b) :
    let X := deg6QRoots b
    X 0 * X 4 = X 0 - 1 ∧ X 2 * X 4 = X 4 - 1 ∧ X 0 * X 2 = X 2 - 1 ∧
    X 1 * X 5 = X 1 - 1 ∧ X 3 * X 5 = X 5 - 1 ∧ X 1 * X 3 = X 3 - 1 := by
  have h := fun i ↦ qReal_pglGamma_pair hb i; simp only [permGamma6_apply] at h
  exact ⟨h 0, by linear_combination h 4, by linear_combination h 2,
    h 1, by linear_combination h 5, by linear_combination h 3⟩

/-- All 3 quantized `JΓ`-pair relations in `LaurentSeries ℤ`
(fourth column of lines 1630–1632). -/
theorem deg6_q_J_gamma_pairs {b : ℤ} (hb : 1 ≤ b) :
    let X := deg6QRoots b; let q : LaurentSeries ℤ := HahnSeries.single 1 1
    X 0 * X 3 = q * (X 0 + X 3) + 1 - q ∧ X 1 * X 2 = q * (X 1 + X 2) + 1 - q ∧
      X 4 * X 5 = q * (X 4 + X 5) + 1 - q := by
  have h := fun i ↦ qReal_pglJGamma_pair hb i; simp only [permGamma6_apply, permJ6_apply] at h
  exact ⟨h 0, by linear_combination h 2, h 4⟩

/-- All 3 quantized `ΓJ`-pair relations in `LaurentSeries ℤ`. -/
theorem deg6_q_gamma_J_pairs {b : ℤ} (hb : 1 ≤ b) :
    let X := deg6QRoots b; let q : LaurentSeries ℤ := HahnSeries.single 1 1
    (q - 1) * (X 0 * X 5) + X 0 + X 5 - q = 0 ∧ (q - 1) * (X 2 * X 3) + X 2 + X 3 - q = 0 ∧
      (q - 1) * (X 1 * X 4) + X 1 + X 4 - q = 0 := by
  have h := fun i ↦ qReal_pglGammaJ_pair hb i; simp only [permJ6_apply, permGamma6_apply] at h
  exact ⟨h 0, h 2, by linear_combination h 4⟩

private lemma cubic_of_roots (a b c s : LaurentSeries ℤ)
    (hs : a + b + c = s) (hp : a * b + a * c + b * c = s - 3) (hprod : a * b * c = -1) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) =
      Polynomial.X ^ 3 - Polynomial.C s * Polynomial.X ^ 2 +
        Polynomial.C (s - 3) * Polynomial.X + 1 := by
  rw [← hp, ← hs]; simp only [map_add, map_mul]
  have hc := congrArg (Polynomial.C (R := LaurentSeries ℤ)) hprod
  simp only [map_mul, map_neg, map_one] at hc; linear_combination -hc

/-- Quantized `Γ`-orbit cubic factorizations in `(LaurentSeries ℤ)[X]` for `1 ≤ b`. -/
theorem deg6_q_orbit_cubics {b : ℤ} (hb : 1 ≤ b) :
    let X := deg6QRoots b; let B₁ := deg6OrbitSum1 b; let B₂ := deg6OrbitSum2 b
    X 0 * X 2 * X 4 = -1 ∧ X 1 * X 3 * X 5 = -1 ∧
    (Polynomial.X - Polynomial.C (X 0)) * (Polynomial.X - Polynomial.C (X 2)) *
        (Polynomial.X - Polynomial.C (X 4)) =
      Polynomial.X ^ 3 - Polynomial.C B₁ * Polynomial.X ^ 2 +
        Polynomial.C (B₁ - 3) * Polynomial.X + 1 ∧
    (Polynomial.X - Polynomial.C (X 1)) * (Polynomial.X - Polynomial.C (X 3)) *
        (Polynomial.X - Polynomial.C (X 5)) =
      Polynomial.X ^ 3 - Polynomial.C B₂ * Polynomial.X ^ 2 +
        Polynomial.C (B₂ - 3) * Polynomial.X + 1 := by
  obtain ⟨h04, h24, h02, h15, h35, h13⟩ := deg6_q_gamma_pairs hb
  have hp1 : deg6QRoots b 0 * deg6QRoots b 2 * deg6QRoots b 4 = -1 := by
    linear_combination deg6QRoots b 2 * h04 + h02
  have hp2 : deg6QRoots b 1 * deg6QRoots b 3 * deg6QRoots b 5 = -1 := by
    linear_combination deg6QRoots b 3 * h15 + h13
  exact ⟨hp1, hp2, cubic_of_roots _ _ _ _ rfl (by rw [h02, h04, h24, deg6OrbitSum1_def]; ring) hp1,
    cubic_of_roots _ _ _ _ rfl (by rw [h13, h15, h35, deg6OrbitSum2_def]; ring) hp2⟩

/-- **Proposition (`\ref{Vieta6}`)**: for `b ≥ 1`, `Σ₁..Σ₆` satisfy the five quantized Vieta
relations in `LaurentSeries ℤ`. -/
theorem deg6_quantized_vieta {b : ℤ} (hb : 1 ≤ b) :
    let q : LaurentSeries ℤ := HahnSeries.single 1 1
    let q2 : LaurentSeries ℤ := HahnSeries.single 2 1
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1) 1
    deg6QSigma6 b = 1 ∧ deg6QSigma5 b = -deg6QSigma1 b + 6 ∧
    deg6QSigma4 b = -5 * deg6QSigma1 b + deg6QSigma2 b + 15 ∧
    deg6QSigma3 b = -5 * deg6QSigma1 b + 2 * deg6QSigma2 b + 10 ∧
    (q - 1) * deg6QSigma2 b =
      (q2 + q - 4 + qInv) * deg6QSigma1 b + 3 * (-q2 + q + 2 - qInv) := by
  obtain ⟨_, _, hc1, hc2⟩ := deg6_q_orbit_cubics hb
  let B₁ := deg6OrbitSum1 b; let B₂ := deg6OrbitSum2 b
  let P : (LaurentSeries ℤ)[X] := ∏ i : Fin 6, (Polynomial.X - Polynomial.C (deg6QRoots b i))
  have hcoeff (k : ℕ) (hk : k ≤ 6) : P.coeff k = (-1) ^ (6 - k) * deg6QSigma b (6 - k) := by
    have hadd : P = ∏ i ∈ (Finset.univ : Finset (Fin 6)),
        (Polynomial.X + Polynomial.C (-deg6QRoots b i)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [map_neg, sub_eq_add_neg]
    rw [hadd, Finset.prod_X_add_C_coeff _ _ (by simpa using hk)]
    simp only [Finset.card_univ, Fintype.card_fin, deg6QSigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2]
  have hP_exp : P = Polynomial.X ^ 6 - Polynomial.C (B₁ + B₂) * Polynomial.X ^ 5 +
      Polynomial.C (B₁ * B₂ + B₁ + B₂ - 6) * Polynomial.X ^ 4 +
      Polynomial.C (-2 * (B₁ * B₂) + 3 * (B₁ + B₂) + 2) * Polynomial.X ^ 3 +
      Polynomial.C (B₁ * B₂ - 4 * (B₁ + B₂) + 9) * Polynomial.X ^ 2 +
      Polynomial.C (B₁ + B₂ - 6) * Polynomial.X + 1 := by
    have hP_eq : P = (Polynomial.X ^ 3 - Polynomial.C B₁ * Polynomial.X ^ 2 +
          Polynomial.C (B₁ - 3) * Polynomial.X + 1) *
        (Polynomial.X ^ 3 - Polynomial.C B₂ * Polynomial.X ^ 2 +
          Polynomial.C (B₂ - 3) * Polynomial.X + 1) := by
      dsimp [P]; rw [← hc1, ← hc2, Fin.prod_univ_six]; ring
    rw [hP_eq]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  have hce (k : ℕ) (hk : k ≤ 6) :=
    (hcoeff k hk).symm.trans (congrArg (fun p : (LaurentSeries ℤ)[X] ↦ p.coeff k) hP_exp)
  have hc0 := hce 0 (by decide); have hc1' := hce 1 (by decide); have hc2' := hce 2 (by decide)
  have hc3' := hce 3 (by decide); have hc4' := hce 4 (by decide)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one] at hc0 hc1' hc2' hc3' hc4'
  norm_num at hc0 hc1' hc2' hc3' hc4'
  have h1 := deg6QSigma1_eq b
  have hBB : B₁ * B₂ = deg6QSigma2 b - deg6QSigma1 b + 6 := by
    rw [deg6QSigma2_def]; linear_combination -hc4' + h1
  refine ⟨by rw [deg6QSigma6_def]; linear_combination hc0,
    by rw [deg6QSigma5_def]; linear_combination -hc1' + h1,
    by rw [deg6QSigma4_def]; linear_combination hc2' + hBB + 4 * h1,
    by rw [deg6QSigma3_def]; linear_combination -hc3' + 2 * hBB + 3 * h1, ?_⟩
  obtain ⟨_, hJ01, hJ34, hJ25⟩ := deg6_q_J_pairs hb
  obtain ⟨h04, h24, h02, h15, h35, h13⟩ := deg6_q_gamma_pairs hb
  obtain ⟨hJG03, hJG12, hJG45⟩ := deg6_q_J_gamma_pairs hb
  obtain ⟨hGJ05, hGJ23, hGJ14⟩ := deg6_q_gamma_J_pairs hb
  let q : LaurentSeries ℤ := HahnSeries.single 1 1
  let qInv : LaurentSeries ℤ := HahnSeries.single (-1) 1
  have hJc (u v : LaurentSeries ℤ) (h : u * v = qInv * (q - 1) * (u + v) + qInv) :
      (q - 1) * (u * v) = (q - 2 + qInv) * (u + v) + 1 - qInv := by
    rw [h]; linear_combination (1 + (q - 2) * (u + v)) * single_one_mul_neg_one
  have hJ01' := hJc _ _ hJ01; have hJ34' := hJc _ _ hJ34; have hJ25' := hJc _ _ hJ25
  rw [deg6QSigma2_eq, deg6QSigma1_eq, deg6OrbitSum1_def, deg6OrbitSum2_def, ← single_one_sq]
  simp only [mul_add]
  rw [h02, h04, h24, h13, h15, h35, hJG03, hJG12, hJG45, hJ01', hJ34', hJ25']
  linear_combination hGJ05 + hGJ23 + hGJ14

/-- Rational `LaurentSeries ℚ` form of the fifth relation of Proposition `\ref{Vieta6}`. -/
theorem deg6_quantized_vieta_rat {b : ℤ} (hb : 1 ≤ b) :
    let q : LaurentSeries ℚ := HahnSeries.single 1 1
    let S1 : LaurentSeries ℚ := intLaurentToRat (deg6QSigma1 b)
    let S2 : LaurentSeries ℚ := intLaurentToRat (deg6QSigma2 b)
    (q - 1) * S2 = (q ^ 2 + q - 4 + q⁻¹) * S1 + 3 * (-q ^ 2 + q + 2 - q⁻¹) := by
  have hq2 : (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) ^ 2 =
      HahnSeries.single (2 : ℤ) (1 : ℚ) := by rw [sq, HahnSeries.single_mul_single]; norm_num
  simpa [hq2, single_one_rat_inv, map_ofNat] using
    congrArg intLaurentToRat (deg6_quantized_vieta hb).2.2.2.2

/-! ### 3. Worked Examples `b = 2` (with Line 1644 Note) and `b = 3` -/

private lemma deg6U1_two : deg6U1 2 ^ 2 - deg6U1 2 - 1 = 0 ∧ 1 < deg6U1 2 ∧ deg6U1 2 < 2 := by
  have hq : deg6U1 2 ^ 2 - deg6U1 2 - 1 = 0 := by
    have h := deg6U_quad (by decide : (1 : ℤ) ≤ 2) _ (Or.inl rfl); push_cast at h; linarith
  have h4 : (4 * ((2 : ℤ) : ℝ) - 3) = 5 := by norm_num
  have h1 : (1 : ℝ) < Real.sqrt 5 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hq, by rw [deg6U1_def, h4]; linarith, by rw [deg6U1_def, h4]; linarith⟩

private lemma deg6Seed_two : deg6Seed 2 = deg6U1 2 + 1 := by
  obtain ⟨hu, hu1, _⟩ := deg6U1_two
  have hd1 := deg6Seed_gt_one (by decide : (1 : ℤ) ≤ 2)
  have hdc := deg6Seed_cubic (by decide : (1 : ℤ) ≤ 2)
  set d := deg6Seed 2; set u := deg6U1 2
  have hfac : (d - (u + 1)) * (d - (1 - u)) * (d - (u - 1)) = 0 := by
    linear_combination hdc - (d - u) * hu
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2 <;> [exact sub_eq_zero.mp h1; linarith]
  · linarith

/-- Explicit expressions and quadratic equations for all six roots when `b = 2`. -/
theorem deg6_b_two_roots_quad :
    let x := deg6Roots 2; let u := deg6U1 2
    (x 0 = u + 1 ∧ x 1 = 2 - u ∧ x 2 = 1 - u ∧ x 3 = u ∧ x 4 = u - 1 ∧ x 5 = -u) ∧
    (x 0 ^ 2 - 3 * x 0 + 1 = 0 ∧ x 1 ^ 2 - 3 * x 1 + 1 = 0 ∧ x 2 ^ 2 - x 2 - 1 = 0 ∧
     x 3 ^ 2 - x 3 - 1 = 0 ∧ x 4 ^ 2 + x 4 - 1 = 0 ∧ x 5 ^ 2 + x 5 - 1 = 0) := by
  obtain ⟨hu, hu1, _⟩ := deg6U1_two; have hs := deg6Seed_two; set u := deg6U1 2
  have hx0 : deg6Roots 2 0 = u + 1 := by rw [deg6Roots_zero, hs]
  have hx1 : deg6Roots 2 1 = 2 - u := by
    rw [deg6Roots_one, hs, div_eq_iff (by linarith)]; linear_combination hu
  have hx2 : deg6Roots 2 2 = 1 - u := by
    rw [deg6Roots_two, hs, div_eq_iff (by linarith)]; linear_combination hu
  have hx3 : deg6Roots 2 3 = u := by
    rw [deg6Roots_three, hs, div_eq_iff (by linarith)]; linear_combination -hu
  have hx4 : deg6Roots 2 4 = u - 1 := by
    rw [deg6Roots_four, hs, div_eq_iff (by linarith)]; linear_combination -hu
  have hx5 : deg6Roots 2 5 = -u := by rw [deg6Roots_five, hs]; ring
  exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5⟩,
    ⟨by rw [hx0]; linear_combination hu, by rw [hx1]; linear_combination hu,
     by rw [hx2]; linear_combination hu, by rw [hx3]; linear_combination hu,
     by rw [hx4]; linear_combination hu, by rw [hx5]; linear_combination hu⟩⟩

private lemma deg6_b_two_q_distinct :
    deg6QRoots 2 0 ≠ deg6QRoots 2 1 ∧ deg6QRoots 2 2 ≠ deg6QRoots 2 3 ∧
      deg6QRoots 2 4 ≠ deg6QRoots 2 5 := by
  obtain ⟨_, hu1, hu2⟩ := deg6U1_two; obtain ⟨⟨h0, _, h2, h3, _, h5⟩, _⟩ := deg6_b_two_roots_quad
  have hi := fun i ↦ deg6Roots_irrational (by decide : (1 : ℤ) ≤ 2) i
  have hfl {x : ℝ} {k : ℤ} (a : (k : ℝ) ≤ x) (b : x < k + 1) : ⌊x⌋ = k :=
    Int.floor_eq_iff.mpr ⟨a, b⟩
  have ho0 : (deg6QRoots 2 0).order = 0 := (orderTop_qReal_of_one_le (hi 0) (by linarith)).2.2.2.2.1
  have ho3 : (deg6QRoots 2 3).order = 0 := (orderTop_qReal_of_one_le (hi 3) (by linarith)).2.2.2.2.1
  have ho1 : (deg6QRoots 2 1).order = 2 := by
    have hf : ⌊1 / deg6Roots 2 1⌋ = 2 := by
      rw [deg6Roots_one, one_div_one_div, ← deg6Roots_zero, h0]
      exact hfl (by norm_num; linarith) (by norm_num; linarith)
    rw [deg6QRoots_apply, (orderTop_qReal_of_mem_Ioo (hi 1) (by linarith) (by linarith)).2.2.2.1,
      hf]
  have ho2 : (deg6QRoots 2 2).order = -1 := by
    have hf : ⌊deg6Roots 2 2⌋ = -1 := by
      rw [h2]; exact hfl (by norm_num; linarith) (by norm_num; linarith)
    rw [deg6QRoots_apply, (orderTop_qReal_of_neg (hi 2) (by linarith)).2.2.2.1, hf]
  have ho4 : (deg6QRoots 2 4).order = 1 := by
    have hf : ⌊1 / deg6Roots 2 4⌋ = 1 := by
      rw [deg6Roots_four, one_div_div, ← deg6Roots_three, h3]
      exact hfl (by norm_num; linarith) (by norm_num; linarith)
    rw [deg6QRoots_apply, (orderTop_qReal_of_mem_Ioo (hi 4) (by linarith) (by linarith)).2.2.2.1,
      hf]
  have ho5 : (deg6QRoots 2 5).order = -2 := by
    have hf : ⌊deg6Roots 2 5⌋ = -2 := by
      rw [h5]; exact hfl (by norm_num; linarith) (by norm_num; linarith)
    rw [deg6QRoots_apply, (orderTop_qReal_of_neg (hi 5) (by linarith)).2.2.2.1, hf]
  exact ⟨fun e ↦ by rw [e, ho1] at ho0; omega,
    fun e ↦ by rw [e, ho3] at ho2; omega, fun e ↦ by rw [e, ho5] at ho4; omega⟩

private lemma matRq_zpow_mul_matSq (k : ℤ) :
    ((matRq ^ k * matSq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![qIntZ qUnit k, -((qUnit ^ (k - 1) : LambdaRingˣ) : LambdaRing); 1, 0] := by
  have h01 : ((qUnit ^ k : LambdaRingˣ) : LambdaRing) *
      (-((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) = -((qUnit ^ (k - 1) : LambdaRingˣ) : LambdaRing) :=
    by rw [mul_neg, ← zpow_neg_one qUnit, ← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]
  ext i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matRq_zpow, matSq_apply, h01]

private lemma scalar_matNq_mul (k : ℤ) {G : GL (Fin 2) LambdaRing} {u v : LambdaRing}
    (hG : (G : Matrix (Fin 2) (Fin 2) LambdaRing) = !![u, v; 1, 0]) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ k) * (matNq * G) :
        GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![((qUnit ^ k : LambdaRingˣ) : LambdaRing) * (-u + (1 - ↑qUnit⁻¹)),
         -((qUnit ^ k : LambdaRingˣ) : LambdaRing) * v;
         ((qUnit ^ k : LambdaRingˣ) : LambdaRing) * ((qElem - 1) * u + 1),
         ((qUnit ^ k : LambdaRingˣ) : LambdaRing) * ((qElem - 1) * v)] := by
  ext i j; rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hG]
  fin_cases i <;> fin_cases j <;> simp [matNq_apply]

private lemma deg6_b_two_fixed {M : PGL(2, ℤ)} {G : GL (Fin 2) LambdaRing}
    (hG : Matrix.ProjGenLinGroup.mk G = pgl2qHom M)
    {a b c d : LambdaRing} (hMat : (G : Matrix (Fin 2) (Fin 2) LambdaRing) = !![a, b; c, d])
    {i : Fin 6} (hact : ModularGroup.pgl2zToPGL2 ℝ M • (deg6Roots 2 i : OnePoint ℝ) =
      (deg6Roots 2 i : OnePoint ℝ)) :
    (lambdaToLaurentZ c * deg6QRoots 2 i + lambdaToLaurentZ d) * deg6QRoots 2 i =
      lambdaToLaurentZ a * deg6QRoots 2 i + lambdaToLaurentZ b := by
  simpa only [← deg6QRoots_apply] using
    qReal_pgl_matrix_eq hG hMat (deg6Roots_irrational (by decide) i) hact

/-- Quantized quadratic equations satisfied by the three root pairs when `b = 2` (line 1642). -/
theorem deg6_b_two_q_quadratics :
    let X := deg6QRoots 2; let q : LaurentSeries ℤ := HahnSeries.single 1 1
    let q2 : LaurentSeries ℤ := HahnSeries.single 2 1; let threeSharp := 1 + q + q2
    (∀ i ∈ ({0, 1} : Finset (Fin 6)), X i ^ 2 - threeSharp * X i + q2 = 0) ∧
    (∀ i ∈ ({2, 3} : Finset (Fin 6)), q * X i ^ 2 - (q2 + q - 1) * X i - 1 = 0) ∧
    (∀ i ∈ ({4, 5} : Finset (Fin 6)), q2 * X i ^ 2 - (q2 - q - 1) * X i - q = 0) := by
  obtain ⟨_, h0q, h1q, h2q, h3q, h4q, h5q⟩ := deg6_b_two_roots_quad
  have hq_inv : qElem * ↑qUnit⁻¹ = 1 := by
    rw [← val_qUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq2_eq : ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing) = qElem ^ 2 := by
    rw [zpow_two, Units.val_mul, val_qUnit, sq]
  have hq2_z : lambdaToLaurentZ ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing) =
      HahnSeries.single (2 : ℤ) (1 : ℤ) := by
    rw [hq2_eq, map_pow, lambdaToLaurentZ_qElem, sq, single_one_sq]
  have hq3_s : lambdaToLaurentZ (qIntZ qUnit 3) =
      1 + HahnSeries.single (1 : ℤ) (1 : ℤ) + HahnSeries.single (2 : ℤ) (1 : ℤ) := by
    have hq3 : qIntZ qUnit 3 = 1 + qElem + ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing) := by
      rw [show (3 : ℤ) = 2 + 1 from rfl, qIntZ_succ, show (2 : ℤ) = 1 + 1 from rfl, qIntZ_succ,
        qIntZ_one, zpow_one, val_qUnit]
    rw [hq3, map_add, map_add, map_one, lambdaToLaurentZ_qElem, hq2_z]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hG : Matrix.ProjGenLinGroup.mk (matRq ^ 3 * matSq) =
        pgl2qHom (ModularGroup.pglT ^ 3 * ModularGroup.pglS) := by
      rw [map_mul pgl2qHom, map_pow pgl2qHom, pgl2qHom_pglT, pgl2qHom_pglS, pglRq_def, pglSq_def,
        ← map_pow, ← map_mul]
    have hxq : deg6Roots 2 i ^ 2 - 3 * deg6Roots 2 i + 1 = 0 :=
      (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ h0q) fun h ↦ Finset.mem_singleton.mp h ▸ h1q
    have hmul := deg6_b_two_fixed hG (by simpa using matRq_zpow_mul_matSq 3) (i := i) <| by
      have hne0 : deg6Roots 2 i ≠ 0 := fun hz ↦ by rw [hz] at hxq; norm_num at hxq
      rw [map_mul, pow_three, map_mul, map_mul, mul_smul, mul_smul, mul_smul,
        pglS_smul_real hne0, pglT_smul_real, pglT_smul_real, pglT_smul_real]
      congr 1; field_simp; linear_combination -hxq
    rw [map_one, map_zero, map_neg, hq3_s, ← hq2_eq, hq2_z] at hmul; linear_combination hmul
  · let G₂ : GL (Fin 2) LambdaRing :=
      Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ (2 : ℤ)) *
        (matNq * (matRq ^ (-1 : ℤ) * matSq))
    have hG : Matrix.ProjGenLinGroup.mk G₂ =
        pgl2qHom (ModularGroup.pglN * ModularGroup.pglT⁻¹ * ModularGroup.pglS) := by
      dsimp [G₂]; simp only [map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul, mul_assoc,
        map_inv, pgl2qHom_pglN, pgl2qHom_pglT, pgl2qHom_pglS, pglNq_def, pglRq_def, pglSq_def,
        zpow_neg_one]
    have hqneg1 : qIntZ qUnit (-1) = -((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) := by
      have h := qIntZ_sub_one qUnit 0; rwa [zero_sub, qIntZ_zero, zero_sub, zpow_neg_one] at h
    have hq2_inv2 : ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing) *
        ((qUnit ^ (-2 : ℤ) : LambdaRingˣ) : LambdaRing) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hMat : (G₂ : Matrix (Fin 2) (Fin 2) LambdaRing) =
        !![((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing), 1; qElem, 1 - qElem] := by
      rw [scalar_matNq_mul 2 (matRq_zpow_mul_matSq (-1)), hqneg1]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;> dsimp
      · ring
      · rw [neg_mul_neg]; exact hq2_inv2
      · rw [hq2_eq]; linear_combination (1 - qElem) * qElem * hq_inv
      · linear_combination -(qElem - 1) * hq2_inv2
    have hxq : deg6Roots 2 i ^ 2 - deg6Roots 2 i - 1 = 0 :=
      (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ h2q) fun h ↦ Finset.mem_singleton.mp h ▸ h3q
    have hmul := deg6_b_two_fixed hG hMat (i := i) <| by
      have hne0 : deg6Roots 2 i ≠ 0 := fun hz ↦ by rw [hz] at hxq; norm_num at hxq
      rw [mul_assoc, map_mul, map_mul, mul_smul, mul_smul, pglS_smul_real hne0,
        pglT_inv_smul_real, pglN_smul_real]
      congr 1; field_simp; linear_combination -hxq
    rw [map_sub, map_one, lambdaToLaurentZ_qElem, hq2_z] at hmul; linear_combination hmul
  · let G₃ : GL (Fin 2) LambdaRing :=
      Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit ^ (1 : ℤ)) *
        (matNq * (matRq ^ (1 : ℤ) * matSq))
    have hG : Matrix.ProjGenLinGroup.mk G₃ = pgl2qHom (ModularGroup.pglN * pglGamma) := by
      dsimp [G₃]; simp only [map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul, pglGamma_def,
        zpow_one, pgl2qHom_pglN, pgl2qHom_pglT, pgl2qHom_pglS, pglNq_def, pglRq_def, pglSq_def]
    have hMat : (G₃ : Matrix (Fin 2) (Fin 2) LambdaRing) =
        !![-1, qElem; ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing),
          qElem - ((qUnit ^ (2 : ℤ) : LambdaRingˣ) : LambdaRing)] := by
      rw [scalar_matNq_mul 1 (by simpa using matRq_zpow_mul_matSq 1)]
      congr 1; ext a b; fin_cases a <;> fin_cases b <;> dsimp <;> rw [zpow_one, val_qUnit]
      · linear_combination -hq_inv
      · ring
      · rw [hq2_eq]; ring
      · rw [hq2_eq]; ring
    have hxq : deg6Roots 2 i ^ 2 + deg6Roots 2 i - 1 = 0 :=
      (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ h4q) fun h ↦ Finset.mem_singleton.mp h ▸ h5q
    have hmul := deg6_b_two_fixed hG hMat (i := i) <| by
      have hne0 : deg6Roots 2 i ≠ 0 := fun hz ↦ by rw [hz] at hxq; norm_num at hxq
      rw [map_mul, mul_smul, pglGamma_smul_real hne0, pglN_smul_real]
      congr 1; field_simp; linear_combination -hxq
    rw [map_neg, map_one, map_sub, lambdaToLaurentZ_qElem, hq2_z] at hmul; linear_combination hmul

private lemma quad_vieta_sum (c₂ c₁ c₀ : LaurentSeries ℤ) {a b : LaurentSeries ℤ} (hne : a ≠ b)
    (ha : c₂ * a ^ 2 + c₁ * a + c₀ = 0) (hb : c₂ * b ^ 2 + c₁ * b + c₀ = 0) :
    c₂ * (a + b) + c₁ = 0 :=
  (mul_eq_zero.mp (by linear_combination ha - hb : (a - b) * (c₂ * (a + b) + c₁) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Sharp closed form for `Σ₁` when `b = 2`: `q^2 + 2q + 3 - 2q⁻¹ - q⁻²`. -/
theorem deg6_b_two_sigma1 :
    deg6QSigma1 2 =
      HahnSeries.single 2 1 + HahnSeries.single 1 2 + 3 -
        HahnSeries.single (-1) 2 - HahnSeries.single (-2) 1 := by
  obtain ⟨hp1, hp2, hp3⟩ := deg6_b_two_q_quadratics
  obtain ⟨hd01, hd23, hd45⟩ := deg6_b_two_q_distinct
  have h01 := quad_vieta_sum 1 (-(1 + HahnSeries.single 1 1 + HahnSeries.single 2 1))
    (HahnSeries.single 2 1) hd01
    (by linear_combination hp1 0 (by simp)) (by linear_combination hp1 1 (by simp))
  have h23 : deg6QRoots 2 2 + deg6QRoots 2 3 =
      HahnSeries.single 1 1 + 1 - HahnSeries.single (-1) 1 := by
    have h := quad_vieta_sum (HahnSeries.single 1 1)
      (-(HahnSeries.single 2 1 + HahnSeries.single 1 1 - 1)) (-1) hd23
      (by linear_combination hp2 2 (by simp)) (by linear_combination hp2 3 (by simp))
    have hs1 : (HahnSeries.single (-1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single 1 1 =
        1 := (single_mul_norm (-1) 1 0 rfl).trans HahnSeries.single_zero_one
    have hs2 : (HahnSeries.single (-1 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single 2 1 =
        HahnSeries.single 1 1 := single_mul_norm (-1) 2 1 rfl
    have hmul := congrArg (HahnSeries.single (-1 : ℤ) (1 : ℤ) * ·) h
    rw [mul_zero, mul_add, ← mul_assoc, hs1, one_mul, mul_neg, mul_sub, mul_add, hs2, hs1,
      mul_one] at hmul
    linear_combination hmul
  have h45 : deg6QRoots 2 4 + deg6QRoots 2 5 =
      1 - HahnSeries.single (-1) 1 - HahnSeries.single (-2) 1 := by
    have h := quad_vieta_sum (HahnSeries.single 2 1)
      (-(HahnSeries.single 2 1 - HahnSeries.single 1 1 - 1)) (-HahnSeries.single 1 1) hd45
      (by linear_combination hp3 4 (by simp)) (by linear_combination hp3 5 (by simp))
    have hq2 : (HahnSeries.single (-2 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single 2 1 =
        1 := (single_mul_norm (-2) 2 0 rfl).trans HahnSeries.single_zero_one
    have hs1 : (HahnSeries.single (-2 : ℤ) (1 : ℤ) : LaurentSeries ℤ) * HahnSeries.single 1 1 =
        HahnSeries.single (-1) 1 := single_mul_norm (-2) 1 (-1) rfl
    have hmul := congrArg (HahnSeries.single (-2 : ℤ) (1 : ℤ) * ·) h
    rw [mul_zero, mul_add, ← mul_assoc, hq2, one_mul, mul_neg, mul_sub, mul_sub, hq2, hs1,
      mul_one] at hmul
    linear_combination hmul
  have hs12 : (HahnSeries.single (1 : ℤ) (2 : ℤ) : LaurentSeries ℤ) =
      2 * HahnSeries.single 1 1 := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, HahnSeries.single_add]; ring
  have hsn12 : (HahnSeries.single (-1 : ℤ) (2 : ℤ) : LaurentSeries ℤ) =
      2 * HahnSeries.single (-1) 1 := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, HahnSeries.single_add]; ring
  rw [deg6QSigma1_eq, deg6OrbitSum1_def, deg6OrbitSum2_def, hs12, hsn12]
  linear_combination h01 + h23 + h45

/-- **Source discrepancy witness (line 1644)**: for `b = 2`, the true sum `deg6QSigma1 2` differs
from the printed formula `q + 2q^2 + 3q^3 + 2q^4 + q^5`. -/
theorem deg6_b_two_sigma1_ne_printed :
    deg6QSigma1 2 ≠
      HahnSeries.single 1 1 + HahnSeries.single 2 2 + HahnSeries.single 3 3 +
        HahnSeries.single 4 2 + HahnSeries.single 5 1 := by
  intro h; have hc := congrArg (fun f : LaurentSeries ℤ ↦ f.coeff 0) h
  rw [deg6_b_two_sigma1, show (3 : LaurentSeries ℤ) = 1 + 1 + 1 by norm_num] at hc; simp at hc

/-- All five Proposition `\ref{Vieta6}` identities specialized at `b = 2`. -/
theorem deg6_b_two_vieta :
    let q : LaurentSeries ℤ := HahnSeries.single 1 1
    let q2 : LaurentSeries ℤ := HahnSeries.single 2 1
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1) 1
    let S1 : LaurentSeries ℤ :=
      q2 + HahnSeries.single 1 2 + 3 - HahnSeries.single (-1) 2 - HahnSeries.single (-2) 1
    deg6QSigma6 2 = 1 ∧ deg6QSigma5 2 = -S1 + 6 ∧
    deg6QSigma4 2 = -5 * S1 + deg6QSigma2 2 + 15 ∧
    deg6QSigma3 2 = -5 * S1 + 2 * deg6QSigma2 2 + 10 ∧
    (q - 1) * deg6QSigma2 2 = (q2 + q - 4 + qInv) * S1 + 3 * (-q2 + q + 2 - qInv) := by
  have hv := deg6_quantized_vieta (by decide : (1 : ℤ) ≤ 2); rwa [deg6_b_two_sigma1] at hv

/-- For `b = 3`, `poly6 3` splits as `(x^3 - 3x^2 + 1)(x^3 - 3x + 1)` (line 1650). -/
theorem deg6_b_three_poly6 : poly6 3 = (X ^ 3 - 3 * X ^ 2 + 1) * (X ^ 3 - 3 * X + 1) := by
  have h := poly6_factor_cubic 1; norm_num at h; simpa only [map_ofNat] using h

/-- For `b = 3`, the two `Γ`-orbits satisfy `x^3 - 3x^2 + 1 = 0` and `x^3 - 3x + 1 = 0`. -/
theorem deg6_b_three_orbit_roots :
    deg6U1 3 = 2 ∧ deg6U2 3 = -1 ∧
    (∀ i ∈ ({0, 2, 4} : Finset (Fin 6)), deg6Roots 3 i ^ 3 - 3 * deg6Roots 3 i ^ 2 + 1 = 0) ∧
    (∀ i ∈ ({1, 3, 5} : Finset (Fin 6)), deg6Roots 3 i ^ 3 - 3 * deg6Roots 3 i + 1 = 0) ∧
    2 < deg6Roots 3 0 ∧ deg6Roots 3 0 < 3 ∧ -2 < deg6Roots 3 5 ∧ deg6Roots 3 5 < -1 := by
  have hsq : Real.sqrt (4 * ((3 : ℤ) : ℝ) - 3) = 3 := by
    rw [show (4 * ((3 : ℤ) : ℝ) - 3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu1 : deg6U1 3 = 2 := by rw [deg6U1_def, hsq]; norm_num
  have hu2 : deg6U2 3 = -1 := by rw [deg6U2_def, hsq]; norm_num
  obtain ⟨hodd, heven⟩ := deg6Roots_cubic_orbit (by decide : (1 : ℤ) ≤ 3)
  rw [hu1] at hodd; rw [hu2] at heven
  have hodd' : ∀ i ∈ ({0, 2, 4} : Finset (Fin 6)),
      deg6Roots 3 i ^ 3 - 3 * deg6Roots 3 i ^ 2 + 1 = 0 :=
    fun i hi ↦ by linear_combination hodd i hi
  have heven' : ∀ i ∈ ({1, 3, 5} : Finset (Fin 6)),
      deg6Roots 3 i ^ 3 - 3 * deg6Roots 3 i + 1 = 0 :=
    fun i hi ↦ by linear_combination heven i hi
  have hx0_eq := hodd' 0 (by decide)
  have hx0_gt1 : 1 < deg6Roots 3 0 := (deg6Roots_intervals (by decide : (1 : ℤ) ≤ 3)).1
  have hx0_gt2 : 2 < deg6Roots 3 0 := by_contra fun hle ↦ by
    have hle' := not_lt.mp hle
    have hp := mul_neg_of_pos_of_neg (by nlinarith : 0 < deg6Roots 3 0 ^ 2 - 1)
      (by linarith : deg6Roots 3 0 - 3 < 0)
    linarith [hx0_eq]
  have hx0_lt3 : deg6Roots 3 0 < 3 := by_contra fun hge ↦ by
    have hge' := not_lt.mp hge
    nlinarith [sq_nonneg (deg6Roots 3 0)]
  have hx5_eq : deg6Roots 3 5 = 1 - deg6Roots 3 0 := by rw [deg6Roots_five, deg6Roots_zero]
  exact ⟨hu1, hu2, hodd', heven', hx0_gt2, hx0_lt3, by linarith, by linarith⟩

/-- Quantized cubic factorization and Proposition `\ref{Vieta6}` specialization for `b = 3`. -/
theorem deg6_b_three_vieta :
    let X := deg6QRoots 3; let B₁ := deg6OrbitSum1 3; let B₂ := deg6OrbitSum2 3
    let q : LaurentSeries ℤ := HahnSeries.single 1 1
    let q2 : LaurentSeries ℤ := HahnSeries.single 2 1
    let qInv : LaurentSeries ℤ := HahnSeries.single (-1) 1
    (Polynomial.X - Polynomial.C (X 0)) * (Polynomial.X - Polynomial.C (X 2)) *
        (Polynomial.X - Polynomial.C (X 4)) =
      Polynomial.X ^ 3 - Polynomial.C B₁ * Polynomial.X ^ 2 +
        Polynomial.C (B₁ - 3) * Polynomial.X + 1 ∧
    (Polynomial.X - Polynomial.C (X 1)) * (Polynomial.X - Polynomial.C (X 3)) *
        (Polynomial.X - Polynomial.C (X 5)) =
      Polynomial.X ^ 3 - Polynomial.C B₂ * Polynomial.X ^ 2 +
        Polynomial.C (B₂ - 3) * Polynomial.X + 1 ∧
    deg6QSigma6 3 = 1 ∧ deg6QSigma5 3 = -deg6QSigma1 3 + 6 ∧
    deg6QSigma4 3 = -5 * deg6QSigma1 3 + deg6QSigma2 3 + 15 ∧
    deg6QSigma3 3 = -5 * deg6QSigma1 3 + 2 * deg6QSigma2 3 + 10 ∧
    (q - 1) * deg6QSigma2 3 =
      (q2 + q - 4 + qInv) * deg6QSigma1 3 + 3 * (-q2 + q + 2 - qInv) := by
  have hc := deg6_q_orbit_cubics (by decide : (1 : ℤ) ≤ 3)
  have hv := deg6_quantized_vieta (by decide : (1 : ℤ) ≤ 3)
  exact ⟨hc.2.2.1, hc.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩

/-- For `b = 3`, `B₁` and `B₂` are distinct (`B₁.coeff (-2) = 0 ≠ -1 = B₂.coeff (-2)`). -/
theorem deg6_b_three_orbitSum_ne : deg6OrbitSum1 3 ≠ deg6OrbitSum2 3 := by
  have hb3 : (1 : ℤ) ≤ 3 := by decide
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := deg6Roots_intervals hb3
  obtain ⟨_, _, _, _, hx0_gt2, _, hx5_gt, hx5_lt⟩ := deg6_b_three_orbit_roots
  have hi := fun i ↦ deg6Roots_irrational hb3 i
  have hIoo (i : Fin 6) (h : deg6Roots 3 i ∈ Set.Ioo 0 1) : (deg6QRoots 3 i).coeff (-2) = 0 := by
    have hfl : 1 ≤ ⌊1 / deg6Roots 3 i⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (one_lt_one_div h.1 h.2).le)
    exact (orderTop_qReal_of_mem_Ioo (hi i) h.1 h.2).1 (-2) (by omega)
  have hc0 : (deg6QRoots 3 0).coeff (-2) = 0 :=
    (orderTop_qReal_of_one_le (hi 0) h0.le).1 (-2) (by decide)
  have hc3 : (deg6QRoots 3 3).coeff (-2) = 0 :=
    (orderTop_qReal_of_one_le (hi 3) h3.le).1 (-2) (by decide)
  have hc2 : (deg6QRoots 3 2).coeff (-2) = 0 := by
    rw [deg6Roots_zero] at hx0_gt2
    have hlt : -1 < deg6Roots 3 2 := by
      rw [deg6Roots_two, neg_div, lt_neg, neg_neg, div_lt_one (by linarith)]; linarith
    have hfl : -1 ≤ ⌊deg6Roots 3 2⌋ := Int.le_floor.mpr (by exact_mod_cast hlt.le)
    exact (orderTop_qReal_of_neg (hi 2) h2).1 (-2) (by omega)
  have hc5 : (deg6QRoots 3 5).coeff (-2) = -1 := by
    have hfl : ⌊deg6Roots 3 5⌋ = -2 :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx5_gt.le, by exact_mod_cast hx5_lt⟩
    rw [deg6QRoots_apply, ← hfl]; exact (orderTop_qReal_of_neg (hi 5) h5).2.1
  intro heq; have hce := congrArg (fun f : LaurentSeries ℤ ↦ f.coeff (-2)) heq
  rw [deg6OrbitSum1_def, deg6OrbitSum2_def, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_add, HahnSeries.coeff_add, hc0, hc2, hIoo 4 h4, hIoo 1 h1, hc3, hc5] at hce
  omega

/-! ### 4. Galois Group $D_3$ Remark (with Line 1661 Note) and Reducible Witnesses -/

/-- The permutation subgroup generated by `permJ6` and `permGamma6` is non-abelian of order `6`
and isomorphic to `DihedralGroup 3`. -/
theorem deg6_permGroup_mulEquiv_dihedral :
    Nonempty
        (↥(Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6)))) ≃*
          DihedralGroup 3) ∧
      ¬ IsMulCommutative
        ↥(Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6)))) ∧
      Nat.card ↥(Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6)))) = 6 := by
  let G := ↥(Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6))))
  let s : G := ⟨permJ6, Subgroup.subset_closure (by simp)⟩
  let g : G := ⟨permGamma6, Subgroup.subset_closure (by simp)⟩
  let t : G := s * g
  have hs : s * s = 1 := Subtype.ext (by decide)
  have ht : t * t = 1 := Subtype.ext (by decide)
  have hs1 : s ≠ 1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have ht1 : t ≠ 1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hst : s * t = g := by rw [← mul_assoc, hs, one_mul]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn : orderOf (s * t) = 3 := by
    rw [hst]; exact orderOf_eq_prime (Subtype.ext permGamma6_cube)
      (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hmem : ∀ x (hx : x ∈ Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6)))),
      (⟨x, hx⟩ : G) ∈ Subgroup.closure ({s, t} : Set G) := fun x hx ↦ by
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact Subgroup.subset_closure (by simp [s])
      · change g ∈ _; rw [← hst]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ iha ihb => exact Subgroup.mul_mem _ iha ihb
    | inv _ _ iha => exact Subgroup.inv_mem _ iha
  obtain ⟨e⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv hs ht hs1 ht1 hn
    (eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ hmem x hx)
  exact ⟨⟨e.symm⟩, fun ⟨⟨hc⟩⟩ ↦ absurd (congrArg Subtype.val (hc s g)) (by decide),
    by rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]⟩

/-- **Source discrepancy witness (line 1661)**: the generators `(1 2)(3 6)(4 5)` and
`(1 3 5)(2 6 4)` printed on line 1661 commute and generate an abelian cyclic group of order `6` not
isomorphic to `DihedralGroup 3`. -/
theorem deg6_printed_gens_commute_card_six :
    permJ6 * permGamma6Printed = permGamma6Printed * permJ6 ∧
      IsMulCommutative
        ↥(Subgroup.closure ({permJ6, permGamma6Printed} : Set (Equiv.Perm (Fin 6)))) ∧
      Nat.card
        ↥(Subgroup.closure ({permJ6, permGamma6Printed} : Set (Equiv.Perm (Fin 6)))) = 6 ∧
      IsEmpty
        (↥(Subgroup.closure ({permJ6, permGamma6Printed} : Set (Equiv.Perm (Fin 6)))) ≃*
          DihedralGroup 3) := by
  let G := ↥(Subgroup.closure ({permJ6, permGamma6Printed} : Set (Equiv.Perm (Fin 6))))
  let z : Equiv.Perm (Fin 6) := permJ6 * permGamma6Printed
  have hord : orderOf z = 6 := orderOf_eq_iff (by positivity) |>.mpr
    ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩
  have heq : Subgroup.closure ({permJ6, permGamma6Printed} : Set (Equiv.Perm (Fin 6))) =
      Subgroup.zpowers z := le_antisymm
    ((Subgroup.closure_le _).mpr fun x hx ↦
      hx.elim (fun h ↦ ⟨3, h ▸ (by decide : z ^ 3 = permJ6)⟩)
        (fun h ↦ ⟨4, h ▸ (by decide : z ^ 4 = permGamma6Printed)⟩))
    (Subgroup.zpowers_le.mpr <| Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)))
  have hmc : IsMulCommutative G := ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨m, hm⟩ := (heq ▸ a.2 : a.1 ∈ Subgroup.zpowers z)
    obtain ⟨n, hn⟩ := (heq ▸ b.2 : b.1 ∈ Subgroup.zpowers z)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]⟩⟩
  have hcard : Nat.card G = 6 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [heq]), Nat.card_zpowers, hord]
  refine ⟨by decide, hmc, hcard, ⟨fun e ↦ ?_⟩⟩
  have hc : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 =
      DihedralGroup.r 1 * DihedralGroup.sr 0 := by
    simpa [map_mul] using
      congrArg e (hmc.1.1 (e.symm (DihedralGroup.sr 0)) (e.symm (DihedralGroup.r 1)))
  revert hc; decide

private lemma aeval_ratCast_eq {K : Type*} [Field K] [Algebra ℚ K] (p : ℚ[X]) (r : ℚ) :
    p.aeval (r : K) = algebraMap ℚ K (p.eval r) := by
  rw [Polynomial.aeval_def, show (r : K) = algebraMap ℚ K r by simp, ← Polynomial.eval₂_id]
  exact (Polynomial.hom_eval₂ p (RingHom.id ℚ) (algebraMap ℚ K) r).symm

private lemma int_monic_irred_of_pm_one {pZ : ℤ[X]} (hpZ : pZ.Monic)
    (hp2 : 2 ≤ (pZ.map (Int.castRingHom ℚ)).natDegree)
    (hp3 : (pZ.map (Int.castRingHom ℚ)).natDegree ≤ 3)
    (h0 : pZ.eval 0 = 1 ∨ pZ.eval 0 = -1) (h1 : pZ.eval 1 ≠ 0) (hn1 : pZ.eval (-1) ≠ 0) :
    Irreducible (pZ.map (Int.castRingHom ℚ)) ∧
      ∀ r : ℚ, (pZ.map (Int.castRingHom ℚ)).eval r ≠ 0 := by
  have hno : ∀ r : ℚ, (pZ.map (Int.castRingHom ℚ)).eval r ≠ 0 := fun r hr ↦ by
    have hrZ : pZ.eval₂ (Int.castRingHom ℚ) r = 0 := by rwa [Polynomial.eval₂_eq_eval_map]
    obtain ⟨z, hz⟩ := (IsIntegral.mem_range_ratCast_iff ⟨pZ, hpZ, hrZ⟩).mp ⟨r, rfl⟩
    have hz_eval : pZ.eval z = 0 := Int.cast_injective (α := ℚ)
      (by simpa [(by exact_mod_cast hz.symm : r = z), Polynomial.eval_map] using hr)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz_eval
    have hdvd : z ∣ pZ.eval 0 := ⟨-q.eval 0, by
      have he := congrArg (Polynomial.eval 0) hq; simp at he; linarith⟩
    have hna : pZ.eval 0 ∣ 1 := by rcases h0 with h | h <;> simp [h]
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one (hdvd.trans hna)) with rfl | rfl
    · exact h1 hz_eval
    · exact hn1 hz_eval
  have hp0 : pZ.map (Int.castRingHom ℚ) ≠ 0 := fun h ↦ by simp [h] at hp2
  exact ⟨(Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hp2 hp3).mpr <|
    Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ hno r ((Polynomial.mem_roots hp0).mp hr),
    hno⟩

private lemma gal_card_eq_of_adjoin {p q : ℚ[X]} (hp_sep : p.Separable) (hq_irr : Irreducible q)
    (hq_mon : q.Monic) {r : p.SplittingField} (hr : q.aeval r = 0)
    (hadj : IntermediateField.adjoin ℚ {r} = ⊤) :
    Nat.card p.Gal = q.natDegree ∧ Fintype.card p.Gal = q.natDegree := by
  have hfinrank : Module.finrank ℚ p.SplittingField = q.natDegree := by
    rw [← LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv, ← hadj,
      IntermediateField.adjoin.finrank ⟨q, hq_mon, hr⟩,
      (minpoly.eq_of_irreducible_of_monic hq_irr hr hq_mon).symm]
  have hcard : Nat.card p.Gal = q.natDegree := by
    rw [Polynomial.Gal.card_of_separable hp_sep, hfinrank]
  exact ⟨hcard, by rwa [← Nat.card_eq_fintype_card]⟩

private lemma exists_factor_aeval_zero {p q : ℚ[X]} (hp0 : p ≠ 0) (hq_mon : q.Monic)
    (hq_deg : 1 ≤ q.natDegree) (hdvd : q ∣ p) :
    ∃ r : p.SplittingField, q.aeval r = 0 := by
  let L := p.SplittingField
  have hspl := Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits p)
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hp0)
    (Polynomial.map_dvd (algebraMap ℚ L) hdvd)
  have hdeg_pos : (q.map (algebraMap ℚ L)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ L).injective,
      Polynomial.degree_eq_natDegree hq_mon.ne_zero]; exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := hspl.exists_eval_eq_zero hdeg_pos
  exact ⟨r, by rwa [← Polynomial.eval_map_algebraMap]⟩

private def deg6SixExprs {K : Type*} [Field K] (α : K) : Fin 6 → K
  | 0 => α | 1 => α⁻¹ | 2 => -1 / (α - 1)
  | 3 => α / (α - 1) | 4 => (α - 1) / α | 5 => 1 - α

private lemma poly6_aeval_eq {K : Type*} [Field K] [Algebra ℚ K] (b : ℤ) (x : K) :
    (poly6 b).aeval x = x ^ 6 - 3 * x ^ 5 - (b : K) * x ^ 4 +
      (2 * (b : K) + 5) * x ^ 3 - (b : K) * x ^ 2 - 3 * x + 1 := by
  simp [poly6_def, map_ofNat]

private lemma deg6SixExprs_aeval {K : Type*} [Field K] [Algebra ℚ K] {b : ℤ} {α : K}
    (hα : (poly6 b).aeval α = 0) (h0 : α ≠ 0) (h1 : α ≠ 1) (i : Fin 6) :
    (poly6 b).aeval (deg6SixExprs α i) = 0 := by
  have h1m : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [poly6_aeval_eq] at hα ⊢
  fin_cases i <;> dsimp [deg6SixExprs] <;> field_simp <;> linear_combination hα

private lemma deg6SixExprs_injective {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {b : ℤ} (hb : 1 ≤ b) {α : K} (hα : (poly6 b).aeval α = 0) :
    α ≠ 0 ∧ α ≠ 1 ∧ Function.Injective (deg6SixExprs α) := by
  have hnot_rat (r : ℚ) : α ≠ (r : K) := fun h ↦ poly6_not_rat_root b r <|
    RingHom.injective (algebraMap ℚ K) <| by rw [← aeval_ratCast_eq, ← h, hα, map_zero]
  have h0 : α ≠ 0 := by simpa using hnot_rat 0
  have h1 : α ≠ 1 := by simpa using hnot_rat 1
  have hn1 : α ≠ -1 := by simpa using hnot_rat (-1)
  have h2 : α ≠ 2 := by simpa using hnot_rat 2
  have hhalf : 2 * α - 1 ≠ 0 := fun h ↦ hnot_rat (1 / 2) (by
    rw [show ((1 / 2 : ℚ) : K) = 1 / 2 by push_cast; rfl, eq_div_iff (by norm_num)]
    linear_combination h)
  have hquad : α ^ 2 - α + 1 ≠ 0 := fun hq ↦ by
    rw [poly6_aeval_eq] at hα
    have hb6 : ((b + 6 : ℤ) : K) = 0 := by
      push_cast; linear_combination -hα +
        (α ^ 4 - 2 * α ^ 3 - ((b : K) + 3) * α ^ 2 + ((b : K) + 4) * α + (b : K) + 7) * hq
    exact (Int.cast_ne_zero (α := K)).mpr (by omega) hb6
  have h1m : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn1' : α + 1 ≠ 0 := fun h ↦ hn1 (eq_neg_of_add_eq_zero_left h)
  have h2' : α - 2 ≠ 0 := sub_ne_zero.mpr h2
  have hlt_ne : ∀ i j : Fin 6, i < j → deg6SixExprs α i ≠ deg6SixExprs α j := by
    intro i j hlt hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide))
    all_goals dsimp [deg6SixExprs] at hij; field_simp at hij
    all_goals first
      | exact absurd (by linear_combination hij : (α - 1) * (α + 1) = 0) (mul_ne_zero h1m hn1')
      | exact absurd (by linear_combination hij : α ^ 2 - α + 1 = 0) hquad
      | exact absurd (by linear_combination -hij : α ^ 2 - α + 1 = 0) hquad
      | exact absurd (by linear_combination hij : α * (α - 2) = 0) (mul_ne_zero h0 h2')
      | exact absurd (by linear_combination hij : 2 * α - 1 = 0) hhalf
      | exact absurd (by linear_combination hij : α - 2 = 0) h2'
      | exact absurd (by linear_combination -hij : α - 2 = 0) h2'
      | exact absurd (by linear_combination -hij : α + 1 = 0) hn1'
  exact ⟨h0, h1, fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt_ne i j h)
    · rfl
    · exact absurd hij.symm (hlt_ne j i h)⟩

private lemma deg6_splitting_field_eq_adjoin {b : ℤ} (hb : 1 ≤ b)
    {α : (poly6 b).SplittingField} (hα : (poly6 b).aeval α = 0) :
    (poly6 b).Separable ∧ IntermediateField.adjoin ℚ {α} = ⊤ ∧
      (∀ i : Fin 6, deg6SixExprs α i ∈ (poly6 b).rootSet (poly6 b).SplittingField) ∧
      (∀ x ∈ (poly6 b).rootSet (poly6 b).SplittingField, ∃ i : Fin 6, x = deg6SixExprs α i) := by
  let p := poly6 b; let L := p.SplittingField
  obtain ⟨h0, h1, hinj⟩ := deg6SixExprs_injective hb hα
  have hp0 : p ≠ 0 := (poly6_monic b).ne_zero
  have hmem : ∀ i : Fin 6, deg6SixExprs α i ∈ p.rootSet L := fun i ↦
    (Polynomial.mem_rootSet_of_ne hp0).mpr (deg6SixExprs_aeval hα h0 h1 i)
  have hprod : p.map (algebraMap ℚ L) = ∏ i : Fin 6, (X - Polynomial.C (deg6SixExprs α i)) :=
    poly6_map_eq_prod hinj (deg6SixExprs_aeval hα h0 h1)
  have hsep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap ℚ L), hprod]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hinj
  have hroots : ∀ x ∈ p.rootSet L, ∃ i : Fin 6, x = deg6SixExprs α i := fun x hx ↦ by
    rw [Polynomial.mem_rootSet_of_ne hp0, ← Polynomial.eval_map_algebraMap, hprod, eval_prod] at hx
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
  have hadj : IntermediateField.adjoin ℚ {α} = ⊤ := by
    have hm := IntermediateField.mem_adjoin_simple_self ℚ α
    have hle : (⊤ : Subalgebra ℚ L) ≤ (IntermediateField.adjoin ℚ ({α} : Set L)).toSubalgebra := by
      rw [← Polynomial.SplittingField.adjoin_rootSet p, Algebra.adjoin_le_iff]
      intro x hx; obtain ⟨i, rfl⟩ := hroots x hx
      fin_cases i <;> dsimp [deg6SixExprs] <;> first
        | exact hm | exact inv_mem hm | exact sub_mem (one_mem _) hm
        | exact div_mem (neg_mem (one_mem _)) (sub_mem hm (one_mem _))
        | exact div_mem hm (sub_mem hm (one_mem _)) | exact div_mem (sub_mem hm (one_mem _)) hm
    exact eq_top_iff.mpr fun x _ ↦ hle (by trivial)
  exact ⟨hsep, hadj, hmem, hroots⟩

/-- Whenever `1 ≤ b` and `poly6 b` is irreducible over `ℚ`, its Galois group is non-abelian of
order `6`, isomorphic to `DihedralGroup 3` and to `Subgroup.closure {permJ6, permGamma6}`. -/
theorem deg6_galois_dihedral {b : ℤ} (hb : 1 ≤ b) (hirr : Irreducible (poly6 b)) :
    Nonempty ((poly6 b).Gal ≃* DihedralGroup 3) ∧ ¬ IsMulCommutative (poly6 b).Gal ∧
      Fintype.card (poly6 b).Gal = 6 ∧
      Nonempty ((poly6 b).Gal ≃*
        ↥(Subgroup.closure ({permJ6, permGamma6} : Set (Equiv.Perm (Fin 6))))) := by
  let p := poly6 b; let L := p.SplittingField
  obtain ⟨α, hα⟩ := exists_factor_aeval_zero hirr.ne_zero (poly6_monic b)
    (by rw [poly6_natDegree]; omega) dvd_rfl
  obtain ⟨hsep, hadj, hmem, hroots⟩ := deg6_splitting_field_eq_adjoin hb hα
  obtain ⟨_, hfintype_card⟩ : Nat.card p.Gal = 6 ∧ Fintype.card p.Gal = 6 := by
    simpa [poly6_natDegree] using gal_card_eq_of_adjoin hsep hirr (poly6_monic b) hα hadj
  have hfix : ∀ τ : p.Gal, τ α = α → τ = 1 := fun τ hτ ↦ Polynomial.Gal.ext p fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hroots x hx
    fin_cases i <;> dsimp [deg6SixExprs] <;>
      simp only [map_div₀, map_sub, map_inv₀, map_neg, map_one, hτ] <;> rfl
  obtain ⟨h0, h1, hinj⟩ := deg6SixExprs_injective hb hα
  have h1m : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  have : Fact (Polynomial.map (algebraMap ℚ L) p).Splits := ⟨Polynomial.SplittingField.splits p⟩
  have hpre := Polynomial.Gal.galAction_isPretransitive p L hirr
  obtain ⟨σJ', hσJ'⟩ := hpre.exists_smul_eq ⟨α, hmem 0⟩ ⟨deg6SixExprs α 1, hmem 1⟩
  obtain ⟨σJ, rfl⟩ := Polynomial.Gal.restrict_surjective p L σJ'
  obtain ⟨σG', hσG'⟩ := hpre.exists_smul_eq ⟨α, hmem 0⟩ ⟨deg6SixExprs α 4, hmem 4⟩
  obtain ⟨σG, rfl⟩ := Polynomial.Gal.restrict_surjective p L σG'
  let s : p.Gal := σJ; let g : p.Gal := σG; let t : p.Gal := s * g
  have hJ_val : s α = deg6SixExprs α 1 :=
    (Polynomial.Gal.restrict_smul σJ ⟨α, hmem 0⟩).symm.trans (congrArg Subtype.val hσJ')
  have hG_val : g α = deg6SixExprs α 4 :=
    (Polynomial.Gal.restrict_smul σG ⟨α, hmem 0⟩).symm.trans (congrArg Subtype.val hσG')
  have hs : s * s = 1 := hfix _ (by
    change s (s α) = α; rw [hJ_val]; dsimp [deg6SixExprs]; rw [map_inv₀, hJ_val]; exact inv_inv α)
  have ht_val : t α = deg6SixExprs α 5 := by
    change s (g α) = 1 - α; rw [hG_val]; dsimp [deg6SixExprs]
    rw [map_div₀, map_sub, map_one, hJ_val]; dsimp [deg6SixExprs]; field_simp
  have ht : t * t = 1 := hfix _ (by
    change t (t α) = α; rw [ht_val]; dsimp [deg6SixExprs]; rw [map_sub, map_one, ht_val]
    dsimp [deg6SixExprs]; ring)
  have hs1 : s ≠ 1 := fun h ↦ Fin.zero_ne_one.symm <|
    hinj <| hJ_val.symm.trans (congrArg (fun τ : p.Gal ↦ τ α) h)
  have ht1 : t ≠ 1 := fun h ↦ (by decide : (5 : Fin 6) ≠ 0) <|
    hinj <| ht_val.symm.trans (congrArg (fun τ : p.Gal ↦ τ α) h)
  have hst : s * t = g := by rw [← mul_assoc, hs, one_mul]
  have hG3 : g ^ 3 = 1 := hfix _ (by
    rw [pow_three]; change g (g (g α)) = α; rw [hG_val]; dsimp [deg6SixExprs]
    rw [map_div₀, map_sub, map_one, hG_val]; dsimp [deg6SixExprs]
    rw [show ((α - 1) / α - 1) / ((α - 1) / α) = -1 / (α - 1) by field_simp; ring]
    rw [map_div₀, map_neg, map_one, map_sub, map_one, hG_val]
    dsimp [deg6SixExprs]; field_simp; ring)
  have hG1 : g ≠ 1 := fun h ↦ (by decide : (4 : Fin 6) ≠ 0) <|
    hinj <| hG_val.symm.trans (congrArg (fun τ : p.Gal ↦ τ α) h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn : orderOf (s * t) = 3 := by rw [hst]; exact orderOf_eq_prime hG3 hG1
  let φ := TauCeti.dihedralHom hs ht (hn ▸ pow_orderOf_eq_one (s * t))
  let e : DihedralGroup 3 ≃* p.Gal := MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨TauCeti.dihedralHom_injective hs ht hs1 ht1 hn, by rw [DihedralGroup.card, hfintype_card]⟩)
  have hnc : ¬ IsMulCommutative p.Gal := fun ⟨⟨hcomm⟩⟩ ↦ by
    have hc := congrArg (fun τ : p.Gal ↦ τ α) (hcomm s g)
    have hGs_val : (g * s) α = deg6SixExprs α 3 := by
      change g (s α) = α / (α - 1); rw [hJ_val]; dsimp [deg6SixExprs]
      rw [map_inv₀, hG_val]; dsimp [deg6SixExprs]; field_simp
    exact (by decide : (5 : Fin 6) ≠ 3) (hinj (ht_val.symm.trans (hc.trans hGs_val)))
  obtain ⟨⟨ePerm⟩, _, _⟩ := deg6_permGroup_mulEquiv_dihedral
  exact ⟨⟨e.symm⟩, hnc, hfintype_card, ⟨e.symm.trans ePerm.symm⟩⟩

/-- Reducible witness (`b = 2`): `poly6 2` splits in `ℚ(φ)` (`φ^2 - φ - 1 = 0`), so
`|(poly6 2).Gal| = 2`. -/
theorem deg6_b_two_galois_card :
    Nat.card (poly6 2).Gal = 2 ∧ Fintype.card (poly6 2).Gal = 2 := by
  let p := poly6 2; let L := p.SplittingField
  let qZ : ℤ[X] := X ^ 2 - X - 1; let q := qZ.map (Int.castRingHom ℚ)
  have hq_map : q = X ^ 2 - X - 1 := by simp [q, qZ]
  have hq_mon : q.Monic := by rw [hq_map]; monicity!
  have hq_deg : q.natDegree = 2 := by rw [hq_map]; compute_degree!
  obtain ⟨hq_irr, hq_not_rat⟩ := int_monic_irred_of_pm_one (pZ := qZ)
    (by dsimp [qZ]; monicity!) (by change 2 ≤ q.natDegree; omega)
    (by change q.natDegree ≤ 3; omega) (Or.inr (by simp [qZ])) (by simp [qZ]) (by simp [qZ])
  have hdvd : q ∣ p := ⟨(X ^ 2 - 3 * X + 1) * (X ^ 2 + X - 1), by
    dsimp [p]; rw [hq_map, poly6_factor_two]; ring⟩
  have hp0 : p ≠ 0 := (poly6_monic 2).ne_zero
  obtain ⟨φ, hφ⟩ := exists_factor_aeval_zero hp0 hq_mon (by omega) hdvd
  have hφ_eq : φ ^ 2 - φ - 1 = 0 := by simpa [hq_map] using hφ
  let coeff : Fin 6 → ℤ × ℤ := ![(1, 1), (-1, 2), (-1, 1), (1, 0), (1, -1), (-1, 0)]
  let rs : Fin 6 → L := fun i ↦ (coeff i).1 * φ + (coeff i).2
  have hrs_inj : Function.Injective rs := fun i j hij ↦ by
    have hlin : ∀ a₁ b₁ a₂ b₂ : ℤ,
        (a₁ : L) * φ + b₁ = (a₂ : L) * φ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun a₁ b₁ a₂ b₂ heq ↦ by
      by_cases ha : a₁ = a₂
      · subst ha; have hb : ((b₁ - b₂ : ℤ) : L) = 0 := by push_cast; linear_combination heq
        exact ⟨rfl, by have := (Int.cast_eq_zero (α := L)).mp hb; omega⟩
      · have haL : ((a₁ - a₂ : ℤ) : L) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr ha)
        have hrat : φ = (((b₂ - b₁ : ℤ) / (a₁ - a₂ : ℤ) : ℚ) : L) := by
          push_cast; push_cast at haL; rw [eq_div_iff haL]; linear_combination heq
        have hev : algebraMap ℚ L (q.eval ((b₂ - b₁ : ℤ) / (a₁ - a₂ : ℤ) : ℚ)) = 0 := by
          rw [← aeval_ratCast_eq, ← hrat]; exact hφ
        exact absurd (RingHom.injective (algebraMap ℚ L) (hev.trans (map_zero _).symm))
          (hq_not_rat _)
    obtain ⟨ha, hb⟩ := hlin (coeff i).1 (coeff i).2 (coeff j).1 (coeff j).2 hij
    fin_cases i <;> fin_cases j <;> simp [coeff] at ha hb <;> rfl
  let P : L[X] := ∏ i : Fin 6, (X - Polynomial.C (rs i))
  have hprod : p.map (algebraMap ℚ L) = P := by
    have hfac (u v s p0 : L) (hs : u + v = s) (hp : u * v = p0) :
        (X - Polynomial.C u) * (X - Polynomial.C v) =
          X ^ 2 - Polynomial.C s * X + Polynomial.C p0 := by
      rw [← hs, ← hp]; simp only [map_add, map_mul]; ring
    have h01 := hfac (rs 0) (rs 1) 3 1 (by simp [rs, coeff]; ring)
      (by simp [rs, coeff]; linear_combination -hφ_eq)
    have h23 := hfac (rs 2) (rs 3) 1 (-1) (by simp [rs, coeff])
      (by simp [rs, coeff]; linear_combination -hφ_eq)
    have h45 := hfac (rs 4) (rs 5) (-1) (-1) (by simp [rs, coeff])
      (by simp [rs, coeff]; linear_combination hφ_eq)
    have hord : P = ((X - Polynomial.C (rs 0)) * (X - Polynomial.C (rs 1))) *
        ((X - Polynomial.C (rs 2)) * (X - Polynomial.C (rs 3))) *
        ((X - Polynomial.C (rs 4)) * (X - Polynomial.C (rs 5))) := by
      dsimp [P]; rw [Fin.prod_univ_six]; ring
    rw [hord, h01, h23, h45]; dsimp [p]; rw [poly6_factor_two]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, map_ofNat, map_one, map_neg]
    ring
  have hsep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap ℚ L), hprod]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hrs_inj
  have hadj : IntermediateField.adjoin ℚ {φ} = ⊤ := by
    have hle : (⊤ : Subalgebra ℚ L) ≤ (IntermediateField.adjoin ℚ ({φ} : Set L)).toSubalgebra := by
      rw [← Polynomial.SplittingField.adjoin_rootSet p, Algebra.adjoin_le_iff]
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hp0, ← Polynomial.eval_map_algebraMap,
        hprod, eval_prod] at hx
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hx
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact hi ▸ add_mem (mul_mem (intCast_mem _ _)
        (IntermediateField.mem_adjoin_simple_self ℚ φ)) (intCast_mem _ _)
    exact eq_top_iff.mpr fun x _ ↦ hle (by trivial)
  simpa [q, hq_deg] using gal_card_eq_of_adjoin hsep hq_irr hq_mon hφ hadj

/-- Reducible witness (`b = 3`): `poly6 3 = (x^3 - 3x^2 + 1)(x^3 - 3x + 1)` splits in `ℚ(r)`
where `r^3 - 3r^2 + 1 = 0`, so `|(poly6 3).Gal| = 3`. -/
theorem deg6_b_three_galois_card :
    Nat.card (poly6 3).Gal = 3 ∧ Fintype.card (poly6 3).Gal = 3 := by
  let p := poly6 3; let cZ : ℤ[X] := X ^ 3 - 3 * X ^ 2 + 1; let c := cZ.map (Int.castRingHom ℚ)
  have hc_map : c = X ^ 3 - 3 * X ^ 2 + 1 := by simp [c, cZ]
  have hc_mon : c.Monic := by rw [hc_map]; monicity!
  have hc_deg : c.natDegree = 3 := by rw [hc_map]; compute_degree!
  obtain ⟨hc_irr, _⟩ := int_monic_irred_of_pm_one (pZ := cZ)
    (by dsimp [cZ]; monicity!) (by change 2 ≤ c.natDegree; omega)
    (by change c.natDegree ≤ 3; omega) (Or.inl (by simp [cZ])) (by simp [cZ]) (by simp [cZ])
  have hdvd : c ∣ p := ⟨X ^ 3 - 3 * X + 1, by rw [hc_map]; exact deg6_b_three_poly6⟩
  obtain ⟨r, hr⟩ := exists_factor_aeval_zero (poly6_monic 3).ne_zero hc_mon (by omega) hdvd
  have hr_p : p.aeval r = 0 := by
    obtain ⟨g, hg⟩ := hdvd; simpa [hr] using congrArg (Polynomial.aeval r) hg
  obtain ⟨hsep, hadj, _, _⟩ := deg6_splitting_field_eq_adjoin (by decide : (1 : ℤ) ≤ 3) hr_p
  simpa [c, hc_deg] using gal_card_eq_of_adjoin hsep hc_irr hc_mon hr hadj

/-- Concrete irreducible witness (`b = 4`): `poly6 4` is irreducible over `ℚ` (via
`deg6_irreducible_iff`), so `(poly6 4).Gal ≃* DihedralGroup 3` and `|(poly6 4).Gal| = 6`. -/
theorem deg6_b_four_galois_dihedral :
    Irreducible (poly6 4) ∧
      Nonempty ((poly6 4).Gal ≃* DihedralGroup 3) ∧
      Fintype.card (poly6 4).Gal = 6 := by
  have hirr : Irreducible (poly6 4) := (deg6_irreducible_iff (by decide : (1 : ℤ) ≤ 4)).mpr
    ⟨by decide, fun ⟨k, hk⟩ ↦ by
      have hk_le : k ≤ 2 := by nlinarith
      interval_cases k <;> simp_all⟩
  obtain ⟨heq, _, hcard, _⟩ := deg6_galois_dihedral (by decide : (1 : ℤ) ≤ 4) hirr
  exact ⟨hirr, heq, hcard⟩

end Papers.arxiv_2503_02122

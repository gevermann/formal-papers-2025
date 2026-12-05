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

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Papers.arxiv_2510_17029.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# $D_6$-Invariants, Orbit Structure, and $\mathbb{P}(1, 2, 3)$

Formalizes the invariant-theoretic and orbit-geometric parts of Section 2 (`rmk: p generates
skw-inv`, `prop: ring of invarints`, `prop: Orbitsize`, `rmk: Action Facts`, and
`obs: P2 to P123`) together with Remark `rmk: S_d` (lines 612–618) of `arXiv:2510.17029`.
For `lem: Engheta-Mult Equality`, `Single6`, and the size-$3$ orbit quadrics remark, see
`Papers.«arxiv-2510.17029».D6OrbitIdeals`.

## Main declarations

* `wCoordEquiv`, `invariantWeightedHom`, `invariantSubalgebra_eq_adjoin`,
  `invariantSubalgebraEquiv`, `isRegularRing_invariantSubalgebra`, `invariantGradeEquiv`,
  `isSkewInvariant_pPoly`, `isSkewInvariant_iff_exists_mul_pPoly`, `pPoly_dvd_of_isSkewInvariant`,
  `pm_action_iff_invariant_or_skewInvariant`, `finrank_invariantGrade`,
  `finrank_invariantGrade_eq_floor`.
* `card_d6ProjOrbit_of_mem_U2`, `card_d6ProjOrbit_eq_one_iff`, `card_d6ProjOrbit_eq_three_iff`,
  `card_d6ProjOrbit_eq_six_iff`, `eval_uPoly_d6AffineEquiv`, `orbit_three_stabilizer_card`,
  `orbit_three_subset_vanishing_pPoly`, `orbit_three_existsUnique_reflLine0`,
  `orbit_three_existsUnique_reflLine1`, `orbit_three_existsUnique_reflLine2`,
  `orbit_six_stabilizer_eq_bot`, `orbit_six_not_vanishesAt_pPoly`, `eval_invariant_d6AffineEquiv`,
  `vanishesAt_invariant_iff_forall_orbit`.
* `invariantGradedRingHom`, `irrelevant_le_radical_map_invariantGradedRingHom`, `projMapP2ToP123`,
  `orbitPointInP123`, `orbitPointInP123_eq_iff`, `affineProjPoint`,
  `projMapP2ToP123_base_affineProjPoint_eq_iff`.

## Source correspondence & errata

Corresponds to `main.tex` lines 296–396 and 612–618 (standard Lean
axioms).
* `prop: Orbitsize` fails at $[1 : i : 0] \notin U_2$ (orbit size $2$), so we formalize the true
  statement on $U_2 \cong \mathbb{A}^2_{\mathbb{C}}$ (`card_d6ProjOrbit_of_mem_U2`).
* `rmk: p generates skw-inv` uses the alternating-sign definition `IsSkewInvariant` (Kane p. 214);
  `pm_action_iff_invariant_or_skewInvariant` connects it to the literal $g \cdot f = \pm f$ wording.
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Complex coordinates $w = x + i y$, $\bar w = x - i y$, and $D_6$ action -/

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma sqrt3_sq_c : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma map_C_algEquiv (e : CoordRing ≃ₐ[ℂ] CoordRing) (c : ℂ) : e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

private lemma map_C_algHom (f : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] CoordRing) (c : ℂ) :
    f (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private noncomputable def mkExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] private lemma mkExp_zero (a b c : ℕ) : mkExp a b c 0 = a := rfl
@[simp] private lemma mkExp_one (a b c : ℕ) : mkExp a b c 1 = b := rfl
@[simp] private lemma mkExp_two (a b c : ℕ) : mkExp a b c 2 = c := rfl

private lemma mkExp_self (e : Fin 3 →₀ ℕ) : mkExp (e 0) (e 1) (e 2) = e := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private lemma monomial_mkExp (a b c : ℕ) (r : ℂ) :
    (monomial (mkExp a b c) r : CoordRing) = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (by intro _ _; exact pow_zero _), Fin.prod_univ_three]
  simp only [mkExp_zero, mkExp_one, mkExp_two]; ring

private noncomputable def zeta3 : ℂ :=
  -(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2

private lemma zeta3_sq :
    zeta3 ^ 2 = -(1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2 := by
  unfold zeta3
  linear_combination (3 / 4 : ℂ) * Complex.I_sq + (Complex.I ^ 2 / 4) * sqrt3_sq_c

private lemma zeta3_pow_three : zeta3 ^ 3 = 1 := by
  rw [pow_succ, zeta3_sq]; unfold zeta3
  linear_combination -(3 / 4 : ℂ) * Complex.I_sq - (Complex.I ^ 2 / 4) * sqrt3_sq_c

private lemma zeta3_sum : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  rw [zeta3_sq]; unfold zeta3; ring

private lemma zeta3_ne_one : zeta3 ≠ 1 := fun h ↦ by
  have him := congr_arg Complex.im h; simp [zeta3] at him

private lemma zeta3_sq_ne_one : zeta3 ^ 2 ≠ 1 := fun h ↦ by
  have him := congr_arg Complex.im h; simp [zeta3_sq] at him

private lemma zeta3_pow_eq_one_iff (n : ℕ) : zeta3 ^ n = 1 ↔ 3 ∣ n := by
  have hred : zeta3 ^ n = zeta3 ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, zeta3_pow_three, one_pow, one_mul]
  rw [hred, Nat.dvd_iff_mod_eq_zero]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases (n % 3)
  · simp
  · exact iff_of_false (by simpa using zeta3_ne_one) (by decide)
  · exact iff_of_false zeta3_sq_ne_one (by decide)

private lemma zmod3_cases : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

private lemma zeta3_pow_eq_iff (a b : ℕ) : zeta3 ^ a = zeta3 ^ b ↔ a % 3 = b % 3 := by
  have hinv : zeta3 ^ b * zeta3 ^ (2 * b) = 1 := by
    rw [← pow_add, show b + 2 * b = 3 * b by omega, pow_mul, zeta3_pow_three, one_pow]
  have heq : zeta3 ^ a = zeta3 ^ b ↔ zeta3 ^ (a + 2 * b) = 1 := by
    constructor
    · intro h; rw [pow_add, h, hinv]
    · intro h
      calc zeta3 ^ a = zeta3 ^ a * (zeta3 ^ b * zeta3 ^ (2 * b)) := by rw [hinv, mul_one]
        _ = zeta3 ^ (a + 2 * b) * zeta3 ^ b := by rw [pow_add]; ring
        _ = zeta3 ^ b := by rw [h, one_mul]
  rw [heq, zeta3_pow_eq_one_iff]; omega

private lemma cube_eq_iff_exists_zeta3 (a b : ℂ) :
    a ^ 3 = b ^ 3 ↔ ∃ k : ZMod 3, a = zeta3 ^ k.val * b := by
  constructor
  · intro h
    have hprod : (a - b) * (a - zeta3 * b) * (a - zeta3 ^ 2 * b) = 0 := by
      have hs := zeta3_sum; have h3 := zeta3_pow_three
      linear_combination h - (a ^ 2 * b - a * b ^ 2 * zeta3) * hs - b ^ 3 * h3
    simp only [mul_eq_zero, sub_eq_zero] at hprod
    rcases hprod with (h0 | h1) | h2
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by simpa [show (1 : ZMod 3).val = 1 from rfl] using h1⟩
    · exact ⟨2, by simpa [show (2 : ZMod 3).val = 2 from rfl] using h2⟩
  · rintro ⟨k, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k.val 3, pow_mul, zeta3_pow_three, one_pow, one_mul]

private lemma d6_forall_of_r_one_sr_zero {P : DihedralGroup 3 → Prop}
    (h1 : P 1) (hmul : ∀ g h, P g → P h → P (g * h))
    (hr : P (DihedralGroup.r 1)) (hs : P (DihedralGroup.sr 0)) :
    ∀ g : DihedralGroup 3, P g := by
  have hr2 : P (DihedralGroup.r 2) :=
    (by decide : DihedralGroup.r (2 : ZMod 3) = DihedralGroup.r 1 * DihedralGroup.r 1) ▸
      hmul _ _ hr hr
  have hsr1 : P (DihedralGroup.sr 1) :=
    (by decide : DihedralGroup.sr (1 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 1) ▸
      hmul _ _ hs hr
  have hsr2 : P (DihedralGroup.sr 2) :=
    (by decide : DihedralGroup.sr (2 : ZMod 3) = DihedralGroup.sr 0 * DihedralGroup.r 2) ▸
      hmul _ _ hs hr2
  intro g
  have hc : g = 1 ∨ g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 2 ∨
      g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 1 ∨ g = DihedralGroup.sr 2 := by decide +revert
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The complex change-of-coordinates algebra equivalence `CoordRing ≃ₐ[ℂ] CoordRing` sending
$X_0 \mapsto x + i y$, $X_1 \mapsto x - i y$, and $X_2 \mapsto z$. -/
noncomputable def wCoordEquiv : CoordRing ≃ₐ[ℂ] CoordRing :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![xPoly + C Complex.I * yPoly, xPoly - C Complex.I * yPoly, zPoly])
    (MvPolynomial.aeval
      ![C (1 / 2 : ℂ) * (X 0 + X 1), C (-(Complex.I / 2)) * (X 0 - X 1), X 2])
    (by
      apply MvPolynomial.algHom_ext; intro i; apply MvPolynomial.funext; intro v
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [xPoly_def, yPoly_def, zPoly_def]
      · ring
      · linear_combination -v 1 * Complex.I_sq)
    (by
      apply MvPolynomial.algHom_ext; intro i; apply MvPolynomial.funext; intro v
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [xPoly_def, yPoly_def, zPoly_def]
      · linear_combination -((v 0 - v 1) / 2) * Complex.I_sq
      · linear_combination ((v 0 - v 1) / 2) * Complex.I_sq)

@[simp] lemma wCoordEquiv_X_zero : wCoordEquiv (X 0) = xPoly + C Complex.I * yPoly := by
  unfold wCoordEquiv; simp
@[simp] lemma wCoordEquiv_X_one : wCoordEquiv (X 1) = xPoly - C Complex.I * yPoly := by
  unfold wCoordEquiv; simp
@[simp] lemma wCoordEquiv_X_two : wCoordEquiv (X 2) = zPoly := by
  unfold wCoordEquiv; simp
@[simp] lemma wCoordEquiv_symm_xPoly :
    wCoordEquiv.symm xPoly = C (1 / 2 : ℂ) * (X 0 + X 1) := by
  rw [xPoly_def]; unfold wCoordEquiv; simp
@[simp] lemma wCoordEquiv_symm_yPoly :
    wCoordEquiv.symm yPoly = C (-(Complex.I / 2)) * (X 0 - X 1) := by
  rw [yPoly_def]; unfold wCoordEquiv; simp
@[simp] lemma wCoordEquiv_symm_zPoly : wCoordEquiv.symm zPoly = X 2 := by
  rw [zPoly_def]; unfold wCoordEquiv; simp

@[simp]
theorem wCoordEquiv_symm_uPoly : wCoordEquiv.symm uPoly = X 0 * X 1 := by
  apply wCoordEquiv.injective; apply MvPolynomial.funext; intro v
  simp only [AlgEquiv.apply_symm_apply, map_mul, wCoordEquiv_X_zero, wCoordEquiv_X_one,
    eval_uPoly, map_add, map_sub, eval_xPoly, eval_C, eval_yPoly]
  linear_combination (v 1 ^ 2) * Complex.I_sq

@[simp]
theorem wCoordEquiv_symm_vPoly :
    wCoordEquiv.symm vPoly = C (1 / 2 : ℂ) * (X 0 ^ 3 + X 1 ^ 3) := by
  apply wCoordEquiv.injective; apply MvPolynomial.funext; intro v
  simp only [AlgEquiv.apply_symm_apply, map_mul, map_add, map_pow, map_C_algEquiv,
    wCoordEquiv_X_zero, wCoordEquiv_X_one, eval_vPoly, map_sub, eval_xPoly, eval_C, eval_yPoly]
  linear_combination -(3 * v 0 * v 1 ^ 2) * Complex.I_sq

@[simp]
theorem wCoordEquiv_symm_pPoly :
    wCoordEquiv.symm pPoly = C (Complex.I / 2) * (X 0 ^ 3 - X 1 ^ 3) := by
  apply wCoordEquiv.injective; apply MvPolynomial.funext; intro v
  simp only [AlgEquiv.apply_symm_apply, map_mul, map_sub, map_pow, map_C_algEquiv,
    wCoordEquiv_X_zero, wCoordEquiv_X_one, eval_pPoly, map_add, eval_xPoly, eval_C, eval_yPoly]
  linear_combination (v 1 ^ 3 * (1 - Complex.I ^ 2) - 3 * v 0 ^ 2 * v 1) * Complex.I_sq

private noncomputable def wAction (g : DihedralGroup 3) : CoordRing ≃ₐ[ℂ] CoordRing :=
  (wCoordEquiv.trans (d6PolyEquiv g)).trans wCoordEquiv.symm

private lemma wAction_apply (g : DihedralGroup 3) (q : CoordRing) :
    wAction g q = wCoordEquiv.symm (d6PolyEquiv g (wCoordEquiv q)) := rfl

private lemma wAction_symm_apply (g : DihedralGroup 3) (f : CoordRing) :
    wCoordEquiv.symm (d6PolyEquiv g f) = wAction g (wCoordEquiv.symm f) := by
  rw [wAction_apply, AlgEquiv.apply_symm_apply]

private lemma wAction_r_one_X (i : Fin 3) :
    wAction (DihedralGroup.r 1) (X i) =
      match i with | 0 => C (zeta3 ^ 2) * X 0 | 1 => C zeta3 * X 1 | 2 => X 2 := by
  apply wCoordEquiv.injective; apply MvPolynomial.funext; intro v
  rw [wAction_apply, AlgEquiv.apply_symm_apply]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [wCoordEquiv_X_zero, map_add, map_mul, map_C_algEquiv, d6PolyEquiv_r_one_xPoly,
      d6PolyEquiv_r_one_yPoly, eval_xPoly, eval_yPoly, eval_C, zeta3_sq]
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) / 2 * v 1) * Complex.I_sq
  · simp only [wCoordEquiv_X_one, map_sub, map_add, map_mul, map_C_algEquiv,
      d6PolyEquiv_r_one_xPoly, d6PolyEquiv_r_one_yPoly, eval_xPoly, eval_yPoly, eval_C, zeta3]
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) / 2 * v 1) * Complex.I_sq
  · simp

private lemma wAction_sr_zero_X (i : Fin 3) :
    wAction (DihedralGroup.sr 0) (X i) =
      match i with | 0 => X 1 | 1 => X 0 | 2 => X 2 := by
  apply wCoordEquiv.injective; apply MvPolynomial.funext; intro v
  rw [wAction_apply, AlgEquiv.apply_symm_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [map_C_algEquiv]
  ring

private lemma coeff_wAction_r_one (q : CoordRing) (e : Fin 3 →₀ ℕ) :
    (wAction (DihedralGroup.r 1) q).coeff e = zeta3 ^ (2 * e 0 + e 1) * q.coeff e := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [← mkExp_self d, monomial_mkExp]
    simp only [map_mul, map_pow, map_C_algEquiv, wAction_r_one_X, mul_pow]
    have hmul : (C a : CoordRing) * ((C zeta3 ^ 2) ^ d 0 * X 0 ^ d 0) *
        (C zeta3 ^ d 1 * X 1 ^ d 1) * X 2 ^ d 2 =
        monomial (mkExp (d 0) (d 1) (d 2)) (zeta3 ^ (2 * d 0 + d 1) * a) := by
      rw [monomial_mkExp, pow_add, pow_mul]; simp only [map_mul, map_pow]; ring
    rw [hmul, ← monomial_mkExp, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rw [mkExp_zero, mkExp_one]
    · simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, mul_add]

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1

private lemma wAction_sr_zero_eq_rename (q : CoordRing) :
    wAction (DihedralGroup.sr 0) q = MvPolynomial.rename swap01 q := by
  have h : (wAction (DihedralGroup.sr 0)).toAlgHom = MvPolynomial.rename swap01 := by
    apply MvPolynomial.algHom_ext; intro i
    change wAction (DihedralGroup.sr 0) (X i) = MvPolynomial.rename swap01 (X i)
    rw [wAction_sr_zero_X, rename_X]; fin_cases i <;> rfl
  exact AlgHom.congr_fun h q

private lemma mapDomain_swap01 (e : Fin 3 →₀ ℕ) :
    Finsupp.mapDomain swap01 e = mkExp (e 1) (e 0) (e 2) := by
  apply Finsupp.ext; intro i; rw [Finsupp.mapDomain_equiv_apply]; fin_cases i <;> rfl

/-- $z$ is invariant under the $D_6$ action. -/
theorem zPoly_mem_invariantSubalgebra : zPoly ∈ invariantSubalgebra :=
  mem_invariantSubalgebra_iff.mpr d6PolyEquiv_zPoly

/-- $u = x^2 + y^2$ is invariant under the $D_6$ action. -/
theorem uPoly_mem_invariantSubalgebra : uPoly ∈ invariantSubalgebra := by
  rw [mem_invariantSubalgebra_iff]
  refine d6_forall_of_r_one_sr_zero (by simp) (fun g h hg hh ↦ by simp [hg, hh]) ?_ ?_
  · apply wCoordEquiv.symm.injective; apply MvPolynomial.funext; intro v
    rw [wAction_symm_apply, wCoordEquiv_symm_uPoly, map_mul, wAction_r_one_X, wAction_r_one_X]
    simp only [map_mul, eval_C, eval_X]
    linear_combination (v 0 * v 1) * zeta3_pow_three
  · apply wCoordEquiv.symm.injective
    rw [wAction_symm_apply, wCoordEquiv_symm_uPoly, map_mul, wAction_sr_zero_X, wAction_sr_zero_X,
      mul_comm]

/-- $v = x^3 - 3 x y^2$ is invariant under the $D_6$ action. -/
theorem vPoly_mem_invariantSubalgebra : vPoly ∈ invariantSubalgebra := by
  rw [mem_invariantSubalgebra_iff]
  refine d6_forall_of_r_one_sr_zero (by simp) (fun g h hg hh ↦ by simp [hg, hh]) ?_ ?_
  · apply wCoordEquiv.symm.injective; apply MvPolynomial.funext; intro v
    rw [wAction_symm_apply, wCoordEquiv_symm_vPoly, map_mul, map_C_algEquiv, map_add, map_pow,
      map_pow, wAction_r_one_X, wAction_r_one_X]
    simp only [map_mul, map_add, map_pow, eval_C, eval_X]
    have h6 : (zeta3 ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, zeta3_pow_three, one_pow]
    linear_combination (1 / 2 * v 0 ^ 3) * h6 + (1 / 2 * v 1 ^ 3) * zeta3_pow_three
  · apply wCoordEquiv.symm.injective
    rw [wAction_symm_apply, wCoordEquiv_symm_vPoly, map_mul, map_C_algEquiv, map_add, map_pow,
      map_pow, wAction_sr_zero_X, wAction_sr_zero_X, add_comm]

@[simp] lemma d6PolyEquiv_uPoly (g : DihedralGroup 3) : d6PolyEquiv g uPoly = uPoly :=
  (mem_invariantSubalgebra_iff.mp uPoly_mem_invariantSubalgebra) g

@[simp] lemma d6PolyEquiv_vPoly (g : DihedralGroup 3) : d6PolyEquiv g vPoly = vPoly :=
  (mem_invariantSubalgebra_iff.mp vPoly_mem_invariantSubalgebra) g

/-- $p = y(y - \sqrt{3} x)(y + \sqrt{3} x)$ is skew-invariant under $D_6$
(`rmk: p generates skw-inv`). -/
theorem isSkewInvariant_pPoly : IsSkewInvariant pPoly := by
  rw [isSkewInvariant_iff]
  refine d6_forall_of_r_one_sr_zero (by simp) (fun g h hg hh ↦ ?_) ?_ ?_
  · rw [d6PolyEquiv_mul, hh, map_smul, hg, smul_smul, map_mul, Units.val_mul, Int.cast_mul,
      mul_comm]
  · simp only [d6Sign_r, Units.val_one, Int.cast_one, one_smul]
    apply wCoordEquiv.symm.injective; apply MvPolynomial.funext; intro v
    rw [wAction_symm_apply, wCoordEquiv_symm_pPoly, map_mul, map_C_algEquiv, map_sub, map_pow,
      map_pow, wAction_r_one_X, wAction_r_one_X]
    simp only [map_mul, map_sub, map_pow, eval_C, eval_X]
    have h6 : (zeta3 ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm 2 3, pow_mul, zeta3_pow_three, one_pow]
    linear_combination (Complex.I / 2 * v 0 ^ 3) * h6 - (Complex.I / 2 * v 1 ^ 3) * zeta3_pow_three
  · simp only [d6Sign_sr, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul]
    apply wCoordEquiv.symm.injective
    rw [map_neg, wAction_symm_apply, wCoordEquiv_symm_pPoly, map_mul, map_C_algEquiv, map_sub,
      map_pow, map_pow, wAction_sr_zero_X, wAction_sr_zero_X]
    ring

@[simp] lemma d6PolyEquiv_pPoly (g : DihedralGroup 3) :
    d6PolyEquiv g pPoly = ((d6Sign g : ℤ) : ℂ) • pPoly :=
  (isSkewInvariant_iff.mp isSkewInvariant_pPoly) g

/-! ### 2. Ring of invariants (`prop: ring of invarints`), skew-invariants, and `rmk: S_d` -/

/-- The algebra homomorphism $\mathbb{C}[T_0, T_1, T_2] \to \mathbb{C}[x, y, z]$ sending
$T_0 \mapsto z$, $T_1 \mapsto u$, $T_2 \mapsto v$. -/
noncomputable def invariantWeightedHom : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] CoordRing :=
  MvPolynomial.aeval ![zPoly, uPoly, vPoly]

lemma invariantWeightedHom_def :
    invariantWeightedHom = MvPolynomial.aeval ![zPoly, uPoly, vPoly] := by
  unfold invariantWeightedHom; rfl

@[simp] lemma invariantWeightedHom_X_zero : invariantWeightedHom (X 0) = zPoly := by
  rw [invariantWeightedHom_def]; simp
@[simp] lemma invariantWeightedHom_X_one : invariantWeightedHom (X 1) = uPoly := by
  rw [invariantWeightedHom_def]; simp
@[simp] lemma invariantWeightedHom_X_two : invariantWeightedHom (X 2) = vPoly := by
  rw [invariantWeightedHom_def]; simp

/-- The image of `invariantWeightedHom` lies inside `invariantSubalgebra`. -/
theorem invariantWeightedHom_mem_invariantSubalgebra (F : MvPolynomial (Fin 3) ℂ) :
    invariantWeightedHom F ∈ invariantSubalgebra := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [invariantWeightedHom_def, aeval_C]; exact invariantSubalgebra.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact invariantSubalgebra.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]; refine invariantSubalgebra.mul_mem hp ?_
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [invariantWeightedHom_X_zero]; exact zPoly_mem_invariantSubalgebra
    · rw [invariantWeightedHom_X_one]; exact uPoly_mem_invariantSubalgebra
    · rw [invariantWeightedHom_X_two]; exact vPoly_mem_invariantSubalgebra

private lemma wCoordEquiv_symm_invariantWeightedHom_monomial (e : Fin 3 →₀ ℕ) (a : ℂ) :
    wCoordEquiv.symm (invariantWeightedHom (monomial e a)) =
      ∑ r ∈ Finset.range (e 2 + 1),
        monomial (mkExp (e 1 + 3 * r) (e 1 + 3 * (e 2 - r)) (e 0))
          (a * (1 / 2 : ℂ) ^ e 2 * ((e 2).choose r : ℂ)) := by
  conv_lhs => rw [← mkExp_self e, monomial_mkExp]
  simp only [map_mul, map_pow, map_C_algHom, map_C_algEquiv, invariantWeightedHom_X_zero,
    invariantWeightedHom_X_one, invariantWeightedHom_X_two, wCoordEquiv_symm_zPoly,
    wCoordEquiv_symm_uPoly, wCoordEquiv_symm_vPoly, mul_pow, add_pow]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [monomial_mkExp, pow_add, pow_add, pow_mul, pow_mul, map_mul, map_mul, map_pow,
    show ((e 2).choose r : CoordRing) = C ((e 2).choose r : ℂ) by simp]
  ring

/-- `invariantWeightedHom` is injective: $z, u, v$ are algebraically independent over $\mathbb{C}$.
-/
theorem invariantWeightedHom_injective : Function.Injective invariantWeightedHom := by
  rw [injective_iff_map_eq_zero]; intro F hF; by_contra hF0
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image F.support (fun e ↦ e 1 + 3 * e 2)
    (MvPolynomial.support_nonempty.mpr hF0)
  let m₀ : Fin 3 →₀ ℕ := mkExp (e₀ 1 + 3 * e₀ 2) (e₀ 1) (e₀ 0)
  have hcoeff0 : (wCoordEquiv.symm (invariantWeightedHom F)).coeff m₀ = 0 := by simp [hF]
  have hexp : (wCoordEquiv.symm (invariantWeightedHom F)).coeff m₀ =
      F.coeff e₀ * (1 / 2 : ℂ) ^ e₀ 2 := by
    conv_lhs => rw [F.as_sum, map_sum, map_sum]
    rw [coeff_sum, Finset.sum_eq_single e₀]
    · rw [wCoordEquiv_symm_invariantWeightedHom_monomial, coeff_sum, Finset.sum_eq_single (e₀ 2)]
      · simp [m₀]
      · intro r _ hne; rw [coeff_monomial, ite_eq_right]; intro heq
        have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
        simp only [m₀, mkExp_zero] at h0; exact False.elim (hne (by omega))
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    · intro e he hne
      rw [wCoordEquiv_symm_invariantWeightedHom_monomial, coeff_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrle : r ≤ e 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [coeff_monomial, ite_eq_right]; intro heq
      have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
      have h1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
      have h2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
      simp only [m₀, mkExp_zero, mkExp_one, mkExp_two] at h0 h1 h2
      have hle : e 1 + 3 * e 2 ≤ e₀ 1 + 3 * e₀ 2 := hmax e he
      exact False.elim (hne (by ext i; rcases fin3_cases i with rfl | rfl | rfl <;> omega))
    · intro hnot; exact absurd he₀ hnot
  rw [hexp] at hcoeff0
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he₀) (pow_ne_zero _ (by norm_num)) hcoeff0

private noncomputable def adjoinW : Subalgebra ℂ CoordRing :=
  Algebra.adjoin ℂ ({X 2, X 0 * X 1, C (1 / 2 : ℂ) * (X 0 ^ 3 + X 1 ^ 3)} : Set CoordRing)

private lemma powerSum_and_diff_adjoinW (k : ℕ) :
    ((X 0 : CoordRing) ^ (3 * k) + X 1 ^ (3 * k) ∈ adjoinW) ∧
      ∃ q ∈ adjoinW, (X 0 : CoordRing) ^ (3 * k) - X 1 ^ (3 * k) = (X 0 ^ 3 - X 1 ^ 3) * q := by
  have hu : (X 0 : CoordRing) * X 1 ∈ adjoinW := Algebra.subset_adjoin (by simp)
  have hs1 : (X 0 : CoordRing) ^ 3 + X 1 ^ 3 ∈ adjoinW := by
    have hv : C (1 / 2 : ℂ) * ((X 0 : CoordRing) ^ 3 + X 1 ^ 3) ∈ adjoinW :=
      Algebra.subset_adjoin (by simp)
    have h := adjoinW.smul_mem hv (2 : ℂ)
    have heq : (2 : ℂ) • (C (1 / 2 : ℂ) * ((X 0 : CoordRing) ^ 3 + X 1 ^ 3)) =
        X 0 ^ 3 + X 1 ^ 3 := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]; norm_num
    rwa [heq] at h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨by simpa using adjoinW.add_mem adjoinW.one_mem adjoinW.one_mem,
        0, adjoinW.zero_mem, by simp⟩
    | 1 => exact ⟨by rw [mul_one]; exact hs1, 1, adjoinW.one_mem, by simp⟩
    | k + 2 =>
      obtain ⟨hs_k1, q₁, hq₁, hd_k1⟩ := ih (k + 1) (by omega)
      obtain ⟨hs_k0, q₀, hq₀, hd_k0⟩ := ih k (by omega)
      have h1 : 3 * (k + 2) = 3 + 3 * (k + 1) := by omega
      have h2 : 3 * (k + 1) = 3 + 3 * k := by omega
      refine ⟨?_, (X 0 ^ 3 + X 1 ^ 3) * q₁ - (X 0 * X 1) ^ 3 * q₀,
        adjoinW.sub_mem (adjoinW.mul_mem hs1 hq₁)
          (adjoinW.mul_mem (adjoinW.pow_mem hu 3) hq₀), ?_⟩
      · have hrec : (X 0 : CoordRing) ^ (3 * (k + 2)) + X 1 ^ (3 * (k + 2)) =
            (X 0 ^ 3 + X 1 ^ 3) * (X 0 ^ (3 * (k + 1)) + X 1 ^ (3 * (k + 1))) -
              (X 0 * X 1) ^ 3 * (X 0 ^ (3 * k) + X 1 ^ (3 * k)) := by
          rw [h1, pow_add, pow_add, h2, pow_add, pow_add]; ring
        rw [hrec]
        exact adjoinW.sub_mem (adjoinW.mul_mem hs1 hs_k1)
          (adjoinW.mul_mem (adjoinW.pow_mem hu 3) hs_k0)
      · have hrec : (X 0 : CoordRing) ^ (3 * (k + 2)) - X 1 ^ (3 * (k + 2)) =
            (X 0 ^ 3 + X 1 ^ 3) * (X 0 ^ (3 * (k + 1)) - X 1 ^ (3 * (k + 1))) -
              (X 0 * X 1) ^ 3 * (X 0 ^ (3 * k) - X 1 ^ (3 * k)) := by
          rw [h1, pow_add, pow_add, h2, pow_add, pow_add]; ring
        rw [hrec, hd_k1, hd_k0]; ring

private lemma monomial_symm_and_skew_adjoinW {a b c : ℕ} (hmod : a % 3 = b % 3) :
    ((monomial (mkExp a b c) (1 : ℂ) : CoordRing) + monomial (mkExp b a c) (1 : ℂ) ∈ adjoinW) ∧
      ∃ q ∈ adjoinW,
        (monomial (mkExp a b c) (1 : ℂ) : CoordRing) - monomial (mkExp b a c) (1 : ℂ) =
          (X 0 ^ 3 - X 1 ^ 3) * q := by
  have hle : ∀ a b : ℕ, a ≤ b → a % 3 = b % 3 →
      ((monomial (mkExp a b c) (1 : ℂ) : CoordRing) + monomial (mkExp b a c) (1 : ℂ) ∈ adjoinW) ∧
        ∃ q ∈ adjoinW,
          (monomial (mkExp a b c) (1 : ℂ) : CoordRing) - monomial (mkExp b a c) (1 : ℂ) =
            (X 0 ^ 3 - X 1 ^ 3) * q := fun a b hab hm ↦ by
    have hz : (X 2 : CoordRing) ∈ adjoinW := Algebra.subset_adjoin (by simp)
    have hu : (X 0 : CoordRing) * X 1 ∈ adjoinW := Algebra.subset_adjoin (by simp)
    obtain ⟨k, hk⟩ : ∃ k, b = a + 3 * k := ⟨(b - a) / 3, by omega⟩
    obtain ⟨hsum, q, hq, hdiff⟩ := powerSum_and_diff_adjoinW k
    have hmul : (X 0 * X 1 : CoordRing) ^ a = X 0 ^ a * X 1 ^ a := mul_pow _ _ _
    have hzu := adjoinW.mul_mem (adjoinW.pow_mem hz c) (adjoinW.pow_mem hu a)
    rw [monomial_mkExp, monomial_mkExp, map_one, one_mul, one_mul]
    refine ⟨?_, -(X 2 ^ c * (X 0 * X 1) ^ a * q), adjoinW.neg_mem (adjoinW.mul_mem hzu hq), ?_⟩
    · rw [show (X 0 : CoordRing) ^ a * X 1 ^ b * X 2 ^ c + X 0 ^ b * X 1 ^ a * X 2 ^ c =
        X 2 ^ c * (X 0 * X 1) ^ a * (X 0 ^ (3 * k) + X 1 ^ (3 * k)) by
          rw [hk, pow_add, pow_add, hmul]; ring]
      exact adjoinW.mul_mem hzu hsum
    · rw [show (X 0 : CoordRing) ^ a * X 1 ^ b * X 2 ^ c - X 0 ^ b * X 1 ^ a * X 2 ^ c =
        -(X 2 ^ c * (X 0 * X 1) ^ a * (X 0 ^ (3 * k) - X 1 ^ (3 * k))) by
          rw [hk, pow_add, pow_add, hmul]; ring, hdiff]; ring
  rcases le_total a b with hab | hba
  · exact hle a b hab hmod
  · obtain ⟨hs, q, hq, hd⟩ := hle b a hba hmod.symm
    exact ⟨by rw [add_comm]; exact hs, -q, adjoinW.neg_mem hq, by linear_combination -hd⟩

private lemma adjoinW_map_eq :
    adjoinW.map wCoordEquiv.toAlgHom =
      Algebra.adjoin ℂ ({zPoly, uPoly, vPoly} : Set CoordRing) := by
  unfold adjoinW; rw [AlgHom.map_adjoin]; congr 1; ext f
  have hu : wCoordEquiv (X 0 * X 1) = uPoly := by
    rw [← wCoordEquiv_symm_uPoly, AlgEquiv.apply_symm_apply]
  have hv : wCoordEquiv (C (1 / 2 : ℂ) * (X 0 ^ 3 + X 1 ^ 3)) = vPoly := by
    rw [← wCoordEquiv_symm_vPoly, AlgEquiv.apply_symm_apply]
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl | rfl | rfl, rfl⟩
    exacts [Or.inl wCoordEquiv_X_two, Or.inr (Or.inl hu), Or.inr (Or.inr hv)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨X 2, Or.inl rfl, wCoordEquiv_X_two⟩, ⟨X 0 * X 1, Or.inr (Or.inl rfl), hu⟩,
      ⟨_, Or.inr (Or.inr rfl), hv⟩]

private lemma mod3_of_wAction_r_one_eq {q : CoordRing}
    (hr : wAction (DihedralGroup.r 1) q = q) {e : Fin 3 →₀ ℕ} (he : e ∈ q.support) :
    e 0 % 3 = e 1 % 3 := by
  have hrc := congr_arg (fun p ↦ p.coeff e) hr; rw [coeff_wAction_r_one] at hrc
  have hdvd : 3 ∣ (2 * e 0 + e 1) := (zeta3_pow_eq_one_iff _).mp
    (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp he) (hrc.trans (one_mul _).symm))
  omega

/-- **Proposition `prop: ring of invarints` (part 1)**: the ring of $D_6$-invariants
$S = \mathbb{C}[x, y, z]^{D_6}$ is generated as a $\mathbb{C}$-algebra by $z, u, v$. -/
theorem invariantSubalgebra_eq_adjoin :
    invariantSubalgebra = Algebra.adjoin ℂ ({zPoly, uPoly, vPoly} : Set CoordRing) := by
  apply le_antisymm
  · intro f hf
    let q : CoordRing := wCoordEquiv.symm f
    have hr : wAction (DihedralGroup.r 1) q = q := by
      rw [wAction_apply, AlgEquiv.apply_symm_apply, (mem_invariantSubalgebra_iff.mp hf) _]
    have hs : wAction (DihedralGroup.sr 0) q = q := by
      rw [wAction_apply, AlgEquiv.apply_symm_apply, (mem_invariantSubalgebra_iff.mp hf) _]
    have h2q : (2 : ℂ) • q ∈ adjoinW := by
      have hsum : (2 : ℂ) • q = ∑ e ∈ q.support, q.coeff e •
          ((monomial (mkExp (e 0) (e 1) (e 2)) (1 : ℂ) : CoordRing) +
            monomial (mkExp (e 1) (e 0) (e 2)) (1 : ℂ)) := by
        rw [two_smul, show q + q = q + wAction (DihedralGroup.sr 0) q by rw [hs]]
        conv_lhs => rw [q.as_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [wAction_sr_zero_eq_rename, rename_monomial, mapDomain_swap01, smul_add, smul_monomial,
          smul_monomial, smul_eq_mul, mul_one, mkExp_self]
      rw [hsum]
      exact adjoinW.sum_mem fun e he ↦
        adjoinW.smul_mem (monomial_symm_and_skew_adjoinW (mod3_of_wAction_r_one_eq hr he)).1 _
    have hqA : q ∈ adjoinW := by
      have := adjoinW.smul_mem h2q (1 / 2 : ℂ)
      rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
    rw [← adjoinW_map_eq]; exact ⟨q, hqA, AlgEquiv.apply_symm_apply wCoordEquiv f⟩
  · rw [Algebra.adjoin_le_iff]; rintro g (rfl | rfl | rfl)
    exacts [zPoly_mem_invariantSubalgebra, uPoly_mem_invariantSubalgebra,
      vPoly_mem_invariantSubalgebra]

private lemma range_invariantWeightedHom : invariantWeightedHom.range = invariantSubalgebra := by
  rw [invariantSubalgebra_eq_adjoin]
  apply le_antisymm
  · rintro _ ⟨F, rfl⟩
    rw [← invariantSubalgebra_eq_adjoin]
    exact invariantWeightedHom_mem_invariantSubalgebra F
  · rw [Algebra.adjoin_le_iff]; rintro g (rfl | rfl | rfl)
    exacts [⟨X 0, invariantWeightedHom_X_zero⟩, ⟨X 1, invariantWeightedHom_X_one⟩,
      ⟨X 2, invariantWeightedHom_X_two⟩]

/-- **Proposition `prop: ring of invarints` (part 2)**: the invariant subalgebra $S$ is isomorphic
to the polynomial ring $\mathbb{C}[T_0, T_1, T_2]$ in $3$ variables. -/
noncomputable def invariantSubalgebraEquiv :
    MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] invariantSubalgebra :=
  (AlgEquiv.ofInjective invariantWeightedHom invariantWeightedHom_injective).trans
    (Subalgebra.equivOfEq _ _ range_invariantWeightedHom)

@[simp] lemma invariantSubalgebraEquiv_apply (F : MvPolynomial (Fin 3) ℂ) :
    (invariantSubalgebraEquiv F : CoordRing) = invariantWeightedHom F := by
  unfold invariantSubalgebraEquiv; rfl

/-- **Proposition `prop: ring of invarints` (part 3)**: the invariant ring $S$ is a regular ring.
-/
theorem isRegularRing_invariantSubalgebra : IsRegularRing invariantSubalgebra :=
  IsRegularRing.of_ringEquiv invariantSubalgebraEquiv.toRingEquiv

/-- **Remark `rmk: p generates skw-inv`**: an element $h \in \mathbb{C}[x, y, z]$ is skew-invariant
if and only if $h = p \cdot q$ for some invariant $q \in S$. -/
theorem isSkewInvariant_iff_exists_mul_pPoly (h : CoordRing) :
    IsSkewInvariant h ↔ ∃ q ∈ invariantSubalgebra, h = pPoly * q := by
  constructor
  · intro hh
    let f : CoordRing := wCoordEquiv.symm h
    have hr : wAction (DihedralGroup.r 1) f = f := by
      rw [wAction_apply, AlgEquiv.apply_symm_apply, (isSkewInvariant_iff.mp hh) _]; simp [f]
    have hs : wAction (DihedralGroup.sr 0) f = -f := by
      rw [wAction_apply, AlgEquiv.apply_symm_apply, (isSkewInvariant_iff.mp hh) _]; simp [f]
    have hterm : ∀ e ∈ f.support, ∃ q ∈ adjoinW,
        f.coeff e • ((monomial (mkExp (e 0) (e 1) (e 2)) (1 : ℂ) : CoordRing) -
          monomial (mkExp (e 1) (e 0) (e 2)) (1 : ℂ)) = (X 0 ^ 3 - X 1 ^ 3) * q := fun e he ↦ by
      obtain ⟨q, hqA, hqe⟩ :=
        (monomial_symm_and_skew_adjoinW (a := e 0) (b := e 1) (c := e 2)
          (mod3_of_wAction_r_one_eq hr he)).2
      exact ⟨f.coeff e • q, adjoinW.smul_mem hqA _, by rw [hqe, mul_smul_comm]⟩
    choose q_of hqA hq_eq using hterm
    let Q : CoordRing := ∑ e ∈ f.support.attach, q_of e.1 e.2
    have hQA : Q ∈ adjoinW := adjoinW.sum_mem fun e _ ↦ hqA e.1 e.2
    have h2feq : (2 : ℂ) • f = (X 0 ^ 3 - X 1 ^ 3) * Q := by
      have hsum : (2 : ℂ) • f = ∑ e ∈ f.support, f.coeff e •
          ((monomial (mkExp (e 0) (e 1) (e 2)) (1 : ℂ) : CoordRing) -
            monomial (mkExp (e 1) (e 0) (e 2)) (1 : ℂ)) := by
        rw [two_smul, show f + f = f - wAction (DihedralGroup.sr 0) f by rw [hs, sub_neg_eq_add]]
        conv_lhs => rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [wAction_sr_zero_eq_rename, rename_monomial, mapDomain_swap01, smul_sub, smul_monomial,
          smul_monomial, smul_eq_mul, mul_one, mkExp_self]
      rw [hsum, Finset.mul_sum, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun e _ ↦ hq_eq e.1 e.2
    refine ⟨(-(Complex.I) : ℂ) • wCoordEquiv Q, ?_, ?_⟩
    · rw [invariantSubalgebra_eq_adjoin, ← adjoinW_map_eq]
      exact (adjoinW.map wCoordEquiv.toAlgHom).smul_mem ⟨Q, hQA, rfl⟩ _
    · apply wCoordEquiv.symm.injective; apply MvPolynomial.funext; intro v
      have hev := congr_arg (MvPolynomial.eval v) h2feq
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_sub, map_pow,
        AlgEquiv.symm_apply_apply, map_C_algEquiv, wCoordEquiv_symm_pPoly, eval_C, eval_X] at hev ⊢
      change eval v f = _
      linear_combination (1 / 2 : ℂ) * hev +
        ((1 / 2 : ℂ) * (v 0 ^ 3 - v 1 ^ 3) * eval v Q) * Complex.I_sq
  · rintro ⟨q, hq, rfl⟩; rw [isSkewInvariant_iff]; intro g
    rw [map_mul, d6PolyEquiv_pPoly, (mem_invariantSubalgebra_iff.mp hq) g, smul_mul_assoc]

/-- Every skew-invariant polynomial is divisible by $p$. -/
theorem pPoly_dvd_of_isSkewInvariant {h : CoordRing} (hh : IsSkewInvariant h) : pPoly ∣ h :=
  let ⟨q, _, hq⟩ := (isSkewInvariant_iff_exists_mul_pPoly h).mp hh; ⟨q, hq⟩

/-- A nonzero polynomial transforms by $\pm 1$ under every element of $D_6$ if and only if it is
invariant or skew-invariant. -/
theorem pm_action_iff_invariant_or_skewInvariant {h : CoordRing} (hh : h ≠ 0) :
    (∀ g : DihedralGroup 3, d6PolyEquiv g h = h ∨ d6PolyEquiv g h = -h) ↔
      h ∈ invariantSubalgebra ∨ IsSkewInvariant h := by
  constructor
  · intro hpm
    have hr : d6PolyEquiv (DihedralGroup.r 1) h = h := by
      rcases hpm (DihedralGroup.r 1) with hr1 | hr1
      · exact hr1
      · exfalso
        have h3 : DihedralGroup.r (1 : ZMod 3) * (DihedralGroup.r 1 * DihedralGroup.r 1) = 1 := by
          decide
        have heq : h = -h := by
          calc h = d6PolyEquiv 1 h := (d6PolyEquiv_one h).symm
            _ = d6PolyEquiv (DihedralGroup.r 1 * (DihedralGroup.r 1 * DihedralGroup.r 1)) h := by
              rw [h3]
            _ = -h := by rw [d6PolyEquiv_mul, d6PolyEquiv_mul, hr1, map_neg, hr1, neg_neg, hr1]
        exact hh ((smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq :
          (2 : ℂ) • h = 0)).resolve_left (by norm_num))
    rcases hpm (DihedralGroup.sr 0) with hs | hs
    · exact Or.inl (mem_invariantSubalgebra_iff.mpr
        (d6_forall_of_r_one_sr_zero (by simp) (fun _ _ hg hk ↦ by simp [hg, hk]) hr hs))
    · refine Or.inr (isSkewInvariant_iff.mpr (d6_forall_of_r_one_sr_zero (by simp) (fun g k hg hk ↦
        by rw [d6PolyEquiv_mul, hk, map_smul, hg, smul_smul, map_mul, Units.val_mul, Int.cast_mul,
          mul_comm]) (by simpa using hr) (by simpa using hs)))
  · rintro (hinv | hskew) g
    · exact Or.inl ((mem_invariantSubalgebra_iff.mp hinv) g)
    · rw [(isSkewInvariant_iff.mp hskew) g]; cases g <;> simp

private lemma weight123_eq (e : Fin 3 →₀ ℕ) :
    Finsupp.weight weights123 e = e 0 + 2 * e 1 + 3 * e 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset e (Finset.subset_univ _) _
    (by intro _ _; simp), Fin.sum_univ_three]
  simp only [smul_eq_mul, weights123_zero, weights123_one, weights123_two]; omega

/-- `invariantWeightedHom` sends weighted-homogeneous polynomials of weight $d$ (for weights
$(1, 2, 3)$) to standard-homogeneous polynomials of degree $d$. -/
theorem invariantWeightedHom_isHomogeneous {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsWeightedHomogeneous weights123 d) :
    (invariantWeightedHom F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hwt : e 0 + 2 * e 1 + 3 * e 2 = d := by
    rw [← weight123_eq]; exact hF (MvPolynomial.mem_support_iff.mp he)
  rw [← mkExp_self e, monomial_mkExp]
  simp only [map_mul, map_pow, map_C_algHom, invariantWeightedHom_X_zero,
    invariantWeightedHom_X_one, invariantWeightedHom_X_two]
  have h0 : (zPoly ^ e 0).IsHomogeneous (e 0) := by simpa using isHomogeneous_zPoly.pow (e 0)
  have h1 : (uPoly ^ e 1).IsHomogeneous (2 * e 1) := by
    simpa [mul_comm] using isHomogeneous_uPoly.pow (e 1)
  have h2 : (vPoly ^ e 2).IsHomogeneous (3 * e 2) := by
    simpa [mul_comm] using isHomogeneous_vPoly.pow (e 2)
  have hall := ((MvPolynomial.isHomogeneous_C (Fin 3) (F.coeff (mkExp (e 0) (e 1) (e 2)))).mul
    h0).mul h1 |>.mul h2
  rwa [zero_add, hwt] at hall

private lemma homogeneousComponent_invariantWeightedHom (d : ℕ) (F : MvPolynomial (Fin 3) ℂ) :
    homogeneousComponent d (invariantWeightedHom F) =
      invariantWeightedHom (weightedHomogeneousComponent weights123 d F) := by
  have hdecomp : F = ∑ k ∈ (weightedHomogeneousComponent_finsupp (w := weights123) F).toFinset,
      weightedHomogeneousComponent weights123 k F := by
    rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F),
      sum_weightedHomogeneousComponent]
  conv_lhs => rw [hdecomp, map_sum, map_sum]
  by_cases hd : d ∈ (weightedHomogeneousComponent_finsupp (w := weights123) F).toFinset
  · rw [Finset.sum_eq_single d]
    · exact homogeneousComponent_eq_self (invariantWeightedHom_isHomogeneous
        (weightedHomogeneousComponent_isWeightedHomogeneous d F))
    · intro k _ hkd
      rw [homogeneousComponent_of_mem (invariantWeightedHom_isHomogeneous
        (weightedHomogeneousComponent_isWeightedHomogeneous k F)), ite_eq_right (Ne.symm hkd)]
    · intro hnot; exact absurd hd hnot
  · have hz : weightedHomogeneousComponent weights123 d F = 0 := by
      by_contra hne; exact hd ((Set.Finite.mem_toFinset _).mpr hne)
    rw [hz, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [homogeneousComponent_of_mem (invariantWeightedHom_isHomogeneous
      (weightedHomogeneousComponent_isWeightedHomogeneous k F)),
      ite_eq_right (fun heq ↦ hd (by rwa [heq]))]

/-- Linear equivalence between the weighted-homogeneous component of degree $d$ in
$\mathbb{C}[T_0, T_1, T_2]$ (with weights $(1, 2, 3)$) and the graded piece $S_d = S \cap R_d$. -/
noncomputable def invariantGradeEquiv (d : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℂ weights123 d ≃ₗ[ℂ] invariantGrade d := by
  let φ : MvPolynomial.weightedHomogeneousSubmodule ℂ weights123 d →ₗ[ℂ] invariantGrade d :=
    { toFun := fun F ↦ ⟨invariantWeightedHom F.1, mem_invariantGrade_iff.mpr
        ⟨invariantWeightedHom_mem_invariantSubalgebra F.1, invariantWeightedHom_isHomogeneous F.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  refine LinearEquiv.ofBijective φ ⟨fun _ _ h ↦ Subtype.ext
    (invariantWeightedHom_injective (congr_arg Subtype.val h)), fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨hf_inv, hf_hom⟩ := mem_invariantGrade_iff.mp hf
  let F : MvPolynomial (Fin 3) ℂ := invariantSubalgebraEquiv.symm ⟨f, hf_inv⟩
  have hFf : invariantWeightedHom F = f := by
    have h1 := congr_arg Subtype.val (invariantSubalgebraEquiv.apply_symm_apply ⟨f, hf_inv⟩)
    rwa [invariantSubalgebraEquiv_apply] at h1
  have hcomp : weightedHomogeneousComponent weights123 d F = F := invariantWeightedHom_injective (by
    rw [← homogeneousComponent_invariantWeightedHom, hFf, homogeneousComponent_eq_self hf_hom])
  exact ⟨⟨F, hcomp ▸ weightedHomogeneousComponent_isWeightedHomogeneous d F⟩, Subtype.ext hFf⟩

private def weighted123Sigma (d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (d / 3 + 1)).sigma fun c ↦ Finset.range ((d - 3 * c) / 2 + 1)

private lemma card_weighted123Sigma (d : ℕ) :
    (weighted123Sigma d).card = (d ^ 2 + 6 * d) / 12 + 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | d + 6 =>
      have hcard : ∀ n, (weighted123Sigma n).card =
          ∑ c ∈ Finset.range (n / 3 + 1), ((n - 3 * c) / 2 + 1) := fun n ↦ by
        simp [weighted123Sigma]
      rw [hcard (d + 6), show (d + 6) / 3 + 1 = (d / 3 + 1) + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift : ∑ c ∈ Finset.range (d / 3 + 1), ((d + 6 - 3 * (c + 1 + 1)) / 2 + 1) =
          (weighted123Sigma d).card := by
        rw [hcard d]; exact Finset.sum_congr rfl fun c _ ↦ by congr 2; omega
      rw [hshift, ih d (by omega),
        show (d + 6) ^ 2 + 6 * (d + 6) = (d ^ 2 + 6 * d) + 12 * (d + 6) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 12)]; omega

/-- **Remark `rmk: S_d` (exact natural-number form)**: the Hilbert function $s_d = \dim_{\mathbb{C}}
S_d$ of $S = \mathbb{C}[z, u, v]$ equals $(d^2 + 6 d) / 12 + 1$. -/
theorem finrank_invariantGrade (d : ℕ) :
    Module.finrank ℂ (invariantGrade d) = (d ^ 2 + 6 * d) / 12 + 1 := by
  rw [← (invariantGradeEquiv d).finrank_eq, weightedHomogeneousSubmodule_eq_finsupp_supported]
  let S : Set (Fin 3 →₀ ℕ) := {e | Finsupp.weight weights123 e = d}
  let b := MvPolynomial.basisRestrictSupport (R := ℂ) S
  have hequiv : S ≃ (weighted123Sigma d : Type) :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨⟨e 2, e 1⟩, by
        have hwt : e 0 + 2 * e 1 + 3 * e 2 = d := (weight123_eq e).symm.trans he
        simp only [weighted123Sigma, Finset.mem_sigma, Finset.mem_range]; omega⟩
      invFun := fun ⟨⟨c, b⟩, hp⟩ ↦ ⟨mkExp (d - 3 * c - 2 * b) b c, by
        simp only [weighted123Sigma, Finset.mem_sigma, Finset.mem_range] at hp
        change Finsupp.weight weights123 (mkExp (d - 3 * c - 2 * b) b c) = d
        rw [weight123_eq]; simp only [mkExp_zero, mkExp_one, mkExp_two]; omega⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
        have hwt : e 0 + 2 * e 1 + 3 * e 2 = d := (weight123_eq e).symm.trans he
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [mkExp]; omega)
      right_inv := fun ⟨⟨c, b⟩, _⟩ ↦ Subtype.ext (by simp) }
  have _ : Fintype S := Fintype.ofEquiv (weighted123Sigma d) hequiv.symm
  change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr hequiv, Fintype.card_coe,
    card_weighted123Sigma]

/-- **Remark `rmk: S_d` (floor form)**:
$\dim_{\mathbb{C}} S_d = \lfloor d^2 / 12 + d / 2 + 1 \rfloor$. -/
theorem finrank_invariantGrade_eq_floor (d : ℕ) :
    (Module.finrank ℂ (invariantGrade d) : ℤ) = ⌊(d : ℝ) ^ 2 / 12 + (d : ℝ) / 2 + 1⌋ := by
  rw [finrank_invariantGrade]; symm; rw [Int.floor_eq_iff]
  set q : ℕ := (d ^ 2 + 6 * d) / 12
  have hcast : ((d ^ 2 + 6 * d : ℕ) : ℝ) = 12 * (q : ℝ) + (((d ^ 2 + 6 * d) % 12 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (d ^ 2 + 6 * d) 12).symm
  have hlt : (((d ^ 2 + 6 * d) % 12 : ℕ) : ℝ) < 12 := by
    exact_mod_cast Nat.mod_lt (d ^ 2 + 6 * d) (by decide)
  have hnn : (0 : ℝ) ≤ (((d ^ 2 + 6 * d) % 12 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at hcast ⊢; constructor <;> linarith

/-! ### 3. Orbit sizes (`prop: Orbitsize`) and action facts (`rmk: Action Facts`) -/

open scoped Papers.arxiv_2510_17029

private lemma d6AffineEquiv_one (w : Fin 2 → ℂ) : d6AffineEquiv 1 w = w :=
  affineEmbed_injective (by rw [← d6ProjEquiv_affineEmbed, d6ProjEquiv_one])

private lemma d6AffineEquiv_mul (g h : DihedralGroup 3) (w : Fin 2 → ℂ) :
    d6AffineEquiv (g * h) w = d6AffineEquiv g (d6AffineEquiv h w) :=
  affineEmbed_injective (by simp only [← d6ProjEquiv_affineEmbed, d6ProjEquiv_mul])

private noncomputable def wVec (w : Fin 2 → ℂ) : ℂ × ℂ :=
  (w 0 + Complex.I * w 1, w 0 - Complex.I * w 1)

private lemma wVec_injective : Function.Injective wVec := by
  intro w₁ w₂ h
  have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
  simp only [wVec] at h1 h2
  ext i; rcases fin2_cases i with rfl | rfl
  · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  · linear_combination (-(Complex.I / 2)) * h1 + (Complex.I / 2) * h2 +
      (w₁ 1 - w₂ 1) * Complex.I_sq

private lemma wVec_d6AffineEquiv_r_one (w : Fin 2 → ℂ) :
    wVec (d6AffineEquiv (DihedralGroup.r 1) w) = (zeta3 * (wVec w).1, zeta3 ^ 2 * (wVec w).2) := by
  have h0 : d6AffineEquiv (DihedralGroup.r 1) w 0 =
      -(1 / 2 : ℂ) * w 0 - ((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 1 := by
    simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      d6RotMat_apply]; ring
  have h1 : d6AffineEquiv (DihedralGroup.r 1) w 1 =
      ((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 0 - (1 / 2 : ℂ) * w 1 := by
    simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      d6RotMat_apply]; ring
  refine Prod.ext ?_ ?_
  · simp only [wVec, h0, h1, zeta3]
    linear_combination -(((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 1) * Complex.I_sq
  · simp only [wVec, h0, h1, zeta3_sq]
    linear_combination -(((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 1) * Complex.I_sq

private lemma wVec_d6AffineEquiv_sr_zero (w : Fin 2 → ℂ) :
    wVec (d6AffineEquiv (DihedralGroup.sr 0) w) = ((wVec w).2, (wVec w).1) := by
  have h0 : d6AffineEquiv (DihedralGroup.sr 0) w 0 = w 0 := by
    simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      d6ReflMat_apply]
  have h1 : d6AffineEquiv (DihedralGroup.sr 0) w 1 = -w 1 := by
    simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      d6ReflMat_apply]
  refine Prod.ext ?_ ?_ <;> (simp only [wVec, h0, h1]; ring)

private lemma wVec_d6AffineEquiv_r (k : ZMod 3) (w : Fin 2 → ℂ) :
    wVec (d6AffineEquiv (DihedralGroup.r k) w) =
      (zeta3 ^ k.val * (wVec w).1, zeta3 ^ (2 * k.val) * (wVec w).2) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · change wVec (d6AffineEquiv 1 w) = _
    rw [d6AffineEquiv_one]; simp [show (0 : ZMod 3).val = 0 from rfl]
  · simp [show (1 : ZMod 3).val = 1 from rfl, wVec_d6AffineEquiv_r_one]
  · rw [show DihedralGroup.r (2 : ZMod 3) = DihedralGroup.r 1 * DihedralGroup.r 1 by decide,
      d6AffineEquiv_mul, wVec_d6AffineEquiv_r_one, wVec_d6AffineEquiv_r_one]
    refine Prod.ext ?_ ?_ <;> simp only [show (2 : ZMod 3).val = 2 from rfl] <;> ring

private lemma wVec_d6AffineEquiv_sr (k : ZMod 3) (w : Fin 2 → ℂ) :
    wVec (d6AffineEquiv (DihedralGroup.sr k) w) =
      (zeta3 ^ (2 * k.val) * (wVec w).2, zeta3 ^ k.val * (wVec w).1) := by
  rw [show DihedralGroup.sr k = DihedralGroup.sr 0 * DihedralGroup.r k by simp,
    d6AffineEquiv_mul, wVec_d6AffineEquiv_sr_zero, wVec_d6AffineEquiv_r]

private lemma vanishesAt_pPoly_affine_iff (w : Fin 2 → ℂ) :
    vanishesAt (affineEmbed w) pPoly ↔ (wVec w).1 ^ 3 = (wVec w).2 ^ 3 := by
  have hev : MvPolynomial.eval ![w 0, w 1, 1] pPoly =
      (Complex.I / 2) * ((wVec w).1 ^ 3 - (wVec w).2 ^ 3) := by
    simp only [eval_pPoly, wVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (w 1 ^ 3 * (1 - Complex.I ^ 2) - 3 * w 0 ^ 2 * w 1) * Complex.I_sq
  rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ isHomogeneous_pPoly, hev,
    mul_eq_zero, sub_eq_zero]
  simp [show (Complex.I / 2 : ℂ) ≠ 0 by simp [Complex.I_ne_zero]]

private lemma d6AffineEquiv_r_fix_iff {k : ZMod 3} (hk : k ≠ 0) (w : Fin 2 → ℂ) :
    d6AffineEquiv (DihedralGroup.r k) w = w ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun hw ↦ hw ▸ map_zero _⟩
  have hw := congr_arg wVec h; rw [wVec_d6AffineEquiv_r] at hw
  have h1 := congr_arg Prod.fst hw; have h2 := congr_arg Prod.snd hw
  have hkv : k.val ≠ 0 := fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
  have hlt : k.val < 3 := k.val_lt
  have hz1 : zeta3 ^ k.val ≠ 1 := fun heq ↦ by have := (zeta3_pow_eq_one_iff _).mp heq; omega
  have hz2 : zeta3 ^ (2 * k.val) ≠ 1 := fun heq ↦ by have := (zeta3_pow_eq_one_iff _).mp heq; omega
  have ha : (wVec w).1 = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 : (zeta3 ^ k.val - 1) * (wVec w).1 = 0)).resolve_left
      (sub_ne_zero.mpr hz1)
  have hb : (wVec w).2 = 0 :=
    (mul_eq_zero.mp (by linear_combination h2 :
      (zeta3 ^ (2 * k.val) - 1) * (wVec w).2 = 0)).resolve_left (sub_ne_zero.mpr hz2)
  exact wVec_injective (Prod.ext (by simpa [wVec] using ha) (by simpa [wVec] using hb))

private lemma d6AffineEquiv_sr_fix_iff (k : ZMod 3) (w : Fin 2 → ℂ) :
    d6AffineEquiv (DihedralGroup.sr k) w = w ↔ (wVec w).2 = zeta3 ^ k.val * (wVec w).1 := by
  rw [← wVec_injective.eq_iff, wVec_d6AffineEquiv_sr, Prod.ext_iff]
  have h3 : zeta3 ^ (2 * k.val) * zeta3 ^ k.val = 1 := by
    rw [← pow_add, show 2 * k.val + k.val = 3 * k.val by omega, pow_mul, zeta3_pow_three, one_pow]
  exact ⟨fun ⟨_, h2⟩ ↦ h2.symm, fun h ↦ ⟨by rw [h, ← mul_assoc, h3, one_mul], h.symm⟩⟩

private lemma orbit_ncard_mul_stabilizer (P : ProjPlane) :
    (d6ProjOrbit P).ncard * Nat.card (MulAction.stabilizer (DihedralGroup 3) P) = 6 := by
  have horb : (d6ProjOrbit P).ncard = (MulAction.stabilizer (DihedralGroup 3) P).index := by
    rw [← Nat.card_coe_set_eq, d6ProjOrbit_eq_mulAction_orbit,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (DihedralGroup 3) P),
      Subgroup.index_eq_card]
  have h6 : Nat.card (DihedralGroup 3) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  rw [horb, Subgroup.index_mul_card, h6]

private lemma stabilizer_affine_card_cases (w : Fin 2 → ℂ) :
    (w = 0 → Nat.card (MulAction.stabilizer (DihedralGroup 3) (affineEmbed w)) = 6) ∧
    (w ≠ 0 → vanishesAt (affineEmbed w) pPoly →
      Nat.card (MulAction.stabilizer (DihedralGroup 3) (affineEmbed w)) = 2) ∧
    (¬ vanishesAt (affineEmbed w) pPoly →
      MulAction.stabilizer (DihedralGroup 3) (affineEmbed w) = ⊥) := by
  have hmem : ∀ g : DihedralGroup 3,
      g ∈ MulAction.stabilizer (DihedralGroup 3) (affineEmbed w) ↔ d6AffineEquiv g w = w :=
    fun g ↦ by rw [MulAction.mem_stabilizer_iff, d6Proj_smul_eq, d6ProjEquiv_affineEmbed,
      affineEmbed_injective.eq_iff]
  refine ⟨fun hw ↦ ?_, fun hw hp ↦ ?_, fun hnp ↦ ?_⟩
  · subst hw
    let H := MulAction.stabilizer (DihedralGroup 3) (affineEmbed 0)
    have htop : (H : Set (DihedralGroup 3)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun g ↦ (hmem g).mpr (map_zero _)
    have hnc : Nat.card H = (H : Set (DihedralGroup 3)).ncard := Nat.card_coe_set_eq _
    rw [hnc, htop, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  · rw [vanishesAt_pPoly_affine_iff] at hp
    have ha0 : (wVec w).1 ≠ 0 := fun ha ↦ hw (wVec_injective (Prod.ext (by simpa [wVec] using ha)
      (by simpa [wVec] using eq_zero_of_pow_eq_zero (by rw [← hp, ha]; ring : (wVec w).2 ^ 3 = 0))))
    obtain ⟨k, hk⟩ := (cube_eq_iff_exists_zeta3 (wVec w).2 (wVec w).1).mp hp.symm
    let H := MulAction.stabilizer (DihedralGroup 3) (affineEmbed w)
    have hset : (H : Set (DihedralGroup 3)) = {1, DihedralGroup.sr k} := by
      ext g; simp only [H, SetLike.mem_coe, hmem, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases g with
      | r j =>
        by_cases hj : j = 0
        · subst hj; exact iff_of_true (d6AffineEquiv_one w) (Or.inl rfl)
        · refine iff_of_false (fun h ↦ hw ((d6AffineEquiv_r_fix_iff hj w).mp h)) ?_
          rintro (h | h)
          · exact hj (by injection h)
          · cases h
      | sr j =>
        rw [d6AffineEquiv_sr_fix_iff, hk]
        refine ⟨fun heq ↦ Or.inr (congr_arg DihedralGroup.sr ?_), fun h ↦ ?_⟩
        · have hmod := (zeta3_pow_eq_iff j.val k.val).mp (mul_right_cancel₀ ha0 heq.symm)
          exact ZMod.val_injective 3 (by have := j.val_lt; have := k.val_lt; omega)
        · rcases h with h | h
          · cases h
          · injection h with h; subst h; rfl
    have hnc : Nat.card H = (H : Set (DihedralGroup 3)).ncard := Nat.card_coe_set_eq _
    rw [hnc, hset, Set.ncard_pair (by intro h; cases h)]
  · rw [Subgroup.eq_bot_iff_forall]; intro g hg; rw [hmem] at hg
    cases g with
    | r j =>
      by_cases hj : j = 0
      · subst hj; rfl
      · exfalso; have hw0 := (d6AffineEquiv_r_fix_iff hj w).mp hg
        exact hnp ((vanishesAt_pPoly_affine_iff w).mpr (by simp [hw0, wVec]))
    | sr j =>
      exfalso; rw [d6AffineEquiv_sr_fix_iff] at hg
      exact hnp ((vanishesAt_pPoly_affine_iff w).mpr
        ((cube_eq_iff_exists_zeta3 _ _).mpr ⟨j, hg⟩).symm)

private lemma orbit_ncard_cases_affine (w : Fin 2 → ℂ) :
    (w = 0 → (d6ProjOrbit (affineEmbed w)).ncard = 1) ∧
    (w ≠ 0 → vanishesAt (affineEmbed w) pPoly → (d6ProjOrbit (affineEmbed w)).ncard = 3) ∧
    (¬ vanishesAt (affineEmbed w) pPoly → (d6ProjOrbit (affineEmbed w)).ncard = 6) := by
  have hmul := orbit_ncard_mul_stabilizer (affineEmbed w)
  obtain ⟨h1, h3, h6⟩ := stabilizer_affine_card_cases w
  refine ⟨fun hw ↦ by rw [h1 hw] at hmul; omega, fun hw hp ↦ by rw [h3 hw hp] at hmul; omega,
    fun hnp ↦ ?_⟩
  have hc : Nat.card (MulAction.stabilizer (DihedralGroup 3) (affineEmbed w)) = 1 := by
    rw [h6 hnp]; exact Nat.card_unique
  rw [hc] at hmul; omega

/-- **Proposition `prop: Orbitsize` (on $U_2$)**: every $D_6$-orbit on the affine chart $U_2$ has
cardinality $1$, $3$, or $6$. -/
theorem card_d6ProjOrbit_of_mem_U2 {P : ProjPlane} (hP : P ∈ affineChartU2) :
    (d6ProjOrbit P).ncard = 1 ∨ (d6ProjOrbit P).ncard = 3 ∨ (d6ProjOrbit P).ncard = 6 := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  obtain ⟨h1, h3, h6⟩ := orbit_ncard_cases_affine w
  by_cases hw : w = 0
  · exact Or.inl (h1 hw)
  · by_cases hp : vanishesAt (affineEmbed w) pPoly
    · exact Or.inr (Or.inl (h3 hw hp))
    · exact Or.inr (Or.inr (h6 hp))

/-- On $U_2$, a $D_6$-orbit has size $1$ iff the point is the origin $[0 : 0 : 1]$. -/
theorem card_d6ProjOrbit_eq_one_iff {P : ProjPlane} (hP : P ∈ affineChartU2) :
    (d6ProjOrbit P).ncard = 1 ↔ P = affineEmbed 0 := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  obtain ⟨h1, h3, h6⟩ := orbit_ncard_cases_affine w
  rw [affineEmbed_injective.eq_iff]
  refine ⟨fun hc ↦ by_contra fun hw ↦ ?_, h1⟩
  by_cases hp : vanishesAt (affineEmbed w) pPoly <;> [linarith [h3 hw hp]; linarith [h6 hp]]

/-- On $U_2$, a $D_6$-orbit has size $3$ iff the point is not the origin and lies on $V(p)$. -/
theorem card_d6ProjOrbit_eq_three_iff {P : ProjPlane} (hP : P ∈ affineChartU2) :
    (d6ProjOrbit P).ncard = 3 ↔ P ≠ affineEmbed 0 ∧ vanishesAt P pPoly := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  obtain ⟨h1, h3, h6⟩ := orbit_ncard_cases_affine w
  rw [ne_eq, affineEmbed_injective.eq_iff]
  exact ⟨fun hc ↦ ⟨fun hw ↦ by linarith [h1 hw], by_contra fun hnp ↦ by linarith [h6 hnp]⟩,
    fun ⟨hw, hp⟩ ↦ h3 hw hp⟩

/-- On $U_2$, a $D_6$-orbit has size $6$ iff $p$ does not vanish at the point. -/
theorem card_d6ProjOrbit_eq_six_iff {P : ProjPlane} (hP : P ∈ affineChartU2) :
    (d6ProjOrbit P).ncard = 6 ↔ ¬ vanishesAt P pPoly := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  obtain ⟨h1, h3, h6⟩ := orbit_ncard_cases_affine w
  refine ⟨fun hc hp ↦ ?_, h6⟩
  by_cases hw : w = 0 <;> [linarith [h1 hw]; linarith [h3 hw hp]]

/-- **Remark `rmk: Action Facts`-(3)**: every $D_6$-invariant polynomial evaluates to the same
value on every point of an affine orbit in $U_2$. -/
theorem eval_invariant_d6AffineEquiv {f : CoordRing} (hf : f ∈ invariantSubalgebra)
    (g : DihedralGroup 3) (w : Fin 2 → ℂ) :
    MvPolynomial.eval ![d6AffineEquiv g w 0, d6AffineEquiv g w 1, 1] f =
      MvPolynomial.eval ![w 0, w 1, 1] f := by
  have hev := congr_arg (MvPolynomial.eval ![w 0, w 1, 1]) ((mem_invariantSubalgebra_iff.mp hf) g⁻¹)
  rwa [eval_d6PolyEquiv, inv_inv, d6VecEquiv_affineVec] at hev

/-- **Remark `rmk: Action Facts`-(1)**: the quadratic invariant $u = x^2 + y^2$ (Euclidean
distance squared on $\mathbb{R}^2$) is constant on each $D_6$-orbit in $U_2$. -/
theorem eval_uPoly_d6AffineEquiv (g : DihedralGroup 3) (w : Fin 2 → ℂ) :
    (d6AffineEquiv g w 0) ^ 2 + (d6AffineEquiv g w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  simpa using eval_invariant_d6AffineEquiv uPoly_mem_invariantSubalgebra g w

/-- **Remark `rmk: Action Facts`-(3)**: a homogeneous $D_6$-invariant polynomial vanishes at $P$
if and only if it vanishes on the entire orbit `d6ProjOrbit P`. -/
theorem vanishesAt_invariant_iff_forall_orbit {d : ℕ} {f : CoordRing}
    (hf_inv : f ∈ invariantSubalgebra) (hf_hom : f.IsHomogeneous d) (P : ProjPlane) :
    vanishesAt P f ↔ ∀ Q ∈ d6ProjOrbit P, vanishesAt Q f := by
  refine ⟨fun hP Q hQ ↦ ?_, fun hall ↦ hall P (mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one P⟩)⟩
  obtain ⟨g, rfl⟩ := mem_d6ProjOrbit_iff.mp hQ
  rw [vanishesAt_d6ProjEquiv_iff g P hf_hom, (mem_invariantSubalgebra_iff.mp hf_inv) g⁻¹]; exact hP

/-- **Remark `rmk: Action Facts`-(2)**: any point whose $D_6$-orbit has size $3$ has stabilizer of
size $2$. -/
theorem orbit_three_stabilizer_card {P : ProjPlane}
    (h3 : (d6ProjOrbit P).ncard = 3) :
    Nat.card (MulAction.stabilizer (DihedralGroup 3) P) = 2 := by
  have hmul := orbit_ncard_mul_stabilizer P; rw [h3] at hmul; omega

/-- **Remark `rmk: Action Facts`-(2)**: every point in a size-$3$ orbit in $U_2$ lies on $V(p)$. -/
theorem orbit_three_subset_vanishing_pPoly {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h3 : (d6ProjOrbit P).ncard = 3) :
    ∀ Q ∈ d6ProjOrbit P, vanishesAt Q pPoly := by
  have hp := ((card_d6ProjOrbit_eq_three_iff hP).mp h3).2
  intro Q hQ; obtain ⟨g, rfl⟩ := mem_d6ProjOrbit_iff.mp hQ
  rw [vanishesAt_d6ProjEquiv_iff g P isHomogeneous_pPoly, d6PolyEquiv_pPoly, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, ← mem_pointIdeal_iff]
  exact (pointIdeal P).mul_mem_left _ ((mem_pointIdeal_iff P pPoly).mpr hp)

private lemma reflLine_vanish_iff_wVec (w : Fin 2 → ℂ) :
    (vanishesAt (affineEmbed w) reflLine0 ↔ (wVec w).2 = (wVec w).1) ∧
    (vanishesAt (affineEmbed w) reflLine1 ↔ (wVec w).2 = zeta3 ^ 2 * (wVec w).1) ∧
    (vanishesAt (affineEmbed w) reflLine2 ↔ (wVec w).2 = zeta3 * (wVec w).1) := by
  have hhom0 : reflLine0.IsHomogeneous 1 := by rw [reflLine0_def]; exact isHomogeneous_yPoly
  have hhom1 : reflLine1.IsHomogeneous 1 := by
    rw [reflLine1_def]; exact isHomogeneous_yPoly.sub
      (by simpa using (isHomogeneous_C (Fin 3) _).mul isHomogeneous_xPoly)
  have hhom2 : reflLine2.IsHomogeneous 1 := by
    rw [reflLine2_def]; exact isHomogeneous_yPoly.add
      (by simpa using (isHomogeneous_C (Fin 3) _).mul isHomogeneous_xPoly)
  refine ⟨?_, ?_, ?_⟩
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ hhom0, reflLine0_def]
    simp only [eval_yPoly, Matrix.cons_val_one, Matrix.cons_val, wVec]
    exact ⟨fun h ↦ by simp [h], fun h ↦
      (mul_eq_zero.mp (by linear_combination -h : (2 * Complex.I) * w 1 = 0)).resolve_left
        (by simp [Complex.I_ne_zero])⟩
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ hhom1, reflLine1_def]
    simp only [map_sub, map_mul, eval_yPoly, eval_C, eval_xPoly, Matrix.cons_val_zero,
      Matrix.cons_val_one, wVec, zeta3_sq]
    have hfac : (w 0 - Complex.I * w 1) -
        (-(1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) * (w 0 + Complex.I * w 1) =
        (-((Real.sqrt 3 : ℝ) : ℂ) / 2 - Complex.I / 2) *
          (w 1 - ((Real.sqrt 3 : ℝ) : ℂ) * w 0) := by
      linear_combination (((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 1) * Complex.I_sq -
        (w 0 / 2) * sqrt3_sq_c
    have hne : -((Real.sqrt 3 : ℝ) : ℂ) / 2 - Complex.I / 2 ≠ 0 := fun h ↦ by
      have him := congr_arg Complex.im h; simp at him
    conv_rhs => rw [← sub_eq_zero, hfac, mul_eq_zero]
    simp [hne]
  · rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ hhom2, reflLine2_def]
    simp only [map_add, map_mul, eval_yPoly, eval_C, eval_xPoly, Matrix.cons_val_zero,
      Matrix.cons_val_one, wVec, zeta3]
    have hfac : (w 0 - Complex.I * w 1) -
        (-(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2) * (w 0 + Complex.I * w 1) =
        (((Real.sqrt 3 : ℝ) : ℂ) / 2 - Complex.I / 2) *
          (w 1 + ((Real.sqrt 3 : ℝ) : ℂ) * w 0) := by
      linear_combination -(((Real.sqrt 3 : ℝ) : ℂ) / 2 * w 1) * Complex.I_sq -
        (w 0 / 2) * sqrt3_sq_c
    have hne : ((Real.sqrt 3 : ℝ) : ℂ) / 2 - Complex.I / 2 ≠ 0 := fun h ↦ by
      have him := congr_arg Complex.im h; simp at him
    conv_rhs => rw [← sub_eq_zero, hfac, mul_eq_zero]
    simp [hne]

private lemma orbit_three_existsUnique_refl {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h3 : (d6ProjOrbit P).ncard = 3) {L : CoordRing} {j : ZMod 3}
    (hL : ∀ w : Fin 2 → ℂ, vanishesAt (affineEmbed w) L ↔ (wVec w).2 = zeta3 ^ j.val * (wVec w).1) :
    ∃! Q, Q ∈ d6ProjOrbit P ∧ vanishesAt Q L := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  obtain ⟨hw0, hp⟩ := (card_d6ProjOrbit_eq_three_iff hP).mp h3
  have hw : w ≠ 0 := fun h ↦ hw0 (congr_arg affineEmbed h)
  rw [vanishesAt_pPoly_affine_iff] at hp
  have ha0 : (wVec w).1 ≠ 0 := fun ha ↦ hw (wVec_injective (Prod.ext (by simpa [wVec] using ha)
    (by simpa [wVec] using eq_zero_of_pow_eq_zero (by rw [← hp, ha]; ring : (wVec w).2 ^ 3 = 0))))
  obtain ⟨k, hk⟩ := (cube_eq_iff_exists_zeta3 (wVec w).2 (wVec w).1).mp hp.symm
  let m : ZMod 3 := j - k
  have hpow : ∀ n : ZMod 3, zeta3 ^ (2 * n.val + k.val) = zeta3 ^ (j.val + n.val) ↔ n = m :=
    fun n ↦ by
      rw [zeta3_pow_eq_iff]
      rcases zmod3_cases n with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
        rcases zmod3_cases k with rfl | rfl | rfl <;> decide
  refine ⟨affineEmbed (d6AffineEquiv (DihedralGroup.r m) w),
    ⟨mem_d6ProjOrbit_iff.mpr ⟨DihedralGroup.r m, d6ProjEquiv_affineEmbed _ _⟩,
      (hL _).mpr (by rw [wVec_d6AffineEquiv_r, hk, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
        (hpow m).mpr rfl])⟩, ?_⟩
  rintro Q ⟨hQ, hv⟩
  obtain ⟨g, rfl⟩ := mem_d6ProjOrbit_iff.mp hQ
  rw [d6ProjEquiv_affineEmbed] at hv ⊢; rw [hL] at hv
  have hr_case : ∀ n : ZMod 3,
      (wVec (d6AffineEquiv (DihedralGroup.r n) w)).2 =
        zeta3 ^ j.val * (wVec (d6AffineEquiv (DihedralGroup.r n) w)).1 → n = m := fun n hn ↦ by
    rw [wVec_d6AffineEquiv_r, hk, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at hn
    exact (hpow n).mp (mul_right_cancel₀ ha0 hn)
  cases g with
  | r n => rw [hr_case n hv]
  | sr n =>
    have hsr_eq : d6AffineEquiv (DihedralGroup.sr n) w =
        d6AffineEquiv (DihedralGroup.r (k - n)) w := by
      apply wVec_injective; rw [wVec_d6AffineEquiv_sr, wVec_d6AffineEquiv_r, hk]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [← mul_assoc, ← pow_add]; congr 1; rw [zeta3_pow_eq_iff]
        rcases zmod3_cases n with rfl | rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl <;>
          decide
      · dsimp only; rw [← mul_assoc, ← pow_add]; congr 1; rw [zeta3_pow_eq_iff]
        rcases zmod3_cases n with rfl | rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl <;>
          decide
    rw [hsr_eq] at hv ⊢; rw [hr_case (k - n) hv]

/-- **Remark `rmk: Action Facts`-(2)**: every size-$3$ orbit in $U_2$ contains a unique point on
the reflection line $l_0 = \{y = 0\}$. -/
theorem orbit_three_existsUnique_reflLine0 {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h3 : (d6ProjOrbit P).ncard = 3) : ∃! Q, Q ∈ d6ProjOrbit P ∧ vanishesAt Q reflLine0 :=
  orbit_three_existsUnique_refl hP h3 (j := 0) fun w ↦ by
    simpa [show (0 : ZMod 3).val = 0 from rfl] using (reflLine_vanish_iff_wVec w).1

/-- **Remark `rmk: Action Facts`-(2)**: every size-$3$ orbit in $U_2$ contains a unique point on
the reflection line $l_1 = \{y - \sqrt{3} x = 0\}$. -/
theorem orbit_three_existsUnique_reflLine1 {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h3 : (d6ProjOrbit P).ncard = 3) : ∃! Q, Q ∈ d6ProjOrbit P ∧ vanishesAt Q reflLine1 :=
  orbit_three_existsUnique_refl hP h3 (j := 2) fun w ↦ by
    simpa [show (2 : ZMod 3).val = 2 from rfl] using (reflLine_vanish_iff_wVec w).2.1

/-- **Remark `rmk: Action Facts`-(2)**: every size-$3$ orbit in $U_2$ contains a unique point on
the reflection line $l_2 = \{y + \sqrt{3} x = 0\}$. -/
theorem orbit_three_existsUnique_reflLine2 {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h3 : (d6ProjOrbit P).ncard = 3) : ∃! Q, Q ∈ d6ProjOrbit P ∧ vanishesAt Q reflLine2 :=
  orbit_three_existsUnique_refl hP h3 (j := 1) fun w ↦ by
    simpa [show (1 : ZMod 3).val = 1 from rfl] using (reflLine_vanish_iff_wVec w).2.2

/-- **Remark `rmk: Action Facts`-(2)**: an orbit of size $6$ in $U_2$ has trivial stabilizer. -/
theorem orbit_six_stabilizer_eq_bot {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h6 : (d6ProjOrbit P).ncard = 6) : MulAction.stabilizer (DihedralGroup 3) P = ⊥ := by
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp hP
  exact (stabilizer_affine_card_cases w).2.2 ((card_d6ProjOrbit_eq_six_iff hP).mp h6)

/-- **Remark `rmk: Action Facts`-(2)**: $p$ does not vanish at any point of a size-$6$ orbit in
$U_2$. -/
theorem orbit_six_not_vanishesAt_pPoly {P : ProjPlane} (hP : P ∈ affineChartU2)
    (h6 : (d6ProjOrbit P).ncard = 6) : ∀ Q ∈ d6ProjOrbit P, ¬ vanishesAt Q pPoly := by
  have hnp := (card_d6ProjOrbit_eq_six_iff hP).mp h6
  intro Q hQ hQp; obtain ⟨g, rfl⟩ := mem_d6ProjOrbit_iff.mp hQ
  rw [vanishesAt_d6ProjEquiv_iff g P isHomogeneous_pPoly, d6PolyEquiv_pPoly,
    ← mem_pointIdeal_iff] at hQp
  cases hg : g⁻¹ with
  | r _ =>
    rw [hg] at hQp
    simp only [d6Sign_r, Units.val_one, Int.cast_one, one_smul, mem_pointIdeal_iff] at hQp
    exact hnp hQp
  | sr _ =>
    rw [hg] at hQp
    simp only [d6Sign_sr, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul] at hQp
    exact hnp ((mem_pointIdeal_iff P pPoly).mp (by simpa using (pointIdeal P).neg_mem hQp))

/-! ### 4. Weighted projective space $\mathbb{P}(1, 2, 3)$ and the quotient morphism $\phi$ -/

/-- Local `GradedAlgebra` instance on $\mathbb{C}[T_0, T_1, T_2]$ for weights $(1, 2, 3)$. -/
noncomputable local instance instWeightedGradedAlgebra123 :
    GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℂ weights123) :=
  MvPolynomial.weightedGradedAlgebra ℂ weights123

/-- The graded ring homomorphism $\mathbb{C}[T_0, T_1, T_2] \to \mathbb{C}[x, y, z]$ with weights
$(1, 2, 3)$ sending $T_0 \mapsto z$, $T_1 \mapsto u$, $T_2 \mapsto v$ (`obs: P2 to P123`). -/
noncomputable def invariantGradedRingHom :
    MvPolynomial.weightedHomogeneousSubmodule ℂ weights123 →+*ᵍ stdGrading where
  __ := invariantWeightedHom.toRingHom
  map_mem {_ _} hF := invariantWeightedHom_isHomogeneous hF

@[simp] lemma invariantGradedRingHom_apply (F : MvPolynomial (Fin 3) ℂ) :
    invariantGradedRingHom F = invariantWeightedHom F := by
  unfold invariantGradedRingHom; rfl

/-- The irrelevant ideal of $\mathbb{C}[x, y, z]$ is contained in the radical of the image of the
weighted irrelevant ideal under `invariantGradedRingHom`. -/
theorem irrelevant_le_radical_map_invariantGradedRingHom :
    HomogeneousIdeal.irrelevant stdGrading ≤
      ((HomogeneousIdeal.irrelevant (MvPolynomial.weightedHomogeneousSubmodule ℂ weights123)).map
        invariantGradedRingHom).radical := by
  let I : Ideal CoordRing :=
    ((HomogeneousIdeal.irrelevant (MvPolynomial.weightedHomogeneousSubmodule ℂ weights123)).map
      invariantGradedRingHom).toIdeal
  have hmem_irr : ∀ (i : Fin 3), (X i : MvPolynomial (Fin 3) ℂ) ∈
      HomogeneousIdeal.irrelevant (MvPolynomial.weightedHomogeneousSubmodule ℂ weights123) :=
    fun i ↦ HomogeneousIdeal.mem_irrelevant_of_mem
      (MvPolynomial.weightedHomogeneousSubmodule ℂ weights123)
      (by rcases fin3_cases i with rfl | rfl | rfl <;> simp : 0 < weights123 i)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ weights123 _ _).mpr
        (MvPolynomial.isWeightedHomogeneous_X ℂ weights123 i))
  have hzI : zPoly ∈ I := invariantWeightedHom_X_zero ▸ Ideal.mem_map_of_mem _ (hmem_irr 0)
  have huI : uPoly ∈ I := invariantWeightedHom_X_one ▸ Ideal.mem_map_of_mem _ (hmem_irr 1)
  have hvI : vPoly ∈ I := invariantWeightedHom_X_two ▸ Ideal.mem_map_of_mem _ (hmem_irr 2)
  have hx3 : xPoly ^ 3 ∈ I := by
    rw [show xPoly ^ 3 = C (1 / 4 : ℂ) * vPoly + C (3 / 4 : ℂ) * xPoly * uPoly by
      apply MvPolynomial.funext; intro v; simp; ring]
    exact I.add_mem (I.mul_mem_left _ hvI) (I.mul_mem_left _ huI)
  have hy6 : yPoly ^ 6 ∈ I := by
    rw [show yPoly ^ 6 = uPoly * (uPoly ^ 2 - C 3 * uPoly * xPoly ^ 2 + C 3 * xPoly ^ 4) -
      (xPoly ^ 3) ^ 2 by apply MvPolynomial.funext; intro v; simp; ring]
    exact I.sub_mem (I.mul_mem_right _ huI) (I.mul_mem_left _ hx3)
  have hXrad : ∀ i : Fin 3, (X i : CoordRing) ∈ I.radical := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [⟨3, by simpa [xPoly_def] using hx3⟩, ⟨6, by simpa [yPoly_def] using hy6⟩,
      ⟨1, by simpa [zPoly_def] using hzI⟩]
  intro f hf
  have hf0 : f.coeff 0 = 0 := by
    by_contra h0ne
    have h0mem : (0 : Fin 3 →₀ ℕ) ∈ f.support := MvPolynomial.mem_support_iff.mpr h0ne
    have hproj0 : GradedRing.proj stdGrading 0 f = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff stdGrading f).mp hf
    have hsum : GradedRing.proj stdGrading 0 f = C (f.coeff 0) := by
      conv_lhs => rw [f.as_sum, map_sum]
      rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
      · rw [monomial_zero', GradedRing.proj_apply,
          DirectSum.decompose_of_mem_same stdGrading (MvPolynomial.isHomogeneous_C (Fin 3) _)]
      · intro e _ he0
        have hdeg : Finsupp.degree e ≠ 0 := by
          intro hd; exact he0 (Finsupp.ext fun i ↦ by
            by_cases hi : e i = 0
            · exact hi
            · have hle : e i ≤ Finsupp.degree e := Finsupp.le_degree i e
              omega)
        rw [GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne stdGrading
            (MvPolynomial.isHomogeneous_monomial (d := e) (r := f.coeff e)
              (rfl : Finsupp.degree e = Finsupp.degree e)) hdeg]
      · intro hnot; exact absurd h0mem hnot
    rw [hsum] at hproj0
    exact h0ne (MvPolynomial.C_injective (Fin 3) ℂ (hproj0.trans (map_zero C).symm))
  rw [f.as_sum]; refine I.radical.sum_mem fun e he ↦ ?_
  have hene : e ≠ 0 := fun h0 ↦ (MvPolynomial.mem_support_iff.mp he) (h0 ▸ hf0)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, e i ≠ 0 := by
    by_contra hall; push Not at hall; exact hene (Finsupp.ext hall)
  have hq : monomial e (f.coeff e) = X i * monomial (e - Finsupp.single i 1) (f.coeff e) := by
    rw [X, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le]
    intro j; by_cases hj : j = i
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hj]
  rw [hq]; exact I.radical.mul_mem_right _ (hXrad i)

/-- **Observation `obs: P2 to P123`**: the global scheme morphism
$\phi : \mathbb{P}^2 \to \mathbb{P}(1, 2, 3)$ induced by $\mathbb{C}[z, u, v] \hookrightarrow
\mathbb{C}[x, y, z]$. -/
noncomputable def projMapP2ToP123 :
    AlgebraicGeometry.Proj stdGrading ⟶ WeightedProjectiveSpace ℂ weights123 :=
  AlgebraicGeometry.Proj.mapOfIrrelevantLERadical invariantGradedRingHom
    irrelevant_le_radical_map_invariantGradedRingHom ≫
    CategoryTheory.eqToHom (weightedProjectiveSpace_def ℂ weights123).symm

/-- The invariant coordinate triple $[1 : u(w) : v(w)] = [1 : w_0^2 + w_1^2 : w_0^3 - 3 w_0 w_1^2]$
representing the image of $(w_0, w_1) \in U_2$ in $\mathbb{P}(1, 2, 3)$. -/
noncomputable def orbitPointInP123 (w : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![1, w 0 ^ 2 + w 1 ^ 2, w 0 ^ 3 - 3 * w 0 * w 1 ^ 2]

lemma orbitPointInP123_def (w : Fin 2 → ℂ) :
    orbitPointInP123 w = ![1, w 0 ^ 2 + w 1 ^ 2, w 0 ^ 3 - 3 * w 0 * w 1 ^ 2] := by
  unfold orbitPointInP123; rfl

@[simp] lemma orbitPointInP123_d6AffineEquiv (g : DihedralGroup 3) (w : Fin 2 → ℂ) :
    orbitPointInP123 (d6AffineEquiv g w) = orbitPointInP123 w := by
  have hu := eval_invariant_d6AffineEquiv uPoly_mem_invariantSubalgebra g w
  have hv := eval_invariant_d6AffineEquiv vPoly_mem_invariantSubalgebra g w
  simp only [eval_uPoly, eval_vPoly, Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [orbitPointInP123_def, hu, hv]

/-- **Observation `obs: P2 to P123` (orbit separation on $U_2$)**: two points in $U_2$ have the
same image under `orbitPointInP123` if and only if they lie in the same $D_6$-orbit. -/
theorem orbitPointInP123_eq_iff (w₁ w₂ : Fin 2 → ℂ) :
    orbitPointInP123 w₁ = orbitPointInP123 w₂ ↔ ∃ g : DihedralGroup 3, d6AffineEquiv g w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨g, rfl⟩; exact (orbitPointInP123_d6AffineEquiv g w₁).symm⟩
  have h1 := congr_fun h 1; have h2 := congr_fun h 2
  simp only [orbitPointInP123_def, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  have hprod : (wVec w₁).1 * (wVec w₁).2 = (wVec w₂).1 * (wVec w₂).2 := by
    simp only [wVec]; linear_combination h1 - (w₁ 1 ^ 2 - w₂ 1 ^ 2) * Complex.I_sq
  have hsum : (wVec w₁).1 ^ 3 + (wVec w₁).2 ^ 3 = (wVec w₂).1 ^ 3 + (wVec w₂).2 ^ 3 := by
    simp only [wVec]
    linear_combination 2 * h2 + (6 * w₁ 0 * w₁ 1 ^ 2 - 6 * w₂ 0 * w₂ 1 ^ 2) * Complex.I_sq
  have hcase : ∀ u : Fin 2 → ℂ,
      (wVec u).1 * (wVec u).2 = (wVec w₂).1 * (wVec w₂).2 →
      (wVec u).1 ^ 3 = (wVec w₂).1 ^ 3 → (wVec u).2 ^ 3 = (wVec w₂).2 ^ 3 →
      ∃ k : ZMod 3, d6AffineEquiv (DihedralGroup.r k) u = w₂ := fun u hp ha3 hb3 ↦ by
    by_cases ha0 : (wVec u).1 = 0
    · have ha2 : (wVec w₂).1 = 0 := eq_zero_of_pow_eq_zero (by rw [← ha3, ha0]; ring)
      obtain ⟨j, hj⟩ := (cube_eq_iff_exists_zeta3 (wVec w₂).2 (wVec u).2).mp hb3.symm
      refine ⟨2 * j, wVec_injective ?_⟩
      rw [wVec_d6AffineEquiv_r, ha0, mul_zero]; refine Prod.ext ha2.symm ?_
      dsimp only; rw [hj]; congr 1; rw [zeta3_pow_eq_iff]
      rcases zmod3_cases j with rfl | rfl | rfl <;> decide
    · obtain ⟨k, hk⟩ := (cube_eq_iff_exists_zeta3 (wVec w₂).1 (wVec u).1).mp ha3.symm
      refine ⟨k, wVec_injective ?_⟩
      rw [wVec_d6AffineEquiv_r]; refine Prod.ext hk.symm ?_
      dsimp only
      have h3 : zeta3 ^ (2 * k.val) * zeta3 ^ k.val = 1 := by
        rw [← pow_add, show 2 * k.val + k.val = 3 * k.val by omega, pow_mul, zeta3_pow_three,
          one_pow]
      have hb := mul_left_cancel₀ ha0
        (show (wVec u).1 * (wVec u).2 = (wVec u).1 * (zeta3 ^ k.val * (wVec w₂).2) by
          rw [hp, hk]; ring)
      rw [hb, ← mul_assoc, h3, one_mul]
  have hfac : ((wVec w₂).1 ^ 3 - (wVec w₁).1 ^ 3) * ((wVec w₂).1 ^ 3 - (wVec w₁).2 ^ 3) = 0 := by
    have hprod3 : (wVec w₁).1 ^ 3 * (wVec w₁).2 ^ 3 = (wVec w₂).1 ^ 3 * (wVec w₂).2 ^ 3 := by
      rw [← mul_pow, ← mul_pow, hprod]
    linear_combination -(wVec w₂).1 ^ 3 * hsum + hprod3
  rcases mul_eq_zero.mp hfac with ha | hb
  · have ha3 : (wVec w₁).1 ^ 3 = (wVec w₂).1 ^ 3 := (sub_eq_zero.mp ha).symm
    obtain ⟨k, hk⟩ := hcase w₁ hprod ha3 (by linear_combination hsum - ha3)
    exact ⟨DihedralGroup.r k, hk⟩
  · have hb3 : (wVec w₁).2 ^ 3 = (wVec w₂).1 ^ 3 := (sub_eq_zero.mp hb).symm
    let u := d6AffineEquiv (DihedralGroup.sr 0) w₁
    have hu1 : (wVec u).1 = (wVec w₁).2 := by rw [wVec_d6AffineEquiv_sr_zero]
    have hu2 : (wVec u).2 = (wVec w₁).1 := by rw [wVec_d6AffineEquiv_sr_zero]
    obtain ⟨k, hk⟩ := hcase u (by rw [hu1, hu2, mul_comm, hprod]) (by rw [hu1, hb3])
      (by rw [hu2]; linear_combination hsum - hb3)
    exact ⟨DihedralGroup.r k * DihedralGroup.sr 0, by rw [d6AffineEquiv_mul]; exact hk⟩

/-- The scheme point of $\mathrm{Proj}(\mathbb{C}[x, y, z])$ corresponding to $(w_0, w_1) \in U_2$.
-/
noncomputable def affineProjPoint (w : Fin 2 → ℂ) : AlgebraicGeometry.Proj stdGrading where
  asHomogeneousIdeal := MvPolynomial.homogEvalIdeal ![w 0, w 1, 1]
  isPrime := MvPolynomial.isPrime_homogEvalIdeal ![w 0, w 1, 1]
  not_irrelevant_le h := by
    have hx2 : (X 2 : CoordRing) ∈ HomogeneousIdeal.irrelevant stdGrading :=
      HomogeneousIdeal.mem_irrelevant_of_mem stdGrading (by decide : 0 < 1)
        ((MvPolynomial.mem_homogeneousSubmodule 1 (X 2)).mpr (MvPolynomial.isHomogeneous_X ℂ 2))
    have hmem := (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous ![w 0, w 1, 1]
      (MvPolynomial.isHomogeneous_X ℂ 2)).mp (h hx2)
    simp at hmem

private lemma eval_invariantWeightedHom_affine (w : Fin 2 → ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval ![w 0, w 1, 1] (invariantWeightedHom F) =
      MvPolynomial.eval (orbitPointInP123 w) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [orbitPointInP123_def]

/-- Membership of a weighted-homogeneous polynomial in the pullback of the point ideal of
`affineProjPoint w` along `invariantGradedRingHom` is equivalent to vanishing at
`orbitPointInP123 w`. -/
theorem mem_comap_invariantGradedRingHom_homogEvalIdeal_iff_of_isWeightedHomogeneous
    (w : Fin 2 → ℂ) {d : ℕ} {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsWeightedHomogeneous weights123 d) :
    F ∈ (MvPolynomial.homogEvalIdeal ![w 0, w 1, 1]).comap invariantGradedRingHom ↔
      MvPolynomial.eval (orbitPointInP123 w) F = 0 := by
  change invariantWeightedHom F ∈ MvPolynomial.homogEvalIdeal ![w 0, w 1, 1] ↔ _
  rw [MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _
    (invariantWeightedHom_isHomogeneous hF), eval_invariantWeightedHom_affine]

/-- **Observation `obs: P2 to P123` (scheme-level agreement)**: `projMapP2ToP123` identifies
`affineProjPoint w₁` and `affineProjPoint w₂` if and only if `orbitPointInP123 w₁ =
orbitPointInP123 w₂`. -/
theorem projMapP2ToP123_base_affineProjPoint_eq_iff (w₁ w₂ : Fin 2 → ℂ) :
    projMapP2ToP123.base (affineProjPoint w₁) = projMapP2ToP123.base (affineProjPoint w₂) ↔
      orbitPointInP123 w₁ = orbitPointInP123 w₂ := by
  let φ := AlgebraicGeometry.Proj.mapOfIrrelevantLERadical invariantGradedRingHom
    irrelevant_le_radical_map_invariantGradedRingHom
  let e := CategoryTheory.eqToIso (weightedProjectiveSpace_def ℂ weights123).symm
  have hcomp : projMapP2ToP123 = φ ≫ e.hom := rfl
  have heq_iff : projMapP2ToP123.base (affineProjPoint w₁) =
      projMapP2ToP123.base (affineProjPoint w₂) ↔
      φ.base (affineProjPoint w₁) = φ.base (affineProjPoint w₂) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      change (φ ≫ e.hom) (affineProjPoint w₁) = (φ ≫ e.hom) (affineProjPoint w₂)
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply, AlgebraicGeometry.Scheme.Hom.comp_apply]
      exact congr_arg e.hom h⟩
    have h1 : (φ ≫ e.hom ≫ e.inv) (affineProjPoint w₁) =
        (φ ≫ e.hom ≫ e.inv) (affineProjPoint w₂) := by
      rw [← Category.assoc, AlgebraicGeometry.Scheme.Hom.comp_apply,
        AlgebraicGeometry.Scheme.Hom.comp_apply]
      exact congr_arg e.inv h
    simpa only [Iso.hom_inv_id, Category.comp_id] using h1
  have hproj : φ.base (affineProjPoint w₁) = φ.base (affineProjPoint w₂) ↔
      (φ (affineProjPoint w₁)).asHomogeneousIdeal =
        (φ (affineProjPoint w₂)).asHomogeneousIdeal :=
    ProjectiveSpectrum.ext_iff
  rw [heq_iff, hproj,
    AlgebraicGeometry.Proj.mapOfIrrelevantLERadical_asHomogeneousIdeal,
    AlgebraicGeometry.Proj.mapOfIrrelevantLERadical_asHomogeneousIdeal]
  change (MvPolynomial.homogEvalIdeal ![w₁ 0, w₁ 1, 1]).comap invariantGradedRingHom =
      (MvPolynomial.homogEvalIdeal ![w₂ 0, w₂ 1, 1]).comap invariantGradedRingHom ↔ _
  constructor
  · intro h
    have hF1 : (X 1 - C (w₁ 0 ^ 2 + w₁ 1 ^ 2) * X 0 ^ 2 :
        MvPolynomial (Fin 3) ℂ).IsWeightedHomogeneous weights123 2 :=
      MvPolynomial.IsWeightedHomogeneous.sub
        (by simpa only [weights123_one] using MvPolynomial.isWeightedHomogeneous_X ℂ weights123 1)
        (by
          simpa only [zero_add, smul_eq_mul, weights123_zero, mul_one] using
            (MvPolynomial.isWeightedHomogeneous_C weights123 (w₁ 0 ^ 2 + w₁ 1 ^ 2)).mul
              ((MvPolynomial.isWeightedHomogeneous_X ℂ weights123 0).pow 2))
    have hF2 : (X 2 - C (w₁ 0 ^ 3 - 3 * w₁ 0 * w₁ 1 ^ 2) * X 0 ^ 3 :
        MvPolynomial (Fin 3) ℂ).IsWeightedHomogeneous weights123 3 :=
      MvPolynomial.IsWeightedHomogeneous.sub
        (by simpa only [weights123_two] using MvPolynomial.isWeightedHomogeneous_X ℂ weights123 2)
        (by
          simpa only [zero_add, smul_eq_mul, weights123_zero, mul_one] using
            (MvPolynomial.isWeightedHomogeneous_C weights123
              (w₁ 0 ^ 3 - 3 * w₁ 0 * w₁ 1 ^ 2)).mul
              ((MvPolynomial.isWeightedHomogeneous_X ℂ weights123 0).pow 3))
    have hm1 : (X 1 - C (w₁ 0 ^ 2 + w₁ 1 ^ 2) * X 0 ^ 2 : MvPolynomial (Fin 3) ℂ) ∈
        (MvPolynomial.homogEvalIdeal ![w₂ 0, w₂ 1, 1]).comap invariantGradedRingHom := by
      rw [← h, mem_comap_invariantGradedRingHom_homogEvalIdeal_iff_of_isWeightedHomogeneous _ hF1]
      simp [orbitPointInP123_def]
    have hm2 : (X 2 - C (w₁ 0 ^ 3 - 3 * w₁ 0 * w₁ 1 ^ 2) * X 0 ^ 3 : MvPolynomial (Fin 3) ℂ) ∈
        (MvPolynomial.homogEvalIdeal ![w₂ 0, w₂ 1, 1]).comap invariantGradedRingHom := by
      rw [← h, mem_comap_invariantGradedRingHom_homogEvalIdeal_iff_of_isWeightedHomogeneous _ hF2]
      simp [orbitPointInP123_def]
    rw [mem_comap_invariantGradedRingHom_homogEvalIdeal_iff_of_isWeightedHomogeneous _ hF1] at hm1
    rw [mem_comap_invariantGradedRingHom_homogEvalIdeal_iff_of_isWeightedHomogeneous _ hF2] at hm2
    simp only [map_sub, map_mul, map_pow, eval_X, eval_C, orbitPointInP123_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
      sub_eq_zero] at hm1 hm2
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [orbitPointInP123_def, hm1, hm2]
  · intro h; ext F
    change invariantWeightedHom F ∈ MvPolynomial.homogEvalIdeal ![w₁ 0, w₁ 1, 1] ↔
      invariantWeightedHom F ∈ MvPolynomial.homogEvalIdeal ![w₂ 0, w₂ 1, 1]
    simp only [MvPolynomial.mem_homogEvalIdeal_iff, homogeneousComponent_invariantWeightedHom,
      eval_invariantWeightedHom_affine, h]

end Papers.arxiv_2510_17029

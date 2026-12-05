module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham,
   and Nguyen D. Phuong, "On a theorem of Mattila in the p-adic setting", arXiv:2502.05818
   (2025-02-09), https://arxiv.org/abs/2502.05818. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05818/README.md.
-/

public import PaperLib.NumberTheory.Padics.PadicCircle.Extension
public import PaperLib.NumberTheory.Padics.PadicCircle.Hensel
public import PaperLib.NumberTheory.Padics.PadicCircle.Orbit

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Normalized Discrete Fourier Analysis, Orbits, and Extension Bridges (`arXiv:2502.05818`)

This module develops the Section 2 and Appendix discrete Fourier, group-order, Hensel-lifting,
orbit-stabilizer, and discrete $L^2$--$L^4$ circle extension preliminaries for
B. Xue, T. Pham, L. Q. Hung, L. Q. Ham, and N. D. Phuong,
*On a theorem of Mattila in the p-adic setting* (`arXiv:2502.05818`), directly on top of
`PaperLib.NumberTheory.PadicCircle` and `PaperLib.Analysis.Fourier.DiscreteTorus`.

## Main declarations

- `ZMod.setIndicatorC`, `ZMod.setIndicatorC_def`, `ZMod.setIndicatorC_apply`:
  complex-valued characteristic function of a `Finset` in $(\mathbb{Z}/p^r\mathbb{Z})^2$.
- `ZMod.dftNorm`, `ZMod.dftNorm_def`, `ZMod.dftNorm_apply`, `ZMod.dftNorm_apply_exp`:
  paper-normalized discrete Fourier transform $\widehat{f}(\mathbf{m}) = p^{-2r} \sum_{\mathbf{x}}
  \chi_r(-\mathbf{m}\cdot\mathbf{x}) f(\mathbf{x})$ via `ZMod.piDFT`.
- `ZMod.sum_piAddChar_eq_ite_finTwo`, `ZMod.fourier_inversion_dftNorm`,
  `ZMod.plancherel_dftNorm`, `ZMod.plancherel_dftNorm_setIndicatorC`:
  character orthogonality, Fourier inversion, and Plancherel identities on
  $(\mathbb{Z}/p^r\mathbb{Z})^2$.
- `ZMod.hensel_lift_bound_and_full_rank`, `ZMod.card_so2_of_mod_four_eq_one`,
  `ZMod.so2_stabilizer_and_orbit_of_mod_four_eq_three`,
  `ZMod.so2_stabilizer_and_orbit_of_mod_four_eq_one`:
  Section 2 and Appendix bridges to multivariate Hensel lifting, $|\mathrm{SO}_2|$, stabilizers,
  and orbits.
- `ZMod.sum_norm_orbitSurfaceExt_pow_four_indicator_eq`,
  `ZMod.isUnit_sqNorm_primPart_iff_castHom_ne_zero`, `ZMod.extension_mod_four_eq_three`,
  `ZMod.extension_mod_four_eq_one_nonisotropic`, `ZMod.extension_mod_four_eq_one_isotropic`:
  fourth-moment energy identity and discrete $L^2$--$L^4$ extension estimates.
- `ZMod.erratum_energy4_zero_shift_counterexample`, `ZMod.energy4_repaired`:
  compiling counterexample for the omitted $\mathbf{z} \neq \mathbf{0}$ hypothesis in Appendix
  Lemma `energy4` together with its repaired `z ≠ 0` energy bounds.

## Source correspondence

- `arXiv:2502.05818`, Section 2 & Appendix:
  - Fourier transform & properties (Section 2, lines 320–345): `ZMod.dftNorm`,
    `ZMod.sum_piAddChar_eq_ite_finTwo`, `ZMod.fourier_inversion_dftNorm`,
    `ZMod.plancherel_dftNorm`, `ZMod.plancherel_dftNorm_setIndicatorC`.
  - `\label{lem_staborb}` (Section 2, lines 306–312):
    `ZMod.so2_stabilizer_and_orbit_of_mod_four_eq_three`.
  - `\label{lem_staborb1}` (Section 2, lines 313–318; Appendix proof lines 917–988):
    `ZMod.so2_stabilizer_and_orbit_of_mod_four_eq_one`.
  - `\label{restriction3}` (Section 2, lines 369–375): `ZMod.extension_mod_four_eq_three`.
  - `\label{restriction6}` (Section 2, lines 379–396; Appendix proof lines 1115–1164):
    `ZMod.extension_mod_four_eq_one_nonisotropic`, `ZMod.extension_mod_four_eq_one_isotropic`.
  - `\label{lem_Hensel}` (Appendix, lines 866–888): `ZMod.hensel_lift_bound_and_full_rank`.
  - `\label{lem_car_Gr1}` (Appendix, lines 891–893): `ZMod.card_so2_of_mod_four_eq_one`.
  - `\label{energy4}` (Appendix, lines 993–1000): `ZMod.energy4_repaired` and
    `ZMod.erratum_energy4_zero_shift_counterexample`.

## Formalization Notes

Appendix Lemma `energy4` omits the nonzero-shift hypothesis $\mathbf{z} \neq \mathbf{0}$ in
the non-isotropic bound $\ll p^{r - v_{\mathbf{m}} - 1}$; at $\mathbf{z} = \mathbf{0}$ with
$r = 1$ and $\mathbf{m} = (1, 1)$, the LHS equals $p - 1$ while $p^{r - v_{\mathbf{m}} - 1} = 1$
(`ZMod.erratum_energy4_zero_shift_counterexample`). Under $\mathbf{z} \neq \mathbf{0}$, both bounds
hold unconditionally (`ZMod.energy4_repaired`).
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace ZMod

open PaperLib.ZMod

section SetIndicators

/-- The complex-valued characteristic function of a finite subset
$A \subseteq (\mathbb{Z}/p^r\mathbb{Z})^2$. -/
def setIndicatorC {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r)))
    (x : Fin 2 → ZMod (p ^ r)) : ℂ :=
  if x ∈ A then 1 else 0

/-- Definitional expansion of `ZMod.setIndicatorC`. -/
lemma setIndicatorC_def {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r))) :
    setIndicatorC A = fun x ↦ if x ∈ A then (1 : ℂ) else 0 := rfl

/-- Evaluation formula for `ZMod.setIndicatorC`. -/
@[simp, grind =]
theorem setIndicatorC_apply {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r)))
    (x : Fin 2 → ZMod (p ^ r)) :
    setIndicatorC A x = if x ∈ A then 1 else 0 := rfl

/-- Complex conjugation leaves `ZMod.setIndicatorC` invariant. -/
theorem star_setIndicatorC {p r : ℕ} (A : Finset (Fin 2 → ZMod (p ^ r)))
    (x : Fin 2 → ZMod (p ^ r)) :
    star (setIndicatorC A x) = setIndicatorC A x := by
  rw [setIndicatorC_apply]
  split_ifs <;> simp

/-- Squared norm of `ZMod.setIndicatorC` sums to the cardinality of $A$. -/
theorem sum_norm_setIndicatorC_sq {p r : ℕ} [NeZero p]
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ x : Fin 2 → ZMod (p ^ r), ‖setIndicatorC A x‖ ^ 2 = (A.card : ℝ) := by
  have hterm : ∀ x : Fin 2 → ZMod (p ^ r),
      ‖setIndicatorC A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := fun x ↦ by
    rw [setIndicatorC_apply]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

end SetIndicators

section NormalizedFourier

/-- The paper-normalized discrete Fourier transform on $(\mathbb{Z}/p^r\mathbb{Z})^2$,
$\widehat{f}(\mathbf{m}) = p^{-2r} \sum_{\mathbf{x} \in (\mathbb{Z}/p^r\mathbb{Z})^2}
\chi_r(-\mathbf{m}\cdot\mathbf{x}) f(\mathbf{x})$. -/
noncomputable def dftNorm (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ)
    (m : Fin 2 → ZMod (p ^ r)) : ℂ :=
  ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * piDFT f m

/-- Definitional expansion of `ZMod.dftNorm`. -/
lemma dftNorm_def (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    dftNorm p r f = fun m ↦ ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * piDFT f m := rfl

/-- Pointwise evaluation formula for `ZMod.dftNorm`. -/
@[simp, grind =]
theorem dftNorm_apply (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ)
    (m : Fin 2 → ZMod (p ^ r)) :
    dftNorm p r f m =
      ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
        ∑ x : Fin 2 → ZMod (p ^ r), star (piAddChar (p ^ r) m x) * f x := by
  rw [dftNorm_def]
  dsimp only
  rw [piDFT_apply]

/-- Explicit complex exponential sum formula for `ZMod.dftNorm`. -/
theorem dftNorm_apply_exp (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ)
    (m : Fin 2 → ZMod (p ^ r)) :
    dftNorm p r f m =
      ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ *
        ∑ x : Fin 2 → ZMod (p ^ r),
          f x * Complex.exp (-2 * Real.pi * Complex.I *
            ((∑ i : Fin 2, (m i).val * (x i).val : ℕ) : ℂ) / ((p ^ r : ℕ) : ℂ)) := by
  rw [dftNorm_def]
  dsimp only
  rw [piDFT_apply_exp]

/-- `ZMod.dftNorm` maps the zero function to zero. -/
@[simp]
theorem dftNorm_zero (p r : ℕ) [NeZero p] :
    dftNorm p r 0 = 0 := by
  ext m
  simp [dftNorm_apply]

/-- Conjugate symmetry of `ZMod.dftNorm` for `Finset` indicator functions:
$\widehat{E}(-\mathbf{m}) = \overline{\widehat{E}(\mathbf{m})}$. -/
theorem dftNorm_neg_setIndicatorC (p r : ℕ) [NeZero p]
    (E : Finset (Fin 2 → ZMod (p ^ r))) (m : Fin 2 → ZMod (p ^ r)) :
    dftNorm p r (setIndicatorC E) (-m) = star (dftNorm p r (setIndicatorC E) m) := by
  rw [dftNorm_apply, dftNorm_apply, star_mul, star_inv₀, star_natCast, star_sum]
  conv_rhs => rw [mul_comm]
  refine congrArg (((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [star_piAddChar, neg_neg, star_mul, star_star, star_setIndicatorC, mul_comm]

/-- Conjugate character-sum identity for `ZMod.dftNorm` of any `Finset` indicator function:
$\overline{\widehat{E}(\mathbf{m})} = p^{-2r} \sum_{\mathbf{y} \in E}
\chi_r(\mathbf{m} \cdot \mathbf{y})$. -/
theorem star_dftNorm_setIndicatorC (p r : ℕ) [NeZero p]
    (E : Finset (Fin 2 → ZMod (p ^ r))) (m : Fin 2 → ZMod (p ^ r)) :
    star (dftNorm p r (setIndicatorC E) m) =
      ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * ∑ y ∈ E, piAddChar (p ^ r) y m := by
  rw [dftNorm_apply, star_mul, star_inv₀, star_natCast, star_sum, mul_comm]
  refine congrArg (((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * ·) ?_
  have hterm : ∀ x : Fin 2 → ZMod (p ^ r),
      star (star (piAddChar (p ^ r) m x) * setIndicatorC E x) =
        if x ∈ E then piAddChar (p ^ r) x m else 0 := fun x ↦ by
    rw [star_mul, star_star, star_setIndicatorC, setIndicatorC_apply, piAddChar_symm]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Evaluation of `ZMod.dftNorm p r (setIndicatorC E) 0 = (E.card : ℂ) / (p ^ (2 * r) : ℂ)`. -/
theorem dftNorm_setIndicatorC_zero (p r : ℕ) [NeZero p]
    (E : Finset (Fin 2 → ZMod (p ^ r))) :
    dftNorm p r (setIndicatorC E) 0 = ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * (E.card : ℂ) := by
  rw [dftNorm_apply]
  refine congrArg (((p ^ (2 * r) : ℕ) : ℂ)⁻¹ * ·) ?_
  have hterm : ∀ x : Fin 2 → ZMod (p ^ r),
      star (piAddChar (p ^ r) 0 x) * setIndicatorC E x = if x ∈ E then (1 : ℂ) else 0 :=
    fun x ↦ by
      rw [piAddChar_zero_left, AddChar.zero_apply, star_one, one_mul, setIndicatorC_apply]
  simp only [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Character orthogonality on $(\mathbb{Z}/p^r\mathbb{Z})^2$** (Section 2, lines 331–338). -/
theorem sum_piAddChar_eq_ite_finTwo (p r : ℕ) [NeZero p] (β : Fin 2 → ZMod (p ^ r)) :
    ∑ α : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) β α =
      if β = 0 then ((p ^ (2 * r) : ℕ) : ℂ) else 0 := by
  have hsum : ∑ α : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) β α =
      ∑ ψ : AddChar (Fin 2 → ZMod (p ^ r)) ℂ, ψ β :=
    Fintype.sum_equiv (piAddCharEquiv (Fin 2) (p ^ r)).toEquiv _ _ fun α ↦ by
      change piAddChar (p ^ r) β α = (piAddCharEquiv (Fin 2) (p ^ r) α) β
      rw [piAddCharEquiv_apply, piAddChar_symm]
  rw [hsum, AddChar.sum_apply_eq_ite β, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- **Fourier inversion formula on $(\mathbb{Z}/p^r\mathbb{Z})^2$** (Section 2, lines 339–340). -/
theorem fourier_inversion_dftNorm (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ)
    (x : Fin 2 → ZMod (p ^ r)) :
    f x = ∑ m : Fin 2 → ZMod (p ^ r), dftNorm p r f m * piAddChar (p ^ r) m x := by
  have hinv := congrFun (piIDFT_piDFT (ι := Fin 2) (N := p ^ r) f) x
  rw [piIDFT_apply_sum] at hinv
  have hpow : (((p ^ r : ℕ) : ℂ) ^ Fintype.card (Fin 2))⁻¹ = ((p ^ (2 * r) : ℕ) : ℂ)⁻¹ := by
    rw [Fintype.card_fin, ← Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hpow, Finset.mul_sum] at hinv
  refine hinv.symm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [dftNorm_def]
  dsimp only
  rw [piAddChar_symm]
  ring

/-- **Plancherel identity for `ZMod.dftNorm`** (Section 2, lines 341–342). -/
theorem plancherel_dftNorm (p r : ℕ) [NeZero p] (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ m : Fin 2 → ZMod (p ^ r), ‖dftNorm p r f m‖ ^ 2 =
      ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * ∑ x : Fin 2 → ZMod (p ^ r), ‖f x‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p ^ (2 * r) : ℕ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos p) _)
  have hp_ne : ((p ^ (2 * r) : ℕ) : ℝ) ≠ 0 := hp_pos.ne'
  let F : EuclideanSpace ℂ (Fin 2 → ZMod (p ^ r)) := WithLp.toLp 2 f
  have hplan := sum_norm_piDFT_sq_eq F
  rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq F] at hplan
  have hpow : ((p ^ r : ℕ) : ℝ) ^ 2 = ((p ^ (2 * r) : ℕ) : ℝ) := by
    rw [← Nat.cast_pow, ← pow_mul, mul_comm]
  have hF_coe : (⇑F : (Fin 2 → ZMod (p ^ r)) → ℂ) = f := rfl
  simp only [hF_coe, hpow] at hplan
  have hsum : ∑ m : Fin 2 → ZMod (p ^ r), ‖dftNorm p r f m‖ ^ 2 =
      (((p ^ (2 * r) : ℕ) : ℝ) ^ 2)⁻¹ * ∑ m : Fin 2 → ZMod (p ^ r), ‖piDFT f m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dftNorm_def]
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hsum, hplan, ← mul_assoc]
  congr 1
  field_simp [hp_ne]

/-- **Plancherel identity for `Finset` indicator functions**:
$\sum_{\mathbf{m}} |\widehat{A}(\mathbf{m})|^2 = p^{-2r} |A|$. -/
theorem plancherel_dftNorm_setIndicatorC (p r : ℕ) [NeZero p]
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ m : Fin 2 → ZMod (p ^ r), ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 =
      ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ * (A.card : ℝ) := by
  rw [plancherel_dftNorm, sum_norm_setIndicatorC_sq]

end NormalizedFourier

section LayerThreeBridges

/-- **Multivariate Hensel lifting modulo prime powers** (Appendix Lemma `lem_Hensel`,
lines 866–888): upper bound $p^{k(n - \mathrm{rank}(J_{\mathbf{G}}(\mathbf{y}) \bmod p))}$ and
exact equality $p^{k(n - m)}$ in the full-row-rank case (for all $k \ge 0$, in particular
$k \ge 1$). -/
theorem hensel_lift_bound_and_full_rank {m n p l k : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (G : Fin m → MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ)
    (hy : ∀ i : Fin m, (MvPolynomial.eval y (G i) : ZMod (p ^ l)) = 0) :
    (mvHenselLiftFinset p l k G y).card ≤ p ^ (k * (n - (mvJacobianMod p G y).rank)) ∧
      ((mvJacobianMod p G y).rank = m →
        (mvHenselLiftFinset p l k G y).card = p ^ (k * (n - m))) :=
  ⟨card_mvHenselLiftFinset_le hl G y hy, fun hrank ↦ card_mvHenselLiftFinset_eq hl G y hy hrank⟩

/-- **Order of $\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$ when $p \equiv 1 \pmod 4$** (Appendix
Lemma `lem_car_Gr1`, lines 891–893). -/
theorem card_so2_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hr : 1 ≤ r) :
    (Fintype.card (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))) : ℝ) =
      (p : ℝ) ^ r * (1 - (p : ℝ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [card_so2_prime_pow_of_mod_four_eq_one hp4 hr, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  field_simp [hp_ne]

/-- **Stabilizers and orbits for $p \equiv 3 \pmod 4$** (Section 2 Lemma `lem_staborb`,
lines 306–312). -/
theorem so2_stabilizer_and_orbit_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    so2Orbit p r x =
        (circleFinset p (r - vecPadicVal p r x) (sqNorm (primPart p r x))).image
          (primePowScaleVec p r (vecPadicVal p r x)) ∧
      #(so2Stabilizer p r x) = p ^ vecPadicVal p r x ∧
      (#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 + (p : ℝ)⁻¹) :=
  ⟨so2Orbit_eq_image_circleFinset hp4 hx,
   card_so2Stabilizer_eq (by omega) hx,
   card_so2Orbit_of_mod_four_eq_three_real hp4 hr hx⟩

/-- **Stabilizers and orbits for $p \equiv 1 \pmod 4$** (Section 2 Lemma `lem_staborb1`,
lines 313–318; Appendix proof lines 917–988). -/
theorem so2_stabilizer_and_orbit_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    so2Orbit p r x =
        (so2Orbit p (r - vecPadicVal p r x) (primPart p r x)).image
          (primePowScaleVec p r (vecPadicVal p r x)) ∧
      #(so2Stabilizer p r x) = p ^ vecPadicVal p r x ∧
      (#(so2Orbit p r x) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r x) * (1 - (p : ℝ)⁻¹) :=
  ⟨so2Orbit_eq_image_so2Orbit (by omega) hx,
   card_so2Stabilizer_eq (by omega) hx,
   card_so2Orbit_of_mod_four_eq_one_real hp4 hr hx⟩

/-- **Fourth-moment additive-quadruple identity on an orbit** (Section 2, lines 361–364). -/
theorem sum_norm_orbitSurfaceExt_pow_four_indicator_eq {p r : ℕ} [NeZero p]
    (m : Fin 2 → ZMod (p ^ r)) (A : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m (setIndicatorC A) y‖ ^ 4 =
      ((p ^ (2 * r) : ℝ) / (#(so2Orbit p r m) : ℝ) ^ 4) *
        (((so2Orbit p r m ×ˢ so2Orbit p r m) ×ˢ (so2Orbit p r m ×ˢ so2Orbit p r m)).filter
          fun q ↦ q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧
            q.1.1 - q.2.1 = q.1.2 - q.2.2).card := by
  rw [sum_norm_orbitSurfaceExt_pow_four_eq]
  congr 1
  have hsum : ∀ ζ : Fin 2 → ZMod (p ^ r),
      ‖∑ xy ∈ (so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = ζ,
        setIndicatorC A xy.1 * star (setIndicatorC A xy.2)‖ ^ 2 =
      ((((so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦
        xy.1 ∈ A ∧ xy.2 ∈ A ∧ xy.1 - xy.2 = ζ).card : ℝ)) ^ 2 := by
    intro ζ
    have hval : ∑ xy ∈ (so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = ζ,
          setIndicatorC A xy.1 * star (setIndicatorC A xy.2) =
        (((so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦
          xy.1 ∈ A ∧ xy.2 ∈ A ∧ xy.1 - xy.2 = ζ).card : ℂ) := by
      have hterm : ∀ xy : (Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r)),
          setIndicatorC A xy.1 * star (setIndicatorC A xy.2) =
            if xy.1 ∈ A ∧ xy.2 ∈ A then (1 : ℂ) else 0 := fun xy ↦ by
        rw [star_setIndicatorC, setIndicatorC_apply, setIndicatorC_apply]
        by_cases h1 : xy.1 ∈ A <;> by_cases h2 : xy.2 ∈ A <;> simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 2
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hval, Complex.norm_natCast]
  simp_rw [hsum]
  norm_cast
  let V := so2Orbit p r m
  let B := (V ×ˢ V).filter fun xy ↦ xy.1 ∈ A ∧ xy.2 ∈ A
  have hsq : ∑ ζ : Fin 2 → ZMod (p ^ r), (B.filter fun xy ↦ xy.1 - xy.2 = ζ).card ^ 2 =
      ((B ×ˢ B).filter fun q ↦ q.1.1 - q.1.2 = q.2.1 - q.2.2).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun q : ((Fin 2 → ZMod (p ^ r)) ×
        (Fin 2 → ZMod (p ^ r))) × ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))) ↦
        q.1.1 - q.1.2)
      (s := (B ×ˢ B).filter fun q ↦ q.1.1 - q.1.2 = q.2.1 - q.2.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [sq, ← Finset.card_product]
    refine (Finset.card_bij (fun pq _ ↦ pq)
      (fun pq hpq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
        exact ⟨⟨hpq.1.1.1, hpq.2⟩, ⟨hpq.1.1.2, by rw [← hpq.1.2, hpq.2]⟩⟩)
      (fun _ _ _ _ heq ↦ heq)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨q, ⟨⟨⟨hq.1.1, hq.2.1⟩, by rw [hq.1.2, hq.2.2]⟩, hq.1.2⟩, rfl⟩)).symm
  have hrel : ∀ ζ : Fin 2 → ZMod (p ^ r),
      (V ×ˢ V).filter (fun xy ↦ xy.1 ∈ A ∧ xy.2 ∈ A ∧ xy.1 - xy.2 = ζ) =
        B.filter fun xy ↦ xy.1 - xy.2 = ζ := fun ζ ↦ by
    ext xy; simp only [B, Finset.mem_filter, Finset.mem_product]; tauto
  have hrewrite : ∑ ζ : Fin 2 → ZMod (p ^ r),
      ((V ×ˢ V).filter fun xy ↦ xy.1 ∈ A ∧ xy.2 ∈ A ∧ xy.1 - xy.2 = ζ).card ^ 2 =
      ∑ ζ : Fin 2 → ZMod (p ^ r), (B.filter fun xy ↦ xy.1 - xy.2 = ζ).card ^ 2 :=
    Finset.sum_congr rfl fun ζ _ ↦ by rw [hrel ζ]
  rw [hrewrite, hsq]
  refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
    (fun q hq ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨⟨hq.1.1.1.1, hq.1.2.1.1⟩, ⟨hq.1.1.1.2, hq.1.2.1.2⟩⟩,
        hq.1.1.2.1, hq.1.2.2.1, hq.1.1.2.2, hq.1.2.2.2, ?_⟩
      linear_combination hq.2)
    (fun q₁ _ q₂ _ heq ↦ by
      have h11 : q₁.1.1 = q₂.1.1 := congrArg (fun x ↦ x.1.1) heq
      have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x ↦ x.2.1) heq
      have h21 : q₁.2.1 = q₂.2.1 := congrArg (fun x ↦ x.1.2) heq
      have h22 : q₁.2.2 = q₂.2.2 := congrArg (fun x ↦ x.2.2) heq
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22))
    (fun q hq ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)),
        ⟨⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2.1, hq.2.2.2.1⟩,
          ⟨⟨hq.1.1.2, hq.1.2.2⟩, hq.2.2.1, hq.2.2.2.2.1⟩⟩,
         by linear_combination hq.2.2.2.2.2⟩, rfl⟩)

/-- Modulo-$p$ nonvanishing characterization of `IsUnit (sqNorm (primPart p r m))`:
$\|\tilde{\mathbf{m}}\| \not\equiv 0 \pmod p$ holds if and only if `sqNorm (primPart p r m)` is
a unit in $\mathbb{Z}/p^{r - v_{\mathbf{m}}}\mathbb{Z}$. -/
theorem isUnit_sqNorm_primPart_iff_castHom_ne_zero {p r : ℕ} [Fact p.Prime]
    {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) :
    IsUnit (sqNorm (primPart p r m)) ↔
      ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt (vecPadicVal_lt_of_ne_zero hm)))
        (ZMod p) (sqNorm (primPart p r m)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hs1 : 1 ≤ r - vecPadicVal p r m := by
    have := vecPadicVal_lt_of_ne_zero hm
    omega
  rw [isUnit_iff_castHom_prime_pow hp hs1, isUnit_iff_ne_zero]

/-- **Discrete $L^2$--$L^4$ circle extension estimate for $p \equiv 3 \pmod 4$** (Section 2
Theorem `restriction3`, lines 369–375). -/
theorem extension_mod_four_eq_three {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ x : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f x‖ ^ 4) ≤
      Real.sqrt 3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 :=
  sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three hp4 hr hm f

/-- **Discrete $L^2$--$L^4$ circle extension estimate for $p \equiv 1 \pmod 4$, non-isotropic case**
(Section 2 Theorem `restriction6`, first inequality, lines 382–383). -/
theorem extension_mod_four_eq_one_nonisotropic {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (hsq : ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt (vecPadicVal_lt_of_ne_zero hm)))
      (ZMod p) (sqNorm (primPart p r m)) ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ x : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f x‖ ^ 4) ≤
      3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 :=
  sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_isUnit_sqNorm hp4 hr hm
    ((isUnit_sqNorm_primPart_iff_castHom_ne_zero hm).mpr hsq) f

/-- **Discrete $L^2$--$L^4$ circle extension estimate for $p \equiv 1 \pmod 4$, isotropic /
unconditional case** (Section 2 Theorem `restriction6`, second inequality, lines 391–392). -/
theorem extension_mod_four_eq_one_isotropic {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ x : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f x‖ ^ 4) ≤
      3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ)) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 :=
  sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_mod_four_eq_one hp4 hr hm f

/-- **Erratum counterexample for Appendix Lemma `energy4` (omitted $\mathbf{z} \neq \mathbf{0}$
hypothesis)**: for every constant $C \in \mathbb{R}$ (in particular every $C > 0$), there exist a
prime $p \equiv 1 \pmod 4$, $r = 1$, $\mathbf{m} = (1, 1)$ (whose coordinates are units modulo $p$
and satisfy $\|\tilde{\mathbf{m}}\| = 2 \not\equiv 0 \pmod p$), and $\mathbf{z} = \mathbf{0}$ such
that $E_1(\mathbf{m}, \mathbf{0}) = p - 1 > C \cdot p^{r - v_{\mathbf{m}} - 1} = C$. -/
theorem erratum_energy4_zero_shift_counterexample :
    ∀ C : ℝ, ∃ (p : ℕ) (_ : Fact p.Prime),
      p % 4 = 1 ∧ ∃ (m : Fin 2 → ZMod (p ^ 1)) (hm : m ≠ 0),
        (∀ i : Fin 2, IsUnit (primPart p 1 m i)) ∧
          ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt (vecPadicVal_lt_of_ne_zero hm)))
            (ZMod p) (sqNorm (primPart p 1 m)) ≠ 0 ∧
          C * (p : ℝ) ^ (1 - vecPadicVal p 1 m - 1) <
            (orbitDiffCount p 1 m 0 : ℝ) := by
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨p, hp_prime, hp_gt, hmod⟩ := Nat.exists_prime_gt_modEq_one (N + 4) (by decide : 4 ≠ 0)
  have hp4 : p % 4 = 1 := by simpa [Nat.ModEq] using hmod
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have h1_lt : 1 < p ^ 1 := by simpa using hp_prime.one_lt
  let _hnontriv : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr h1_lt.ne'
  let m : Fin 2 → ZMod (p ^ 1) := ![1, 1]
  have hm0 : m ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hv0 : vecPadicVal p 1 m = 0 := by
    have hval1 : (m 0).val = 1 := by
      have h1 : m 0 = ((1 : ℕ) : ZMod (p ^ 1)) := by simp [m]
      rw [h1, ZMod.val_natCast_of_lt h1_lt]
    exact (vecPadicVal_eq_zero_iff (p := p) (r := 1) Nat.one_pos m).mpr
      ⟨0, by rw [hval1]; exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hp_prime.one_lt⟩
  have hprim_one : ∀ i : Fin 2, primPart p 1 m i = 1 := fun i ↦ by
    rw [primPart_apply, hv0, pow_zero, Nat.div_one]
    have hmi : m i = 1 := by fin_cases i <;> rfl
    rw [hmi, ZMod.natCast_zmod_val]
  have hprim_unit : ∀ i : Fin 2, IsUnit (primPart p 1 m i) := fun i ↦ by
    rw [hprim_one i]; exact isUnit_one
  have hsq_ne : ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt
      (vecPadicVal_lt_of_ne_zero hm0))) (ZMod p) (sqNorm (primPart p 1 m)) ≠ 0 := by
    rw [sqNorm_apply, hprim_one 0, hprim_one 1, one_pow, map_add, map_one, one_add_one_eq_two]
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨p, hp_fact, hp4, m, hm0, hprim_unit, hsq_ne, ?_⟩
  have hdiff := @orbitDiffCount_zero_of_mod_four_eq_one p 1 hp_fact hp4 le_rfl m hm0
  rw [hv0, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul] at hdiff
  rw [hdiff, hv0, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
  have hNp : (N : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  exact hN.trans hNp

/-- **Repaired Appendix Lemma `energy4`** (lines 993–1000, with the required $\mathbf{z} \neq
\mathbf{0}$ hypothesis): for any prime $p \equiv 1 \pmod 4$, $r \ge 1$, nonzero $\mathbf{m}$ and
$\mathbf{z}$ in $(\mathbb{Z}/p^r\mathbb{Z})^2$, the orbit difference count satisfies
$E_r(\mathbf{m}, \mathbf{z}) \le 2 p^{r - v_{\mathbf{m}} - 1}$ when
$\|\tilde{\mathbf{m}}\| \not\equiv 0 \pmod p$, and $E_r(\mathbf{m}, \mathbf{z}) \le
p^{r - v_{\mathbf{m}}}$ unconditionally. -/
theorem energy4_repaired {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hr : 1 ≤ r)
    {m z : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) (hz : z ≠ 0) :
    (ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt (vecPadicVal_lt_of_ne_zero hm)))
        (ZMod p) (sqNorm (primPart p r m)) ≠ 0 →
      orbitDiffCount p r m z ≤ 2 * p ^ (r - vecPadicVal p r m - 1)) ∧
    orbitDiffCount p r m z ≤ p ^ (r - vecPadicVal p r m) :=
  ⟨fun hsq ↦ orbitDiffCount_le_two_mul_of_isUnit_sqNorm (by omega) hr hm hz
      ((isUnit_sqNorm_primPart_iff_castHom_ne_zero hm).mpr hsq),
   orbitDiffCount_le (by omega) hr hm hz⟩

end LayerThreeBridges

end ZMod

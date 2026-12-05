module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

/-!
# Characteristic Series, Formal Topological Genera, and Coprime-Ray Products

This module defines the characteristic power series, universal symmetric-function genera,
and coprime-ray analytic genera studied in *Some topological genera and Jacobi forms*
(`arXiv:2502.02432`):

1. **Characteristic power series and formal topological genera**: the analytic characteristic
   functions $Q_{\widehat{A}}(w) = \frac{\sqrt{w}/2}{\sinh(\sqrt{w}/2)}$ and
   $Q_L(w) = \frac{\sqrt{w}}{\tanh(\sqrt{w})}$ (regularized at $w = 0$ via `dslope`), their
   formal power series definitions in $\mathbb{Q}\llbracket X \rrbracket$, universal genera in
   `TauCeti.SymmetricFunction ℚ` and `MvPolynomial ℕ ℚ`, and power-sum / Bernoulli-modified
   partition coefficients $\beta_F(\lambda)$ and $\beta_F^\star(\lambda)$.
2. **Coprime-ray index sets and analytic genera**: the ray set
   $X_\tau(s) = \{((m\tau + n)^2 \lVert m\tau + n \rVert^s)^{-1} : \gcd(m, n) = 1\}$ on
   $\mathbb{H}$, its canonical bijection with positive half-lattice coprime pairs, and the
   analytic genera $\widehat{A}(X_\tau(s); t)$ and $L(X_\tau(s); t)$.

## Main declarations

* `Papers.arxiv_2502_02432.charSeriesAHat`, `Papers.arxiv_2502_02432.charSeriesL`,
  `Papers.arxiv_2502_02432.formalSinhSeries`, `Papers.arxiv_2502_02432.formalAHatSeries`,
  `Papers.arxiv_2502_02432.formalLSeries`: characteristic series of the $\widehat{A}$- and
  $L$-genera.
* `Papers.arxiv_2502_02432.formalGenusComponent`, `Papers.arxiv_2502_02432.formalGenusPoly`,
  `Papers.arxiv_2502_02432.aHatPoly`, `Papers.arxiv_2502_02432.lGenusPoly`,
  `Papers.arxiv_2502_02432.powerSumCoeff`,
  `Papers.arxiv_2502_02432.bernoulliModifiedCoeff`: formal genera in symmetric functions and
  Pontryagin variables, and their partition expansions.
* `Papers.arxiv_2502_02432.PosCoprime`, `Papers.arxiv_2502_02432.xRaySet`,
  `Papers.arxiv_2502_02432.posCoprimeEquivXRaySet`, `Papers.arxiv_2502_02432.aHatAnalytic`,
  `Papers.arxiv_2502_02432.lGenusAnalytic`: coprime-ray sets and analytic genera.

## Source correspondence

Corresponds to Section 1 (equations `(1.1)`–`(1.3)`, `(1.5)`–`(1.9)`, `(1.14)`, `(1.16)`) of
`GenusJacobi_Revision.tex`.

## Formalization notes

None (see `Papers.arxiv_2502_02432.ModularDefs` and `Papers.arxiv_2502_02432.Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2502_02432

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped Nat PowerSeries Real UpperHalfPlane

/-! ### 1. Characteristic Power Series and Analytic Characteristic Functions -/

noncomputable section CharacteristicSeries

/-- Analytic characteristic function $Q_{\widehat{A}}(w) = \frac{\sqrt{w}/2}{\sinh(\sqrt{w}/2)}$
of the $\widehat{A}$-genus on $\mathbb{C}$, regularized at $w = 0$ to $1$ via `dslope`. -/
def charSeriesAHat (w : ℂ) : ℂ :=
  (dslope Complex.sinh 0 (1 / 2 * Complex.sqrt w))⁻¹

/-- Definitional formula for `charSeriesAHat`. -/
theorem charSeriesAHat_def (w : ℂ) :
    charSeriesAHat w = (dslope Complex.sinh 0 (1 / 2 * Complex.sqrt w))⁻¹ := rfl

/-- Normalization $Q_{\widehat{A}}(0) = 1$. -/
@[simp, grind =]
theorem charSeriesAHat_zero : charSeriesAHat 0 = 1 := by
  simp [charSeriesAHat_def]

private lemma complex_sq_sqrt (w : ℂ) : w.sqrt ^ 2 = w := by
  rw [Complex.sqrt, ← Complex.cpow_nat_mul]
  norm_num

private lemma complex_sqrt_sq_eq_or_eq_neg (ζ : ℂ) :
    (ζ ^ 2).sqrt = ζ ∨ (ζ ^ 2).sqrt = -ζ :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (complex_sq_sqrt (ζ ^ 2))

private lemma dslope_sinh_zero_neg (u : ℂ) :
    dslope Complex.sinh 0 (-u) = dslope Complex.sinh 0 u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    rw [dslope_of_ne Complex.sinh hnu, dslope_of_ne Complex.sinh hu,
      slope_def_field, slope_def_field]
    simp [Complex.sinh_neg]

private lemma dslope_sinh_zero_sqrt_sq (ζ : ℂ) :
    dslope Complex.sinh 0 (Complex.sqrt (ζ ^ 2)) = dslope Complex.sinh 0 ζ := by
  rcases complex_sqrt_sq_eq_or_eq_neg ζ with h | h <;> rw [h]
  exact dslope_sinh_zero_neg ζ

/-- Branch-free evaluation
$Q_{\widehat{A}}(\zeta^2) = (\mathrm{dslope}\,\sinh\,0\,(\zeta/2))^{-1}$. -/
@[simp, grind =]
theorem charSeriesAHat_sq (ζ : ℂ) :
    charSeriesAHat (ζ ^ 2) = (dslope Complex.sinh 0 (1 / 2 * ζ))⁻¹ := by
  rw [charSeriesAHat_def]
  rcases complex_sqrt_sq_eq_or_eq_neg ζ with h | h
  · rw [h]
  · rw [h, mul_neg, dslope_sinh_zero_neg]

/-- Away from $w = 0$,
$Q_{\widehat{A}}(w) = \frac{\frac{1}{2}\sqrt{w}}{\sinh(\frac{1}{2}\sqrt{w})}$. -/
theorem charSeriesAHat_eq_div_sinh {w : ℂ} (hw : w ≠ 0) :
    charSeriesAHat w = (1 / 2 * Complex.sqrt w) / Complex.sinh (1 / 2 * Complex.sqrt w) := by
  have hsq : Complex.sqrt w ≠ 0 := fun h ↦
    hw (by have := complex_sq_sqrt w; rw [h] at this; simpa using this.symm)
  have hu : 1 / 2 * Complex.sqrt w ≠ 0 := mul_ne_zero (by norm_num) hsq
  rw [charSeriesAHat_def, dslope_of_ne Complex.sinh hu, slope_def_field,
    sub_zero, Complex.sinh_zero, sub_zero, inv_div]

/-- Analytic characteristic function $Q_L(w) = \frac{\sqrt{w}}{\tanh(\sqrt{w})}$ of Hirzebruch's
$L$-genus on $\mathbb{C}$, regularized at $w = 0$ to $1$ via `dslope`. -/
def charSeriesL (w : ℂ) : ℂ :=
  Complex.cosh (Complex.sqrt w) * (dslope Complex.sinh 0 (Complex.sqrt w))⁻¹

/-- Definitional formula for `charSeriesL`. -/
theorem charSeriesL_def (w : ℂ) :
    charSeriesL w =
      Complex.cosh (Complex.sqrt w) * (dslope Complex.sinh 0 (Complex.sqrt w))⁻¹ := rfl

/-- Normalization $Q_L(0) = 1$. -/
@[simp, grind =]
theorem charSeriesL_zero : charSeriesL 0 = 1 := by
  simp [charSeriesL_def]

/-- Branch-free evaluation $Q_L(\zeta^2) = \cosh(\zeta) (\mathrm{dslope}\,\sinh\,0\,\zeta)^{-1}$. -/
@[simp, grind =]
theorem charSeriesL_sq (ζ : ℂ) :
    charSeriesL (ζ ^ 2) = Complex.cosh ζ * (dslope Complex.sinh 0 ζ)⁻¹ := by
  rw [charSeriesL_def, dslope_sinh_zero_sqrt_sq]
  rcases complex_sqrt_sq_eq_or_eq_neg ζ with h | h
  · rw [h]
  · rw [h, Complex.cosh_neg]

/-- Away from $w = 0$, $Q_L(w) = \frac{\sqrt{w}}{\tanh(\sqrt{w})}$. -/
theorem charSeriesL_eq_div_tanh {w : ℂ} (hw : w ≠ 0) :
    charSeriesL w = Complex.sqrt w / Complex.tanh (Complex.sqrt w) := by
  have hsq : Complex.sqrt w ≠ 0 := fun h ↦
    hw (by have := complex_sq_sqrt w; rw [h] at this; simpa using this.symm)
  rw [charSeriesL_def, dslope_of_ne Complex.sinh hsq, slope_def_field,
    sub_zero, Complex.sinh_zero, sub_zero, Complex.tanh_eq_sinh_div_cosh]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Formal power series
$\frac{\sinh(\sqrt{X}/2)}{\sqrt{X}/2} = \sum_{n=0}^\infty \frac{X^n}{4^n (2n+1)!}$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
def formalSinhSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (1 : ℚ) / (4 ^ n * (2 * n + 1).factorial)

/-- Definitional formula for `formalSinhSeries`. -/
theorem formalSinhSeries_def :
    formalSinhSeries = PowerSeries.mk fun n ↦ (1 : ℚ) / (4 ^ n * (2 * n + 1).factorial) := rfl

/-- Coefficient extraction for `formalSinhSeries`. -/
@[simp, grind =]
theorem coeff_formalSinhSeries (n : ℕ) :
    PowerSeries.coeff n formalSinhSeries = (1 : ℚ) / (4 ^ n * (2 * n + 1).factorial) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `formalSinhSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_formalSinhSeries : PowerSeries.constantCoeff formalSinhSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalSinhSeries]
  norm_num

/-- Formal power series $\frac{\sinh(\sqrt{X})}{\sqrt{X}} = \sum_{n=0}^\infty \frac{X^n}{(2n+1)!}$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
def formalSinhOneSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (1 : ℚ) / (2 * n + 1).factorial

/-- Coefficient extraction for `formalSinhOneSeries`. -/
@[simp, grind =]
theorem coeff_formalSinhOneSeries (n : ℕ) :
    PowerSeries.coeff n formalSinhOneSeries = (1 : ℚ) / (2 * n + 1).factorial :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `formalSinhOneSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_formalSinhOneSeries : PowerSeries.constantCoeff formalSinhOneSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalSinhOneSeries]
  norm_num

/-- Formal power series $\cosh(\sqrt{X}) = \sum_{n=0}^\infty \frac{X^n}{(2n)!}$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
def formalCoshOneSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (1 : ℚ) / (2 * n).factorial

/-- Coefficient extraction for `formalCoshOneSeries`. -/
@[simp, grind =]
theorem coeff_formalCoshOneSeries (n : ℕ) :
    PowerSeries.coeff n formalCoshOneSeries = (1 : ℚ) / (2 * n).factorial :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `formalCoshOneSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_formalCoshOneSeries : PowerSeries.constantCoeff formalCoshOneSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalCoshOneSeries]
  norm_num

/-- `formalSinhSeries` is a unit in $\mathbb{Q}\llbracket X \rrbracket$ since its constant
coefficient is $1$. -/
theorem isUnit_formalSinhSeries : IsUnit formalSinhSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- `formalSinhOneSeries` is a unit in $\mathbb{Q}\llbracket X \rrbracket$ since its constant
coefficient is $1$. -/
theorem isUnit_formalSinhOneSeries : IsUnit formalSinhOneSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Formal characteristic power series
$Q_{\widehat{A}}(X) = \frac{\sqrt{X}/2}{\sinh(\sqrt{X}/2)}
= \bigl(\frac{\sinh(\sqrt{X}/2)}{\sqrt{X}/2}\bigr)^{-1}$
in $\mathbb{Q}\llbracket X \rrbracket$ (equation `(1.2)`). -/
def formalAHatSeries : ℚ⟦X⟧ :=
  Ring.inverse formalSinhSeries

/-- Definitional formula for `formalAHatSeries`. -/
theorem formalAHatSeries_def :
    formalAHatSeries = Ring.inverse formalSinhSeries := rfl

/-- Product identity $\frac{\sinh(\sqrt{X}/2)}{\sqrt{X}/2} \cdot Q_{\widehat{A}}(X) = 1$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem formalSinhSeries_mul_formalAHatSeries : formalSinhSeries * formalAHatSeries = 1 :=
  Ring.mul_inverse_cancel formalSinhSeries isUnit_formalSinhSeries

/-- Constant coefficient of `formalAHatSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_formalAHatSeries : PowerSeries.constantCoeff formalAHatSeries = 1 := by
  have h := congrArg PowerSeries.constantCoeff formalSinhSeries_mul_formalAHatSeries
  simpa [map_mul, constantCoeff_formalSinhSeries] using h

/-- Formal characteristic power series
$Q_L(X) = \frac{\sqrt{X}}{\tanh(\sqrt{X})}
= \cosh(\sqrt{X}) \cdot \bigl(\frac{\sinh(\sqrt{X})}{\sqrt{X}}\bigr)^{-1}$
in $\mathbb{Q}\llbracket X \rrbracket$ (equation `(1.7)`). -/
def formalLSeries : ℚ⟦X⟧ :=
  formalCoshOneSeries * Ring.inverse formalSinhOneSeries

/-- Definitional formula for `formalLSeries`. -/
theorem formalLSeries_def :
    formalLSeries = formalCoshOneSeries * Ring.inverse formalSinhOneSeries := rfl

/-- Product identity $\frac{\sinh(\sqrt{X})}{\sqrt{X}} \cdot Q_L(X) = \cosh(\sqrt{X})$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem formalSinhOneSeries_mul_formalLSeries :
    formalSinhOneSeries * formalLSeries = formalCoshOneSeries := by
  rw [formalLSeries_def, mul_left_comm,
    Ring.mul_inverse_cancel formalSinhOneSeries isUnit_formalSinhOneSeries, mul_one]

/-- Constant coefficient of `formalLSeries` is $1$. -/
@[simp, grind =]
theorem constantCoeff_formalLSeries : PowerSeries.constantCoeff formalLSeries = 1 := by
  have h := congrArg PowerSeries.constantCoeff formalSinhOneSeries_mul_formalLSeries
  simpa [map_mul, constantCoeff_formalSinhOneSeries, constantCoeff_formalCoshOneSeries] using h

end CharacteristicSeries

/-! ### 2. Formal Genera in Symmetric Functions and Partition Coefficients -/

noncomputable section FormalGenera

/-- Finite-variable formal genus product $\prod_{i : \mathrm{Fin}\,d} Q(X_i T)$ in
`(MvPolynomial (Fin d) ℚ)⟦X⟧`. -/
def genusProdSeries (Q : ℚ⟦X⟧) (d : ℕ) : (MvPolynomial (Fin d) ℚ)⟦X⟧ :=
  ∏ i : Fin d,
    PowerSeries.mk fun n ↦ MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n

/-- Definitional formula for `genusProdSeries`. -/
theorem genusProdSeries_def (Q : ℚ⟦X⟧) (d : ℕ) :
    genusProdSeries Q d =
      ∏ i : Fin d,
        PowerSeries.mk fun n ↦
          MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n := rfl

private lemma genusProd_finset_isHomogeneous (Q : ℚ⟦X⟧) (d : ℕ) (s : Finset (Fin d)) (k : ℕ) :
    (PowerSeries.coeff k
      (∏ i ∈ s, PowerSeries.mk fun n ↦
        MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n)).IsHomogeneous k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ k
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, PowerSeries.coeff_mk]
    convert ((MvPolynomial.isHomogeneous_C _ _).mul
      ((MvPolynomial.isHomogeneous_X _ _).pow p.1)).mul (ih p.2) using 2
    omega

private lemma genusProdCoeff_isSymmetric (Q : ℚ⟦X⟧) (d k : ℕ) :
    (PowerSeries.coeff k (genusProdSeries Q d)).IsSymmetric := by
  intro g
  rw [genusProdSeries_def, ← AlgHom.coe_toRingHom (MvPolynomial.rename g),
    ← PowerSeries.coeff_map, map_prod]
  congr 1
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (Equiv.prod_comp g fun i ↦
    PowerSeries.mk fun n ↦ MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X i) ^ n)
  refine PowerSeries.ext fun n ↦ ?_
  simp [PowerSeries.coeff_map, MvPolynomial.rename_X]

/-- Every coefficient `PowerSeries.coeff k (genusProdSeries Q d)` is a homogeneous symmetric
polynomial of degree `k` in `d` variables. -/
theorem genusProdCoeff_mem_symmHomog (Q : ℚ⟦X⟧) (d k : ℕ) :
    PowerSeries.coeff k (genusProdSeries Q d) ∈
      TauCeti.symmetricHomogeneousSubmodule (Fin d) ℚ k :=
  TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    ⟨genusProdCoeff_isSymmetric Q d k, genusProd_finset_isHomogeneous Q d Finset.univ k⟩

/-- The degree-$k$ homogeneous component of the formal genus associated with
$Q \in \mathbb{Q}\llbracket X \rrbracket$, represented as a compatible family of symmetric
polynomials in `TauCeti.stableSymmetricSubmodule ℚ k`. -/
def formalGenusComponent (Q : ℚ⟦X⟧) (k : ℕ) : TauCeti.stableSymmetricSubmodule ℚ k :=
  (TauCeti.stableSymmetricProjEquiv ℚ le_rfl).symm ⟨PowerSeries.coeff k (genusProdSeries Q k),
    genusProdCoeff_mem_symmHomog Q k k⟩

/-- Projection of `formalGenusComponent Q k` to `k` variables recovers the `k`-th coefficient of
`genusProdSeries Q k`. -/
@[simp, grind =]
theorem coe_stableSymmetricProj_formalGenusComponent_self (Q : ℚ⟦X⟧) (k : ℕ) :
    (TauCeti.stableSymmetricProj ℚ k k (formalGenusComponent Q k) : MvPolynomial (Fin k) ℚ) =
      PowerSeries.coeff k (genusProdSeries Q k) := by
  have h := congrArg Subtype.val
    ((TauCeti.stableSymmetricProjEquiv ℚ le_rfl).apply_symm_apply
      ⟨PowerSeries.coeff k (genusProdSeries Q k), genusProdCoeff_mem_symmHomog Q k k⟩)
  rw [TauCeti.stableSymmetricProjEquiv_apply] at h
  exact h

/-- When `PowerSeries.constantCoeff Q = 1`, projecting `formalGenusComponent Q k` to any finite
alphabet `Fin d` gives the `k`-th coefficient of `genusProdSeries Q d`. -/
theorem coe_stableSymmetricProj_formalGenusComponent (Q : ℚ⟦X⟧)
    (hQ : PowerSeries.constantCoeff Q = 1) (d k : ℕ) :
    (TauCeti.stableSymmetricProj ℚ k d (formalGenusComponent Q k) : MvPolynomial (Fin d) ℚ) =
      PowerSeries.coeff k (genusProdSeries Q d) := by
  let fam : ∀ e : ℕ, TauCeti.symmetricHomogeneousSubmodule (Fin e) ℚ k :=
    fun e ↦ ⟨PowerSeries.coeff k (genusProdSeries Q e), genusProdCoeff_mem_symmHomog Q e k⟩
  have hstab : fam ∈ TauCeti.stableSymmetricSubmodule ℚ k := by
    rw [TauCeti.mem_stableSymmetricSubmodule]
    intro e
    set evalE : MvPolynomial (Fin (e + 1)) ℚ →+* MvPolynomial (Fin e) ℚ :=
      (MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin e → MvPolynomial (Fin e) ℚ) 0)).toRingHom
    have hcoeff :
        MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin e → MvPolynomial (Fin e) ℚ) 0)
          (PowerSeries.coeff k (genusProdSeries Q (e + 1))) =
        PowerSeries.coeff k ((genusProdSeries Q (e + 1)).map evalE) :=
      (PowerSeries.coeff_map evalE k (genusProdSeries Q (e + 1))).symm
    have hlast :
        (PowerSeries.mk fun n ↦
          MvPolynomial.C (PowerSeries.coeff n Q) *
            (MvPolynomial.X (Fin.last e) : MvPolynomial (Fin (e + 1)) ℚ) ^ n).map evalE = 1 := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      cases n with
      | zero =>
        simp [evalE, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ]
      | succ m =>
        simp [evalE, pow_succ, Fin.snoc_last]
    have hcast : ∀ j : Fin e,
        (PowerSeries.mk fun n ↦
          MvPolynomial.C (PowerSeries.coeff n Q) *
            (MvPolynomial.X (Fin.castSucc j) : MvPolynomial (Fin (e + 1)) ℚ) ^ n).map evalE =
        PowerSeries.mk fun n ↦
          MvPolynomial.C (PowerSeries.coeff n Q) * (MvPolynomial.X j) ^ n := by
      intro j
      refine PowerSeries.ext fun n ↦ ?_
      simp [evalE, PowerSeries.coeff_map, Fin.snoc_castSucc]
    change MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin e → MvPolynomial (Fin e) ℚ) 0)
        (PowerSeries.coeff k (genusProdSeries Q (e + 1))) =
      PowerSeries.coeff k (genusProdSeries Q e)
    rw [hcoeff, genusProdSeries_def, genusProdSeries_def, Fin.prod_univ_castSucc,
      map_mul, map_prod, hlast, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hcast j
  have heq : (⟨fam, hstab⟩ : TauCeti.stableSymmetricSubmodule ℚ k) = formalGenusComponent Q k := by
    refine TauCeti.stableSymmetricProj_injective le_rfl (Subtype.ext ?_)
    rw [TauCeti.stableSymmetricProj_mk, coe_stableSymmetricProj_formalGenusComponent_self]
  rw [← heq, TauCeti.stableSymmetricProj_mk]

/-- Universal Pontryagin-variable polynomial
$b_k(F; p_1, p_2, \dots) \in \mathbb{Q}[p_1, p_2, \dots]$ of a formal genus
$Q \in \mathbb{Q}\llbracket X \rrbracket$, where `MvPolynomial.X r` stands for $p_{r+1}$. -/
def formalGenusPoly (Q : ℚ⟦X⟧) (k : ℕ) : MvPolynomial ℕ ℚ :=
  (TauCeti.SymmetricFunction.esymmAlgEquiv ℚ).symm (DirectSum.of _ k (formalGenusComponent Q k))

/-- Definitional formula for `formalGenusPoly`. -/
theorem formalGenusPoly_def (Q : ℚ⟦X⟧) (k : ℕ) :
    formalGenusPoly Q k =
      (TauCeti.SymmetricFunction.esymmAlgEquiv ℚ).symm
        (DirectSum.of _ k (formalGenusComponent Q k)) := rfl

/-- Universal polynomial $\widehat{A}_k(p_1, p_2, \dots) \in \mathbb{Q}[p_1, p_2, \dots]$ of the
$\widehat{A}$-genus, where `MvPolynomial.X r` represents $p_{r+1}$. -/
def aHatPoly (k : ℕ) : MvPolynomial ℕ ℚ :=
  formalGenusPoly formalAHatSeries k

/-- Definitional formula for `aHatPoly`. -/
theorem aHatPoly_def (k : ℕ) : aHatPoly k = formalGenusPoly formalAHatSeries k := rfl

/-- Universal polynomial $L_k(p_1, p_2, \dots) \in \mathbb{Q}[p_1, p_2, \dots]$ of Hirzebruch's
$L$-genus, where `MvPolynomial.X r` represents $p_{r+1}$. -/
def lGenusPoly (k : ℕ) : MvPolynomial ℕ ℚ :=
  formalGenusPoly formalLSeries k

/-- Definitional formula for `lGenusPoly`. -/
theorem lGenusPoly_def (k : ℕ) : lGenusPoly k = formalGenusPoly formalLSeries k := rfl

/-- Power-sum coefficient $\beta_F(\lambda) \in \mathbb{Q}$ in the expansion
$b_k(F) = \sum_{\lambda \vdash k} \beta_F(\lambda) s_\lambda$ (unnumbered display at line 408,
before equation `(1.15)`). -/
def powerSumCoeff (Q : ℚ⟦X⟧) {k : ℕ} (μ : k.Partition) : ℚ :=
  (TauCeti.psumPartBasis (Fin k) ℚ (by simp)).repr
    (TauCeti.stableSymmetricProj ℚ k k (formalGenusComponent Q k)) μ

/-- Definitional formula for `powerSumCoeff`. -/
theorem powerSumCoeff_def (Q : ℚ⟦X⟧) {k : ℕ} (μ : k.Partition) :
    powerSumCoeff Q μ =
      (TauCeti.psumPartBasis (Fin k) ℚ (by simp)).repr
        (TauCeti.stableSymmetricProj ℚ k k (formalGenusComponent Q k)) μ := rfl

/-- Expansion of `PowerSeries.coeff k (genusProdSeries Q k)` in the `MvPolynomial.psumPart`
basis. -/
theorem coeff_genusProdSeries_eq_sum_powerSumCoeff (Q : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (genusProdSeries Q k) =
      ∑ μ : k.Partition, powerSumCoeff Q μ • MvPolynomial.psumPart (Fin k) ℚ μ := by
  have hsum := (TauCeti.psumPartBasis (Fin k) ℚ (by simp)).sum_repr
    (TauCeti.stableSymmetricProj ℚ k k (formalGenusComponent Q k))
  have hval := congrArg Subtype.val hsum
  rw [coe_stableSymmetricProj_formalGenusComponent_self] at hval
  rw [← hval, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Submodule.coe_smul, TauCeti.coe_psumPartBasis, powerSumCoeff_def]

/-- Uniqueness of power-sum expansion coefficients in `k` variables by linear independence of
`MvPolynomial.psumPart (Fin k) ℚ`. -/
theorem powerSumCoeff_eq_of_coeff_eq (Q : ℚ⟦X⟧) (k : ℕ) (c : k.Partition → ℚ)
    (hc : PowerSeries.coeff k (genusProdSeries Q k) =
      ∑ μ : k.Partition, c μ • MvPolynomial.psumPart (Fin k) ℚ μ) (μ : k.Partition) :
    powerSumCoeff Q μ = c μ := by
  have heq : ∑ ν : k.Partition, powerSumCoeff Q ν • MvPolynomial.psumPart (Fin k) ℚ ν =
      ∑ ν : k.Partition, c ν • MvPolynomial.psumPart (Fin k) ℚ ν :=
    (coeff_genusProdSeries_eq_sum_powerSumCoeff Q k).symm.trans hc
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_psumPart (Fin k) ℚ (by simp))
    (fun ν ↦ powerSumCoeff Q ν - c ν)
    (by simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]) μ)

/-- Bernoulli-modified partition coefficient
$\beta_F^\star(\lambda) := \beta_F(\lambda) \prod_{j=1}^k \left(\frac{2j}{B_{2j}}\right)^{m_j}$
(equation `(1.16)`). -/
def bernoulliModifiedCoeff (Q : ℚ⟦X⟧) {k : ℕ} (μ : k.Partition) : ℚ :=
  powerSumCoeff Q μ *
    ∏ j ∈ Finset.Icc 1 k, ((2 * (j : ℚ)) / bernoulli (2 * j)) ^ TauCeti.partMultiplicity μ j

/-- Definitional formula for `bernoulliModifiedCoeff`. -/
theorem bernoulliModifiedCoeff_def (Q : ℚ⟦X⟧) {k : ℕ} (μ : k.Partition) :
    bernoulliModifiedCoeff Q μ =
      powerSumCoeff Q μ *
        ∏ j ∈ Finset.Icc 1 k,
          ((2 * (j : ℚ)) / bernoulli (2 * j)) ^ TauCeti.partMultiplicity μ j := rfl

end FormalGenera

/-! ### 3. Coprime-Ray Index Sets and Analytic Genera -/

noncomputable section AnalyticGenera

/-- Strict positive half-plane predicate $\mathrm{Im}(w) > 0 \lor (\mathrm{Im}(w) = 0 \land
\mathrm{Re}(w) > 0)$ selecting one representative from each antipodal pair $\{w, -w\} \subset
\mathbb{C} \setminus \{0\}$ (matching equation `(2.2)`). -/
def IsPosHalfPlane (w : ℂ) : Prop :=
  0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)

/-- Definitional unfolding of `IsPosHalfPlane`. -/
theorem isPosHalfPlane_iff (w : ℂ) :
    IsPosHalfPlane w ↔ 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re) := Iff.rfl

/-- Zero does not lie in the strict positive half-plane. -/
theorem not_isPosHalfPlane_zero : ¬ IsPosHalfPlane 0 := by
  simp [IsPosHalfPlane]

/-- Every point in the strict positive half-plane is nonzero. -/
theorem IsPosHalfPlane.ne_zero {w : ℂ} (hw : IsPosHalfPlane w) : w ≠ 0 := by
  intro h0
  exact not_isPosHalfPlane_zero (h0 ▸ hw)

/-- Antipodal exclusion: if $w$ lies in the strict positive half-plane, then $-w$ does not. -/
theorem IsPosHalfPlane.not_neg {w : ℂ} (hw : IsPosHalfPlane w) : ¬ IsPosHalfPlane (-w) := by
  rcases hw with him | ⟨him, hre⟩
  · rintro (h | ⟨h, _⟩) <;> simp at h <;> linarith
  · rintro (h | ⟨_, h⟩) <;> simp at h <;> linarith

/-- Every nonzero complex number satisfies `IsPosHalfPlane w` or `IsPosHalfPlane (-w)`. -/
theorem isPosHalfPlane_or_neg {w : ℂ} (hw : w ≠ 0) :
    IsPosHalfPlane w ∨ IsPosHalfPlane (-w) := by
  rcases lt_trichotomy 0 w.im with him | him | him
  · exact Or.inl (Or.inl him)
  · rcases lt_trichotomy 0 w.re with hre | hre | hre
    · exact Or.inl (Or.inr ⟨him.symm, hre⟩)
    · exfalso
      exact hw (Complex.ext hre.symm him.symm)
    · exact Or.inr (Or.inr ⟨by simp [him.symm], by simp; linarith⟩)
  · exact Or.inr (Or.inl (by simp; linarith))

/-- Positive real scaling preserves `IsPosHalfPlane`. -/
theorem isPosHalfPlane_pos_mul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    IsPosHalfPlane ((r : ℂ) * w) ↔ IsPosHalfPlane w := by
  simp only [IsPosHalfPlane, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.mul_re, sub_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hr.ne', pos_of_mul_pos_right h2 hr.le⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (mul_pos hr h)
    · exact Or.inr ⟨by rw [h1, mul_zero], mul_pos hr h2⟩

/-- Injectivity of squaring on `IsPosHalfPlane`. -/
theorem eq_of_sq_eq_of_isPosHalfPlane {u v : ℂ} (hu : IsPosHalfPlane u) (hv : IsPosHalfPlane v)
    (hsq : u ^ 2 = v ^ 2) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    exact hv.not_neg (h ▸ hu)

/-- Positive half-lattice coprime integer pairs $(m, n) \in \mathbb{Z}^2$ with $\gcd(m, n) = 1$
and $m\tau + n \in \mathbb{C}^+$ (representing $\mathbb{Z}^2 / (\pm 1)$). -/
abbrev PosCoprime (τ : ℍ) : Type :=
  {p : ℤ × ℤ // p.1.gcd p.2 = 1 ∧ IsPosHalfPlane ((p.1 : ℂ) * (τ : ℂ) + p.2)}

/-- Every positive half-lattice coprime pair gives a nonzero complex lattice point $m\tau + n$. -/
theorem PosCoprime.linear_ne_zero {τ : ℍ} (p : PosCoprime τ) :
    (p.1.1 : ℂ) * (τ : ℂ) + p.1.2 ≠ 0 :=
  p.2.2.ne_zero

/-- Coprime-ray index set
$X_\tau(s) := \left\{\frac{1}{(m\tau + n)^2 \lVert m\tau + n \rVert^s} : \gcd(m, n) = 1\right\}$
(equation `(1.6)`). -/
def xRaySet (τ : ℍ) (s : ℝ) : Set ℂ :=
  {x : ℂ | ∃ m n : ℤ, m.gcd n = 1 ∧
    x = (((m : ℂ) * (τ : ℂ) + n) ^ 2 * ((‖(m : ℂ) * (τ : ℂ) + n‖ ^ s : ℝ) : ℂ))⁻¹}

/-- Definitional characterization of `xRaySet`. -/
theorem xRaySet_def (τ : ℍ) (s : ℝ) :
    xRaySet τ s =
      {x : ℂ | ∃ m n : ℤ, m.gcd n = 1 ∧
        x = (((m : ℂ) * (τ : ℂ) + n) ^ 2 * ((‖(m : ℂ) * (τ : ℂ) + n‖ ^ s : ℝ) : ℂ))⁻¹} := rfl

/-- Membership characterization for `xRaySet`. -/
@[simp, grind =]
theorem mem_xRaySet_iff (τ : ℍ) (s : ℝ) (x : ℂ) :
    x ∈ xRaySet τ s ↔ ∃ m n : ℤ, m.gcd n = 1 ∧
      x = (((m : ℂ) * (τ : ℂ) + n) ^ 2 * ((‖(m : ℂ) * (τ : ℂ) + n‖ ^ s : ℝ) : ℂ))⁻¹ := Iff.rfl

private lemma linear_ne_zero_of_gcd_eq_one (τ : ℍ) {m n : ℤ} (hcop : m.gcd n = 1) :
    (m : ℂ) * (τ : ℂ) + n ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, UpperHalfPlane.coe_im,
    Complex.intCast_im, UpperHalfPlane.coe_re, zero_mul, add_zero, Complex.zero_im] at him
  have hm0 : m = 0 := by
    have : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    exact Int.cast_eq_zero.mp this
  rw [hm0] at h0 hcop
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
  subst h0
  norm_num at hcop

/-- Canonical bijection between positive half-lattice coprime pairs `PosCoprime τ` and the
ray set `xRaySet τ s` for any $s \ge 0$. -/
def posCoprimeEquivXRaySet (τ : ℍ) {s : ℝ} (hs : 0 ≤ s) : PosCoprime τ ≃ xRaySet τ s :=
  Equiv.ofBijective
    (fun p ↦ ⟨(((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
        ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ))⁻¹,
      p.1.1, p.1.2, p.2.1, rfl⟩)
    ⟨fun p₁ p₂ heq ↦ by
      set w₁ : ℂ := (p₁.1.1 : ℂ) * (τ : ℂ) + p₁.1.2
      set w₂ : ℂ := (p₂.1.1 : ℂ) * (τ : ℂ) + p₂.1.2
      have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr p₁.linear_ne_zero
      have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr p₂.linear_ne_zero
      have hval : (w₁ ^ 2 * ((‖w₁‖ ^ s : ℝ) : ℂ))⁻¹ = (w₂ ^ 2 * ((‖w₂‖ ^ s : ℝ) : ℂ))⁻¹ :=
        congrArg Subtype.val heq
      have hmul : w₁ ^ 2 * ((‖w₁‖ ^ s : ℝ) : ℂ) = w₂ ^ 2 * ((‖w₂‖ ^ s : ℝ) : ℂ) :=
        inv_inj.mp hval
      have hnorm : ‖w₁‖ ^ (2 + s) = ‖w₂‖ ^ (2 + s) := by
        have hn := congrArg norm hmul
        simp only [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hw₁_pos.le s),
          Real.norm_of_nonneg (Real.rpow_nonneg hw₂_pos.le s)] at hn
        rw [Real.rpow_add hw₁_pos, Real.rpow_add hw₂_pos]
        norm_cast
      have h2s : (2 : ℝ) + s ≠ 0 := by linarith
      have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
        have h := congrArg (fun r : ℝ ↦ r ^ (2 + s)⁻¹) hnorm
        rwa [← Real.rpow_mul hw₁_pos.le, ← Real.rpow_mul hw₂_pos.le,
          mul_inv_cancel₀ h2s, Real.rpow_one, Real.rpow_one] at h
      have hrpow_ne : ((‖w₁‖ ^ s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw₁_pos s).ne'
      have hsq : w₁ ^ 2 = w₂ ^ 2 := by
        rw [← hnorm_eq] at hmul
        exact mul_right_cancel₀ hrpow_ne hmul
      have hlin : w₁ = w₂ := eq_of_sq_eq_of_isPosHalfPlane p₁.2.2 p₂.2.2 hsq
      have hlat : τ.periodPair.latticeEquivProd.symm p₁.1 =
          τ.periodPair.latticeEquivProd.symm p₂.1 := by
        ext
        simpa [w₁, w₂, τ.periodPair.latticeEquiv_symm_apply] using hlin
      exact Subtype.ext (τ.periodPair.latticeEquivProd.symm.injective hlat),
    fun ⟨x, m, n, hcop, hx⟩ ↦ by
      subst hx
      rcases isPosHalfPlane_or_neg (linear_ne_zero_of_gcd_eq_one τ hcop) with hpos | hneg
      · exact ⟨⟨(m, n), hcop, hpos⟩, rfl⟩
      · refine ⟨⟨(-m, -n), by simpa using hcop, ?_⟩, ?_⟩
        · convert hneg using 1
          push_cast; ring
        · ext
          dsimp only
          have hneg_w : ((-m : ℤ) : ℂ) * (τ : ℂ) + ((-n : ℤ) : ℂ) =
              -((m : ℂ) * (τ : ℂ) + n) := by push_cast; ring
          rw [hneg_w, neg_sq, norm_neg]⟩

/-- Evaluation of `posCoprimeEquivXRaySet` on a positive half-lattice coprime pair. -/
@[simp, grind =]
theorem coe_posCoprimeEquivXRaySet (τ : ℍ) {s : ℝ} (hs : 0 ≤ s) (p : PosCoprime τ) :
    (posCoprimeEquivXRaySet τ hs p : ℂ) =
      (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
        ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ))⁻¹ := rfl

/-- Analytic $\widehat{A}$-genus
$\widehat{A}(X_\tau(s); t) := \prod_{x \in X_\tau(s)} Q_{\widehat{A}}(xt)$
(equation `(1.5)`). -/
def aHatAnalytic (τ : ℍ) (s : ℝ) (t : ℂ) : ℂ :=
  ∏' x : xRaySet τ s, charSeriesAHat ((x : ℂ) * t)

/-- Definitional formula for `aHatAnalytic`. -/
theorem aHatAnalytic_def (τ : ℍ) (s : ℝ) (t : ℂ) :
    aHatAnalytic τ s t = ∏' x : xRaySet τ s, charSeriesAHat ((x : ℂ) * t) := rfl

/-- Analytic Hirzebruch $L$-genus
$L(X_\tau(s); t) := \prod_{x \in X_\tau(s)} Q_L(xt)$
(equation `(1.9)`). -/
def lGenusAnalytic (τ : ℍ) (s : ℝ) (t : ℂ) : ℂ :=
  ∏' x : xRaySet τ s, charSeriesL ((x : ℂ) * t)

/-- Definitional formula for `lGenusAnalytic`. -/
theorem lGenusAnalytic_def (τ : ℍ) (s : ℝ) (t : ℂ) :
    lGenusAnalytic τ s t = ∏' x : xRaySet τ s, charSeriesL ((x : ℂ) * t) := rfl

end AnalyticGenera

end Papers.arxiv_2502_02432

end

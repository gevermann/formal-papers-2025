module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar,
   "Arnol'd's limit and the Lagrange inversion", arXiv:2507.22743 (v1),
   https://arxiv.org/abs/2507.22743v1 (2025). Original paper copyright (c) 2025 Martin Klazar,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Formal Power Series Lagrange Inversion and Order of Compositional Inverses

This module formalizes Section 2 of Martin Klazar, *Arnol'd's limit and the Lagrange inversion*
(`arXiv:2507.22743v1`), establishing the compositional inverse API for regular formal power series,
the formal Laurent series quotient formulation of the Lagrange inversion formula, and Klazar's main
theorem equating the order and leading nonzero coefficient of $f - g$ with those of
$g^{\langle -1 \rangle} - f^{\langle -1 \rangle}$ for distinct regular series $f, g$ with unit
linear coefficient $1$.

## Main declarations

- `Papers.arxiv_2507_22743.IsCompRegular`, `Papers.arxiv_2507_22743.isCompRegular_iff`,
  `Papers.arxiv_2507_22743.isCompRegular_iff_ne_zero`,
  `Papers.arxiv_2507_22743.isCompRegular_complex_iff`:
  compositionally regular formal power series ($[X^0] f = 0$ and $[X^1] f \in R^\times$).
- `Papers.arxiv_2507_22743.compInv`, `Papers.arxiv_2507_22743.subst_compInv_right`,
  `Papers.arxiv_2507_22743.subst_compInv_left`, `Papers.arxiv_2507_22743.eq_compInv_iff`,
  `Papers.arxiv_2507_22743.existsUnique_isCompRegular_subst_eq_X`,
  `Papers.arxiv_2507_22743.compInv_compInv`, `Papers.arxiv_2507_22743.compInv_subst`,
  `Papers.arxiv_2507_22743.compInv_ne_of_ne`:
  unique compositional inverse $f^{\langle -1 \rangle}$ and groupoid/group laws under substitution.
- `Papers.arxiv_2507_22743.divXUnit`, `Papers.arxiv_2507_22743.nsmul_coeff_compInv`,
  `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff`,
  `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff_complex`:
  unit quotient $f(X) / X \in R\llbracket X \rrbracket^\times$, division-free Lagrange inversion
  over commutative rings, and formal Laurent series quotient Lagrange inversion over fields of
  characteristic zero and over $\mathbb{C}$.
- `Papers.arxiv_2507_22743.initialCoeff`, `Papers.arxiv_2507_22743.initialCoeff_zero`,
  `Papers.arxiv_2507_22743.initialCoeff_ne_zero`,
  `Papers.arxiv_2507_22743.initialCoeff_eq_of_order_eq`,
  `Papers.arxiv_2507_22743.initialCoeff_map_of_injective`:
  leading nonzero coefficient $m(f) = [X^{\mathrm{ord}(f)}] f$.
- `Papers.arxiv_2507_22743.order_sub_eq_order_compInv_sub`,
  `Papers.arxiv_2507_22743.order_toNat_sub_eq_order_toNat_compInv_sub`,
  `Papers.arxiv_2507_22743.initialCoeff_sub_eq_initialCoeff_compInv_sub`,
  `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub`,
  `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub_complex`,
  `Papers.arxiv_2507_22743.initialCoeff_compInv_sub_eq_neg`,
  `Papers.arxiv_2507_22743.complex_quadratic_compInv_order_and_initialCoeff_witness`:
  equality of order and leading coefficient between $f - g$ and
  $g^{\langle -1 \rangle} - f^{\langle -1 \rangle}$, together with a non-vacuity witness on
  $(X, X + X^2) \in \mathbb{C}\llbracket X \rrbracket^2$.

## Source correspondence

Section 2 of `limiLagr.tex` (`arXiv:2507.22743v1`):
- Regular formal power series and compositional inverse (`limiLagr.tex`, lines 84–89):
  `Papers.arxiv_2507_22743.IsCompRegular`, `Papers.arxiv_2507_22743.isCompRegular_def`,
  `Papers.arxiv_2507_22743.isCompRegular_iff`,
  `Papers.arxiv_2507_22743.isCompRegular_iff_ne_zero`,
  `Papers.arxiv_2507_22743.isCompRegular_complex_iff`,
  `Papers.arxiv_2507_22743.IsCompRegular.constantCoeff_eq_zero`,
  `Papers.arxiv_2507_22743.IsCompRegular.isUnit_coeff_one`,
  `Papers.arxiv_2507_22743.IsCompRegular.hasSubst`,
  `Papers.arxiv_2507_22743.IsCompRegular.ne_zero`,
  `Papers.arxiv_2507_22743.IsCompRegular.order_eq_one`,
  `Papers.arxiv_2507_22743.isCompRegular_X`,
  `Papers.arxiv_2507_22743.IsCompRegular.of_coeff_one_eq_one`,
  `Papers.arxiv_2507_22743.IsCompRegular.subst`, `Papers.arxiv_2507_22743.IsCompRegular.map`,
  `Papers.arxiv_2507_22743.compInv`, `Papers.arxiv_2507_22743.compInv_def`,
  `Papers.arxiv_2507_22743.constantCoeff_compInv`,
  `Papers.arxiv_2507_22743.coeff_one_compInv`,
  `Papers.arxiv_2507_22743.coeff_one_compInv_of_eq_one`,
  `Papers.arxiv_2507_22743.IsCompRegular.compInv`,
  `Papers.arxiv_2507_22743.subst_compInv_right`,
  `Papers.arxiv_2507_22743.subst_compInv_left`,
  `Papers.arxiv_2507_22743.eq_compInv_of_subst_right`,
  `Papers.arxiv_2507_22743.eq_compInv_iff`,
  `Papers.arxiv_2507_22743.existsUnique_isCompRegular_subst_eq_X`,
  `Papers.arxiv_2507_22743.map_compInv`, `Papers.arxiv_2507_22743.compInv_compInv`,
  `Papers.arxiv_2507_22743.compInv_subst`, `Papers.arxiv_2507_22743.compInv_ne_of_ne`.
- `\label{thm_LIF}` (`limiLagr.tex`, lines 92–97):
  `Papers.arxiv_2507_22743.divXUnit`, `Papers.arxiv_2507_22743.divXUnit_def`,
  `Papers.arxiv_2507_22743.coeff_divXUnit`,
  `Papers.arxiv_2507_22743.constantCoeff_divXUnit`,
  `Papers.arxiv_2507_22743.X_mul_divXUnit`, `Papers.arxiv_2507_22743.nsmul_coeff_compInv`,
  `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff`,
  `Papers.arxiv_2507_22743.coeff_compInv_eq_inv_mul_laurentCoeff_complex`.
- Order and leading coefficient $m(f)$ (`limiLagr.tex`, lines 100–105):
  `Papers.arxiv_2507_22743.initialCoeff`, `Papers.arxiv_2507_22743.initialCoeff_def`,
  `Papers.arxiv_2507_22743.initialCoeff_zero`,
  `Papers.arxiv_2507_22743.initialCoeff_ne_zero`,
  `Papers.arxiv_2507_22743.initialCoeff_eq_of_order_eq`,
  `Papers.arxiv_2507_22743.initialCoeff_map_of_injective`.
- `\label{thm_main}` (`limiLagr.tex`, lines 108–159):
  `Papers.arxiv_2507_22743.order_sub_eq_order_compInv_sub`,
  `Papers.arxiv_2507_22743.order_toNat_sub_eq_order_toNat_compInv_sub`,
  `Papers.arxiv_2507_22743.initialCoeff_sub_eq_initialCoeff_compInv_sub`,
  `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub`,
  `Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub_complex`,
  `Papers.arxiv_2507_22743.initialCoeff_compInv_sub_eq_neg`,
  `Papers.arxiv_2507_22743.complex_quadratic_compInv_order_and_initialCoeff_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22743

open PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Compositionally regular formal power series -/

section CompRegular

variable {R : Type*} [CommRing R]

/-- A formal power series $f \in R\llbracket X \rrbracket$ over a commutative ring $R$ is
compositionally regular if its constant coefficient vanishes ($[X^0] f = 0$) and its linear
coefficient is a unit ($[X^1] f \in R^\times$). -/
def IsCompRegular (f : R⟦X⟧) : Prop :=
  constantCoeff f = 0 ∧ IsUnit (coeff 1 f)

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.IsCompRegular`. -/
theorem isCompRegular_def (f : R⟦X⟧) :
    IsCompRegular f = (constantCoeff f = 0 ∧ IsUnit (coeff 1 f)) := by rfl

@[simp, grind =]
theorem isCompRegular_iff {f : R⟦X⟧} :
    IsCompRegular f ↔ constantCoeff f = 0 ∧ IsUnit (coeff 1 f) := by rfl

/-- The constant coefficient of a compositionally regular formal power series vanishes. -/
theorem IsCompRegular.constantCoeff_eq_zero {f : R⟦X⟧} (hf : IsCompRegular f) :
    constantCoeff f = 0 := hf.1

/-- The linear coefficient $[X^1] f$ of a compositionally regular formal power series is a unit. -/
theorem IsCompRegular.isUnit_coeff_one {f : R⟦X⟧} (hf : IsCompRegular f) :
    IsUnit (coeff 1 f) := hf.2

/-- Every compositionally regular formal power series has zero constant term and hence may be
substituted into arbitrary formal power series. -/
theorem IsCompRegular.hasSubst {f : R⟦X⟧} (hf : IsCompRegular f) : HasSubst f :=
  .of_constantCoeff_zero' hf.constantCoeff_eq_zero

/-- Over a nontrivial commutative ring, every compositionally regular formal power series is
nonzero. -/
theorem IsCompRegular.ne_zero [Nontrivial R] {f : R⟦X⟧} (hf : IsCompRegular f) : f ≠ 0 :=
  fun h ↦ hf.isUnit_coeff_one.ne_zero (by simp [h])

/-- Over a nontrivial commutative ring, every compositionally regular formal power series has
order $1$. -/
theorem IsCompRegular.order_eq_one [Nontrivial R] {f : R⟦X⟧} (hf : IsCompRegular f) :
    f.order = 1 := by
  rw [← Nat.cast_one, order_eq_nat]
  refine ⟨hf.isUnit_coeff_one.ne_zero, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  simpa [coeff_zero_eq_constantCoeff] using hf.constantCoeff_eq_zero

/-- The indeterminate $X \in R\llbracket X \rrbracket$ is compositionally regular. -/
theorem isCompRegular_X : IsCompRegular (X : R⟦X⟧) :=
  ⟨constantCoeff_X, by simp⟩

/-- Any formal power series $f \in R\llbracket X \rrbracket$ with $[X^0] f = 0$ and $[X^1] f = 1$
is compositionally regular. -/
theorem IsCompRegular.of_coeff_one_eq_one {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf1 : coeff 1 f = 1) : IsCompRegular f :=
  ⟨hf0, hf1 ▸ isUnit_one⟩

private lemma coeff_one_subst_of_constantCoeff_zero {f g : R⟦X⟧} (hg0 : constantCoeff g = 0) :
    coeff 1 (f.subst g) = coeff 1 f * coeff 1 g := by
  have hderiv : ∀ h : R⟦X⟧, constantCoeff (d⁄dX h) = coeff 1 h := by
    intro h
    have h0 := coeff_derivative h 0
    rwa [coeff_zero_eq_constantCoeff_apply, Nat.cast_zero, zero_add, zero_add, mul_one] at h0
  rw [← hderiv (f.subst g), derivative_subst (.of_constantCoeff_zero' hg0), map_mul,
    show constantCoeff ((d⁄dX f).subst g) = constantCoeff (d⁄dX f) from
      (constantCoeff_subst_of_constantCoeff_zero hg0 (d⁄dX f)).trans (RingHom.id_apply _),
    hderiv f, hderiv g]

/-- Compositional regularity is preserved under formal power series substitution. -/
theorem IsCompRegular.subst {f g : R⟦X⟧} (hf : IsCompRegular f) (hg : IsCompRegular g) :
    IsCompRegular (f.subst g) :=
  ⟨constantCoeff_subst_eq_zero hg.constantCoeff_eq_zero f hf.constantCoeff_eq_zero,
    coeff_one_subst_of_constantCoeff_zero hg.constantCoeff_eq_zero ▸
      hf.isUnit_coeff_one.mul hg.isUnit_coeff_one⟩

/-- Compositional regularity is preserved under applying a ring homomorphism to coefficients. -/
theorem IsCompRegular.map {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : IsCompRegular f) : IsCompRegular (f.map φ) := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hf.constantCoeff_eq_zero, map_zero]
  · rw [coeff_map]
    exact hf.isUnit_coeff_one.map φ

end CompRegular

/-- Over a field $K$, a formal power series $f \in K\llbracket X \rrbracket$ is compositionally
regular if and only if $[X^0] f = 0$ and $[X^1] f \ne 0$. -/
theorem isCompRegular_iff_ne_zero {K : Type*} [Field K] {f : K⟦X⟧} :
    IsCompRegular f ↔ constantCoeff f = 0 ∧ coeff 1 f ≠ 0 := by
  rw [isCompRegular_iff, isUnit_iff_ne_zero]

/-- A complex formal power series $f \in \mathbb{C}\llbracket X \rrbracket$ is compositionally
regular if and only if $[X^0] f = 0$ and $[X^1] f \ne 0$. -/
theorem isCompRegular_complex_iff {f : ℂ⟦X⟧} :
    IsCompRegular f ↔ constantCoeff f = 0 ∧ coeff 1 f ≠ 0 :=
  isCompRegular_iff_ne_zero

/-! ### Unique compositional inverse $f^{\langle -1 \rangle}$ -/

section CompInv

variable {R : Type*} [CommRing R]

/-- The unique compositional inverse $f^{\langle -1 \rangle} \in R\llbracket X \rrbracket$ of a
compositionally regular formal power series $f \in R\llbracket X \rrbracket$. -/
noncomputable def compInv (f : R⟦X⟧) (hf : IsCompRegular f) : R⟦X⟧ :=
  f.substInvOfIsUnit hf.isUnit_coeff_one

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.compInv`. -/
theorem compInv_def (f : R⟦X⟧) (hf : IsCompRegular f) :
    compInv f hf = f.substInvOfIsUnit hf.isUnit_coeff_one := by rfl

@[simp, grind =]
theorem constantCoeff_compInv {f : R⟦X⟧} (hf : IsCompRegular f) :
    constantCoeff (compInv f hf) = 0 :=
  f.constantCoeff_substInvOfIsUnit hf.isUnit_coeff_one

@[simp]
theorem coeff_one_compInv {f : R⟦X⟧} (hf : IsCompRegular f) :
    coeff 1 (compInv f hf) = ↑(hf.isUnit_coeff_one.unit⁻¹) :=
  f.coeff_one_substInvOfIsUnit hf.isUnit_coeff_one

/-- If a compositionally regular power series $f$ has linear coefficient $[X^1] f = 1$, then its
compositional inverse $f^{\langle -1 \rangle}$ also has linear coefficient
$[X^1] f^{\langle -1 \rangle} = 1$. -/
theorem coeff_one_compInv_of_eq_one {f : R⟦X⟧} (hf : IsCompRegular f) (hf1 : coeff 1 f = 1) :
    coeff 1 (compInv f hf) = 1 := by
  have hu : hf.isUnit_coeff_one.unit = 1 := Units.ext (hf.isUnit_coeff_one.unit_spec.trans hf1)
  rw [coeff_one_compInv, hu, inv_one, Units.val_one]

/-- The compositional inverse $f^{\langle -1 \rangle}$ of a compositionally regular power series
$f$ is itself compositionally regular. -/
theorem IsCompRegular.compInv {f : R⟦X⟧} (hf : IsCompRegular f) :
    IsCompRegular (Papers.arxiv_2507_22743.compInv f hf) :=
  ⟨constantCoeff_compInv hf, coeff_one_compInv hf ▸ Units.isUnit _⟩

/-- Right compositional inverse identity $f(f^{\langle -1 \rangle}(X)) = X$. -/
theorem subst_compInv_right {f : R⟦X⟧} (hf : IsCompRegular f) :
    f.subst (compInv f hf) = X :=
  f.subst_substInvOfIsUnit_right hf.constantCoeff_eq_zero hf.isUnit_coeff_one

/-- Left compositional inverse identity $f^{\langle -1 \rangle}(f(X)) = X$. -/
theorem subst_compInv_left {f : R⟦X⟧} (hf : IsCompRegular f) :
    (compInv f hf).subst f = X :=
  f.subst_substInvOfIsUnit_left hf.constantCoeff_eq_zero hf.isUnit_coeff_one

/-- Uniqueness of right compositional inverses: if $g \in R\llbracket X \rrbracket$ has zero
constant term and $f(g(X)) = X$, then $g = f^{\langle -1 \rangle}$. -/
theorem eq_compInv_of_subst_right {f g : R⟦X⟧} (hf : IsCompRegular f) (hg0 : constantCoeff g = 0)
    (hfg : f.subst g = X) : g = compInv f hf :=
  f.eq_substInvOfIsUnit_of_subst_eq_X hf.constantCoeff_eq_zero hf.isUnit_coeff_one
    (.of_constantCoeff_zero' hg0) hfg

/-- Characterization of $f^{\langle -1 \rangle}$: for a compositionally regular series $f$, a
series $g \in R\llbracket X \rrbracket$ equals $f^{\langle -1 \rangle}$ if and only if $g(0) = 0$
and $f(g(X)) = X$. -/
theorem eq_compInv_iff {f g : R⟦X⟧} (hf : IsCompRegular f) :
    g = compInv f hf ↔ constantCoeff g = 0 ∧ f.subst g = X :=
  ⟨fun h ↦ h ▸ ⟨constantCoeff_compInv hf, subst_compInv_right hf⟩,
    fun ⟨hg0, hfg⟩ ↦ eq_compInv_of_subst_right hf hg0 hfg⟩

/-- Every compositionally regular formal power series $f \in R\llbracket X \rrbracket$ admits a
unique compositionally regular two-sided compositional inverse $g \in R\llbracket X \rrbracket$
satisfying $f(g(X)) = X$ and $g(f(X)) = X$. -/
theorem existsUnique_isCompRegular_subst_eq_X {f : R⟦X⟧} (hf : IsCompRegular f) :
    ∃! g : R⟦X⟧, IsCompRegular g ∧ f.subst g = X ∧ g.subst f = X :=
  ⟨compInv f hf, ⟨hf.compInv, subst_compInv_right hf, subst_compInv_left hf⟩,
    fun _ ⟨hg, hfg, _⟩ ↦ eq_compInv_of_subst_right hf hg.constantCoeff_eq_zero hfg⟩

@[simp]
theorem map_compInv {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧} (hf : IsCompRegular f) :
    (compInv f hf).map φ = compInv (f.map φ) (hf.map φ) := by
  rw [compInv_def, compInv_def, map_substInvOfIsUnit]

/-- Double compositional inversion recovers the original formal power series:
$(f^{\langle -1 \rangle})^{\langle -1 \rangle} = f$. -/
@[simp]
theorem compInv_compInv {f : R⟦X⟧} (hf : IsCompRegular f) :
    compInv (compInv f hf) hf.compInv = f :=
  (eq_compInv_of_subst_right hf.compInv hf.constantCoeff_eq_zero (subst_compInv_left hf)).symm

/-- Anti-homomorphism law for compositional inversion under substitution:
$(f \circ g)^{\langle -1 \rangle} = g^{\langle -1 \rangle} \circ f^{\langle -1 \rangle}$. -/
theorem compInv_subst {f g : R⟦X⟧} (hf : IsCompRegular f) (hg : IsCompRegular g) :
    compInv (f.subst g) (hf.subst hg) = (compInv g hg).subst (compInv f hf) := by
  refine (eq_compInv_of_subst_right (hf.subst hg)
    (hg.compInv.subst hf.compInv).constantCoeff_eq_zero ?_).symm
  rw [subst_comp_subst_apply hg.hasSubst (hg.compInv.subst hf.compInv).hasSubst,
    ← subst_comp_subst_apply hg.compInv.hasSubst hf.compInv.hasSubst,
    subst_compInv_right hg, subst_X hf.compInv.hasSubst, subst_compInv_right hf]

/-- Distinct compositionally regular formal power series have distinct compositional inverses. -/
theorem compInv_ne_of_ne {f g : R⟦X⟧} (hf : IsCompRegular f) (hg : IsCompRegular g)
    (hfg : f ≠ g) : compInv f hf ≠ compInv g hg := by
  intro h
  exact hfg ((compInv_compInv hf).symm.trans
    (eq_compInv_of_subst_right hf.compInv hg.constantCoeff_eq_zero
      (h ▸ subst_compInv_left hg)).symm)

end CompInv

/-! ### Lagrange inversion formula -/

section DivXUnit

variable {R : Type*} [CommRing R]

/-- For a compositionally regular formal power series $f \in R\llbracket X \rrbracket$,
`divXUnit f hf` is the unit $u(X) = \sum_{n \ge 0} [X^{n+1}] f \cdot X^n \in
R\llbracket X \rrbracket^\times$ satisfying $X \cdot u(X) = f(X)$. -/
noncomputable def divXUnit (f : R⟦X⟧) (hf : IsCompRegular f) : R⟦X⟧ˣ where
  val := mk fun n ↦ coeff (n + 1) f
  inv := invOfUnit (mk fun n ↦ coeff (n + 1) f) hf.isUnit_coeff_one.unit
  val_inv := mul_invOfUnit _ _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add]
    exact hf.isUnit_coeff_one.unit_spec.symm)
  inv_val := invOfUnit_mul _ _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add]
    exact hf.isUnit_coeff_one.unit_spec.symm)

/-- Explicit unfolding formula for the underlying series of
`Papers.arxiv_2507_22743.divXUnit`. -/
theorem divXUnit_def (f : R⟦X⟧) (hf : IsCompRegular f) :
    (↑(divXUnit f hf) : R⟦X⟧) = mk fun n ↦ coeff (n + 1) f := by rfl

/-- The $n$-th coefficient of `divXUnit f hf` equals $[X^{n+1}] f$. -/
@[simp, grind =]
theorem coeff_divXUnit {f : R⟦X⟧} (hf : IsCompRegular f) (n : ℕ) :
    coeff n (↑(divXUnit f hf) : R⟦X⟧) = coeff (n + 1) f := by
  rw [divXUnit_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_divXUnit {f : R⟦X⟧} (hf : IsCompRegular f) :
    constantCoeff (↑(divXUnit f hf) : R⟦X⟧) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divXUnit, zero_add]

/-- Multiplying the unit factor `divXUnit f hf` by $X$ recovers $f$. -/
theorem X_mul_divXUnit {f : R⟦X⟧} (hf : IsCompRegular f) :
    X * (↑(divXUnit f hf) : R⟦X⟧) = f := by
  rw [divXUnit_def, ← sub_const_eq_X_mul_shift, hf.constantCoeff_eq_zero, map_zero, sub_zero]

/-- **Division-free Lagrange inversion formula.** Over any commutative ring $R$, if
$f \in R\llbracket X \rrbracket$ is compositionally regular with $f(X) = X \cdot u(X)$
(`u = divXUnit f hf`), then for every integer $n \ge 1$,
$n \cdot [X^n] f^{\langle -1 \rangle} = [X^{n-1}] u(X)^{-n}$. -/
theorem nsmul_coeff_compInv {f : R⟦X⟧} (hf : IsCompRegular f) {n : ℕ} (hn : 1 ≤ n) :
    n • coeff n (compInv f hf) = coeff (n - 1) ((↑((divXUnit f hf)⁻¹) : R⟦X⟧) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := nsmul_coeff_succ_subst_substInvOfIsUnit (X : R⟦X⟧) (X_mul_divXUnit hf).symm
    hf.isUnit_coeff_one m
  rwa [← compInv_def, subst_X hf.compInv.hasSubst, derivative_X, one_mul,
     ← Nat.add_sub_cancel m 1] at h

end DivXUnit

section LaurentLIF

private lemma div_coe_eq_coe_divXUnit_inv {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : IsCompRegular f) :
    ((X : K⟦X⟧) : K⸨X⸩) / (f : K⸨X⸩) = ((↑((divXUnit f hf)⁻¹) : K⟦X⟧) : K⸨X⸩) := by
  have hf_ne : (f : K⸨X⸩) ≠ 0 := by
    intro h
    exact hf.ne_zero (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [div_eq_iff hf_ne, ← PowerSeries.coe_mul]
  congr 1
  calc
    (X : K⟦X⟧) = X * ((↑(divXUnit f hf) : K⟦X⟧) * ↑((divXUnit f hf)⁻¹)) := by
      rw [(divXUnit f hf).mul_inv, mul_one]
    _ = (↑((divXUnit f hf)⁻¹) : K⟦X⟧) * (X * ↑(divXUnit f hf)) := by ring
    _ = ↑((divXUnit f hf)⁻¹) * f := by rw [X_mul_divXUnit]

private lemma laurentCoeff_div_pow_eq_coeff_divXUnit_inv_pow {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : IsCompRegular f) (n m : ℕ) :
    HahnSeries.coeff ((((X : K⟦X⟧) : K⸨X⸩) / (f : K⸨X⸩)) ^ n) (m : ℤ) =
      coeff m ((↑((divXUnit f hf)⁻¹) : K⟦X⟧) ^ n) := by
  rw [div_coe_eq_coe_divXUnit_inv hf, ← PowerSeries.coe_pow, LaurentSeries.coeff_coe_powerSeries]

/-- **Lagrange inversion formula in formal Laurent quotient form.** Over any field $K$ of
characteristic zero, if $f \in K\llbracket X \rrbracket$ is compositionally regular and $n \ge 1$,
then $[X^n] f^{\langle -1 \rangle} = n^{-1} \cdot [X^{n-1}] \bigl(X / f(X)\bigr)^n$, where the
quotient $X / f(X)$ is taken in the field of formal Laurent series
$K\mathopen{(\!(}X\mathclose{)\!)}$. -/
theorem coeff_compInv_eq_inv_mul_laurentCoeff {K : Type*} [Field K] [CharZero K]
    {f : K⟦X⟧} (hf : IsCompRegular f) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (compInv f hf) =
      (n : K)⁻¹ *
        HahnSeries.coeff ((((X : K⟦X⟧) : K⸨X⸩) / (f : K⸨X⸩)) ^ n) ((n - 1 : ℕ) : ℤ) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [laurentCoeff_div_pow_eq_coeff_divXUnit_inv_pow hf, ← nsmul_coeff_compInv hf hn,
    nsmul_eq_mul, inv_mul_cancel_left₀ hn0]

/-- **Lagrange inversion formula over $\mathbb{C}$.** For every compositionally regular complex
formal power series $f \in \mathbb{C}\llbracket X \rrbracket$ and every integer $n \ge 1$,
$[X^n] f^{\langle -1 \rangle} = n^{-1} \cdot [X^{n-1}] \bigl(X / f(X)\bigr)^n$ in
$\mathbb{C}\mathopen{(\!(}X\mathclose{)\!)}$. -/
theorem coeff_compInv_eq_inv_mul_laurentCoeff_complex
    {f : ℂ⟦X⟧} (hf : IsCompRegular f) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (compInv f hf) =
      (n : ℂ)⁻¹ *
        HahnSeries.coeff ((((X : ℂ⟦X⟧) : ℂ⸨X⸩) / (f : ℂ⸨X⸩)) ^ n) ((n - 1 : ℕ) : ℤ) :=
  coeff_compInv_eq_inv_mul_laurentCoeff hf hn

end LaurentLIF

/-! ### Order and leading nonzero coefficient $m(f)$ -/

section InitialCoeff

variable {R : Type*} [Semiring R]

/-- The leading (initial) coefficient $m(f) := [X^{\mathrm{ord}(f)}] f \in R$ of a formal power
series $f \in R\llbracket X \rrbracket$ (taking the constant coefficient $0$ when $f = 0$). -/
noncomputable def initialCoeff (f : R⟦X⟧) : R :=
  coeff f.order.toNat f

/-- Explicit unfolding formula for `Papers.arxiv_2507_22743.initialCoeff`. -/
theorem initialCoeff_def (f : R⟦X⟧) :
    initialCoeff f = coeff f.order.toNat f := by rfl

/-- The leading coefficient of the zero formal power series is `0`. -/
@[simp]
theorem initialCoeff_zero : initialCoeff (0 : R⟦X⟧) = 0 := by simp [initialCoeff_def]

/-- For every nonzero formal power series $f \in R\llbracket X \rrbracket$, its leading
coefficient $m(f) = [X^{\mathrm{ord}(f)}] f$ is nonzero. -/
theorem initialCoeff_ne_zero {f : R⟦X⟧} (hf : f ≠ 0) : initialCoeff f ≠ 0 :=
  coeff_order hf

/-- When a formal power series $f \in R\llbracket X \rrbracket$ has finite order $k \in
\mathbb{N}$, its leading coefficient $m(f)$ equals $[X^k] f$. -/
theorem initialCoeff_eq_of_order_eq {f : R⟦X⟧} {k : ℕ} (hk : f.order = k) :
    initialCoeff f = coeff k f := by
  rw [initialCoeff_def, hk, ENat.toNat_natCast]

@[simp]
theorem initialCoeff_map_of_injective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) (f : R⟦X⟧) :
    initialCoeff (f.map φ) = φ (initialCoeff f) := by
  rw [initialCoeff_def, order_map_of_injective hφ, coeff_map, ← initialCoeff_def]

end InitialCoeff

/-! ### Equality of order and leading coefficient for compositional inverses -/

section MainTheorem

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [Semiring R] {a b : R⟦X⟧} {m M : ℕ}
    (hb : ∀ j < M, coeff j b = 0) (hm : m < M) :
    coeff m (a * b) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hb p.2 (by omega), mul_zero]

private lemma coeff_mul_eq_constantCoeff_mul {R : Type*} [Semiring R] {a b : R⟦X⟧} {M : ℕ}
    (hb : ∀ j < M, coeff j b = 0) :
    coeff M (a * b) = constantCoeff a * coeff M b := by
  rw [coeff_mul, Finset.sum_eq_single (0, M)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · intro p hp hp0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hne : p.1 ≠ 0 ∨ p.2 ≠ M := by rwa [ne_eq, Prod.ext_iff, not_and_or] at hp0
    rw [hb p.2 (by omega), mul_zero]
  · intro habs
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add M)) habs

variable {K : Type*} [Field K] [CharZero K]

private lemma coeff_compInv_sub_below_and_at_order {f g : K⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    (∀ n < (f - g).order.toNat, coeff n (compInv g hg - compInv f hf) = 0) ∧
      coeff (f - g).order.toNat (compInv g hg - compInv f hf) =
        coeff (f - g).order.toNat (f - g) := by
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  let k : ℕ := (f - g).order.toNat
  have hk_ord : (f - g).order = (k : ℕ∞) := (ENat.natCast_toNat (order_eq_top.not.mpr hsub_ne)).symm
  obtain ⟨hk_ne, hk_lt⟩ := order_eq_nat.mp hk_ord
  have hk0 : k ≠ 0 := by
    intro h0
    apply hk_ne
    rw [h0]
    simp [coeff_zero_eq_constantCoeff, hf.constantCoeff_eq_zero, hg.constantCoeff_eq_zero]
  have hk1 : k ≠ 1 := by
    intro h1
    apply hk_ne
    rw [h1]
    simp [hf1, hg1]
  have hk2 : 2 ≤ k := by omega
  let uUnit : K⟦X⟧ˣ := divXUnit f hf
  let vUnit : K⟦X⟧ˣ := divXUnit g hg
  let u : K⟦X⟧ := ↑uUnit
  let v : K⟦X⟧ := ↑vUnit
  let uInv : K⟦X⟧ := ↑(uUnit⁻¹)
  let vInv : K⟦X⟧ := ↑(vUnit⁻¹)
  have hu0 : constantCoeff uInv = 1 := by
    have h := congrArg constantCoeff uUnit.mul_inv
    simpa only [uUnit, uInv, map_mul, map_one, constantCoeff_divXUnit, hf1, one_mul] using h
  have hv0 : constantCoeff vInv = 1 := by
    have h := congrArg constantCoeff vUnit.mul_inv
    simpa only [vUnit, vInv, map_mul, map_one, constantCoeff_divXUnit, hg1, one_mul] using h
  have huv_lt : ∀ j < k - 1, coeff j (u - v) = 0 := by
    intro j hj
    simpa [u, v, uUnit, vUnit, map_sub] using hk_lt (j + 1) (by omega)
  have huv_eq : coeff (k - 1) (u - v) = coeff k (f - g) := by
    have hidx : k - 1 + 1 = k := by omega
    simp [u, v, uUnit, vUnit, map_sub, hidx]
  have hinv_sub : uInv - vInv = -(uInv * vInv) * (u - v) := by
    calc
      uInv - vInv = uInv * (v * vInv) - (u * uInv) * vInv := by
        rw [uUnit.mul_inv, vUnit.mul_inv, mul_one, one_mul]
      _ = -(uInv * vInv) * (u - v) := by ring
  have h1_lt : ∀ j < k - 1, coeff j (uInv - vInv) = 0 := by
    intro j hj
    rw [hinv_sub]
    exact coeff_mul_eq_zero_of_lt huv_lt hj
  have h1_eq : coeff (k - 1) (uInv - vInv) = -coeff k (f - g) := by
    rw [hinv_sub, coeff_mul_eq_constantCoeff_mul huv_lt, map_neg, map_mul, hu0, hv0, mul_one,
      huv_eq, neg_one_mul]
  have hpow : ∀ n : ℕ,
      (∀ j < k - 1, coeff j (uInv ^ n - vInv ^ n) = 0) ∧
        coeff (k - 1) (uInv ^ n - vInv ^ n) = -(n : K) * coeff k (f - g) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : uInv ^ (m + 1) - vInv ^ (m + 1) =
          uInv * (uInv ^ m - vInv ^ m) + vInv ^ m * (uInv - vInv) := by ring
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hsplit, map_add, coeff_mul_eq_zero_of_lt ih.1 hj, coeff_mul_eq_zero_of_lt h1_lt hj,
          add_zero]
      · rw [hsplit, map_add, coeff_mul_eq_constantCoeff_mul ih.1,
          coeff_mul_eq_constantCoeff_mul h1_lt, map_pow, hu0, hv0, one_pow, one_mul, one_mul,
          ih.2, h1_eq, Nat.cast_add, Nat.cast_one]
        ring
  have hlif_sub : ∀ {n : ℕ} (hn : 1 ≤ n),
      coeff n (compInv g hg - compInv f hf) =
        -(n : K)⁻¹ * coeff (n - 1) (uInv ^ n - vInv ^ n) := by
    intro n hn
    rw [map_sub, coeff_compInv_eq_inv_mul_laurentCoeff hg hn,
      coeff_compInv_eq_inv_mul_laurentCoeff hf hn,
      laurentCoeff_div_pow_eq_coeff_divXUnit_inv_pow hg,
      laurentCoeff_div_pow_eq_coeff_divXUnit_inv_pow hf, map_sub]
    change (n : K)⁻¹ * coeff (n - 1) (vInv ^ n) - (n : K)⁻¹ * coeff (n - 1) (uInv ^ n) =
      -(n : K)⁻¹ * (coeff (n - 1) (uInv ^ n) - coeff (n - 1) (vInv ^ n))
    ring
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_zero_eq_constantCoeff]
    · have hn1 : 1 ≤ n := by omega
      rw [hlif_sub hn1, (hpow n).1 (n - 1) (by omega), mul_zero]
  · have hk_pos : 1 ≤ k := by omega
    have hk_cast : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change coeff k (compInv g hg - compInv f hf) = coeff k (f - g)
    rw [hlif_sub hk_pos, (hpow k).2]
    calc
      -(k : K)⁻¹ * (-(k : K) * coeff k (f - g)) = ((k : K)⁻¹ * (k : K)) * coeff k (f - g) := by
        ring
      _ = coeff k (f - g) := by rw [inv_mul_cancel₀ hk_cast, one_mul]

/-- **Order equality for compositional inverses.** Over any field $K$ of characteristic zero, if
$f, g \in K\llbracket X \rrbracket$ are distinct compositionally regular formal power series with
$[X^1] f = [X^1] g = 1$, then $\mathrm{ord}(f - g) =
\mathrm{ord}(g^{\langle -1 \rangle} - f^{\langle -1 \rangle})$. -/
theorem order_sub_eq_order_compInv_sub {f g : K⟦X⟧} (hf : IsCompRegular f) (hg : IsCompRegular g)
    (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    (f - g).order = (compInv g hg - compInv f hf).order := by
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  obtain ⟨h_lt, h_eq⟩ := coeff_compInv_sub_below_and_at_order hf hg hfg hf1 hg1
  have hk_ne : coeff (f - g).order.toNat (compInv g hg - compInv f hf) ≠ 0 :=
    h_eq ▸ coeff_order hsub_ne
  exact (ENat.natCast_toNat (order_eq_top.not.mpr hsub_ne)).symm.trans
    (order_eq_nat.mpr ⟨hk_ne, h_lt⟩).symm

/-- Natural-number order equality `(f - g).order.toNat =
(compInv g hg - compInv f hf).order.toNat` for distinct compositionally regular power series with
$[X^1] f = [X^1] g = 1$ over a field of characteristic zero. -/
theorem order_toNat_sub_eq_order_toNat_compInv_sub {f g : K⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    (f - g).order.toNat = (compInv g hg - compInv f hf).order.toNat :=
  congrArg ENat.toNat (order_sub_eq_order_compInv_sub hf hg hfg hf1 hg1)

/-- **Leading coefficient equality for compositional inverses.** Over any field $K$ of
characteristic zero, if $f, g \in K\llbracket X \rrbracket$ are distinct compositionally regular
formal power series with $[X^1] f = [X^1] g = 1$, then $m(f - g) =
m(g^{\langle -1 \rangle} - f^{\langle -1 \rangle})$. -/
theorem initialCoeff_sub_eq_initialCoeff_compInv_sub {f g : K⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    initialCoeff (f - g) = initialCoeff (compInv g hg - compInv f hf) := by
  rw [initialCoeff_def, initialCoeff_def,
    ← order_toNat_sub_eq_order_toNat_compInv_sub hf hg hfg hf1 hg1]
  exact (coeff_compInv_sub_below_and_at_order hf hg hfg hf1 hg1).2.symm

/-- **Klazar's order and leading-coefficient theorem for compositional inverses.** Over any field
$K$ of characteristic zero, if $f, g \in K\llbracket X \rrbracket$ are distinct compositionally
regular formal power series with $[X^1] f = [X^1] g = 1$, then $\mathrm{ord}(f - g) =
\mathrm{ord}(g^{\langle -1 \rangle} - f^{\langle -1 \rangle})$ and $m(f - g) =
m(g^{\langle -1 \rangle} - f^{\langle -1 \rangle}) \ne 0$. -/
theorem order_and_initialCoeff_sub_eq_compInv_sub {f g : K⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    (f - g).order = (compInv g hg - compInv f hf).order ∧
      initialCoeff (f - g) = initialCoeff (compInv g hg - compInv f hf) ∧
      initialCoeff (f - g) ≠ 0 :=
  ⟨order_sub_eq_order_compInv_sub hf hg hfg hf1 hg1,
    initialCoeff_sub_eq_initialCoeff_compInv_sub hf hg hfg hf1 hg1,
    initialCoeff_ne_zero (sub_ne_zero.mpr hfg)⟩

/-- Without reversing the difference order, the leading coefficient of
$f^{\langle -1 \rangle} - g^{\langle -1 \rangle}$ is the negative $-m(f - g)$ of the leading
coefficient of $f - g$. -/
theorem initialCoeff_compInv_sub_eq_neg {f g : K⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    initialCoeff (compInv f hf - compInv g hg) = -initialCoeff (f - g) := by
  have hneg : compInv f hf - compInv g hg = -(compInv g hg - compInv f hf) :=
    (neg_sub _ _).symm
  rw [hneg, initialCoeff_def, order_neg, map_neg, ← initialCoeff_def,
    ← initialCoeff_sub_eq_initialCoeff_compInv_sub hf hg hfg hf1 hg1]

end MainTheorem

/-- **Klazar's order and leading-coefficient theorem over $\mathbb{C}$.** For any two distinct
compositionally regular complex formal power series $f, g \in \mathbb{C}\llbracket X \rrbracket$
with $[X^1] f = [X^1] g = 1$, $\mathrm{ord}(f - g) =
\mathrm{ord}(g^{\langle -1 \rangle} - f^{\langle -1 \rangle})$ and $m(f - g) =
m(g^{\langle -1 \rangle} - f^{\langle -1 \rangle}) \ne 0$. -/
theorem order_and_initialCoeff_sub_eq_compInv_sub_complex {f g : ℂ⟦X⟧} (hf : IsCompRegular f)
    (hg : IsCompRegular g) (hfg : f ≠ g) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) :
    (f - g).order = (compInv g hg - compInv f hf).order ∧
      initialCoeff (f - g) = initialCoeff (compInv g hg - compInv f hf) ∧
      initialCoeff (f - g) ≠ 0 :=
  order_and_initialCoeff_sub_eq_compInv_sub hf hg hfg hf1 hg1

/-- Concrete non-vacuity witness for
`Papers.arxiv_2507_22743.order_and_initialCoeff_sub_eq_compInv_sub_complex`: on the complex
polynomials $f(X) = X$ and $g(X) = X + X^2$, both differences $f - g$ and
$g^{\langle -1 \rangle} - f^{\langle -1 \rangle}$ have order $2$ and leading coefficient $-1$. -/
theorem complex_quadratic_compInv_order_and_initialCoeff_witness :
    let f : ℂ⟦X⟧ := X
    let g : ℂ⟦X⟧ := X + X ^ 2
    ∃ (hf : IsCompRegular f) (hg : IsCompRegular g),
      f ≠ g ∧ coeff 1 f = 1 ∧ coeff 1 g = 1 ∧
      (f - g).order = 2 ∧
      (compInv g hg - compInv f hf).order = 2 ∧
      initialCoeff (f - g) = -1 ∧
      initialCoeff (compInv g hg - compInv f hf) = -1 := by
  let f : ℂ⟦X⟧ := X
  let g : ℂ⟦X⟧ := X + X ^ 2
  have hf0 : constantCoeff f = 0 := by simp [f]
  have hf1 : coeff 1 f = 1 := by simp [f]
  have hg0 : constantCoeff g = 0 := by simp [g]
  have hg1 : coeff 1 g = 1 := by simp [g]
  have hf : IsCompRegular f := .of_coeff_one_eq_one hf0 hf1
  have hg : IsCompRegular g := .of_coeff_one_eq_one hg0 hg1
  have hfg : f ≠ g := by
    intro h
    have h2 := congrArg (coeff 2) h
    simp [f, g] at h2
  have hord : (f - g).order = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, order_eq_nat]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simp [f, g]
    · interval_cases i <;> simp [f, g]
  have hinit : initialCoeff (f - g) = -1 := by
    rw [initialCoeff_eq_of_order_eq hord]
    simp [f, g]
  obtain ⟨hord_eq, hinit_eq, _⟩ :=
    order_and_initialCoeff_sub_eq_compInv_sub_complex hf hg hfg hf1 hg1
  exact ⟨hf, hg, hfg, hf1, hg1, hord, hord_eq.symm.trans hord, hinit, hinit_eq.symm.trans hinit⟩

end Papers.arxiv_2507_22743

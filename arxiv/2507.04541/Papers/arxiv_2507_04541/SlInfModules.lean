module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Iryna Kashuba,
   "Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables",
   arXiv:2507.04541, https://arxiv.org/abs/2507.04541. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterDerivation.LocallyFinite
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2507_04541.Defs

import PaperLib.Algebra.Lie.SpecialLinear.KillingForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Whitehead

/-!
# Locally Finite-Dimensional Modules and First Cohomology of $\mathfrak{sl}_\infty(\mathbb{F})$

This module formalizes the representation-theoretic and cohomological results on
$\mathfrak{sl}_\infty(\mathbb{F})$-modules in Section 2 of Bezushchak–Kashuba (2025),
*Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables* (`arXiv:2507.04541`),
over a field `F` of characteristic zero (`[Field F] [CharZero F]`):

1. **Cartesian sums of finitely many finite-dimensional module types**
   (`lemma1_cartesianSum_isLocallyFinite`): both the Cartesian product `∀ i : I, V i` and the
   direct sum `⨁ i : I, V i` are locally finite over a finite-dimensional Lie algebra `L` when
   every `V i` is `L`-module isomorphic to one of finitely many finite-dimensional `L`-modules
   `M₀, ..., M_{s-1}`.
2. **Homogeneous degree subspaces and local finiteness** (`WtildeDeg`, `projWtildeDeg`,
   `lemma2_slN_isLocallyFinite`, `cor1_slInf_isLocallyFinite`): for `-1 ≤ k`, the homogeneous
   degree-`k` subspace `WtildeDeg F k` of `Wtilde F` is an `slInf F`-submodule that is locally
   finite over `slN F n` for every `n ≥ 1` and hence locally finite over `slInf F`.
3. **Centralizers of `slN F n` and `slInf F` in `Wtilde F`** (`lemma3_slN_centralizer`,
   `cor2_slInf_centralizer`): for `n ≥ 3`, the centralizer of `slN F n` in `Wtilde F` consists of
   multiples of `∑ i < n, x_i ∂/∂x_i` by power series in variables `≥ n` together with arbitrary
   power series in variables `≥ n` in components `l ≥ n`; the centralizer of `slInf F` is `F`
   spanned by `eulerVec F`.
4. **Vanishing of first cohomology** (`lemma4_firstCohomology_slN_eq_zero`,
   `lemma5_firstCohomology_slInf_deg_eq_zero`, `lemma6_firstCohomology_slInf_eq_zero`): every
   derivation `slN F n → WtildeDeg F k` (`n ≥ 2`), `slInf F → WtildeDeg F k` (`k ≥ -1`), and
   `slInf F → Wtilde F` is inner.

All definitions and results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04541.lemma1_cartesianSum_isLocallyFinite`.
- `Papers.arxiv_2507_04541.WtildeDeg`, `Papers.arxiv_2507_04541.mem_wtildeDeg_iff`,
  `Papers.arxiv_2507_04541.wtildeDeg_toSubmodule`, `Papers.arxiv_2507_04541.projWtildeDeg`,
  `Papers.arxiv_2507_04541.projWtildeDeg_apply_coeff`.
- `Papers.arxiv_2507_04541.lemma2_slN_isLocallyFinite`,
  `Papers.arxiv_2507_04541.cor1_slInf_isLocallyFinite`.
- `Papers.arxiv_2507_04541.lemma3_slN_centralizer`,
  `Papers.arxiv_2507_04541.cor2_slInf_centralizer`.
- `Papers.arxiv_2507_04541.lemma4_firstCohomology_slN_eq_zero`,
  `Papers.arxiv_2507_04541.lemma5_firstCohomology_slInf_deg_eq_zero`,
  `Papers.arxiv_2507_04541.lemma6_firstCohomology_slInf_eq_zero`.

## Source correspondence

Formalizes Section 2 (`\label{Lemma1}`, lines 129–278) of
`new_paper1-3.tex` (`arXiv:2507.04541`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04541

open scoped BigOperators DirectSum Papers.arxiv_2507_04541

/-! ### Private Algebraic and Power-Series Helpers -/

private lemma monomDegree_add (m₁ m₂ : ℕ →₀ ℕ) :
    ((m₁ + m₂).sum fun _ e ↦ e) = (m₁.sum fun _ e ↦ e) + (m₂.sum fun _ e ↦ e) :=
  map_add Finsupp.degree m₁ m₂

private lemma monomDegree_single (i k : ℕ) : ((Finsupp.single i k : ℕ →₀ ℕ).sum fun _ e ↦ e) = k :=
  Finsupp.degree_single i k

private lemma coeff_X_mul_series {F : Type*} [CommRing F] (j : ℕ) (f : SeriesX F) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X j * f) =
      if 1 ≤ m j then MvPowerSeries.coeff (m - Finsupp.single j 1) f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]; simp [Finsupp.single_le_iff]

private lemma coeff_pderiv_series {F : Type*} [CommRing F] (i : ℕ) (f : SeriesX F) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.pderiv i f) =
      MvPowerSeries.coeff (m + Finsupp.single i 1) f * ((m i + 1 : ℕ) : F) := by
  rw [MvPowerSeries.coeff_pderiv]; simp

private lemma coeff_X_mul_pderiv_series {F : Type*} [CommRing F] (j i : ℕ) (f : SeriesX F)
    (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X j * MvPowerSeries.pderiv i f) =
      if 1 ≤ m j then
        MvPowerSeries.coeff ((m - Finsupp.single j 1) + Finsupp.single i 1) f *
          ((((m - Finsupp.single j 1 : ℕ →₀ ℕ) i + 1 : ℕ)) : F)
      else 0 := by
  rw [coeff_X_mul_series]; split_ifs <;> [rw [coeff_pderiv_series]; rfl]

private lemma monomDegree_sub_single_add_single (m : ℕ →₀ ℕ) {j i : ℕ} (hm : 1 ≤ m j) :
    (((m - Finsupp.single j 1) + Finsupp.single i 1).sum fun _ e ↦ e) = m.sum fun _ e ↦ e := by
  rw [monomDegree_add, monomDegree_single]
  have hsum : ((m - Finsupp.single j 1) + Finsupp.single j 1).sum (fun _ e ↦ e) =
      m.sum fun _ e ↦ e := by rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm)]
  rw [monomDegree_add, monomDegree_single] at hsum; omega

private lemma finsupp_sub_add_apply (m : ℕ →₀ ℕ) (a b x : ℕ) :
    ((m - Finsupp.single a 1 + Finsupp.single b 1 : ℕ →₀ ℕ) x) =
      (m x - if a = x then 1 else 0) + if b = x then 1 else 0 := by
  simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]

private lemma finsupp_add_single_apply (m : ℕ →₀ ℕ) (a x : ℕ) :
    ((m + Finsupp.single a 1 : ℕ →₀ ℕ) x) = m x + if a = x then 1 else 0 := by
  simp [Finsupp.add_apply, Finsupp.single_apply]

private lemma coeff_elemVecWInf_lie_wtilde {F : Type*} [Field F] (j i : ℕ) (w : Wtilde F)
    (l : ℕ) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (⁅elemVecWInf F j i, w⁆ l) =
      MvPowerSeries.coeff m (MvPowerSeries.X j * MvPowerSeries.pderiv i (w l)) -
        (if l = i then MvPowerSeries.coeff m (w j) else 0) := by
  have heq : elemVecWInf F j i = ⟨elemVec j i, elemVec_mem_wInf j i⟩ :=
    Subtype.ext (elemVecWInf_coe F j i)
  rw [heq, lie_elemVec_wtilde_apply, map_sub]; split_ifs <;> simp

private lemma add_mem_deg_pred {F : Type*} [Field F] (P : ℤ → Prop) {w₁ w₂ : Wtilde F}
    (hw₁ : ∀ l m, MvPowerSeries.coeff m (w₁ l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1))
    (hw₂ : ∀ l m, MvPowerSeries.coeff m (w₂ l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1)) :
    ∀ l m, MvPowerSeries.coeff m ((w₁ + w₂) l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1) := by
  intro l m h; rw [wtilde_add_apply, map_add] at h; by_contra hP
  rw [by_contra fun hc ↦ hP (hw₁ l m hc), by_contra fun hc ↦ hP (hw₂ l m hc), add_zero] at h
  exact h rfl

private lemma glInf_lie_mem_deg_pred {F : Type*} [Field F] (P : ℤ → Prop) {w : Wtilde F}
    (hw : ∀ l m, MvPowerSeries.coeff m (w l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1))
    {x : WInf F} (hx : x ∈ glInf F) :
    ∀ l m, MvPowerSeries.coeff m (⁅x, w⁆ l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1) := by
  let K : LieSubalgebra F (WInf F) :=
    { carrier := { y : WInf F | ∀ w' : Wtilde F,
        (∀ l m, MvPowerSeries.coeff m (w' l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1)) →
        ∀ l m, MvPowerSeries.coeff m (⁅y, w'⁆ l) ≠ 0 → P (((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1) }
      zero_mem' := fun _ _ _ _ hne ↦ by simp at hne
      add_mem' := fun {y₁ y₂} hy₁ hy₂ w' hw' ↦ by
        simpa only [add_lie] using add_mem_deg_pred P (hy₁ w' hw') (hy₂ w' hw')
      smul_mem' := fun c {y} hy w' hw' l m hne ↦ by
        rw [smul_lie, wtilde_smul_apply, map_smul, smul_eq_mul] at hne
        exact hy w' hw' l m (right_ne_zero_of_mul hne)
      lie_mem' := fun {y₁ y₂} hy₁ hy₂ w' hw' l m hne ↦ by
        rw [lie_lie, wtilde_sub_apply, map_sub] at hne; by_contra hP
        rw [by_contra fun hc ↦ hP (hy₁ ⁅y₂, w'⁆ (hy₂ w' hw') l m hc),
          by_contra fun hc ↦ hP (hy₂ ⁅y₁, w'⁆ (hy₁ w' hw') l m hc), sub_zero] at hne
        exact hne rfl }
  have hle : glInf F ≤ K := by
    rw [glInf_eq_lieSpan, LieSubalgebra.lieSpan_le]
    rintro _ ⟨⟨j, i⟩, rfl⟩ w' hw' l m hne; by_contra hP; apply hne
    rw [coeff_elemVecWInf_lie_wtilde, coeff_X_mul_pderiv_series]
    have h1 : (if 1 ≤ m j then
        MvPowerSeries.coeff ((m - Finsupp.single j 1) + Finsupp.single i 1) (w' l) *
          ((((m - Finsupp.single j 1 : ℕ →₀ ℕ) i + 1 : ℕ) : F)) else 0) = 0 := by
      split_ifs with hmj
      · have hc : MvPowerSeries.coeff ((m - Finsupp.single j 1) + Finsupp.single i 1)
            (w' l) = 0 := by_contra fun hnz ↦ by
          have hdeg := hw' l _ hnz
          rw [monomDegree_sub_single_add_single m hmj] at hdeg; exact hP hdeg
        rw [hc, zero_mul]
      · rfl
    have h2 : (if l = i then MvPowerSeries.coeff m (w' j) else 0) = 0 := by
      split_ifs <;> [exact by_contra fun hnz ↦ hP (hw' j m hnz); rfl]
    rw [h1, h2, sub_zero]
  exact hle hx w hw

/-! ### Cartesian Sums of Finitely Many Finite-Dimensional Module Types -/

section Lemma1

open scoped LieModule.Pi

/-- Let `L` be a finite-dimensional Lie algebra over a field `F`, `s : ℕ`, `M : Fin s → Type*`
finite-dimensional `L`-modules, and `V : I → Type*` a family of `L`-modules each `L`-module
isomorphic to one of the `M j`. Then both the Cartesian product `∀ i : I, V i` and the direct
sum `⨁ i : I, V i` are locally finite-dimensional `L`-modules. -/
theorem lemma1_cartesianSum_isLocallyFinite
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {s : ℕ} (M : Fin s → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module F (M j)]
    [∀ j, LieRingModule L (M j)] [∀ j, LieModule F L (M j)]
    [∀ j, FiniteDimensional F (M j)]
    {I : Type*} (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, LieRingModule L (V i)] [∀ i, LieModule F L (V i)]
    (hiso : ∀ i : I, ∃ j : Fin s, Nonempty (V i ≃ₗ⁅F,L⁆ M j)) :
    LieModule.IsLocallyFinite F L (∀ i : I, V i) ∧
      LieModule.IsLocallyFinite F L (⨁ i : I, V i) :=
  ⟨LieModule.isLocallyFinite_pi_of_finite_types M V hiso,
    LieModule.isLocallyFinite_dfinsupp_of_finite_types M V hiso⟩

end Lemma1

/-! ### Homogeneous Degree Subspaces of `Wtilde` -/

/-- The homogeneous degree-`k` `slInf F`-submodule of `Wtilde F`, consisting of formal vector
fields `w` whose nonzero coefficients `coeff m (w l)` have total monomial degree `k + 1`. -/
noncomputable def WtildeDeg (F : Type*) [Field F] (k : ℤ) :
    LieSubmodule F (slInf F) (Wtilde F) where
  carrier := { w : Wtilde F | ∀ (l : ℕ) (m : ℕ →₀ ℕ),
    MvPowerSeries.coeff m (w l) ≠ 0 → ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k }
  zero_mem' l m h := by simp at h
  add_mem' hw₁ hw₂ := add_mem_deg_pred (· = k) hw₁ hw₂
  smul_mem' c {w} hw l m h := by
    rw [wtilde_smul_apply, map_smul, smul_eq_mul] at h
    exact hw l m (right_ne_zero_of_mul h)
  lie_mem {x w} hw l m h := by
    rw [lie_slInf_wtilde_eq] at h
    exact glInf_lie_mem_deg_pred (· = k) hw (slInf_le_glInf F x.2) l m h

@[simp]
theorem mem_wtildeDeg_iff {F : Type*} [Field F] (k : ℤ) (w : Wtilde F) :
    w ∈ WtildeDeg F k ↔ ∀ (l : ℕ) (m : ℕ →₀ ℕ),
      MvPowerSeries.coeff m (w l) ≠ 0 → ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k :=
  Iff.rfl

theorem wtildeDeg_toSubmodule {F : Type*} [Field F] (k : ℤ) :
    (WtildeDeg F k).toSubmodule =
      { carrier := { w : Wtilde F | ∀ (l : ℕ) (m : ℕ →₀ ℕ),
          MvPowerSeries.coeff m (w l) ≠ 0 → ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k }
        zero_mem' := fun l m h ↦ by simp at h
        add_mem' := fun {w₁ w₂} hw₁ hw₂ l m h ↦ by
          rw [wtilde_add_apply, map_add] at h; by_contra hk
          rw [by_contra fun hc ↦ hk (hw₁ l m hc), by_contra fun hc ↦ hk (hw₂ l m hc),
            add_zero] at h
          exact h rfl
        smul_mem' := fun c {w} hw l m h ↦ by
          rw [wtilde_smul_apply, map_smul, smul_eq_mul] at h
          exact hw l m (right_ne_zero_of_mul h) } := by
  ext w; exact mem_wtildeDeg_iff k w

noncomputable instance instLieRingModuleSlNWtildeDeg {F : Type*} [Field F] (n : ℕ) (k : ℤ) :
    LieRingModule (slN F n) (WtildeDeg F k) where
  bracket x w :=
    ⟨⁅x, w.1⁆, by
      rw [mem_wtildeDeg_iff, lie_slN_wtilde_eq]
      exact glInf_lie_mem_deg_pred (· = k) ((mem_wtildeDeg_iff k w.1).mp w.2)
        (slN_le_glInf F n x.2)⟩
  add_lie x y w := Subtype.ext (add_lie x y w.1)
  lie_add x w₁ w₂ := Subtype.ext (lie_add x w₁.1 w₂.1)
  leibniz_lie x y w := Subtype.ext (leibniz_lie x y w.1)

noncomputable instance instLieModuleSlNWtildeDeg {F : Type*} [Field F] (n : ℕ) (k : ℤ) :
    LieModule F (slN F n) (WtildeDeg F k) where
  smul_lie c x w := Subtype.ext (smul_lie c x w.1)
  lie_smul c x w := Subtype.ext (lie_smul c x w.1)

@[simp]
theorem coe_bracket_slN_wtildeDeg {F : Type*} [Field F] (n : ℕ) (k : ℤ) (x : slN F n)
    (w : WtildeDeg F k) : ((⁅x, w⁆ : WtildeDeg F k) : Wtilde F) = ⁅x, (w : Wtilde F)⁆ :=
  rfl

private noncomputable def projWtildeDegFun {F : Type*} [Field F] (k : ℤ) (w : Wtilde F) :
    Wtilde F :=
  fun l m ↦ if ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k then MvPowerSeries.coeff m (w l) else 0

private lemma projWtildeDegFun_mem {F : Type*} [Field F] (k : ℤ) (w : Wtilde F) :
    projWtildeDegFun k w ∈ WtildeDeg F k := by
  rw [mem_wtildeDeg_iff]; intro l m hne; by_contra hm
  exact hne (ite_eq_right_iff.mpr fun h ↦ (hm h).elim)

/-- Projection from `Wtilde F` onto the homogeneous degree-`k` submodule `WtildeDeg F k` as an
`slInf F`-Lie module homomorphism. -/
noncomputable def projWtildeDeg (F : Type*) [Field F] (k : ℤ) :
    Wtilde F →ₗ⁅F,slInf F⁆ WtildeDeg F k where
  toFun w := ⟨projWtildeDegFun k w, projWtildeDegFun_mem k w⟩
  map_add' w₁ w₂ := Subtype.ext (wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ by
    change (if _ = k then MvPowerSeries.coeff m ((w₁ + w₂) l) else 0) =
      (if _ = k then MvPowerSeries.coeff m (w₁ l) else 0) +
      (if _ = k then MvPowerSeries.coeff m (w₂ l) else 0)
    split_ifs <;> simp)
  map_smul' c w := Subtype.ext (wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ by
    change (if _ = k then MvPowerSeries.coeff m ((c • w) l) else 0) =
      c * (if _ = k then MvPowerSeries.coeff m (w l) else 0)
    split_ifs <;> simp)
  map_lie' {x w} := by
    apply Subtype.ext; refine wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_
    let w' : Wtilde F := projWtildeDegFun k w
    have hw' : w' ∈ WtildeDeg F k := projWtildeDegFun_mem k w
    change (if ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k then
        MvPowerSeries.coeff m (⁅x, w⁆ l) else 0) = MvPowerSeries.coeff m (⁅x, w'⁆ l)
    rw [lie_slInf_wtilde_eq, lie_slInf_wtilde_eq]
    have hrem : ∀ l' m', MvPowerSeries.coeff m' ((w - w') l') ≠ 0 →
        ((m'.sum fun _ e ↦ e : ℕ) : ℤ) - 1 ≠ k := fun l' m' hne hm' ↦ by
      rw [wtilde_sub_apply, map_sub] at hne; apply hne
      have hc : MvPowerSeries.coeff m' (w' l') = MvPowerSeries.coeff m' (w l') :=
        ite_eq_left_iff.mpr fun h ↦ (h hm').elim
      rw [hc, sub_self]
    split_ifs with hm
    · conv_lhs => rw [← add_sub_cancel w' w]
      rw [lie_add, wtilde_add_apply, map_add]
      have h0 : MvPowerSeries.coeff m (⁅(x : WInf F), w - w'⁆ l) = 0 := by_contra fun hnz ↦
        glInf_lie_mem_deg_pred (· ≠ k) hrem (slInf_le_glInf F x.2) l m hnz hm
      rw [h0, add_zero]
    · symm; exact by_contra fun hnz ↦
        hm (glInf_lie_mem_deg_pred (· = k) hw' (slInf_le_glInf F x.2) l m hnz)

@[simp]
theorem projWtildeDeg_apply_coeff {F : Type*} [Field F] (k : ℤ) (w : Wtilde F) (l : ℕ)
    (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m ((projWtildeDeg F k w).1 l) =
      if ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k then MvPowerSeries.coeff m (w l) else 0 := by
  rw [projWtildeDeg]; rfl

/-! ### Local Finiteness of `WtildeDeg` over `slN` and `slInf` -/

section Lemma2AndCor1

private noncomputable def liftToFinN {n : ℕ} (m : Fin n →₀ ℕ) : ℕ →₀ ℕ := m.mapDomain Fin.val

private lemma liftToFinN_apply_of_lt {n : ℕ} (m : Fin n →₀ ℕ) {i : ℕ} (hi : i < n) :
    liftToFinN m i = m ⟨i, hi⟩ :=
  Finsupp.mapDomain_apply_of_injective Fin.val_injective m ⟨i, hi⟩

private lemma liftToFinN_apply_of_ge {n : ℕ} (m : Fin n →₀ ℕ) {i : ℕ} (hi : n ≤ i) :
    liftToFinN m i = 0 :=
  Finsupp.mapDomain_of_notMem_range m i fun ⟨j, hj⟩ ↦ Nat.not_lt_of_ge hi (hj ▸ j.2)

private noncomputable def truncTail (n : ℕ) (m : ℕ →₀ ℕ) : ℕ →₀ ℕ := by
  classical
  exact m.filter (fun i ↦ n ≤ i)

private noncomputable def truncHead (n : ℕ) (m : ℕ →₀ ℕ) : Fin n →₀ ℕ := by
  classical
  exact (m.subtypeDomain (fun i ↦ i < n)).mapDomain (fun a ↦ ⟨a.1, a.2⟩)

private lemma truncTail_apply_lt (n : ℕ) (m : ℕ →₀ ℕ) {i : ℕ} (hi : i < n) :
    truncTail n m i = 0 := by
  classical
  exact Finsupp.filter_apply_neg _ _ (Nat.not_le_of_lt hi)

private lemma truncTail_apply_ge (n : ℕ) (m : ℕ →₀ ℕ) {i : ℕ} (hi : n ≤ i) :
    truncTail n m i = m i := by
  classical
  exact Finsupp.filter_apply_pos _ _ hi

private lemma truncHead_apply {n : ℕ} (m : ℕ →₀ ℕ) (j : Fin n) : truncHead n m j = m j.1 := by
  have hinj : Function.Injective (fun a : { i : ℕ // i < n } ↦ (⟨a.1, a.2⟩ : Fin n)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ Subtype.ext (congrArg Fin.val hab)
  rw [truncHead, ← show (fun a : { i : ℕ // i < n } ↦ (⟨a.1, a.2⟩ : Fin n)) ⟨j.1, j.2⟩ = j
    from rfl, Finsupp.mapDomain_apply_of_injective hinj]
  exact Finsupp.subtypeDomain_apply

private lemma liftToFinN_truncHead_add_truncTail (n : ℕ) (m : ℕ →₀ ℕ) :
    liftToFinN (truncHead n m) + truncTail n m = m := by
  ext i; rw [Finsupp.add_apply]; by_cases hi : i < n
  · rw [liftToFinN_apply_of_lt _ hi, truncTail_apply_lt n m hi, add_zero, truncHead_apply]
  · have hge := Nat.not_lt.mp hi
    rw [liftToFinN_apply_of_ge _ hge, truncTail_apply_ge n m hge, zero_add]

private lemma truncHead_liftToFinN_add_tail (n : ℕ) (m₀ : Fin n →₀ ℕ) {m' : ℕ →₀ ℕ}
    (hm' : ∀ i < n, m' i = 0) : truncHead n (liftToFinN m₀ + m') = m₀ := by
  ext j
  rw [truncHead_apply, Finsupp.add_apply, liftToFinN_apply_of_lt _ j.2, hm' j.1 j.2, add_zero]

private lemma truncTail_liftToFinN_add_tail (n : ℕ) (m₀ : Fin n →₀ ℕ) {m' : ℕ →₀ ℕ}
    (hm' : ∀ i < n, m' i = 0) : truncTail n (liftToFinN m₀ + m') = m' := by
  ext i; by_cases hi : i < n
  · rw [truncTail_apply_lt n _ hi, hm' i hi]
  · have hge := Nat.not_lt.mp hi
    rw [truncTail_apply_ge n _ hge, Finsupp.add_apply, liftToFinN_apply_of_ge _ hge, zero_add]

private lemma degree_eq_truncHead_add_truncTail (n : ℕ) (m : ℕ →₀ ℕ) :
    m.degree = (truncHead n m).degree + (truncTail n m).degree := by
  conv_lhs => rw [← liftToFinN_truncHead_add_truncTail n m]
  rw [map_add, liftToFinN, Finsupp.degree_mapDomain]

private abbrev PolyXHomog (F : Type*) [Field F] (n i : ℕ) :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin n) F i)

private lemma finiteDimensional_polyXHomog (F : Type*) [Field F] (n i : ℕ) :
    FiniteDimensional F (PolyXHomog F n i) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) F i)

private noncomputable def slNEndPolyX {F : Type*} [Field F] (n : ℕ) (x : slN F n) :
    Derivation F (MvPolynomial (Fin n) F) (MvPolynomial (Fin n) F) :=
  MvPolynomial.mkDerivation F fun j ↦
    ∑ i : Fin n, ((slEquivSlN F n).symm x).1 i j • MvPolynomial.X i

private lemma slNEndPolyX_X {F : Type*} [Field F] (n : ℕ) (x : slN F n) (j : Fin n) :
    slNEndPolyX n x (MvPolynomial.X j) =
      ∑ i : Fin n, ((slEquivSlN F n).symm x).1 i j • MvPolynomial.X i :=
  MvPolynomial.mkDerivation_X F _ j

private lemma slNEndPolyX_apply_eq {F : Type*} [Field F] (n : ℕ) (x : slN F n)
    (p : MvPolynomial (Fin n) F) :
    slNEndPolyX n x p =
      ∑ j : Fin n, ∑ i : Fin n,
        ((slEquivSlN F n).symm x).1 i j • (MvPolynomial.X i * MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, smul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, slNEndPolyX_X, hp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, smul_eq_mul, mul_add, smul_add,
      Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    · simp only [Finset.mul_sum, mul_smul_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
    · symm; rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, mul_one, Finset.mul_sum, mul_smul_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring
      · intro k _ hkj
        simp only [Pi.single_eq_of_ne hkj.symm, mul_zero, smul_zero, Finset.sum_const_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma slEquivSlN_symm_lie {F : Type*} [Field F] {n : ℕ} (x y : slN F n) (i j : Fin n) :
    ((slEquivSlN F n).symm ⁅x, y⁆).1 i j =
      ∑ r : Fin n, (((slEquivSlN F n).symm x).1 i r * ((slEquivSlN F n).symm y).1 r j -
        ((slEquivSlN F n).symm y).1 i r * ((slEquivSlN F n).symm x).1 r j) := by
  rw [(slEquivSlN F n).symm.map_lie x y]
  change ((((slEquivSlN F n).symm x).1 * ((slEquivSlN F n).symm y).1 -
      ((slEquivSlN F n).symm y).1 * ((slEquivSlN F n).symm x).1) i j) = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]

private lemma slNEndPolyX_add {F : Type*} [Field F] (n : ℕ) (x y : slN F n) :
    slNEndPolyX n (x + y) = slNEndPolyX n x + slNEndPolyX n y :=
  MvPolynomial.derivation_ext fun k ↦ by
    change slNEndPolyX n (x + y) (MvPolynomial.X k) =
      slNEndPolyX n x (MvPolynomial.X k) + slNEndPolyX n y (MvPolynomial.X k)
    simp only [slNEndPolyX_X, map_add, AddMemClass.coe_add, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib]

private lemma slNEndPolyX_smul {F : Type*} [Field F] (n : ℕ) (c : F) (x : slN F n) :
    slNEndPolyX n (c • x) = c • slNEndPolyX n x :=
  MvPolynomial.derivation_ext fun k ↦ by
    change slNEndPolyX n (c • x) (MvPolynomial.X k) = c • slNEndPolyX n x (MvPolynomial.X k)
    simp only [slNEndPolyX_X, map_smul, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
      ← mul_smul, Finset.smul_sum]

private lemma slNEndPolyX_lie {F : Type*} [Field F] (n : ℕ) (x y : slN F n) :
    slNEndPolyX n ⁅x, y⁆ = ⁅slNEndPolyX n x, slNEndPolyX n y⁆ := by
  refine MvPolynomial.derivation_ext fun k ↦ ?_
  change slNEndPolyX n ⁅x, y⁆ (MvPolynomial.X k) =
    slNEndPolyX n x (slNEndPolyX n y (MvPolynomial.X k)) -
      slNEndPolyX n y (slNEndPolyX n x (MvPolynomial.X k))
  simp_rw [slNEndPolyX_X, slEquivSlN_symm_lie, Finset.sum_smul, sub_smul, Finset.sum_sub_distrib,
    map_sum, Derivation.map_smul, slNEndPolyX_X, Finset.smul_sum, smul_smul]
  congr 1 <;> [skip; skip] <;>
    exact (Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm])

private lemma slNEndPolyX_mem_homog {F : Type*} [Field F] (n d : ℕ) (x : slN F n)
    {p : MvPolynomial (Fin n) F} (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) F d) :
    slNEndPolyX n x p ∈ MvPolynomial.homogeneousSubmodule (Fin n) F d := by
  rw [slNEndPolyX_apply_eq, MvPolynomial.mem_homogeneousSubmodule]
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]; refine MvPolynomial.IsHomogeneous.C_mul (fun m hm ↦ ?_) _
  rw [MvPolynomial.coeff_X_mul'] at hm; split_ifs at hm with hmi
  · rw [MvPolynomial.coeff_pderiv] at hm
    have hpnz : p.coeff (m - Finsupp.single i 1 + Finsupp.single j 1) ≠ 0 :=
      fun hc ↦ by simp [hc] at hm
    have hdeg_w : ∀ q : Fin n →₀ ℕ, q.degree = q.weight (1 : Fin n → ℕ) := fun q ↦ by
      rw [Finsupp.degree_eq_weight_one]; rfl
    have hdeg : (m - Finsupp.single i 1 + Finsupp.single j 1).degree = d :=
      (hdeg_w _).trans (hp hpnz)
    have hsingle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi))
    have hsum : (m - Finsupp.single i 1 + Finsupp.single i 1).degree = m.degree := by
      rw [tsub_add_cancel_of_le hsingle]
    rw [map_add, Finsupp.degree_single] at hdeg hsum
    have hw : m.weight (1 : Fin n → ℕ) = m.degree := (hdeg_w m).symm
    omega
  · exact (hm rfl).elim

private lemma wx_sum_apply_X {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (g : ι → WX F) (k : ℕ) :
    (∑ a ∈ s, g a) (MvPolynomial.X k) = ∑ a ∈ s, g a (MvPolynomial.X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma wInf_sum_apply_X {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (g : ι → WInf F) (k : ℕ) :
    ((∑ a ∈ s, g a : WInf F) : WX F) (MvPolynomial.X k) =
      ∑ a ∈ s, (g a : WX F) (MvPolynomial.X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : ((∑ b ∈ insert a s, g b : WInf F) : WX F) =
        (g a : WX F) + ((∑ b ∈ s, g b : WInf F) : WX F) := by rw [Finset.sum_insert ha]; rfl
    rw [hsub, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma slN_val_eq_sum_elemVec {F : Type*} [Field F] {n : ℕ} (x : slN F n) :
    (x : WInf F) =
      ∑ i : Fin n, ∑ j : Fin n, ((slEquivSlN F n).symm x).1 i j • elemVecWInf F i.1 j.1 := by
  let A := (slEquivSlN F n).symm x
  have hx : (x : WInf F) = (slEquivSlN F n A : WInf F) := by simp [A]
  rw [hx]; refine Subtype.ext (wx_ext fun k ↦ ?_)
  have h1 := congrArg (fun D : WX F ↦ D (MvPolynomial.X k)) (slEquivSlN_apply_val F n A)
  change ((slEquivSlN F n A : WInf F) : WX F) (MvPolynomial.X k) = _ at h1
  rw [h1, wx_sum_apply_X, wInf_sum_apply_X]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wx_sum_apply_X, wInf_sum_apply_X]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : ((A.1 i j • elemVecWInf F i.1 j.1 : WInf F) : WX F) =
      A.1 i j • elemVec (F := F) i.1 j.1 := by rw [SetLike.val_smul, elemVecWInf_coe]
  rw [hs]

private lemma wtilde_sum_coeff {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (g : ι → Wtilde F) (l : ℕ) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m ((∑ a ∈ s, g a) l) = ∑ a ∈ s, MvPowerSeries.coeff m (g a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wtilde_add_apply, map_add, Finset.sum_insert ha, ih]

private lemma slN_lie_wtilde_apply_coeff {F : Type*} [Field F] {n : ℕ} (x : slN F n)
    (w : Wtilde F) (l : ℕ) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (⁅x, w⁆ l) =
      (∑ i : Fin n, ∑ j : Fin n, ((slEquivSlN F n).symm x).1 i j *
        (if 1 ≤ m i.1 then
          MvPowerSeries.coeff ((m - Finsupp.single i.1 1) + Finsupp.single j.1 1) (w l) *
            ((((m - Finsupp.single i.1 1 : ℕ →₀ ℕ) j.1 + 1 : ℕ)) : F)
        else 0)) -
      (if hl : l < n then
        ∑ i : Fin n, ((slEquivSlN F n).symm x).1 i ⟨l, hl⟩ * MvPowerSeries.coeff m (w i.1)
      else 0) := by
  have hsum : ⁅x, w⁆ = ∑ i : Fin n, ∑ j : Fin n,
      ((slEquivSlN F n).symm x).1 i j • ⁅elemVecWInf F i.1 j.1, w⁆ := by
    rw [lie_slN_wtilde_eq, slN_val_eq_sum_elemVec x]; simp only [sum_lie, smul_lie]
  rw [hsum, wtilde_sum_coeff]
  simp_rw [wtilde_sum_coeff, wtilde_smul_apply, map_smul, smul_eq_mul,
    coeff_elemVecWInf_lie_wtilde, coeff_X_mul_pderiv_series, mul_sub, Finset.sum_sub_distrib]
  congr 1; split_ifs with hl
  · rw [Finset.sum_comm]
    refine (Finset.sum_eq_single ⟨l, hl⟩ (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (Finset.sum_congr rfl fun i _ ↦ by simp)
    have hne : l ≠ j.1 := fun h ↦ hj (Fin.ext h.symm); simp [hne]
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : l ≠ j.1 := fun h ↦ hl (h ▸ j.2); simp [hne]

private lemma slNEndPolyX_coeff {F : Type*} [Field F] {n : ℕ} (x : slN F n)
    (p : MvPolynomial (Fin n) F) (m₀ : Fin n →₀ ℕ) :
    (slNEndPolyX n x p).coeff m₀ =
      ∑ i : Fin n, ∑ j : Fin n, ((slEquivSlN F n).symm x).1 i j *
        (if 1 ≤ m₀ i then
          p.coeff ((m₀ - Finsupp.single i 1) + Finsupp.single j 1) *
            ((((m₀ - Finsupp.single i 1 : Fin n →₀ ℕ) j + 1 : ℕ)) : F)
        else 0) := by
  classical
  rw [slNEndPolyX_apply_eq]; simp_rw [MvPolynomial.coeff_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X_mul']; congr 1
  by_cases hi : 1 ≤ m₀ i
  · have hmem : i ∈ m₀.support := Finsupp.mem_support_iff.mpr (Nat.one_le_iff_ne_zero.mp hi)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim), ite_eq_left_iff.mpr (fun h ↦ (h hi).elim),
      MvPolynomial.coeff_pderiv, Nat.cast_add, Nat.cast_one]
  · have hnot : i ∉ m₀.support :=
      fun hmem ↦ hi (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem))
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]

private noncomputable instance instLieRingModulePolyXHomog {F : Type*} [Field F] (n i : ℕ) :
    LieRingModule (slN F n) (PolyXHomog F n i) where
  bracket x p := ⟨slNEndPolyX n x p.1, slNEndPolyX_mem_homog n i x p.2⟩
  add_lie x y p := Subtype.ext <| by
    change slNEndPolyX n (x + y) p.1 = slNEndPolyX n x p.1 + slNEndPolyX n y p.1
    rw [slNEndPolyX_add]; rfl
  lie_add x p q := Subtype.ext (map_add (slNEndPolyX n x) p.1 q.1)
  leibniz_lie x y p := Subtype.ext <| by
    change slNEndPolyX n x (slNEndPolyX n y p.1) =
      slNEndPolyX n ⁅x, y⁆ p.1 + slNEndPolyX n y (slNEndPolyX n x p.1)
    rw [slNEndPolyX_lie]; change _ = (slNEndPolyX n x (slNEndPolyX n y p.1) -
      slNEndPolyX n y (slNEndPolyX n x p.1)) + _; abel

private noncomputable instance instLieModulePolyXHomog {F : Type*} [Field F] (n i : ℕ) :
    LieModule F (slN F n) (PolyXHomog F n i) where
  smul_lie c x p := Subtype.ext <| by
    change slNEndPolyX n (c • x) p.1 = c • slNEndPolyX n x p.1; rw [slNEndPolyX_smul]; rfl
  lie_smul c x p := Subtype.ext ((slNEndPolyX n x).map_smul c p.1)

private abbrev HeadTuple (F : Type*) [Field F] (n i : ℕ) := Fin n → PolyXHomog F n i

private noncomputable def headCorr {F : Type*} [Field F] {n i : ℕ} (x : slN F n)
    (f : HeadTuple F n i) (l : Fin n) : PolyXHomog F n i :=
  ⟨∑ r : Fin n, ((slEquivSlN F n).symm x).1 r l • (f r).1,
    (MvPolynomial.homogeneousSubmodule (Fin n) F i).sum_mem fun r _ ↦
      (MvPolynomial.homogeneousSubmodule (Fin n) F i).smul_mem _ (f r).2⟩

private noncomputable def headBracket {F : Type*} [Field F] {n i : ℕ} (x : slN F n)
    (f : HeadTuple F n i) : HeadTuple F n i := fun l ↦ ⁅x, f l⁆ - headCorr x f l

private noncomputable instance instLieRingModuleHeadTuple {F : Type*} [Field F] (n i : ℕ) :
    LieRingModule (slN F n) (HeadTuple F n i) where
  bracket := headBracket
  add_lie x y f := funext fun l ↦ Subtype.ext <| by
    change ⁅x + y, f l⁆.1 - (headCorr (x + y) f l).1 =
      (⁅x, f l⁆.1 - (headCorr x f l).1) + (⁅y, f l⁆.1 - (headCorr y f l).1)
    rw [add_lie]; change ⁅x, f l⁆.1 + ⁅y, f l⁆.1 - _ = _
    have hc : (headCorr (x + y) f l).1 = (headCorr x f l).1 + (headCorr y f l).1 := by
      dsimp only [headCorr]; rw [map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [AddMemClass.coe_add, Matrix.add_apply, add_smul]
    rw [hc]; abel
  lie_add x f g := funext fun l ↦ Subtype.ext <| by
    change ⁅x, f l + g l⁆.1 - (headCorr x (f + g) l).1 =
      (⁅x, f l⁆.1 - (headCorr x f l).1) + (⁅x, g l⁆.1 - (headCorr x g l).1)
    rw [lie_add]; change ⁅x, f l⁆.1 + ⁅x, g l⁆.1 - _ = _
    have hc : (headCorr x (f + g) l).1 = (headCorr x f l).1 + (headCorr x g l).1 := by
      dsimp only [headCorr]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change ((slEquivSlN F n).symm x).1 r l • (f r + g r).1 = _
        rw [AddMemClass.coe_add, smul_add]
    rw [hc]; abel
  leibniz_lie x y f := funext fun l ↦ Subtype.ext <| by
    let A := (slEquivSlN F n).symm x; let B := (slEquivSlN F n).symm y
    change ⁅x, ⁅y, f l⁆ - headCorr y f l⁆.1 - (headCorr x (headBracket y f) l).1 =
      (⁅⁅x, y⁆, f l⁆.1 - (headCorr ⁅x, y⁆ f l).1) +
        (⁅y, ⁅x, f l⁆ - headCorr x f l⁆.1 - (headCorr y (headBracket x f) l).1)
    have hX1 : ⁅x, headCorr y f l⁆.1 = ∑ r : Fin n, B.1 r l • ⁅x, f r⁆.1 := by
      change slNEndPolyX n x (∑ r : Fin n, B.1 r l • (f r).1) =
        ∑ r : Fin n, B.1 r l • slNEndPolyX n x (f r).1
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ (slNEndPolyX n x).map_smul _ _
    have hY1 : ⁅y, headCorr x f l⁆.1 = ∑ r : Fin n, A.1 r l • ⁅y, f r⁆.1 := by
      change slNEndPolyX n y (∑ r : Fin n, A.1 r l • (f r).1) =
        ∑ r : Fin n, A.1 r l • slNEndPolyX n y (f r).1
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ (slNEndPolyX n y).map_smul _ _
    rw [lie_sub, lie_sub]; simp only [AddSubgroupClass.coe_sub, hX1, hY1, leibniz_lie x y (f l)]
    change (⁅⁅x, y⁆, f l⁆.1 + ⁅y, ⁅x, f l⁆⁆.1) - _ - _ = _
    have hAB : (headCorr ⁅x, y⁆ f l).1 =
        (∑ r : Fin n, ∑ s : Fin n, (A.1 r s * B.1 s l) • (f r).1) -
        (∑ r : Fin n, ∑ s : Fin n, (B.1 r s * A.1 s l) • (f r).1) := by
      dsimp only [headCorr]; simp_rw [slEquivSlN_symm_lie, Finset.sum_smul, sub_smul,
        Finset.sum_sub_distrib]; rfl
    have hs1 : (∑ r : Fin n, A.1 r l • (headCorr y f r).1) =
        ∑ r : Fin n, ∑ s : Fin n, (B.1 r s * A.1 s l) • (f r).1 := by
      dsimp only [headCorr]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    have hs2 : (∑ r : Fin n, B.1 r l • (headCorr x f r).1) =
        ∑ r : Fin n, ∑ s : Fin n, (A.1 r s * B.1 s l) • (f r).1 := by
      dsimp only [headCorr]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    have hcx : (headCorr x (headBracket y f) l).1 =
        (∑ r : Fin n, A.1 r l • ⁅y, f r⁆.1) - ∑ r : Fin n, A.1 r l • (headCorr y f r).1 := by
      change (∑ r : Fin n, A.1 r l • (⁅y, f r⁆.1 - (headCorr y f r).1)) = _
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hcy : (headCorr y (headBracket x f) l).1 =
        (∑ r : Fin n, B.1 r l • ⁅x, f r⁆.1) - ∑ r : Fin n, B.1 r l • (headCorr x f r).1 := by
      change (∑ r : Fin n, B.1 r l • (⁅x, f r⁆.1 - (headCorr x f r).1)) = _
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hAB, hcx, hcy, hs1, hs2]; abel

private noncomputable instance instLieModuleHeadTuple {F : Type*} [Field F] (n i : ℕ) :
    LieModule F (slN F n) (HeadTuple F n i) where
  smul_lie c x f := funext fun l ↦ Subtype.ext <| by
    change ⁅c • x, f l⁆.1 - (headCorr (c • x) f l).1 = c • (⁅x, f l⁆.1 - (headCorr x f l).1)
    rw [smul_lie]; change c • ⁅x, f l⁆.1 - _ = _
    have hc : (headCorr (c • x) f l).1 = c • (headCorr x f l).1 := by
      dsimp only [headCorr]; rw [map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, mul_smul]
    rw [hc, smul_sub]
  lie_smul c x f := funext fun l ↦ Subtype.ext <| by
    have hl : ⁅x, (c • f) l⁆ = c • ⁅x, f l⁆ := lie_smul c x (f l)
    change ⁅x, (c • f) l⁆.1 - (headCorr x (c • f) l).1 = c • (⁅x, f l⁆.1 - (headCorr x f l).1)
    rw [hl]; change c • ⁅x, f l⁆.1 - _ = _
    have hc : (headCorr x (c • f) l).1 = c • (headCorr x f l).1 := by
      dsimp only [headCorr]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change ((slEquivSlN F n).symm x).1 r l • (c • f r).1 = _
        rw [SetLike.val_smul, smul_comm]
    rw [hc, smul_sub]

private lemma slN_lie_monomial_split {F : Type*} [Field F] {n : ℕ} (x : slN F n) (w : Wtilde F)
    (l : ℕ) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (⁅x, w⁆ l) =
      (∑ i : Fin n, ∑ j : Fin n, ((slEquivSlN F n).symm x).1 i j *
        (if 1 ≤ (truncHead n m) i then
          MvPowerSeries.coeff
            (liftToFinN ((truncHead n m - Finsupp.single i 1) + Finsupp.single j 1) +
              truncTail n m) (w l) *
            ((((truncHead n m - Finsupp.single i 1 : Fin n →₀ ℕ) j + 1 : ℕ)) : F)
        else 0)) -
      (if hl : l < n then
        ∑ i : Fin n, ((slEquivSlN F n).symm x).1 i ⟨l, hl⟩ * MvPowerSeries.coeff m (w i.1)
      else 0) := by
  rw [slN_lie_wtilde_apply_coeff]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hmi : m i.1 = truncHead n m i := (truncHead_apply m i).symm
  by_cases hpos : 1 ≤ m i.1
  · have hpos' : 1 ≤ truncHead n m i := hmi ▸ hpos
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hpos').elim)]
    have hm_eq : (m - Finsupp.single i.1 1) + Finsupp.single j.1 1 =
        liftToFinN ((truncHead n m - Finsupp.single i 1) + Finsupp.single j 1) +
          truncTail n m := by
      ext r; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases hr : r < n
      · rw [liftToFinN_apply_of_lt _ hr, truncTail_apply_lt n m hr, add_zero, Finsupp.add_apply,
          Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply, truncHead_apply]
        have hri : i.1 = r ↔ i = ⟨r, hr⟩ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        have hrj : j.1 = r ↔ j = ⟨r, hr⟩ := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        simp [hri, hrj]
      · have hge := Nat.not_lt.mp hr
        rw [liftToFinN_apply_of_ge _ hge, truncTail_apply_ge n m hge, zero_add]
        simp [show i.1 ≠ r from fun h ↦ hr (h ▸ i.2), show j.1 ≠ r from fun h ↦ hr (h ▸ j.2)]
    have hmj : ((m - Finsupp.single i.1 1 : ℕ →₀ ℕ) j.1) =
        ((truncHead n m - Finsupp.single i 1 : Fin n →₀ ℕ) j) := by
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply,
        truncHead_apply]
      have hij : i.1 = j.1 ↔ i = j := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [hij]
    rw [hm_eq, hmj]
  · have hpos' : ¬ 1 ≤ truncHead n m i := fun h ↦ hpos (hmi ▸ h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hpos' h).elim)]

private abbrev TailBound (n : ℕ) (k : ℤ) : Type :=
  { m' : ℕ →₀ ℕ // (∀ i < n, m' i = 0) ∧ m'.degree ≤ (k + 1).toNat }

private noncomputable def extractPoly {F : Type*} [Field F] {n : ℕ} {k : ℤ}
    (w : WtildeDeg F k) (m' : TailBound n k) (l : ℕ) :
    PolyXHomog F n ((k + 1).toNat - m'.1.degree) := by
  classical
  let hfin : { m₀ : Fin n →₀ ℕ | m₀.degree = (k + 1).toNat - m'.1.degree }.Finite :=
    Finsupp.finite_of_degree_eq _
  refine ⟨∑ m₀ ∈ hfin.toFinset,
      MvPolynomial.monomial m₀ (MvPowerSeries.coeff (liftToFinN m₀ + m'.1) (w.1 l)), ?_⟩
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m₀ hm₀ ↦
    MvPolynomial.isHomogeneous_monomial _ (hfin.mem_toFinset.mp hm₀)

private lemma extractPoly_coeff {F : Type*} [Field F] {n : ℕ} {k : ℤ}
    (w : WtildeDeg F k) (m' : TailBound n k) (l : ℕ) (m₀ : Fin n →₀ ℕ) :
    (extractPoly w m' l).1.coeff m₀ =
      if m₀.degree = (k + 1).toNat - m'.1.degree then
        MvPowerSeries.coeff (liftToFinN m₀ + m'.1) (w.1 l)
      else 0 := by
  classical
  dsimp only [extractPoly]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm₀ : m₀.degree = (k + 1).toNat - m'.1.degree
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm₀).elim), Finset.sum_eq_single m₀]
    · simp
    · intro b _ hbm; exact ite_eq_right_iff.mpr (fun h ↦ (hbm h).elim)
    · intro hnot; exact (hnot ((Finsupp.finite_of_degree_eq _).mem_toFinset.mpr hm₀)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm₀ h).elim)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    exact (hm₀ (h ▸ (Finsupp.finite_of_degree_eq _).mem_toFinset.mp hb)).elim

private lemma extractPoly_slNEndPolyX_coeff {F : Type*} [Field F] {n : ℕ} {k : ℤ}
    (x : slN F n) (w : WtildeDeg F k) (m' : TailBound n k) (l : ℕ) (m₀ : Fin n →₀ ℕ) :
    (slNEndPolyX n x (extractPoly w m' l).1).coeff m₀ =
      if m₀.degree = (k + 1).toNat - m'.1.degree then
        ∑ i : Fin n, ∑ j : Fin n, ((slEquivSlN F n).symm x).1 i j *
          (if 1 ≤ m₀ i then
            MvPowerSeries.coeff (liftToFinN ((m₀ - Finsupp.single i 1) +
              Finsupp.single j 1) + m'.1) (w.1 l) *
              ((((m₀ - Finsupp.single i 1 : Fin n →₀ ℕ) j + 1 : ℕ)) : F)
          else 0)
      else 0 := by
  rw [slNEndPolyX_coeff]; simp_rw [extractPoly_coeff]
  have hdeg_step : ∀ {i j : Fin n}, 1 ≤ m₀ i →
      ((m₀ - Finsupp.single i 1) + Finsupp.single j 1).degree = m₀.degree := fun {i j} hi ↦ by
    have hsum : (m₀ - Finsupp.single i 1 + Finsupp.single i 1).degree = m₀.degree := by
      rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
    rw [map_add, Finsupp.degree_single] at hsum ⊢; omega
  by_cases hm₀ : m₀.degree = (k + 1).toNat - m'.1.degree
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm₀).elim)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    by_cases hpos : 1 ≤ m₀ i
    · simp only [hpos, ↓reduceIte, (hdeg_step (j := j) hpos).trans hm₀]
    · simp only [hpos, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hm₀ h).elim)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hpos : 1 ≤ m₀ i
    · have hne : ((m₀ - Finsupp.single i 1) + Finsupp.single j 1).degree ≠
          (k + 1).toNat - m'.1.degree := (hdeg_step (j := j) hpos) ▸ hm₀
      simp only [hpos, ↓reduceIte, hne, zero_mul, mul_zero]
    · simp only [hpos, ↓reduceIte, mul_zero]

private lemma extractPoly_lie_head_coeff {F : Type*} [Field F] {n : ℕ} {k : ℤ}
    (x : slN F n) (w : WtildeDeg F k) (m' : TailBound n k) (l : Fin n) (m₀ : Fin n →₀ ℕ) :
    (extractPoly ⁅x, w⁆ m' l.1).1.coeff m₀ =
      (slNEndPolyX n x (extractPoly w m' l.1).1 -
        ∑ r : Fin n, ((slEquivSlN F n).symm x).1 r l • (extractPoly w m' r.1).1).coeff m₀ := by
  rw [extractPoly_coeff, MvPolynomial.coeff_sub, extractPoly_slNEndPolyX_coeff,
    MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, extractPoly_coeff]
  by_cases hm₀ : m₀.degree = (k + 1).toNat - m'.1.degree
  · simp only [hm₀, ↓reduceIte]
    change MvPowerSeries.coeff (liftToFinN m₀ + m'.1) (⁅x, w.1⁆ l.1) = _
    rw [slN_lie_monomial_split x w.1 l.1 (liftToFinN m₀ + m'.1),
      truncHead_liftToFinN_add_tail n m₀ m'.2.1, truncTail_liftToFinN_add_tail n m₀ m'.2.1]
    simp only [l.2, ↓reduceDIte]
  · simp [hm₀]

private lemma extractPoly_lie_tail_coeff {F : Type*} [Field F] {n : ℕ} {k : ℤ}
    (x : slN F n) (w : WtildeDeg F k) (m' : TailBound n k) {l : ℕ} (hl : n ≤ l)
    (m₀ : Fin n →₀ ℕ) :
    (extractPoly ⁅x, w⁆ m' l).1.coeff m₀ = (slNEndPolyX n x (extractPoly w m' l).1).coeff m₀ := by
  rw [extractPoly_coeff, extractPoly_slNEndPolyX_coeff]
  by_cases hm₀ : m₀.degree = (k + 1).toNat - m'.1.degree
  · simp only [hm₀, ↓reduceIte]
    change MvPowerSeries.coeff (liftToFinN m₀ + m'.1) (⁅x, w.1⁆ l) = _
    rw [slN_lie_monomial_split x w.1 l (liftToFinN m₀ + m'.1),
      truncHead_liftToFinN_add_tail n m₀ m'.2.1, truncTail_liftToFinN_add_tail n m₀ m'.2.1]
    simp [Nat.not_lt.mpr hl]
  · simp [hm₀]

section BlockEmbedding

open scoped LieModule.Pi

private noncomputable def wtildeDegToHead {F : Type*} [Field F] (n : ℕ) (k : ℤ) :
    WtildeDeg F k →ₗ⁅F,slN F n⁆
      (∀ m' : TailBound n k, HeadTuple F n ((k + 1).toNat - m'.1.degree)) where
  toFun w m' l := extractPoly w m' l.1
  map_add' w₁ w₂ := funext fun m' ↦ funext fun l ↦ Subtype.ext <| by
    ext m₀; change (extractPoly (w₁ + w₂) m' l.1).1.coeff m₀ =
      (extractPoly w₁ m' l.1).1.coeff m₀ + (extractPoly w₂ m' l.1).1.coeff m₀
    simp only [extractPoly_coeff]; split_ifs <;> simp
  map_smul' c w := funext fun m' ↦ funext fun l ↦ Subtype.ext <| by
    ext m₀; change (extractPoly (c • w) m' l.1).1.coeff m₀ = c * (extractPoly w m' l.1).1.coeff m₀
    simp only [extractPoly_coeff]; split_ifs <;> simp
  map_lie' {x w} := funext fun m' ↦ funext fun l ↦ Subtype.ext <| by
    ext m₀; exact extractPoly_lie_head_coeff x w m' l m₀

private noncomputable def wtildeDegToTail {F : Type*} [Field F] (n : ℕ) (k : ℤ) :
    WtildeDeg F k →ₗ⁅F,slN F n⁆
      (∀ p : TailBound n k × { l : ℕ // n ≤ l },
        PolyXHomog F n ((k + 1).toNat - p.1.1.degree)) where
  toFun w p := extractPoly w p.1 p.2.1
  map_add' w₁ w₂ := funext fun ⟨m', l⟩ ↦ Subtype.ext <| by
    ext m₀; change (extractPoly (w₁ + w₂) m' l.1).1.coeff m₀ =
      (extractPoly w₁ m' l.1).1.coeff m₀ + (extractPoly w₂ m' l.1).1.coeff m₀
    simp only [extractPoly_coeff]; split_ifs <;> simp
  map_smul' c w := funext fun ⟨m', l⟩ ↦ Subtype.ext <| by
    ext m₀; change (extractPoly (c • w) m' l.1).1.coeff m₀ = c * (extractPoly w m' l.1).1.coeff m₀
    simp only [extractPoly_coeff]; split_ifs <;> simp
  map_lie' {x w} := funext fun ⟨m', l⟩ ↦ Subtype.ext <| by
    ext m₀; exact extractPoly_lie_tail_coeff x w m' l.2 m₀

private lemma wtildeDegToHead_ker_inf_tail_ker_eq_bot {F : Type*} [Field F] (n : ℕ) {k : ℤ} :
    (wtildeDegToHead (F := F) n k).ker ⊓ (wtildeDegToTail (F := F) n k).ker = ⊥ := by
  rw [eq_bot_iff]; intro w hw
  rw [LieSubmodule.mem_inf, LieModuleHom.mem_ker, LieModuleHom.mem_ker] at hw
  rw [LieSubmodule.mem_bot]; apply Subtype.ext
  refine wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_
  change MvPowerSeries.coeff m (w.1 l) = MvPowerSeries.coeff m (0 : SeriesX F)
  rw [MvPowerSeries.coeff_zero]; by_contra hnz
  have hdeg : ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = k := (mem_wtildeDeg_iff k w.1).mp w.2 l m hnz
  have hm_deg : m.degree = (k + 1).toNat := by change ((m.degree : ℕ) : ℤ) - 1 = k at hdeg; omega
  have hsplit := degree_eq_truncHead_add_truncTail n m
  let m' : TailBound n k := ⟨truncTail n m, fun _ hi ↦ truncTail_apply_lt n m hi, by omega⟩
  have hhead_deg : (truncHead n m).degree = (k + 1).toNat - m'.1.degree := by
    change (truncHead n m).degree = (k + 1).toNat - (truncTail n m).degree; omega
  by_cases hl : l < n
  · have hc := congrArg (fun p : PolyXHomog F n _ ↦ p.1.coeff (truncHead n m))
      (congrFun (congrFun hw.1 m') ⟨l, hl⟩)
    change (extractPoly w m' l).1.coeff (truncHead n m) = 0 at hc
    rw [extractPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ (h hhead_deg).elim),
      liftToFinN_truncHead_add_truncTail n m] at hc; exact hnz hc
  · have hc := congrArg (fun p : PolyXHomog F n _ ↦ p.1.coeff (truncHead n m))
      (congrFun hw.2 (m', ⟨l, Nat.not_lt.mp hl⟩))
    change (extractPoly w m' l).1.coeff (truncHead n m) = 0 at hc
    rw [extractPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ (h hhead_deg).elim),
      liftToFinN_truncHead_add_truncTail n m] at hc; exact hnz hc

private lemma isLocallyFinite_of_inf_ker_eq_bot
    {F L W M₁ M₂ : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    [AddCommGroup W] [Module F W] [LieRingModule L W]
    [AddCommGroup M₁] [Module F M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module F M₂] [LieRingModule L M₂]
    (f : W →ₗ⁅F,L⁆ M₁) (g : W →ₗ⁅F,L⁆ M₂) (hker : f.ker ⊓ g.ker = ⊥)
    (h1 : LieModule.IsLocallyFinite F L M₁) (h2 : LieModule.IsLocallyFinite F L M₂) :
    LieModule.IsLocallyFinite F L W := by
  classical
  rw [LieModule.isLocallyFinite_iff] at h1 h2 ⊢; intro T S
  let L₁ := LieSubalgebra.lieSpan F L (T : Set L)
  let P₁ := LieSubmodule.lieSpan F L₁ ((S.image f : Finset M₁) : Set M₁)
  let P₂ := LieSubmodule.lieSpan F L₁ ((S.image g : Finset M₂) : Set M₂)
  have : Module.Finite F P₁ := h1 T (S.image f); have : Module.Finite F P₂ := h2 T (S.image g)
  let Q : LieSubmodule F L₁ W :=
    { carrier := { w : W | f w ∈ P₁ ∧ g w ∈ P₂ }
      zero_mem' := ⟨(map_zero f).symm ▸ P₁.zero_mem, (map_zero g).symm ▸ P₂.zero_mem⟩
      add_mem' := fun ha hb ↦
        ⟨(map_add f _ _).symm ▸ P₁.add_mem ha.1 hb.1, (map_add g _ _).symm ▸ P₂.add_mem ha.2 hb.2⟩
      smul_mem' := fun c {_} ha ↦
        ⟨(map_smul f c _).symm ▸ P₁.smul_mem c ha.1, (map_smul g c _).symm ▸ P₂.smul_mem c ha.2⟩
      lie_mem := fun {x _} ha ↦
        ⟨(f.map_lie x.1 _).symm ▸ P₁.lie_mem (x := x) ha.1,
          (g.map_lie x.1 _).symm ▸ P₂.lie_mem (x := x) ha.2⟩ }
  have hle : LieSubmodule.lieSpan F L₁ (S : Set W) ≤ Q :=
    LieSubmodule.lieSpan_le.mpr fun _ hw ↦
      ⟨LieSubmodule.subset_lieSpan (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)),
        LieSubmodule.subset_lieSpan (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))⟩
  let q : LieSubmodule.lieSpan F L₁ (S : Set W) →ₗ[F] P₁ × P₂ :=
    { toFun := fun w ↦ (⟨f w.1, (hle w.2).1⟩, ⟨g w.1, (hle w.2).2⟩)
      map_add' := fun a b ↦ Prod.ext (Subtype.ext (map_add f a.1 b.1))
        (Subtype.ext (map_add g a.1 b.1))
      map_smul' := fun c a ↦ Prod.ext (Subtype.ext (map_smul f c a.1))
        (Subtype.ext (map_smul g c a.1)) }
  refine Module.Finite.of_injective q fun a b hab ↦ ?_
  have hf_sub : f (a.1 - b.1) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg (fun p : P₁ × P₂ ↦ p.1.1) hab
  have hg_sub : g (a.1 - b.1) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg (fun p : P₁ × P₂ ↦ p.2.1) hab
  have hbot : a.1 - b.1 ∈ f.ker ⊓ g.ker := ⟨hf_sub, hg_sub⟩
  rw [hker, LieSubmodule.mem_bot, sub_eq_zero] at hbot; exact Subtype.ext hbot

end BlockEmbedding

section Lemma2Main

open scoped LieModule.Pi

/-- For any `n ≥ 1` and `-1 ≤ k`, the `slN F n`-module `WtildeDeg F k` is locally
finite-dimensional. -/
theorem lemma2_slN_isLocallyFinite {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk : -1 ≤ k) : LieModule.IsLocallyFinite F (slN F n) (WtildeDeg F k) := by
  rcases n with _ | n
  · exact absurd hn (by omega)
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k + 1)
    have hd_eq : (k + 1).toNat = d := by omega
    have : FiniteDimensional F (slN F (n + 1)) :=
      (slEquivSlN F (n + 1)).toLinearEquiv.finiteDimensional
    have : ∀ i : Fin (d + 1), FiniteDimensional F (PolyXHomog F (n + 1) i.1) :=
      fun i ↦ finiteDimensional_polyXHomog F (n + 1) i.1
    have : ∀ i : Fin (d + 1), FiniteDimensional F (HeadTuple F (n + 1) i.1) :=
      fun i ↦ inferInstanceAs (FiniteDimensional F (Fin (n + 1) → PolyXHomog F (n + 1) i.1))
    have h1 := (lemma1_cartesianSum_isLocallyFinite
      (fun i : Fin (d + 1) ↦ HeadTuple F (n + 1) i.1)
      (fun m' : TailBound (n + 1) k ↦ HeadTuple F (n + 1) ((k + 1).toNat - m'.1.degree))
      fun m' ↦ ⟨⟨(k + 1).toNat - m'.1.degree, by omega⟩,
        ⟨LieModuleEquiv.refl (R := F) (L := slN F (n + 1))⟩⟩).1
    have h2 := (lemma1_cartesianSum_isLocallyFinite
      (fun i : Fin (d + 1) ↦ PolyXHomog F (n + 1) i.1)
      (fun p : TailBound (n + 1) k × { l : ℕ // n + 1 ≤ l } ↦
        PolyXHomog F (n + 1) ((k + 1).toNat - p.1.1.degree))
      fun p ↦ ⟨⟨(k + 1).toNat - p.1.1.degree, by omega⟩,
        ⟨LieModuleEquiv.refl (R := F) (L := slN F (n + 1))⟩⟩).1
    exact isLocallyFinite_of_inf_ker_eq_bot (wtildeDegToHead (n + 1) k)
      (wtildeDegToTail (n + 1) k) (wtildeDegToHead_ker_inf_tail_ker_eq_bot (n + 1)) h1 h2

end Lemma2Main

/-- For `-1 ≤ k`, the `slInf F`-module `WtildeDeg F k` is locally finite-dimensional. -/
theorem cor1_slInf_isLocallyFinite {F : Type*} [Field F] {k : ℤ} (hk : -1 ≤ k) :
    LieModule.IsLocallyFinite F (slInf F) (WtildeDeg F k) := by
  classical
  let L_sub : ℕ → LieSubalgebra F (slInf F) := fun n ↦ (slN F (n + 1)).comap (slInf F).incl
  have hmono : Monotone L_sub := fun _ _ hab _ hx ↦ slN_mono F (Nat.add_le_add_right hab 1) hx
  have hsup : ⨆ n : ℕ, L_sub n = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨m, hm⟩ := mem_slInf_iff.mp x.2; exact le_iSup L_sub m (slN_mono F (Nat.le_succ m) hm)
  refine LieModule.isLocallyFinite_iSup_of_monotone hmono hsup fun n ↦ ?_
  let e : slN F (n + 1) ≃ₗ⁅F⁆ L_sub n :=
    { toFun := fun x ↦ ⟨⟨x.1, slN_le_slInf F (n + 1) x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h2 := lemma2_slN_isLocallyFinite (F := F) (n := n + 1) (Nat.le_add_left 1 n) hk
  rw [LieModule.isLocallyFinite_iff] at h2 ⊢; intro T S
  let T' : Finset (slN F (n + 1)) := T.map ⟨e.symm, e.symm.injective⟩
  have : Module.Finite F _ := h2 T' S
  let H' := LieSubalgebra.lieSpan F (slN F (n + 1)) (T' : Set (slN F (n + 1)))
  let H := LieSubalgebra.lieSpan F (L_sub n) (T : Set (L_sub n))
  have hmap : H'.map e.toLieHom = H := by
    dsimp [H', H]; rw [LieSubalgebra.map_lieSpan]; congr 1; ext y
    simp only [T', LieEquiv.coe_toLieHom, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨a, ⟨b, hb, hab⟩, hay⟩ ↦ by subst hay; subst hab; simpa using hb,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  let P' := LieSubmodule.lieSpan F H' (S : Set (WtildeDeg F k))
  let P := LieSubmodule.lieSpan F H (S : Set (WtildeDeg F k))
  let P'_H : LieSubmodule F H (WtildeDeg F k) :=
    { P'.toSubmodule with
      lie_mem := fun {y m} hm ↦ by
        obtain ⟨x, hx, hxy⟩ := (LieSubalgebra.mem_map e.toLieHom H' y.1).mp (hmap.symm ▸ y.2)
        have hx' : e x ∈ H := hmap ▸ (LieSubalgebra.mem_map e.toLieHom H' (e x)).mpr ⟨x, hx, rfl⟩
        rw [show y = ⟨e x, hx'⟩ from Subtype.ext hxy.symm]; exact P'.lie_mem (x := ⟨x, hx⟩) hm }
  let P_H' : LieSubmodule F H' (WtildeDeg F k) :=
    { P.toSubmodule with
      lie_mem := fun {x m} hm ↦ by
        have hx' : e x.1 ∈ H :=
          hmap ▸ (LieSubalgebra.mem_map e.toLieHom H' (e x.1)).mpr ⟨x.1, x.2, rfl⟩
        exact P.lie_mem (x := ⟨e x.1, hx'⟩) hm }
  have hP_eq : P.toSubmodule = P'.toSubmodule := le_antisymm
    (LieSubmodule.lieSpan_le (N := P'_H).mpr fun _ hs ↦ LieSubmodule.subset_lieSpan hs)
    (LieSubmodule.lieSpan_le (N := P_H').mpr fun _ hs ↦ LieSubmodule.subset_lieSpan hs)
  exact Module.Finite.equiv (LinearEquiv.ofEq P'.toSubmodule P.toSubmodule hP_eq.symm)

end Lemma2AndCor1

/-! ### Centralizers of `slN` and `slInf` in `Wtilde` -/

section Lemma3AndCor2

private lemma pderiv_eq_zero_iff_coeff_zero {F : Type*} [Field F] [CharZero F] (i : ℕ)
    (f : SeriesX F) :
    MvPowerSeries.pderiv i f = 0 ↔ ∀ m : ℕ →₀ ℕ, m i ≠ 0 → MvPowerSeries.coeff m f = 0 := by
  constructor
  · intro hf m hm
    have hc := congrArg (MvPowerSeries.coeff (m - Finsupp.single i 1)) hf
    rw [MvPowerSeries.coeff_zero, coeff_pderiv_series, Finsupp.sub_add_single_one_cancel hm] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · intro h; ext m; rw [MvPowerSeries.coeff_zero, coeff_pderiv_series]
    rw [h _ (by simp : ((m + Finsupp.single i 1 : ℕ →₀ ℕ) i) ≠ 0), zero_mul]

private lemma X_mul_pderiv_eq_self {F : Type*} [CommRing F] (j : ℕ) (f : SeriesX F)
    (hf : ∀ m : ℕ →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 → m j = 1) :
    MvPowerSeries.X j * MvPowerSeries.pderiv j f = f := by
  ext m; rw [coeff_X_mul_pderiv_series]
  by_cases hmj : 1 ≤ m j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmj).elim),
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmj)]
    by_cases hcf : MvPowerSeries.coeff m f = 0 <;> simp [hcf, hf m]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmj h).elim)]; symm; by_contra hcf; have := hf m hcf; omega

private lemma coeff_X_mul_pderiv_self_eq {F : Type*} [CommRing F] (i : ℕ) (f : SeriesX F)
    (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      (m i : F) * MvPowerSeries.coeff m f := by
  rw [coeff_X_mul_pderiv_series]
  by_cases hi : 1 ≤ m i
  · have hmi : (m - Finsupp.single i 1 : ℕ →₀ ℕ) i + 1 = m i := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim),
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), hmi, mul_comm]
  · have h0 : m i = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim), h0, Nat.cast_zero, zero_mul]

private lemma X_mul_pderiv_eq_X_mul_pderiv_iff {F : Type*} [Field F] [CharZero F]
    (i j : ℕ) (f : SeriesX F) :
    MvPowerSeries.X i * MvPowerSeries.pderiv i f = MvPowerSeries.X j * MvPowerSeries.pderiv j f ↔
      ∀ m : ℕ →₀ ℕ, MvPowerSeries.coeff m f ≠ 0 → m i = m j := by
  constructor
  · intro heq m hm
    have hc := congrArg (MvPowerSeries.coeff m) heq
    rw [coeff_X_mul_pderiv_self_eq, coeff_X_mul_pderiv_self_eq] at hc
    have hsub0 : ((m i : F) - (m j : F)) * MvPowerSeries.coeff m f = 0 := by linear_combination hc
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hm))
  · intro h; ext m; rw [coeff_X_mul_pderiv_self_eq, coeff_X_mul_pderiv_self_eq]
    by_cases hm : MvPowerSeries.coeff m f = 0 <;> simp [hm, h m]

private lemma seriesX_mul_X_cancel {F : Type*} [CommRing F] {a b : SeriesX F} {i : ℕ}
    (h : a * MvPowerSeries.X i = b * MvPowerSeries.X i) : a = b := by
  ext d; have h1 := congrArg (MvPowerSeries.coeff (d + Finsupp.single i 1)) h
  rw [mul_comm a, mul_comm b, coeff_X_mul_series, coeff_X_mul_series] at h1; simpa using h1

/-- Characterization of the centralizer of `slN F n` in `Wtilde F` for `n ≥ 3`. -/
theorem lemma3_slN_centralizer {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 3 ≤ n)
    (w : Wtilde F) :
    (∀ x : slN F n, ⁅x, w⁆ = 0) ↔
      ∃ (a : SeriesX F) (b : ℕ → SeriesX F),
        (∀ m, MvPowerSeries.coeff m a ≠ 0 → ∀ i < n, m i = 0) ∧
        (∀ l ≥ n, ∀ m, MvPowerSeries.coeff m (b l) ≠ 0 → ∀ i < n, m i = 0) ∧
        (∀ l < n, w l = a * MvPowerSeries.X l) ∧
        (∀ l ≥ n, w l = b l) := by
  constructor
  · intro hcent
    have helem : ∀ {j i : ℕ}, j < n → i < n → j ≠ i →
        ⁅(⟨elemVec j i, elemVec_mem_wInf j i⟩ : WInf F), w⁆ = 0 := fun {j i} hj hi hji ↦
      (Subtype.ext (elemVecWInf_coe F j i) :
        (elemVecWInf F j i : WInf F) = ⟨elemVec j i, elemVec_mem_wInf j i⟩) ▸
        ((lie_slN_wtilde_eq n ⟨elemVecWInf F j i, elemVecWInf_mem_slN hj hi hji⟩ w).symm.trans
          (hcent ⟨elemVecWInf F j i, elemVecWInf_mem_slN hj hi hji⟩))
    have hcartan : ∀ {i j : ℕ}, i < n → j < n →
        ⁅(⟨cartanVec i j, cartanVec_mem_wInf i j⟩ : WInf F), w⁆ = 0 := fun {i j} hi hj ↦
      (Subtype.ext (cartanVecWInf_coe F i j) :
        (cartanVecWInf F i j : WInf F) = ⟨cartanVec i j, cartanVec_mem_wInf i j⟩) ▸
        ((lie_slN_wtilde_eq n ⟨cartanVecWInf F i j, cartanVecWInf_mem_slN hi hj⟩ w).symm.trans
          (hcent ⟨cartanVecWInf F i j, cartanVecWInf_mem_slN hi hj⟩))
    have htail_vars : ∀ l ≥ n, ∀ m, MvPowerSeries.coeff m (w l) ≠ 0 → ∀ i < n, m i = 0 := by
      intro l hl m hm i hi
      obtain ⟨j, hj, hji⟩ : ∃ j < n, j ≠ i :=
        if hi0 : i = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, fun h ↦ hi0 h.symm⟩
      have h0 := congrArg (fun u : Wtilde F ↦ u l) (helem hj hi hji)
      rw [wtilde_zero_apply, lie_elemVec_wtilde_apply,
        ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero] at h0
      have hpd : MvPowerSeries.pderiv i (w l) = 0 := by
        ext d; rw [MvPowerSeries.coeff_zero]
        have h1 := congrArg (MvPowerSeries.coeff (d + Finsupp.single j 1)) h0
        rw [MvPowerSeries.coeff_zero, coeff_X_mul_series] at h1; simpa using h1
      exact by_contra fun hmi ↦ hm ((pderiv_eq_zero_iff_coeff_zero i (w l)).mp hpd m hmi)
    have hhead_eq_deg : ∀ {l i j : ℕ}, l < n → i < n → j < n → l ≠ i → l ≠ j → i ≠ j →
        ∀ m, MvPowerSeries.coeff m (w l) ≠ 0 → m i = m j := by
      intro l i j hl hi hj hli hlj _ m hm
      have h0 := congrArg (fun u : Wtilde F ↦ u l) (hcartan hi hj)
      rw [wtilde_zero_apply, lie_cartanVec_wtilde_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hli h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hlj h).elim), sub_zero, add_zero] at h0
      exact (X_mul_pderiv_eq_X_mul_pderiv_iff i j (w l)).mp (sub_eq_zero.mp h0) m hm
    have hhead_kill : ∀ {l r : ℕ}, l < n → r < n → l ≠ r →
        ∀ m, MvPowerSeries.coeff m (w l) ≠ 0 → m r = 0 := by
      intro l r hl hr hlr m hm
      obtain ⟨j, hj, hjl, hjr⟩ : ∃ j < n, j ≠ l ∧ j ≠ r :=
        if h0 : 0 ≠ l ∧ 0 ≠ r then ⟨0, by omega, h0.1, h0.2⟩
        else if h1 : 1 ≠ l ∧ 1 ≠ r then ⟨1, by omega, h1.1, h1.2⟩
        else ⟨2, by omega, by omega, by omega⟩
      have hsame : ∀ k, (∀ s < n, s ≠ l → m s = k) → k = 0 := by
        intro k hk; by_contra hknz
        have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hknz
        let m' : ℕ →₀ ℕ := (m - Finsupp.single j 1) + Finsupp.single l 1
        have h0 := congrArg (fun u : Wtilde F ↦ u l) (helem hj hl hjl)
        rw [wtilde_zero_apply, lie_elemVec_wtilde_apply,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at h0
        have hc := congrArg (MvPowerSeries.coeff m') h0
        rw [MvPowerSeries.coeff_zero, map_sub, coeff_X_mul_pderiv_series] at hc
        have hm'j : m' j = k - 1 := by simp [m', finsupp_sub_add_apply, hjl.symm, hk j hj hjl]
        have hfirst : (if 1 ≤ m' j then
            MvPowerSeries.coeff ((m' - Finsupp.single j 1) + Finsupp.single l 1) (w l) *
              ((((m' - Finsupp.single j 1 : ℕ →₀ ℕ) l + 1 : ℕ)) : F) else 0) = 0 := by
          split_ifs with hj1
          · have hneq : MvPowerSeries.coeff ((m' - Finsupp.single j 1) + Finsupp.single l 1)
                (w l) = 0 := by_contra fun hnz ↦ by
              have hsame' := hhead_eq_deg hl hj hr hjl.symm hlr hjr _ hnz
              have hjval : ((m' - Finsupp.single j 1 + Finsupp.single l 1 : ℕ →₀ ℕ) j) = k - 2 := by
                simp [finsupp_sub_add_apply, hjl.symm, hm'j]; omega
              have hrval : ((m' - Finsupp.single j 1 + Finsupp.single l 1 : ℕ →₀ ℕ) r) = k := by
                simp [m', finsupp_sub_add_apply, hjr, hlr, hk r hr hlr.symm]
              omega
            rw [hneq, zero_mul]
          · rfl
        rw [hfirst, zero_sub, neg_eq_zero] at hc
        have h1' := congrArg (fun u : Wtilde F ↦ u l) (helem hl hj hjl.symm)
        rw [wtilde_zero_apply, lie_elemVec_wtilde_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hjl h.symm).elim), sub_zero] at h1'
        have hc'' := congrArg (MvPowerSeries.coeff m') h1'
        rw [MvPowerSeries.coeff_zero, coeff_X_mul_pderiv_series] at hc''
        have hm'l : 1 ≤ m' l := by simp [m', finsupp_sub_add_apply]
        have hsub_m' : (m' - Finsupp.single l 1) + Finsupp.single j 1 = m := by
          ext s; simp only [m', finsupp_sub_add_apply]
          by_cases hsl : s = l
          · subst hsl; simp [hjl]
          · by_cases hsj : s = j
            · subst hsj; have hmj : m s = k := hk s hj hjl
              simp [hjl.symm, hmj]; omega
            · simp [Ne.symm hsl, Ne.symm hsj]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hm'l).elim), hsub_m'] at hc''
        exact hm ((mul_eq_zero.mp hc'').resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
      refine hsame (m r) fun s hs hsl ↦
        if hsr : s = r then hsr ▸ rfl else hhead_eq_deg hl hs hr hsl.symm hlr hsr m hm
    have hhead_X_mul : ∀ {l i : ℕ}, l < n → i < n → l ≠ i →
        w l = MvPowerSeries.X l * MvPowerSeries.pderiv i (w i) := fun {l i} hl hi hli ↦ by
      have h0 := congrArg (fun u : Wtilde F ↦ u i) (helem hl hi hli)
      rw [wtilde_zero_apply, lie_elemVec_wtilde_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at h0; exact (sub_eq_zero.mp h0).symm
    have hhead_deg_one : ∀ {l : ℕ}, l < n →
        ∀ m, MvPowerSeries.coeff m (w l) ≠ 0 → m l = 1 := by
      intro l hl m hm
      obtain ⟨i, hi, hil⟩ : ∃ i < n, i ≠ l :=
        if hl0 : l = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, fun h ↦ hl0 h.symm⟩
      have hc := congrArg (MvPowerSeries.coeff m) (hhead_X_mul hl hi hil.symm)
      rw [coeff_X_mul_pderiv_series] at hc
      by_cases hml : 1 ≤ m l
      · have hne_sub : MvPowerSeries.coeff ((m - Finsupp.single l 1) + Finsupp.single i 1)
            (w i) ≠ 0 := fun h0 ↦
          hm (by rwa [ite_eq_left_iff.mpr (fun h ↦ (h hml).elim), h0, zero_mul] at hc)
        have hkill := hhead_kill hi hl hil _ hne_sub
        have hval : ((m - Finsupp.single l 1 + Finsupp.single i 1 : ℕ →₀ ℕ) l) = m l - 1 := by
          simp [finsupp_sub_add_apply, hil]
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hml h).elim)] at hc; exact (hm hc).elim
    let a : SeriesX F := MvPowerSeries.pderiv 0 (w 0)
    have ha_vars : ∀ m, MvPowerSeries.coeff m a ≠ 0 → ∀ i < n, m i = 0 := by
      intro m hm i hi; dsimp only [a] at hm; rw [coeff_pderiv_series] at hm
      have hnz := left_ne_zero_of_mul hm
      by_cases hi0 : i = 0
      · subst hi0; have h1 := hhead_deg_one (by omega : 0 < n) _ hnz; simp at h1; omega
      · have h0 := hhead_kill (by omega : 0 < n) hi (fun h ↦ hi0 h.symm) _ hnz
        rwa [finsupp_add_single_apply, ite_eq_right_iff.mpr (fun h ↦ (hi0 h.symm).elim),
          add_zero] at h0
    have hw_head : ∀ l < n, w l = a * MvPowerSeries.X l := fun l hl ↦ by
      by_cases hl0 : l = 0
      · subst hl0; rw [mul_comm]
        exact (X_mul_pderiv_eq_self 0 (w 0) (hhead_deg_one (by omega : 0 < n))).symm
      · rw [mul_comm, hhead_X_mul hl (by omega : 0 < n) hl0]
    refine ⟨a, w, ha_vars, htail_vars, hw_head, fun _ _ ↦ rfl⟩
  · rintro ⟨a, b, ha, hb, hw_head, hw_tail⟩ x
    rw [lie_slN_wtilde_eq, slN_val_eq_sum_elemVec x]; simp only [sum_lie, smul_lie]
    refine wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_
    rw [wtilde_zero_apply, MvPowerSeries.coeff_zero, wtilde_sum_coeff]
    simp_rw [wtilde_sum_coeff, wtilde_smul_apply, map_smul, smul_eq_mul,
      coeff_elemVecWInf_lie_wtilde]
    have hpderiv_tail : ∀ {l i : ℕ}, n ≤ l → i < n → MvPowerSeries.pderiv i (w l) = 0 := by
      intro l i hl hi; rw [hw_tail l hl, pderiv_eq_zero_iff_coeff_zero]
      exact fun m' hm' ↦ by_contra fun hnz ↦ hm' (hb l hl m' hnz i hi)
    have hpderiv_head : ∀ {l i : ℕ}, l < n → i < n →
        MvPowerSeries.pderiv i (w l) = if l = i then a else 0 := by
      intro l i hl hi; rw [hw_head l hl, (MvPowerSeries.pderiv i).leibniz, smul_eq_mul,
        smul_eq_mul, MvPowerSeries.pderiv_X]
      have hpa : MvPowerSeries.pderiv i a = 0 := by
        rw [pderiv_eq_zero_iff_coeff_zero]
        exact fun m' hm' ↦ by_contra fun hnz ↦ hm' (ha m' hnz i hi)
      rw [hpa, mul_zero, add_zero]; by_cases hli : l = i <;> simp [hli]
    by_cases hl : l < n
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hpderiv_head hl j.2]; by_cases hlj : l = j.1 <;> simp [hlj, hw_head i.1 i.2, mul_comm a]
    · have hge : n ≤ l := Nat.not_lt.mp hl
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hli : l ≠ j.1 := fun h ↦ hl (h ▸ j.2); simp [hli, hpderiv_tail hge j.2]

/-- The centralizer of `slInf F` in `Wtilde F` is the 1-dimensional subspace `F • eulerVec F`. -/
theorem cor2_slInf_centralizer {F : Type*} [Field F] [CharZero F] (w : Wtilde F) :
    (∀ x : slInf F, ⁅x, w⁆ = 0) ↔ ∃ c : F, w = c • eulerVec F := by
  constructor
  · intro hcent
    have hn : ∀ n ≥ 3, ∃ (a : SeriesX F) (b : ℕ → SeriesX F),
        (∀ m, MvPowerSeries.coeff m a ≠ 0 → ∀ i < n, m i = 0) ∧
        (∀ l ≥ n, ∀ m, MvPowerSeries.coeff m (b l) ≠ 0 → ∀ i < n, m i = 0) ∧
        (∀ l < n, w l = a * MvPowerSeries.X l) ∧ (∀ l ≥ n, w l = b l) := fun n hn3 ↦
      (lemma3_slN_centralizer hn3 w).mp fun x ↦ by
        have h0 := hcent ⟨x.1, slN_le_slInf F n x.2⟩
        rw [lie_slN_wtilde_eq]
        rwa [lie_slInf_wtilde_eq] at h0
    obtain ⟨a3, _, _, _, hw3_head, _⟩ := hn 3 le_rfl
    let c : F := MvPowerSeries.coeff 0 a3
    refine ⟨c, wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_⟩
    rw [wtilde_smul_apply, eulerVec_apply, map_smul, smul_eq_mul]
    let N := max 3 (max l (m.support.sup id + 1)) + 1
    obtain ⟨aN, _, _, _, hwN_head, _⟩ := hn N (by omega)
    have ha_eq : a3 = aN :=
      seriesX_mul_X_cancel ((hw3_head 0 (by omega)).symm.trans (hwN_head 0 (by omega)))
    have haN_const : ∀ d ≠ 0, MvPowerSeries.coeff d aN = 0 := fun d hd ↦ by
      obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hd
      let M := max N (r + 1); obtain ⟨aM, _, haM, _, hwM_head, _⟩ := hn M (by omega)
      have ha_eqM : aN = aM :=
        seriesX_mul_X_cancel ((hwN_head 0 (by omega)).symm.trans (hwM_head 0 (by omega)))
      rw [ha_eqM]; exact by_contra fun hnz ↦ hr (haM d hnz r (by omega))
    have ha3_const : a3 = MvPowerSeries.C c := by
      ext d; by_cases hd : d = 0
      · subst hd; simp [c]
      · rw [ha_eq, haN_const d hd]; simp [MvPowerSeries.coeff_C, hd]
    rw [hwN_head l (by omega), ← ha_eq, ha3_const, ← MvPowerSeries.smul_eq_C_mul,
      map_smul, smul_eq_mul]
  · rintro ⟨c, rfl⟩ x; rw [lie_smul, smul_eq_zero]; right; rw [lie_slInf_wtilde_eq]
    obtain ⟨n, hn⟩ := mem_slInf_iff.mp x.2
    have h3 : (∀ x' : slN F (max 3 n), ⁅x', eulerVec F⁆ = 0) := by
      rw [lemma3_slN_centralizer (le_max_left 3 n)]
      refine ⟨1, fun l ↦ MvPowerSeries.X l, ?_, ?_, ?_, ?_⟩
      · intro m hm i _; by_contra hmi
        have hzero : m = 0 := by_contra fun hne ↦
          hm (by rw [MvPowerSeries.coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim)
        subst hzero; exact hmi rfl
      · intro l hl m hm i hi; change MvPowerSeries.coeff m (MvPowerSeries.X l) ≠ 0 at hm
        rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial] at hm; split_ifs at hm with hml
        · subst hml; simp [show l ≠ i by omega]
        · exact (hm rfl).elim
      · intro l _; rw [one_mul, eulerVec_apply]
      · intro l _; rw [eulerVec_apply]
    have h0 := h3 ⟨(x : WInf F), slN_mono F (le_max_right 3 n) hn⟩; rwa [lie_slN_wtilde_eq] at h0

end Lemma3AndCor2

/-! ### Vanishing of First Cohomology `H¹(sl_n, Wtilde_k)` and `H¹(sl_∞, Wtilde)` -/

section Lemma4To6

/-- For `n ≥ 2` and `-1 ≤ k`, every `F`-linear Lie derivation from `slN F n` to `WtildeDeg F k`
is inner (`H¹(slN F n, WtildeDeg F k) = 0`). -/
theorem lemma4_firstCohomology_slN_eq_zero {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : -1 ≤ k)
    (d : LieDerivation F (slN F n) (WtildeDeg F k)) :
    ∃ v : WtildeDeg F k, LieDerivation.inner F (slN F n) (WtildeDeg F k) v = d := by
  classical
  have hfinL : FiniteDimensional F (slN F n) := (slEquivSlN F n).toLinearEquiv.finiteDimensional
  have hkill_sl : LieAlgebra.IsKilling F (LieAlgebra.SpecialLinear.sl (Fin n) F) :=
    LieAlgebra.SpecialLinear.isKilling_sl (by simpa using hn)
  have hkill : LieAlgebra.IsKilling F (slN F n) := LieAlgebra.isKilling_of_equiv (slEquivSlN F n)
  let b := Module.finBasis F (slN F n)
  let S : Finset (WtildeDeg F k) := Finset.univ.image (fun i ↦ d (b i))
  let V := LieSubmodule.lieSpan F (slN F n) (S : Set (WtildeDeg F k))
  have hloc := lemma2_slN_isLocallyFinite (F := F) (by omega : 1 ≤ n) hk
  have hfinV : FiniteDimensional F V := by
    let T : Finset (slN F n) := Finset.univ.image b
    let L₁ := LieSubalgebra.lieSpan F (slN F n) (T : Set (slN F n))
    let V₁ := LieSubmodule.lieSpan F L₁ (S : Set (WtildeDeg F k))
    have hT : L₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [← b.sum_repr x]
      exact L₁.sum_mem fun i _ ↦ L₁.smul_mem _ (LieSubalgebra.subset_lieSpan
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hfin' := (LieModule.isLocallyFinite_iff F (slN F n) (WtildeDeg F k)).mp hloc T S
    have hV_le : V.toSubmodule ≤ V₁.toSubmodule :=
      LieSubmodule.lieSpan_le (N := { V₁.toSubmodule with
        lie_mem := fun {x m} hm ↦ V₁.lie_mem (x := ⟨x, hT ▸ LieSubalgebra.mem_top x⟩) hm }).mpr
        fun _ hs ↦ LieSubmodule.subset_lieSpan hs
    exact Module.Finite.of_injective (Submodule.inclusion hV_le) (Submodule.inclusion_injective _)
  have hd_mem : ∀ x : slN F n, d x ∈ V := fun x ↦ by
    rw [← b.sum_repr x, map_sum]
    exact V.sum_mem fun i _ ↦ (map_smul d _ _).symm ▸ V.smul_mem _
      (LieSubmodule.subset_lieSpan
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let dV : LieDerivation F (slN F n) V :=
    { toLinearMap := ⟨⟨fun x ↦ ⟨d x, hd_mem x⟩, fun x y ↦ Subtype.ext (map_add d x y)⟩,
        fun c x ↦ Subtype.ext (map_smul d c x)⟩
      leibniz' := fun x y ↦ Subtype.ext (d.apply_lie_eq_sub x y) }
  obtain ⟨v, hv⟩ := LieDerivation.IsKilling.exists_eq_inner dV
  exact ⟨v.1, LieDerivation.ext fun x ↦ congrArg Subtype.val (LieDerivation.congr_fun hv x)⟩

private noncomputable def eulerFin {F : Type*} [CommRing F] (n : ℕ) : Wtilde F :=
  fun i ↦ if i < n then MvPowerSeries.X i else 0

private lemma eulerFin_mem_wtildeDeg_zero {F : Type*} [Field F] (n : ℕ) :
    eulerFin (F := F) n ∈ WtildeDeg F 0 := by
  rw [mem_wtildeDeg_iff]; intro l m hne; dsimp only [eulerFin] at hne
  split_ifs at hne with hl
  · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial] at hne; split_ifs at hne with hm
    · subst hm; rw [monomDegree_single]; norm_num
    · exact (hne rfl).elim
  · simp at hne

private lemma eulerFin_centralizes_slN {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 3 ≤ n) :
    ∀ x : slN F n, ⁅x, eulerFin (F := F) n⁆ = 0 := by
  rw [lemma3_slN_centralizer hn]; refine ⟨1, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
  · intro m hm i _; by_contra hmi
    have h0 : m = 0 := by_contra fun hne ↦
      hm (by rw [MvPowerSeries.coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim)
    subst h0; exact hmi rfl
  · intro l _ m hm; simp at hm
  · intro l hl; simp [eulerFin, hl]
  · intro l hl; simp [eulerFin, Nat.not_lt.mpr hl]

private noncomputable def restrictDerivSlN {F : Type*} [Field F] {k : ℤ} (n : ℕ)
    (d : LieDerivation F (slInf F) (WtildeDeg F k)) :
    LieDerivation F (slN F n) (WtildeDeg F k) where
  toLinearMap :=
    { toFun := fun x ↦ d ⟨x.1, slN_le_slInf F n x.2⟩
      map_add' := fun x y ↦ map_add d ⟨x.1, slN_le_slInf F n x.2⟩ ⟨y.1, slN_le_slInf F n y.2⟩
      map_smul' := fun c x ↦ map_smul d c ⟨x.1, slN_le_slInf F n x.2⟩ }
  leibniz' x y := Subtype.ext (congrArg Subtype.val
    (d.apply_lie_eq_sub ⟨x.1, slN_le_slInf F n x.2⟩ ⟨y.1, slN_le_slInf F n y.2⟩))

/-- For `-1 ≤ k`, every `F`-linear Lie derivation from `slInf F` to `WtildeDeg F k` is inner
(`H¹(slInf F, WtildeDeg F k) = 0`). -/
theorem lemma5_firstCohomology_slInf_deg_eq_zero {F : Type*} [Field F] [CharZero F]
    {k : ℤ} (hk : -1 ≤ k) (d : LieDerivation F (slInf F) (WtildeDeg F k)) :
    ∃ v : WtildeDeg F k, LieDerivation.inner F (slInf F) (WtildeDeg F k) v = d := by
  classical
  have hw_raw : ∀ n : ℕ, ∃ w : WtildeDeg F k,
      (∀ x : slN F (n + 3), ⁅x, w⁆ = restrictDerivSlN (n + 3) d x) ∧
      MvPowerSeries.coeff (Finsupp.single 0 1) (w.1 0) = 0 := fun n ↦ by
    obtain ⟨w₀, hw₀⟩ := lemma4_firstCohomology_slN_eq_zero (by omega : 2 ≤ n + 3) hk
      (restrictDerivSlN (n + 3) d)
    by_cases hk0 : k = 0
    · subst hk0; let c : F := MvPowerSeries.coeff (Finsupp.single 0 1) (w₀.1 0)
      let e : WtildeDeg F 0 := ⟨eulerFin (n + 3), eulerFin_mem_wtildeDeg_zero (n + 3)⟩
      refine ⟨w₀ - c • e, fun x ↦ ?_, ?_⟩
      · have hx0 : ⁅x, e⁆ = 0 := Subtype.ext (eulerFin_centralizes_slN (by omega : 3 ≤ n + 3) x)
        rw [lie_sub, lie_smul, hx0, smul_zero, sub_zero]; exact LieDerivation.congr_fun hw₀ x
      · change MvPowerSeries.coeff (Finsupp.single 0 1) ((w₀.1 - c • e.1) 0) = 0
        rw [wtilde_sub_apply, wtilde_smul_apply, map_sub, map_smul, smul_eq_mul]
        have he0 : MvPowerSeries.coeff (Finsupp.single 0 1) (e.1 0) = 1 := by simp [e, eulerFin]
        rw [he0, mul_one, sub_self]
    · refine ⟨w₀, fun x ↦ LieDerivation.congr_fun hw₀ x, by_contra fun hnz ↦ ?_⟩
      have hdeg := (mem_wtildeDeg_iff k w₀.1).mp w₀.2 0 (Finsupp.single 0 1) hnz
      rw [monomDegree_single] at hdeg; omega
  choose w_seq hw_deriv hw_norm using hw_raw
  have hw_stab : ∀ (m : ℕ →₀ ℕ) (i n : ℕ), i < n + 3 → (∀ r ∈ m.support, r < n + 3) →
      MvPowerSeries.coeff m ((w_seq n).1 i) = MvPowerSeries.coeff m ((w_seq (n + 1)).1 i) := by
    intro m i n hi hm_sup
    have hdiff_cent : ∀ x : slN F (n + 3), ⁅x, (w_seq n).1 - (w_seq (n + 1)).1⁆ = 0 := fun x ↦ by
      let x' : slN F (n + 1 + 3) := ⟨x.1, slN_mono F (by omega : n + 3 ≤ n + 1 + 3) x.2⟩
      have hx1 := congrArg Subtype.val (hw_deriv n x)
      have hx2 := congrArg Subtype.val (hw_deriv (n + 1) x')
      change ⁅x, (w_seq n).1⁆ = _ at hx1; change ⁅x', (w_seq (n + 1)).1⁆ = _ at hx2
      rw [lie_sub, hx1, show ⁅x, (w_seq (n + 1)).1⁆ = ⁅x', (w_seq (n + 1)).1⁆ from
        by rw [lie_slN_wtilde_eq, lie_slN_wtilde_eq], hx2]; exact sub_self _
    obtain ⟨a, _, ha, _, hhead, _⟩ := (lemma3_slN_centralizer (by omega : 3 ≤ n + 3)
      ((w_seq n).1 - (w_seq (n + 1)).1)).mp hdiff_cent
    have hc_diff : MvPowerSeries.coeff m (((w_seq n).1 - (w_seq (n + 1)).1) i) = 0 := by
      rw [hhead i hi, mul_comm]
      by_cases hm_single : m = Finsupp.single i 1
      · subst hm_single
        have h0_diff : MvPowerSeries.coeff (Finsupp.single 0 1)
            (((w_seq n).1 - (w_seq (n + 1)).1) 0) = 0 := by
          rw [wtilde_sub_apply, map_sub, hw_norm n, hw_norm (n + 1), sub_self]
        rw [hhead 0 (by omega : 0 < n + 3), mul_comm a, coeff_X_mul_series] at h0_diff
        have hc0 : MvPowerSeries.coeff 0 a = 0 := by simpa using h0_diff
        rw [coeff_X_mul_series]; simpa using hc0
      · rw [coeff_X_mul_series]; split_ifs with hmi
        · have hsub_ne : m - Finsupp.single i 1 ≠ 0 := fun h0 ↦ hm_single (by
            have hadd := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi)
            rw [h0, zero_add] at hadd; exact hadd.symm)
          obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hsub_ne
          have hr_m : r ∈ m.support := Finsupp.mem_support_iff.mpr fun hm0 ↦
            hr (by simp [Finsupp.tsub_apply, hm0])
          exact by_contra fun hnz ↦ hr (ha (m - Finsupp.single i 1) hnz r (hm_sup r hr_m))
        · rfl
    rw [wtilde_sub_apply, map_sub] at hc_diff; exact sub_eq_zero.mp hc_diff
  have hw_stab_ge : ∀ (m : ℕ →₀ ℕ) (i n₁ n₂ : ℕ), i < n₁ + 3 → (∀ r ∈ m.support, r < n₁ + 3) →
      n₁ ≤ n₂ → MvPowerSeries.coeff m ((w_seq n₁).1 i) = MvPowerSeries.coeff m ((w_seq n₂).1 i) :=
    fun m i n₁ n₂ hi hm_sup hle ↦ by
      induction hle with
      | refl => rfl
      | @step n₂ hle ih =>
        exact ih.trans (hw_stab m i n₂ (Nat.lt_of_lt_of_le hi (Nat.add_le_add_right hle 3))
          fun r hr ↦ lt_of_lt_of_le (hm_sup r hr) (Nat.add_le_add_right hle 3))
  let N (i : ℕ) (m : ℕ →₀ ℕ) : ℕ := max i (m.support.sup id + 1)
  have hN_i : ∀ i m, i < N i m + 3 := fun i m ↦ by dsimp [N]; omega
  have hN_m : ∀ i m, ∀ r ∈ m.support, r < N i m + 3 := fun i m r hr ↦ by
    have hle : r ≤ m.support.sup id := Finset.le_sup (f := id) hr; dsimp [N]; omega
  let w : WtildeDeg F k := ⟨fun i m ↦ MvPowerSeries.coeff m ((w_seq (N i m)).1 i),
    fun l m hnz ↦ (mem_wtildeDeg_iff k (w_seq (N l m)).1).mp (w_seq (N l m)).2 l m hnz⟩
  refine ⟨w, LieDerivation.ext fun x ↦
    Subtype.ext (wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_)⟩
  rw [LieDerivation.inner_apply_apply]; obtain ⟨n₀, hn₀⟩ := mem_slInf_iff.mp x.2
  let M₀ := max n₀ (max (l + 1) (m.support.sup id + 2))
  let xM : slN F (M₀ + 3) := ⟨x.1, slN_mono F (by omega : n₀ ≤ M₀ + 3) hn₀⟩
  change _ = MvPowerSeries.coeff m (((restrictDerivSlN (M₀ + 3) d) xM).1 l)
  rw [← congrArg Subtype.val (hw_deriv M₀ xM)]
  change MvPowerSeries.coeff m (⁅x, w.1⁆ l) = MvPowerSeries.coeff m (⁅xM, (w_seq M₀).1⁆ l)
  rw [lie_slInf_wtilde_eq, ← lie_slN_wtilde_eq (M₀ + 3) xM w.1]
  have hcoeff_eq : ∀ (l' : ℕ) (m' : ℕ →₀ ℕ), l' < M₀ + 3 → (∀ r ∈ m'.support, r < M₀ + 3) →
      MvPowerSeries.coeff m' (w.1 l') = MvPowerSeries.coeff m' ((w_seq M₀).1 l') :=
    fun l' m' hl' hm' ↦
      (hw_stab_ge m' l' (N l' m') (max (N l' m') M₀) (hN_i l' m') (hN_m l' m')
        (le_max_left _ _)).trans (hw_stab_ge m' l' M₀ (max (N l' m') M₀) hl' hm'
          (le_max_right _ _)).symm
  rw [slN_lie_wtilde_apply_coeff xM w.1 l m, slN_lie_wtilde_apply_coeff xM (w_seq M₀).1 l m]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    by_cases hpos : 1 ≤ m i.1
    · simp only [hpos, ↓reduceIte]; congr 1
      refine hcoeff_eq l ((m - Finsupp.single i.1 1) + Finsupp.single j.1 1) (by omega) ?_
      have hM : m.support.sup id + 2 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      intro r hr; by_cases hrm : r ∈ m.support
      · have hle : r ≤ m.support.sup id := Finset.le_sup (f := id) hrm; omega
      · have hzero := Finsupp.notMem_support_iff.mp hrm
        by_cases hrj : r = j.1
        · subst hrj; omega
        · exfalso; apply Finsupp.mem_support_iff.mp hr; simp [hzero, hrj]
    · simp only [hpos, ↓reduceIte]
  · simp only [show l < M₀ + 3 by omega, ↓reduceDIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    exact hcoeff_eq i.1 m i.2 fun r hr ↦ by
      have hle : r ≤ m.support.sup id := Finset.le_sup (f := id) hr
      have hM : m.support.sup id + 2 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _); omega

/-- Every `F`-linear Lie derivation from `slInf F` to `Wtilde F` is inner
(`H¹(slInf F, Wtilde F) = 0`). -/
theorem lemma6_firstCohomology_slInf_eq_zero {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (slInf F) (Wtilde F)) :
    ∃ w : Wtilde F, LieDerivation.inner F (slInf F) (Wtilde F) w = d := by
  let dProj (d₀ : ℕ) : LieDerivation F (slInf F) (WtildeDeg F ((d₀ : ℤ) - 1)) :=
    { toLinearMap := (projWtildeDeg F ((d₀ : ℤ) - 1)).toLinearMap.comp d.toLinearMap
      leibniz' := fun x y ↦ by
        change projWtildeDeg F ((d₀ : ℤ) - 1) (d ⁅x, y⁆) =
          ⁅x, projWtildeDeg F ((d₀ : ℤ) - 1) (d y)⁆ - ⁅y, projWtildeDeg F ((d₀ : ℤ) - 1) (d x)⁆
        rw [d.apply_lie_eq_sub, map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie] }
  have hdeg : ∀ d₀ : ℕ, ∃ w : WtildeDeg F ((d₀ : ℤ) - 1),
      LieDerivation.inner F (slInf F) (WtildeDeg F ((d₀ : ℤ) - 1)) w = dProj d₀ := fun d₀ ↦
    lemma5_firstCohomology_slInf_deg_eq_zero (by omega : (-1 : ℤ) ≤ (d₀ : ℤ) - 1) (dProj d₀)
  choose w_deg hw_deg using hdeg
  let w : Wtilde F := fun l m ↦ MvPowerSeries.coeff m ((w_deg m.degree).1 l)
  refine ⟨w, LieDerivation.ext fun x ↦ wtilde_ext fun l ↦ MvPowerSeries.ext fun m ↦ ?_⟩
  rw [LieDerivation.inner_apply_apply]; let d₀ := m.degree
  have hcomp := LieDerivation.congr_fun (hw_deg d₀) x
  change ⁅x, w_deg d₀⁆ = projWtildeDeg F ((d₀ : ℤ) - 1) (d x) at hcomp
  have hcomp_m := congrArg (fun v : WtildeDeg F ((d₀ : ℤ) - 1) ↦
    MvPowerSeries.coeff m (v.1 l)) hcomp
  have hdeg_m : ((m.sum fun _ e ↦ e : ℕ) : ℤ) - 1 = (d₀ : ℤ) - 1 := rfl
  rw [projWtildeDeg_apply_coeff, ite_eq_left_iff.mpr (fun h ↦ (h hdeg_m).elim)] at hcomp_m
  rw [← hcomp_m]; obtain ⟨n, hn⟩ := mem_slInf_iff.mp x.2; let xN : slN F n := ⟨x.1, hn⟩
  have hx1 : ⁅x, w⁆ = ⁅xN, w⁆ := by rw [lie_slInf_wtilde_eq, lie_slN_wtilde_eq]
  have hx2 : ⁅x, w_deg d₀⁆.1 = ⁅xN, (w_deg d₀).1⁆ := by
    rw [LieSubmodule.coe_bracket, lie_slInf_wtilde_eq, lie_slN_wtilde_eq]
  rw [hx1, hx2, slN_lie_wtilde_apply_coeff, slN_lie_wtilde_apply_coeff]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  by_cases hpos : 1 ≤ m i.1
  · simp only [hpos, ↓reduceIte]; congr 1
    exact congrArg (fun k ↦ MvPowerSeries.coeff ((m - Finsupp.single i.1 1) +
      Finsupp.single j.1 1) ((w_deg k).1 l)) (monomDegree_sub_single_add_single m (i := j.1) hpos)
  · simp only [hpos, ↓reduceIte]

end Lemma4To6

end Papers.arxiv_2507_04541

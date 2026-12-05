module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.PuiseuxVal
public import Papers.arxiv_2503_10182.SegreQuadric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Images of Projective Lines under the $PSL_2$ Phase Valuation `VAL`

This module formalizes Section 4 ("The case of lines") of Shkolnikov–Petrov
(`arXiv:2503.10182`), computing the exact image $\mathrm{VAL}(L) \subseteq \mathrm{ConePoint}$
for every projective line $L \subset \mathbb{K}P^3$:

- **Theorem 1** (`val_image_tangent_line`): lines intersecting
  $Q(\mathbb{K})$ in a single point realize either `tangentLineConePos`
  or `tangentLineConeZero`.
- **Theorem 2** (`val_image_secant_line`): lines intersecting
  $Q(\mathbb{K})$ in two distinct points realize `secantLineConePos`,
  `secantLineConeZero`, `tangentLineConePos`, or
  `tangentLineConeZero`.
- **Quadric lines & Exhaustive Classification** (`val_image_quadric_line`,
  `projLine_quadric_trichotomy`, `val_image_projLine_classification`): lines contained in
  $Q(\mathbb{K})$ map onto a ruling line of $Q(\mathbb{C})$ at infinity (`quadricLineCone`), and
  every projective line in $\mathbb{K}P^3$ falls into one of these five shapes.

Per Section 4 (paragraph 1) of the paper, height intervals on the cone cylinder over the Puiseux
field $\mathbb{K}$ with rational exponents $\mathbb{Q}$ consist of rational heights. All proofs
use only standard Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization

public section

/-! ### Part 1: Cone-Image Shapes for Projective Lines -/

/-- Cone image shape `(1)`:
$\{r\} \times \sigma(l \setminus \{p\}) \cup ((r, \infty) \cap \mathbb{Q}) \times
\mathcal{S}|_{\{p\}} \cup \{\infty\} \times \{p\}$. -/
@[expose] def tangentLineConePos (r : ℚ) (hr : 0 < r)
    (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p : QuadricC)
    (σ : QuadricC → CircleBundle) : Set ConePoint :=
  { z | (∃ x : QuadricC, x.1 ∈ l ∧ x ≠ p ∧
          z = .cyl ⟨(r : ℝ), Rat.cast_pos.mpr hr⟩ (σ x)) ∨
        (∃ (q : ℚ) (hq : r < q) (s : CircleBundle),
          circleBundleProj s = p ∧
          z = .cyl ⟨(q : ℝ), Rat.cast_pos.mpr (lt_trans hr hq)⟩ s) ∨
        z = .base p }

/-- Cone image shape `(2)`:
$\{0\} \times \varkappa^\circ(l \setminus \{p\}) \cup ((0, \infty) \cap \mathbb{Q}) \times
\mathcal{S}|_{\{p\}} \cup \{\infty\} \times \{p\}$ for a line $l \subset \mathbb{C}P^3$ tangent
to $Q(\mathbb{C})$ at $p$ (so $l \setminus \{p\} = l \cap PSL_2(\mathbb{C})$). -/
@[expose] def tangentLineConeZero (l : Projectivization.Subspace ℂ (Mat2 ℂ))
    (p : QuadricC) : Set ConePoint :=
  { z | (∃ x : PSL2C, x.1 ∈ l ∧ z = .tip (coamoebaMap x)) ∨
        (∃ (q : ℚ) (hq : 0 < q) (s : CircleBundle),
          circleBundleProj s = p ∧
          z = .cyl ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ s) ∨
        z = .base p }

/-- Cone image shape `(3)`:
$\{r\} \times \sigma(l \setminus \{p, q\}) \cup ((r, \infty) \cap \mathbb{Q}) \times
\mathcal{S}|_{\{p, q\}} \cup \{\infty\} \times \{p, q\}$. -/
@[expose] def secantLineConePos (r : ℚ) (hr : 0 < r)
    (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p q : QuadricC)
    (σ : QuadricC → CircleBundle) : Set ConePoint :=
  { z | (∃ x : QuadricC, x.1 ∈ l ∧ x ≠ p ∧ x ≠ q ∧
          z = .cyl ⟨(r : ℝ), Rat.cast_pos.mpr hr⟩ (σ x)) ∨
        (∃ (q' : ℚ) (hq' : r < q') (s : CircleBundle),
          (circleBundleProj s = p ∨ circleBundleProj s = q) ∧
          z = .cyl ⟨(q' : ℝ), Rat.cast_pos.mpr (lt_trans hr hq')⟩ s) ∨
        z = .base p ∨ z = .base q }

/-- Cone image shape `(4)`:
$\{0\} \times \varkappa^\circ(l \setminus \{p, q\}) \cup ((0, \infty) \cap \mathbb{Q}) \times
\mathcal{S}|_{\{p, q\}} \cup \{\infty\} \times \{p, q\}$ for a line $l \subset \mathbb{C}P^3$
intersecting $Q(\mathbb{C})$ at two distinct points $p, q$. -/
@[expose] def secantLineConeZero (l : Projectivization.Subspace ℂ (Mat2 ℂ))
    (p q : QuadricC) : Set ConePoint :=
  { z | (∃ x : PSL2C, x.1 ∈ l ∧ z = .tip (coamoebaMap x)) ∨
        (∃ (q' : ℚ) (hq' : 0 < q') (s : CircleBundle),
          (circleBundleProj s = p ∨ circleBundleProj s = q) ∧
          z = .cyl ⟨(q' : ℝ), Rat.cast_pos.mpr hq'⟩ s) ∨
        z = .base p ∨ z = .base q }

/-- Cone image shape for a projective line contained in $Q(\mathbb{K})$: $\{\infty\} \times l$
for a ruling line $l \subset Q(\mathbb{C})$. -/
@[expose] def quadricLineCone (l : Projectivization.Subspace ℂ (Mat2 ℂ)) : Set ConePoint :=
  { z | ∃ q : QuadricC, q.1 ∈ l ∧ z = .base q }

/-! ### Part 2: Valuation Dominance and Non-Cancellation Helpers -/

private theorem coe_puiseux_ne_zero {x : PuiseuxC} (hx : x ≠ 0) :
    (x : HahnSeries ℚ ℂ) ≠ 0 := by
  simpa [ZeroMemClass.coe_eq_zero] using hx

private theorem hahn_orderTop_eq_coe_neg_topExp {x : PuiseuxC} (hx : x ≠ 0) :
    (x : HahnSeries ℚ ℂ).orderTop = ((-puiseuxTopExp x : ℚ) : WithTop ℚ) := by
  have hc := coe_puiseux_ne_zero hx
  have hne : (x : HahnSeries ℚ ℂ).orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.mpr hc
  have hlead : (x : HahnSeries ℚ ℂ).coeff (x : HahnSeries ℚ ℂ).order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc
  have hle : (x : HahnSeries ℚ ℂ).orderTop ≤ ((x : HahnSeries ℚ ℂ).order : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero hlead
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne
  have hcu : (x : HahnSeries ℚ ℂ).coeff u ≠ 0 := fun h0 =>
    HahnSeries.orderTop_ne_of_coeff_eq_zero h0 hu.symm
  have hge' : u ≤ (x : HahnSeries ℚ ℂ).order := WithTop.coe_le_coe.mp (hu ▸ hle)
  have hle' : (x : HahnSeries ℚ ℂ).order ≤ u := HahnSeries.order_le_of_coeff_ne_zero hcu
  rw [puiseuxTopExp_def, neg_neg, ← hu, le_antisymm hge' hle']

/-- Criterion identifying `puiseuxTopExp` and `puiseuxLead` from an order bound and leading
coefficient. -/
theorem puiseuxTopExp_and_puiseuxLead_of_coeff {x : PuiseuxC} {m : ℚ} {c : ℂ}
    (hc : c ≠ 0) (hord : ((-m : ℚ) : WithTop ℚ) ≤ (x : HahnSeries ℚ ℂ).orderTop)
    (hcoeff : (x : HahnSeries ℚ ℂ).coeff (-m) = c) :
    x ≠ 0 ∧ puiseuxTopExp x = m ∧ puiseuxLead x = c := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at hcoeff
    exact hc hcoeff.symm
  have hle : (x : HahnSeries ℚ ℂ).orderTop ≤ ((-m : ℚ) : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero (hcoeff ▸ hc)
  have heq : (x : HahnSeries ℚ ℂ).orderTop = ((-m : ℚ) : WithTop ℚ) := le_antisymm hle hord
  rw [hahn_orderTop_eq_coe_neg_topExp hx] at heq
  have hm : puiseuxTopExp x = m := by
    have := WithTop.coe_injective heq
    linarith
  exact ⟨hx, hm, by rw [puiseuxLead_def, hm, hcoeff]⟩

/-- Criterion identifying `matTopExp` and `matLead` from entrywise order bounds and leading
coefficients. -/
theorem matTopExp_and_matLead_of_coeff {M : Mat2 PuiseuxC} {m : ℚ} {M₀ : Mat2 ℂ}
    (hM₀ : M₀ ≠ 0)
    (hord : ∀ i j : Fin 2, ((-m : ℚ) : WithTop ℚ) ≤ (M i j : HahnSeries ℚ ℂ).orderTop)
    (hcoeff : ∀ i j : Fin 2, (M i j : HahnSeries ℚ ℂ).coeff (-m) = M₀ i j) :
    M ≠ 0 ∧ matTopExp M = m ∧ matLead M = M₀ := by
  have hex : ∃ i j : Fin 2, M₀ i j ≠ 0 := by
    by_contra h; push Not at h; exact hM₀ (Matrix.ext fun i j => h i j)
  rcases hex with ⟨i₀, j₀, hij₀⟩
  have hM : M ≠ 0 := by
    intro h0
    have := hcoeff i₀ j₀
    rw [h0, Matrix.zero_apply, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at this
    exact hij₀ this.symm
  have hmin_le : matMinOrder M ≤ -m := by
    have h1 := matMinOrder_le_orderTop hM i₀ j₀
    have h2 : (M i₀ j₀ : HahnSeries ℚ ℂ).orderTop ≤ ((-m : ℚ) : WithTop ℚ) :=
      HahnSeries.orderTop_le_of_coeff_ne_zero ((hcoeff i₀ j₀).symm ▸ hij₀)
    exact WithTop.coe_le_coe.mp (le_trans h1 h2)
  have hex1 : ∃ i j : Fin 2, matLead M i j ≠ 0 := by
    by_contra h; push Not at h; exact matLead_ne_zero hM (Matrix.ext fun i j => h i j)
  rcases hex1 with ⟨i₁, j₁, hij₁⟩
  have hle_min : -m ≤ matMinOrder M := by
    rw [matLead_apply] at hij₁
    have h1 : (M i₁ j₁ : HahnSeries ℚ ℂ).orderTop ≤ (matMinOrder M : WithTop ℚ) :=
      HahnSeries.orderTop_le_of_coeff_ne_zero hij₁
    exact WithTop.coe_le_coe.mp (le_trans (hord i₁ j₁) h1)
  have hmin_eq : matMinOrder M = -m := le_antisymm hmin_le hle_min
  have htop_eq : matTopExp M = m := by rw [matTopExp_def, hmin_eq, neg_neg]
  refine ⟨hM, htop_eq, ?_⟩
  ext i j
  rw [matLead_apply, hmin_eq, hcoeff i j]

private theorem hahn_coeff_eq_zero_of_lt_orderTop {x : HahnSeries ℚ ℂ} {q : ℚ}
    (hlt : (q : WithTop ℚ) < x.orderTop) : x.coeff q = 0 := by
  by_contra hne
  exact not_le_of_gt hlt (HahnSeries.orderTop_le_of_coeff_ne_zero hne)

/-- Strict dominance for scalar addition in `PuiseuxC`. -/
theorem puiseuxTopExp_add_of_gt {x y : PuiseuxC} (hx : x ≠ 0)
    (hy : y = 0 ∨ puiseuxTopExp y < puiseuxTopExp x) :
    x + y ≠ 0 ∧ puiseuxTopExp (x + y) = puiseuxTopExp x ∧ puiseuxLead (x + y) = puiseuxLead x := by
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨by simpa using hx, by simp, by simp⟩
  · have hlt : puiseuxTopExp y < puiseuxTopExp x := hy.resolve_left hy0
    have hlt_ord : ((-puiseuxTopExp x : ℚ) : WithTop ℚ) < (y : HahnSeries ℚ ℂ).orderTop := by
      rw [hahn_orderTop_eq_coe_neg_topExp hy0, WithTop.coe_lt_coe]; linarith
    have hx_ord : ((-puiseuxTopExp x : ℚ) : WithTop ℚ) ≤ (x : HahnSeries ℚ ℂ).orderTop := by
      rw [hahn_orderTop_eq_coe_neg_topExp hx]
    refine puiseuxTopExp_and_puiseuxLead_of_coeff (puiseuxLead_ne_zero hx) ?_ ?_
    · rw [AddMemClass.coe_add]
      exact le_trans (le_min hx_ord hlt_ord.le) HahnSeries.min_orderTop_le_orderTop_add
    · rw [AddMemClass.coe_add, HahnSeries.coeff_add,
        hahn_coeff_eq_zero_of_lt_orderTop hlt_ord, add_zero, ← puiseuxLead_def]

/-- Non-cancelling equal-exponent scalar addition in `PuiseuxC`. -/
theorem puiseuxTopExp_add_of_eq {x y : PuiseuxC} {m : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hmx : puiseuxTopExp x = m) (hmy : puiseuxTopExp y = m)
    (hlead : puiseuxLead x + puiseuxLead y ≠ 0) :
    x + y ≠ 0 ∧ puiseuxTopExp (x + y) = m ∧
      puiseuxLead (x + y) = puiseuxLead x + puiseuxLead y := by
  have hx_ord : ((-m : ℚ) : WithTop ℚ) ≤ (x : HahnSeries ℚ ℂ).orderTop := by
    rw [hahn_orderTop_eq_coe_neg_topExp hx, hmx]
  have hy_ord : ((-m : ℚ) : WithTop ℚ) ≤ (y : HahnSeries ℚ ℂ).orderTop := by
    rw [hahn_orderTop_eq_coe_neg_topExp hy, hmy]
  refine puiseuxTopExp_and_puiseuxLead_of_coeff hlead ?_ ?_
  · rw [AddMemClass.coe_add]
    exact le_trans (le_min hx_ord hy_ord) HahnSeries.min_orderTop_le_orderTop_add
  · rw [AddMemClass.coe_add, HahnSeries.coeff_add, ← hmx, ← puiseuxLead_def, hmx,
      ← hmy, ← puiseuxLead_def]

/-- Strict dominance for matrix addition in `Mat2 PuiseuxC`. -/
theorem matTopExp_add_of_gt {X Y : Mat2 PuiseuxC} (hX : X ≠ 0)
    (hY : Y = 0 ∨ matTopExp Y < matTopExp X) :
    X + Y ≠ 0 ∧ matTopExp (X + Y) = matTopExp X ∧ matLead (X + Y) = matLead X := by
  by_cases hY0 : Y = 0
  · subst hY0; exact ⟨by simpa using hX, by simp, by simp⟩
  · have hlt : matTopExp Y < matTopExp X := hY.resolve_left hY0
    have hlt_min : -matTopExp X < matMinOrder Y := by rw [matTopExp_def] at hlt; linarith
    refine matTopExp_and_matLead_of_coeff (matLead_ne_zero hX) (fun i j => ?_) (fun i j => ?_)
    · have h1 : ((-matTopExp X : ℚ) : WithTop ℚ) ≤ (X i j : HahnSeries ℚ ℂ).orderTop := by
        rw [matTopExp_def, neg_neg]; exact matMinOrder_le_orderTop hX i j
      have h2 : ((-matTopExp X : ℚ) : WithTop ℚ) < (Y i j : HahnSeries ℚ ℂ).orderTop :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt_min) (matMinOrder_le_orderTop hY0 i j)
      rw [Matrix.add_apply, AddMemClass.coe_add]
      exact le_trans (le_min h1 h2.le) HahnSeries.min_orderTop_le_orderTop_add
    · have h2 : ((-matTopExp X : ℚ) : WithTop ℚ) < (Y i j : HahnSeries ℚ ℂ).orderTop :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt_min) (matMinOrder_le_orderTop hY0 i j)
      rw [Matrix.add_apply, AddMemClass.coe_add, HahnSeries.coeff_add,
        hahn_coeff_eq_zero_of_lt_orderTop h2, add_zero, matTopExp_def, neg_neg, ← matLead_apply]

/-- Non-cancelling equal-exponent matrix addition in `Mat2 PuiseuxC`. -/
theorem matTopExp_add_of_eq {X Y : Mat2 PuiseuxC} {m : ℚ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hmX : matTopExp X = m) (hmY : matTopExp Y = m) (hlead : matLead X + matLead Y ≠ 0) :
    X + Y ≠ 0 ∧ matTopExp (X + Y) = m ∧ matLead (X + Y) = matLead X + matLead Y := by
  have hminX : matMinOrder X = -m := by rw [matTopExp_def] at hmX; linarith
  have hminY : matMinOrder Y = -m := by rw [matTopExp_def] at hmY; linarith
  refine matTopExp_and_matLead_of_coeff hlead (fun i j => ?_) (fun i j => ?_)
  · have h1 : ((-m : ℚ) : WithTop ℚ) ≤ (X i j : HahnSeries ℚ ℂ).orderTop :=
      hminX ▸ matMinOrder_le_orderTop hX i j
    have h2 : ((-m : ℚ) : WithTop ℚ) ≤ (Y i j : HahnSeries ℚ ℂ).orderTop :=
      hminY ▸ matMinOrder_le_orderTop hY i j
    rw [Matrix.add_apply, AddMemClass.coe_add]
    exact le_trans (le_min h1 h2) HahnSeries.min_orderTop_le_orderTop_add
  · rw [Matrix.add_apply, AddMemClass.coe_add, HahnSeries.coeff_add, Matrix.add_apply,
      matLead_apply, matLead_apply, hminX, hminY]

/-- Cancelling equal-exponent matrix addition strictly lowers `matTopExp`. -/
theorem matTopExp_add_lt_of_cancel {X Y : Mat2 PuiseuxC} {m : ℚ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hmX : matTopExp X = m) (hmY : matTopExp Y = m) (hcancel : matLead X + matLead Y = 0)
    (hXY : X + Y ≠ 0) : matTopExp (X + Y) < m := by
  have hminX : matMinOrder X = -m := by rw [matTopExp_def] at hmX; linarith
  have hminY : matMinOrder Y = -m := by rw [matTopExp_def] at hmY; linarith
  have hex : ∃ i j : Fin 2, matLead (X + Y) i j ≠ 0 := by
    by_contra h; push Not at h; exact matLead_ne_zero hXY (Matrix.ext fun i j => h i j)
  rcases hex with ⟨i, j, hij⟩
  rw [matLead_apply] at hij
  have hord_le : (((X + Y) i j : PuiseuxC) : HahnSeries ℚ ℂ).orderTop ≤
      (matMinOrder (X + Y) : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero hij
  have h1 : ((-m : ℚ) : WithTop ℚ) ≤ (X i j : HahnSeries ℚ ℂ).orderTop :=
    hminX ▸ matMinOrder_le_orderTop hX i j
  have h2 : ((-m : ℚ) : WithTop ℚ) ≤ (Y i j : HahnSeries ℚ ℂ).orderTop :=
    hminY ▸ matMinOrder_le_orderTop hY i j
  have hge : ((-m : ℚ) : WithTop ℚ) ≤ (((X + Y) i j : PuiseuxC) : HahnSeries ℚ ℂ).orderTop := by
    rw [Matrix.add_apply, AddMemClass.coe_add]
    exact le_trans (le_min h1 h2) HahnSeries.min_orderTop_le_orderTop_add
  have hc0 : (((X + Y) i j : PuiseuxC) : HahnSeries ℚ ℂ).coeff (-m) = 0 := by
    rw [Matrix.add_apply, AddMemClass.coe_add, HahnSeries.coeff_add, ← hminX, ← matLead_apply,
      hminX, ← hminY, ← matLead_apply, ← Matrix.add_apply, hcancel, Matrix.zero_apply]
  have hlt : ((-m : ℚ) : WithTop ℚ) < (((X + Y) i j : PuiseuxC) : HahnSeries ℚ ℂ).orderTop :=
    lt_of_le_of_ne hge (HahnSeries.orderTop_ne_of_coeff_eq_zero hc0).symm
  have hlt' : -m < matMinOrder (X + Y) := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hord_le)
  rw [matTopExp_def]; linarith


/-- Single Puiseux monomial $c t^q \in \mathbb{K}$. -/
noncomputable def monomPuiseux (c : ℂ) (q : ℚ) : PuiseuxC :=
  algebraMap ℂ PuiseuxC c * puiseuxT q

/-- Nonvanishing of `monomPuiseux c q` for `c ≠ 0`. -/
theorem monomPuiseux_ne_zero {c : ℂ} (hc : c ≠ 0) (q : ℚ) : monomPuiseux c q ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff (algebraMap ℂ PuiseuxC) (RingHom.injective _)).mpr hc)
    (puiseuxT_ne_zero q)

/-- Top exponent of `monomPuiseux c q` for `c ≠ 0`. -/
theorem puiseuxTopExp_monomPuiseux {c : ℂ} (hc : c ≠ 0) (q : ℚ) :
    puiseuxTopExp (monomPuiseux c q) = q := by
  rw [monomPuiseux, puiseuxTopExp_mul
    ((map_ne_zero_iff (algebraMap ℂ PuiseuxC) (RingHom.injective _)).mpr hc)
    (puiseuxT_ne_zero q), puiseuxTopExp_algebraMap, puiseuxTopExp_puiseuxT, zero_add]

/-- Leading coefficient of `monomPuiseux c q`. -/
@[simp]
theorem puiseuxLead_monomPuiseux (c : ℂ) (q : ℚ) :
    puiseuxLead (monomPuiseux c q) = c := by
  rw [monomPuiseux, puiseuxLead_mul, puiseuxLead_algebraMap, puiseuxLead_puiseuxT, mul_one]

/-- Leading coefficient of an inverse in `PuiseuxC`. -/
theorem puiseuxLead_inv {x : PuiseuxC} (hx : x ≠ 0) :
    puiseuxLead x⁻¹ = (puiseuxLead x)⁻¹ := by
  have h1 : puiseuxLead (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp,
      puiseuxLead_algebraMap]
  rw [puiseuxLead_mul] at h1
  exact (inv_eq_of_mul_eq_one_right h1).symm

/-- An entry where `matLead M i j ≠ 0` achieves `matTopExp M` with lead `matLead M i j`. -/
theorem entry_topExp_and_lead_of_matLead_ne_zero {M : Mat2 PuiseuxC} {i j : Fin 2}
    (hM : M ≠ 0) (hij : matLead M i j ≠ 0) :
    M i j ≠ 0 ∧ puiseuxTopExp (M i j) = matTopExp M ∧ puiseuxLead (M i j) = matLead M i j := by
  have hmin : ((-matTopExp M : ℚ) : WithTop ℚ) ≤ (M i j : HahnSeries ℚ ℂ).orderTop := by
    rw [matTopExp_def, neg_neg]; exact matMinOrder_le_orderTop hM i j
  have hcoeff : (M i j : HahnSeries ℚ ℂ).coeff (-matTopExp M) = matLead M i j := by
    rw [matTopExp_def, neg_neg, ← matLead_apply]
  exact puiseuxTopExp_and_puiseuxLead_of_coeff hij hmin hcoeff

/-! ### Part 3: Two-Dimensional Span Lines and Bundle Sections -/

private def spanMap2 {K : Type*} [Field K] (M₁ M₂ : Mat2 K) : (Fin 2 → K) →ₗ[K] Mat2 K where
  toFun v := v 0 • M₁ + v 1 • M₂
  map_add' u v := by simp [add_smul]; abel
  map_smul' c v := by simp [mul_smul, smul_add]

/-- Projective subspace spanned by two matrices $M_1, M_2 \in \mathrm{Mat}_2(K)$. -/
noncomputable def spanLine2 {K : Type*} [Field K] (M₁ M₂ : Mat2 K) :
    Projectivization.Subspace K (Mat2 K) :=
  (LinearMap.range (spanMap2 M₁ M₂)).projectivization

private theorem spanMap2_injective {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    Function.Injective (spanMap2 M₁ M₂) := by
  intro u v huv
  have hsub : (u 0 - v 0) • M₁ + (u 1 - v 1) • M₂ = 0 := by
    have h0 : (u 0 • M₁ + u 1 • M₂) - (v 0 • M₁ + v 1 • M₂) = 0 := sub_eq_zero.mpr huv
    rw [sub_smul, sub_smul, ← h0]; abel
  obtain ⟨h0, h1⟩ := hli _ _ hsub
  ext i; fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

/-- `spanLine2 M₁ M₂` is a projective line when $M_1, M_2$ are linearly independent. -/
theorem isProjLine_spanLine2 {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    IsProjLine K (spanLine2 M₁ M₂) := by
  rw [isProjLine_iff, spanLine2, Projectivization.Subspace.submodule.apply_symm_apply,
    LinearMap.finrank_range_of_inj (spanMap2_injective hli), Module.finrank_fin_fun]

/-- Membership of `Projectivization.mk K M hM` in `spanLine2 M₁ M₂`. -/
theorem mk_mem_spanLine2_iff {K : Type*} [Field K] {M₁ M₂ M : Mat2 K} (hM : M ≠ 0) :
    Projectivization.mk K M hM ∈ spanLine2 M₁ M₂ ↔ ∃ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = M := by
  rw [spanLine2, Submodule.mk_mem_projectivization_iff, LinearMap.mem_range]
  exact ⟨fun ⟨v, hv⟩ => ⟨v 0, v 1, hv⟩, fun ⟨c₁, c₂, hc⟩ => ⟨![c₁, c₂], hc⟩⟩

/-- Representative characterization of membership in `spanLine2 M₁ M₂`. -/
theorem mem_spanLine2_iff_rep {K : Type*} [Field K] (M₁ M₂ : Mat2 K)
    (x : ℙ K (Mat2 K)) :
    x ∈ spanLine2 M₁ M₂ ↔ ∃ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = x.rep := by
  conv_lhs => rw [← Projectivization.mk_rep x]
  exact mk_mem_spanLine2_iff x.rep_ne_zero

/-- The first generator belongs to `spanLine2 M₁ M₂`. -/
theorem spanLine2_mem_left {K : Type*} [Field K] {M₁ M₂ : Mat2 K} (hM₁ : M₁ ≠ 0) :
    Projectivization.mk K M₁ hM₁ ∈ spanLine2 M₁ M₂ :=
  (mk_mem_spanLine2_iff hM₁).mpr ⟨1, 0, by simp⟩

/-- The second generator belongs to `spanLine2 M₁ M₂`. -/
theorem spanLine2_mem_right {K : Type*} [Field K] {M₁ M₂ : Mat2 K} (hM₂ : M₂ ≠ 0) :
    Projectivization.mk K M₂ hM₂ ∈ spanLine2 M₁ M₂ :=
  (mk_mem_spanLine2_iff hM₂).mpr ⟨0, 1, by simp⟩

/-- A nontrivial linear combination of linearly independent matrices is nonzero. -/
theorem lin_comb_ne_zero {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {c₁ c₂ : K} (h : c₁ ≠ 0 ∨ c₂ ≠ 0) : c₁ • M₁ + c₂ • M₂ ≠ 0 := by
  intro h0
  obtain ⟨hc1, hc2⟩ := hli c₁ c₂ h0
  exact h.elim (fun h1 => h1 hc1) (fun h2 => h2 hc2)

/-- Nonvanishing of the first matrix in a linearly independent pair. -/
theorem left_ne_zero_of_li {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) : M₁ ≠ 0 := by
  simpa using lin_comb_ne_zero hli (c₁ := 1) (c₂ := 0) (Or.inl one_ne_zero)

/-- Nonvanishing of `w • M₁ + M₂` for linearly independent `M₁, M₂`. -/
theorem smul_add_right_ne_zero_of_li {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) (w : K) :
    w • M₁ + M₂ ≠ 0 := by
  simpa using lin_comb_ne_zero hli (c₁ := w) (c₂ := 1) (Or.inr one_ne_zero)

/-- Coordinates of `x.rep` in the basis $(M_1, M_2)$ of `spanLine2 M₁ M₂`. -/
noncomputable def spanLineCoord {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {x : ℙ K (Mat2 K)} (hx : x ∈ spanLine2 M₁ M₂) : Fin 2 → K :=
  (LinearEquiv.ofInjective (spanMap2 M₁ M₂) (spanMap2_injective hli)).symm
    ⟨x.rep, by
      rw [← Projectivization.mk_rep x, spanLine2, Submodule.mk_mem_projectivization_iff] at hx
      exact hx⟩

/-- Defining linear combination identity for `spanLineCoord`. -/
theorem spanLineCoord_spec {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {x : ℙ K (Mat2 K)} (hx : x ∈ spanLine2 M₁ M₂) :
    (spanLineCoord hli hx 0) • M₁ + (spanLineCoord hli hx 1) • M₂ = x.rep := by
  have h := (LinearEquiv.ofInjective (spanMap2 M₁ M₂) (spanMap2_injective hli)).apply_symm_apply
    ⟨x.rep, by
      rw [← Projectivization.mk_rep x, spanLine2, Submodule.mk_mem_projectivization_iff] at hx
      exact hx⟩
  exact congrArg Subtype.val h

/-- Affine parametrization `[w • M₁ + M₂]` of `spanLine2 M₁ M₂` away from `[M₁]`. -/
theorem spanLine_param_away_left {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hM₁ : M₁ ≠ 0) {x : ℙ K (Mat2 K)} (hx : x ∈ spanLine2 M₁ M₂)
    (hne : x ≠ Projectivization.mk K M₁ hM₁) :
    let v := spanLineCoord hli hx
    v 1 ≠ 0 ∧
      Projectivization.mk K ((v 0 / v 1) • M₁ + M₂)
        (smul_add_right_ne_zero_of_li hli (v 0 / v 1)) = x := by
  intro v
  have hspec : v 0 • M₁ + v 1 • M₂ = x.rep := spanLineCoord_spec hli hx
  have hv1 : v 1 ≠ 0 := by
    intro hv10
    rw [hv10, zero_smul, add_zero] at hspec
    have hv0 : v 0 ≠ 0 := fun hv00 => by
      rw [hv00, zero_smul] at hspec; exact x.rep_ne_zero hspec.symm
    apply hne
    rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (v 0) hv0, by rw [Units.smul_def, Units.val_mk0, hspec]⟩
  refine ⟨hv1, ?_⟩
  rw [← Projectivization.mk_rep x, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (v 1)⁻¹ (inv_ne_zero hv1), ?_⟩
  rw [Units.smul_def, Units.val_mk0, ← hspec, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hv1, one_smul, inv_mul_eq_div]

/-- Uniqueness of the affine parameter `w` in `[w • M₁ + M₂]`. -/
theorem spanLine_param_unique {K : Type*} [Field K] {M₁ M₂ : Mat2 K}
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {w₁ w₂ : K}
    (heq : Projectivization.mk K (w₁ • M₁ + M₂) (smul_add_right_ne_zero_of_li hli w₁) =
      Projectivization.mk K (w₂ • M₁ + M₂) (smul_add_right_ne_zero_of_li hli w₂)) :
    w₁ = w₂ := by
  rw [Projectivization.mk_eq_mk_iff] at heq
  rcases heq with ⟨u, hu⟩
  rw [Units.smul_def, smul_add, smul_smul] at hu
  have h0 : ((u : K) * w₂ - w₁) • M₁ + ((u : K) - 1) • M₂ = 0 := by
    rw [sub_smul, sub_smul, one_smul, ← sub_eq_zero.mpr hu]; abel
  obtain ⟨hw, hu1⟩ := hli _ _ h0
  have hu_eq : (u : K) = 1 := sub_eq_zero.mp hu1
  rw [hu_eq, one_mul] at hw
  exact (sub_eq_zero.mp hw).symm

/-- Explicit complex-scalar fiber parameterization of `circleBundleProj` over `[B]`. -/
theorem circleBundleProj_eq_mk_iff {s : CircleBundle} {B : Mat2 ℂ}
    (hB : B ≠ 0) (hdet : B.det = 0) :
    circleBundleProj s = ⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩ ↔
      ∃ (c : ℂ) (hc : c ≠ 0),
        s = circleBundleMk (c • B) (smul_ne_zero hc hB)
          (by rw [Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]) := by
  rw [← circleBundleProj_mk hB hdet, circleBundleProj_eq_iff]
  constructor
  · rintro ⟨c, hc, hrep⟩
    have hmk_rep := circleBundleMk_rep (circleBundleMk B hB hdet)
    obtain ⟨r, hr0, hr⟩ := (circleBundleMk_eq_iff _ _ hB hdet).mp hmk_rep
    have hrep_c : (circleBundleMk B hB hdet).1.rep = ((r : ℝ) : ℂ) • B := by
      rw [← hr]; ext i j; simp [Complex.real_smul]
    have hc' : c * (r : ℝ) ≠ 0 := mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hr0)
    refine ⟨c * (r : ℝ), hc', ?_⟩
    rw [← circleBundleMk_rep s, circleBundleMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, ← hrep, hrep_c, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    rw [← circleBundleProj_eq_iff, circleBundleProj_mk, circleBundleProj_mk]
    apply Subtype.ext
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hc, rfl⟩

/-- Section of `CircleBundle` over a line `spanLine2 E₀ F₀ ⊆ quadric ℂ` away from `[E₀]`. -/
noncomputable def tangentSection {E₀ F₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • E₀ + c₂ • F₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hE₀_det : E₀.det = 0) (hdet_all : ∀ μ : ℂ, (μ • E₀ + F₀).det = 0) :
    QuadricC → CircleBundle := fun x => by
  classical
  have hE₀_ne : E₀ ≠ 0 := left_ne_zero_of_li hli
  let p : QuadricC := ⟨Projectivization.mk ℂ E₀ hE₀_ne, (mem_quadric_mk_iff hE₀_ne).mpr hE₀_det⟩
  exact if h : x.1 ∈ spanLine2 E₀ F₀ ∧ x ≠ p then
    let v := spanLineCoord hli h.1
    circleBundleMk ((v 0 / v 1) • E₀ + F₀)
      (smul_add_right_ne_zero_of_li hli (v 0 / v 1)) (hdet_all (v 0 / v 1))
  else
    circleBundleMk E₀ hE₀_ne hE₀_det

/-- Properties of `spanLine2 E₀ F₀` and `tangentSection` when `∀ μ, det (μ E₀ + F₀) = 0`. -/
theorem spanLine2_quadric_section {E₀ F₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • E₀ + c₂ • F₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hE₀_det : E₀.det = 0) (hdet_all : ∀ μ : ℂ, (μ • E₀ + F₀).det = 0) :
    let hE₀_ne : E₀ ≠ 0 := left_ne_zero_of_li hli
    let p : QuadricC := ⟨Projectivization.mk ℂ E₀ hE₀_ne, (mem_quadric_mk_iff hE₀_ne).mpr hE₀_det⟩
    let l := spanLine2 E₀ F₀
    let σ := tangentSection hli hE₀_det hdet_all
    IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p.1 ∈ l ∧
      (∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x) ∧
      ∀ s : CircleBundle,
        (∃ x : QuadricC, x.1 ∈ l ∧ x ≠ p ∧ s = σ x) ↔
          ∃ μ : ℂ, s = circleBundleMk (μ • E₀ + F₀)
            (smul_add_right_ne_zero_of_li hli μ) (hdet_all μ) := by
  classical
  intro hE₀_ne p l σ
  have hsub : (l : Set CP3) ⊆ quadric ℂ := by
    intro y hy
    obtain ⟨c₁, c₂, hcomb⟩ := (mem_spanLine2_iff_rep E₀ F₀ y).mp hy
    rw [mem_quadric_iff, ← hcomb]
    by_cases hc₂ : c₂ = 0
    · rw [hc₂, zero_smul, add_zero, Matrix.det_smul, Fintype.card_fin, hE₀_det, mul_zero]
    · have : c₁ • E₀ + c₂ • F₀ = c₂ • ((c₁ / c₂) • E₀ + F₀) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hc₂]
      rw [this, Matrix.det_smul, Fintype.card_fin, hdet_all (c₁ / c₂), mul_zero]
  have hsec : ∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x := by
    intro x hx hne
    have hne1 : x.1 ≠ p.1 := fun h => hne (Subtype.ext h)
    dsimp only [σ, tangentSection]
    split_ifs with h
    · rw [circleBundleProj_mk]
      apply Subtype.ext
      exact (spanLine_param_away_left hli hE₀_ne h.1 hne1).2
    · exact absurd ⟨hx, hne⟩ h
  refine ⟨isProjLine_spanLine2 hli, hsub, spanLine2_mem_left hE₀_ne, hsec, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hne, rfl⟩
    dsimp only [σ, tangentSection]
    split_ifs with h
    · exact ⟨spanLineCoord hli h.1 0 / spanLineCoord hli h.1 1, rfl⟩
    · exact absurd ⟨hx, hne⟩ h
  · rintro ⟨μ, rfl⟩
    have hne_μ' : μ • E₀ + F₀ ≠ 0 := smul_add_right_ne_zero_of_li hli μ
    let x : QuadricC := ⟨Projectivization.mk ℂ (μ • E₀ + F₀) hne_μ',
      (mem_quadric_mk_iff hne_μ').mpr (hdet_all μ)⟩
    have hx_l : x.1 ∈ l := (mk_mem_spanLine2_iff hne_μ').mpr ⟨μ, 1, by simp⟩
    have hx_ne : x ≠ p := by
      intro heq
      have hmk := congrArg Subtype.val heq
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨u, hu⟩
      rw [Units.smul_def] at hu
      have h0 : (μ - (u : ℂ)) • E₀ + (1 : ℂ) • F₀ = 0 := by
        rw [sub_smul, one_smul, ← sub_eq_zero.mpr hu.symm]; abel
      exact one_ne_zero (hli _ _ h0).2
    refine ⟨x, hx_l, hx_ne, ?_⟩
    dsimp only [σ, tangentSection]
    split_ifs with h
    · have hparam :=
        (spanLine_param_away_left hli hE₀_ne h.1 (fun h1 => hx_ne (Subtype.ext h1))).2
      have hμ : spanLineCoord hli h.1 0 / spanLineCoord hli h.1 1 = μ :=
        spanLine_param_unique hli hparam
      rw [circleBundleMk_eq_iff]
      exact ⟨1, one_ne_zero, by rw [one_smul, hμ]⟩
    · exact absurd ⟨hx_l, hx_ne⟩ h

/-- Coamoeba image over a tangent line `spanLine2 E₀ F₀` when `∀ μ, det (μ E₀ + F₀) = 1`. -/
theorem spanLine2_tangent_coamoeba {E₀ F₀ : Mat2 ℂ}
    (hli : ∀ c₁ c₂ : ℂ, c₁ • E₀ + c₂ • F₀ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hE₀_det : E₀.det = 0) (hdet_one : ∀ μ : ℂ, (μ • E₀ + F₀).det = 1) :
    let hE₀_ne : E₀ ≠ 0 := left_ne_zero_of_li hli
    let p : QuadricC := ⟨Projectivization.mk ℂ E₀ hE₀_ne, (mem_quadric_mk_iff hE₀_ne).mpr hE₀_det⟩
    let l := spanLine2 E₀ F₀
    IsProjLine ℂ l ∧ (l : Set CP3) ∩ quadric ℂ = {p.1} ∧
      ∀ u : PSU2,
        (∃ x : PSL2C, x.1 ∈ l ∧ u = coamoebaMap x) ↔
          ∃ μ : ℂ, u = coamoebaMap ⟨Projectivization.mk ℂ (μ • E₀ + F₀)
            (ne_zero_of_det_one (hdet_one μ)),
            (mem_psl2Set_mk_iff _).mpr (by rw [hdet_one μ]; exact one_ne_zero)⟩ := by
  intro hE₀_ne p l
  have hinter : (l : Set CP3) ∩ quadric ℂ = {p.1} := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy_l, hy_q⟩
      by_contra hne
      have hparam := (spanLine_param_away_left hli hE₀_ne hy_l hne).2
      rw [← hparam, mem_quadric_mk_iff, hdet_one] at hy_q
      exact one_ne_zero hy_q
    · rintro rfl
      exact ⟨spanLine2_mem_left hE₀_ne, p.2⟩
  refine ⟨isProjLine_spanLine2 hli, hinter, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx_l, rfl⟩
    have hne : x.1 ≠ p.1 := by
      intro heq
      have hpq : x.1 ∈ quadric ℂ := heq.symm ▸ p.2
      exact ((mem_psl2Set_iff x.1).mp x.2) ((mem_quadric_iff x.1).mp hpq)
    have hparam := (spanLine_param_away_left hli hE₀_ne hx_l hne).2
    refine ⟨spanLineCoord hli hx_l 0 / spanLineCoord hli hx_l 1, ?_⟩
    congr 1
    exact Subtype.ext hparam.symm
  · rintro ⟨μ, rfl⟩
    exact ⟨⟨Projectivization.mk ℂ (μ • E₀ + F₀) (ne_zero_of_det_one (hdet_one μ)),
      (mem_psl2Set_mk_iff _).mpr (by rw [hdet_one μ]; exact one_ne_zero)⟩,
      (mk_mem_spanLine2_iff _).mpr ⟨μ, 1, by simp⟩, rfl⟩

/-! ### Part 4: Linear Pencil Valuation Helper and Theorem 1 -/

/-- Three-regime valuation formula for `s • E + c • F` when `matLead E, matLead F` are
$\mathbb{C}$-linearly independent and `c` has top exponent `0` and lead `1`. -/
theorem topExp_and_lead_sc {E F : Mat2 PuiseuxC}
    (hE : E ≠ 0) (hF : F ≠ 0)
    (hli : ∀ c₁ c₂ : ℂ, c₁ • matLead E + c₂ • matLead F = 0 → c₁ = 0 ∧ c₂ = 0)
    {s c : PuiseuxC} (hc_ne : c ≠ 0) (hc_exp : puiseuxTopExp c = 0) (hc_lead : puiseuxLead c = 1) :
    let α := matTopExp E
    let r := matTopExp F
    (s = 0 ∨ puiseuxTopExp s + α < r →
      s • E + c • F ≠ 0 ∧ matTopExp (s • E + c • F) = r ∧
        matLead (s • E + c • F) = (0 : ℂ) • matLead E + matLead F) ∧
    (s ≠ 0 → puiseuxTopExp s + α = r →
      s • E + c • F ≠ 0 ∧ matTopExp (s • E + c • F) = r ∧
        matLead (s • E + c • F) = puiseuxLead s • matLead E + matLead F) ∧
    (s ≠ 0 → r < puiseuxTopExp s + α →
      s • E + c • F ≠ 0 ∧ matTopExp (s • E + c • F) = puiseuxTopExp s + α ∧
        matLead (s • E + c • F) = puiseuxLead s • matLead E) := by
  intro α r
  have hcF_ne : c • F ≠ 0 := smul_ne_zero hc_ne hF
  have hcF_exp : matTopExp (c • F) = r := by rw [matTopExp_smul hc_ne hF, hc_exp, zero_add]
  have hcF_lead : matLead (c • F) = matLead F := by rw [matLead_smul hc_ne hF, hc_lead, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hsE : s • E = 0 ∨ matTopExp (s • E) < matTopExp (c • F) := by
      rcases eq_or_ne s 0 with rfl | hs
      · exact Or.inl (zero_smul _ _)
      · right
        rw [matTopExp_smul hs hE, hcF_exp]
        exact hlt.resolve_left hs
    obtain ⟨hne, hexp, hlead⟩ := matTopExp_add_of_gt hcF_ne hsE
    rw [add_comm] at hne hexp hlead
    rw [hcF_exp] at hexp
    rw [hcF_lead, ← zero_add (matLead F), ← zero_smul ℂ (matLead E)] at hlead
    exact ⟨hne, hexp, hlead⟩
  · intro hs heq
    have hsE_ne : s • E ≠ 0 := smul_ne_zero hs hE
    have hsE_exp : matTopExp (s • E) = r := by rw [matTopExp_smul hs hE, heq]
    have hsE_lead : matLead (s • E) = puiseuxLead s • matLead E := matLead_smul hs hE
    have hsum_ne : matLead (s • E) + matLead (c • F) ≠ 0 := by
      rw [hsE_lead, hcF_lead]
      exact smul_add_right_ne_zero_of_li hli (puiseuxLead s)
    obtain ⟨hne, hexp, hlead⟩ := matTopExp_add_of_eq hsE_ne hcF_ne hsE_exp hcF_exp hsum_ne
    rw [hsE_lead, hcF_lead] at hlead
    exact ⟨hne, hexp, hlead⟩
  · intro hs hgt
    have hsE_ne : s • E ≠ 0 := smul_ne_zero hs hE
    have hsE_exp : matTopExp (s • E) = puiseuxTopExp s + α := matTopExp_smul hs hE
    have hsE_lead : matLead (s • E) = puiseuxLead s • matLead E := matLead_smul hs hE
    have hcF_lt : c • F = 0 ∨ matTopExp (c • F) < matTopExp (s • E) := by
      right; rw [hcF_exp, hsE_exp]; exact hgt
    obtain ⟨hne, hexp, hlead⟩ := matTopExp_add_of_gt hsE_ne hcF_lt
    rw [hsE_exp] at hexp
    rw [hsE_lead] at hlead
    exact ⟨hne, hexp, hlead⟩

/-- Any two linearly independent vectors in a projective line `L` span `L`. -/
theorem spanLine2_eq_of_mem_of_isProjLine {K : Type*} [Field K]
    {L : Projectivization.Subspace K (Mat2 K)} (hL : IsProjLine K L)
    {M₁ M₂ : Mat2 K} (hM₁ : M₁ ∈ L.submodule) (hM₂ : M₂ ∈ L.submodule)
    (hli : ∀ c₁ c₂ : K, c₁ • M₁ + c₂ • M₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    L = spanLine2 M₁ M₂ := by
  have hle : LinearMap.range (spanMap2 M₁ M₂) ≤ L.submodule := by
    rintro _ ⟨v, rfl⟩
    exact L.submodule.add_mem (L.submodule.smul_mem (v 0) hM₁) (L.submodule.smul_mem (v 1) hM₂)
  have hfr :
      Module.finrank K (LinearMap.range (spanMap2 M₁ M₂)) = Module.finrank K L.submodule := by
    rw [LinearMap.finrank_range_of_inj (spanMap2_injective hli), Module.finrank_fin_fun,
      (isProjLine_iff K L).mp hL]
  have hsub_eq : L.submodule = (spanLine2 M₁ M₂).submodule := by
    rw [spanLine2, Projectivization.Subspace.submodule.apply_symm_apply]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  exact Projectivization.Subspace.submodule.injective hsub_eq


private theorem det_lin_pencil_eq_one {K : Type*} [Field K] {A B : Mat2 K} (hA_det : A.det = 0)
    (hB_det : B.det = 1) (hno_root : ∀ z : K, z • A + B ≠ 0 ∧ (z • A + B).det ≠ 0) :
    ∀ z : K, (z • A + B).det = 1 := by
  have hdA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by simpa [Matrix.det_fin_two] using hA_det
  have hdB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa [Matrix.det_fin_two] using hB_det
  let m : K := A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0
  have hexp : ∀ z : K, (z • A + B).det = z * m + 1 := fun z => by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, m]
    linear_combination z ^ 2 * hdA + hdB
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hr := (hno_root (-m⁻¹)).2
    rw [hexp (-m⁻¹), neg_mul, inv_mul_cancel₀ hm_ne, neg_add_cancel] at hr
    exact hr rfl
  intro z
  rw [hexp z, hm0, mul_zero, zero_add]

private theorem exists_projLine_complement {K : Type*} [Field K]
    {L : Projectivization.Subspace K (Mat2 K)} (hL : IsProjLine K L)
    {A : Mat2 K} (hA_ne : A ≠ 0) :
    ∃ B₁ : Mat2 K, B₁ ∈ L.submodule ∧ (∀ u v : K, u • A + v • B₁ = 0 → u = 0 ∧ v = 0) := by
  let b : Module.Basis (Fin 2) K L.submodule :=
    Module.finBasisOfFinrankEq K L.submodule ((isProjLine_iff K L).mp hL)
  have hb_not_both : ¬ ((∃ c : K, (b 0 : Mat2 K) = c • A) ∧
      ∃ d : K, (b 1 : Mat2 K) = d • A) := by
    rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc
      exact (b.ne_zero 0) (Subtype.ext hc)
    have hdep : ∑ i : Fin 2, ![d, -c] i • b i = 0 := by
      rw [Fin.sum_univ_two]
      apply Subtype.ext
      change d • (b 0 : Mat2 K) + (-c) • (b 1 : Mat2 K) = 0
      rw [hc, hd, smul_smul, smul_smul, neg_mul, mul_comm d c, neg_smul, add_neg_cancel]
    exact hc0 (neg_eq_zero.mp
      (Fintype.linearIndependent_iff.mp b.linearIndependent ![d, -c] hdep 1))
  have hmk_li : ∀ B₁ : Mat2 K, B₁ ∈ L.submodule → (∀ d : K, B₁ ≠ d • A) →
      ∀ u v : K, u • A + v • B₁ = 0 → u = 0 ∧ v = 0 := by
    intro B₁ _ hnot u v huv
    by_cases hv : v = 0
    · rw [hv, zero_smul, add_zero] at huv
      exact ⟨(smul_eq_zero.mp huv).resolve_right hA_ne, hv⟩
    · exfalso
      refine hnot (-(v⁻¹ * u)) ?_
      have h1 : v • B₁ = (-u) • A := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right huv
      calc B₁ = v⁻¹ • (v • B₁) := by rw [smul_smul, inv_mul_cancel₀ hv, one_smul]
        _ = (-(v⁻¹ * u)) • A := by rw [h1, smul_smul, mul_neg, neg_smul]
  by_cases h0 : ∃ c : K, (b 0 : Mat2 K) = c • A
  · exact ⟨(b 1 : Mat2 K), (b 1).2, hmk_li _ (b 1).2 (fun d hd => hb_not_both ⟨h0, ⟨d, hd⟩⟩)⟩
  · push Not at h0
    exact ⟨(b 0 : Mat2 K), (b 0).2, hmk_li _ (b 0).2 h0⟩

private theorem exists_tangent_line_basis {K : Type*} [Field K] [IsAlgClosed K]
    {L : Projectivization.Subspace K (Mat2 K)} (hL : IsProjLine K L)
    {pK : ℙ K (Mat2 K)} (hpK_eq : (L : Set (ℙ K (Mat2 K))) ∩ quadric K = {pK})
    (i₀ j₀ : Fin 2) (hA_ij_ne : pK.rep i₀ j₀ ≠ 0) :
    ∃ B : Mat2 K, B ∈ L.submodule ∧ B i₀ j₀ = 0 ∧
      (∀ u v : K, u • pK.rep + v • B = 0 → u = 0 ∧ v = 0) ∧
      (∀ z : K, (z • pK.rep + B).det = 1) := by
  have hpK_mem : pK ∈ (L : Set (ℙ K (Mat2 K))) ∩ quadric K := by rw [hpK_eq]; exact rfl
  have hA_ne : pK.rep ≠ 0 := pK.rep_ne_zero
  have hA_det : pK.rep.det = 0 := (mem_quadric_iff pK).mp hpK_mem.2
  have hA_sub : pK.rep ∈ L.submodule := by
    rw [Projectivization.Subspace.mem_submodule_iff L hA_ne, Projectivization.mk_rep]
    exact hpK_mem.1
  obtain ⟨B₁, hB₁_sub, hli₁⟩ := exists_projLine_complement hL hA_ne
  have hB₁_ne : B₁ ≠ 0 := smul_add_right_ne_zero_of_li hli₁ 0 |> fun h => by simpa using h
  have hB₁_det_ne : B₁.det ≠ 0 := by
    intro hd0
    have hmem : Projectivization.mk K B₁ hB₁_ne ∈ (L : Set (ℙ K (Mat2 K))) ∩ quadric K :=
      ⟨(Projectivization.Subspace.mem_submodule_iff L hB₁_ne).mp hB₁_sub,
        (mem_quadric_mk_iff hB₁_ne).mpr hd0⟩
    rw [hpK_eq, Set.mem_singleton_iff] at hmem
    have hmem' : Projectivization.mk K B₁ hB₁_ne = Projectivization.mk K pK.rep hA_ne :=
      hmem.trans (Projectivization.mk_rep pK).symm
    rw [Projectivization.mk_eq_mk_iff] at hmem'
    rcases hmem' with ⟨u, hu⟩
    rw [Units.smul_def] at hu
    exact u.ne_zero (hli₁ (u : K) (-1) (by rw [← hu, neg_one_smul, add_neg_cancel])).1
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq B₁.det (by norm_num : 0 < 2)
  have hs₀_ne : s₀ ≠ 0 := fun h0 => hB₁_det_ne (by rw [← hs₀, h0, zero_pow (by norm_num)])
  let B₂ : Mat2 K := s₀⁻¹ • B₁
  have hB₂_det : B₂.det = 1 := by
    simp only [B₂, Matrix.det_smul, Fintype.card_fin, ← hs₀, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hs₀_ne)]
  have hli₂ : ∀ u v : K, u • pK.rep + v • B₂ = 0 → u = 0 ∧ v = 0 := fun u v huv => by
    rw [smul_smul] at huv
    obtain ⟨hu, hv⟩ := hli₁ u (v * s₀⁻¹) huv
    exact ⟨hu, (mul_eq_zero.mp hv).resolve_right (inv_ne_zero hs₀_ne)⟩
  have hB₂_sub : B₂ ∈ L.submodule := L.submodule.smul_mem s₀⁻¹ hB₁_sub
  let z₀ : K := -(B₂ i₀ j₀ / pK.rep i₀ j₀)
  let B : Mat2 K := z₀ • pK.rep + B₂
  have hB_sub : B ∈ L.submodule := L.submodule.add_mem (L.submodule.smul_mem z₀ hA_sub) hB₂_sub
  have hli_AB : ∀ u v : K, u • pK.rep + v • B = 0 → u = 0 ∧ v = 0 := fun u v huv => by
    have hcomb : (u + v * z₀) • pK.rep + v • B₂ = 0 := by
      simp only [B, smul_add, add_smul, smul_smul, ← huv]; abel
    obtain ⟨huz, hv⟩ := hli₂ _ _ hcomb
    rw [hv, zero_mul, add_zero] at huz
    exact ⟨huz, hv⟩
  have hno_root₂ : ∀ z : K, z • pK.rep + B₂ ≠ 0 ∧ (z • pK.rep + B₂).det ≠ 0 := fun z => by
    have hne' : z • pK.rep + B₂ ≠ 0 := smul_add_right_ne_zero_of_li hli₂ z
    refine ⟨hne', fun hd0 => ?_⟩
    have hmem : Projectivization.mk K (z • pK.rep + B₂) hne' ∈
        (L : Set (ℙ K (Mat2 K))) ∩ quadric K :=
      ⟨(Projectivization.Subspace.mem_submodule_iff L hne').mp
        (L.submodule.add_mem (L.submodule.smul_mem z hA_sub) hB₂_sub),
        (mem_quadric_mk_iff hne').mpr hd0⟩
    rw [hpK_eq, Set.mem_singleton_iff] at hmem
    have hmem' : Projectivization.mk K (z • pK.rep + B₂) hne' =
        Projectivization.mk K pK.rep hA_ne :=
      hmem.trans (Projectivization.mk_rep pK).symm
    rw [Projectivization.mk_eq_mk_iff] at hmem'
    rcases hmem' with ⟨u, hu⟩
    rw [Units.smul_def] at hu
    have h0 : (z - (u : K)) • pK.rep + (1 : K) • B₂ = 0 := by
      rw [sub_smul, one_smul, ← sub_eq_zero.mpr hu.symm]; abel
    exact one_ne_zero (hli₂ _ _ h0).2
  have hdet_B_all : ∀ z : K, (z • pK.rep + B).det = 1 := fun z => by
    have heq : z • pK.rep + B = (z + z₀) • pK.rep + B₂ := by simp only [B, add_smul]; abel
    rw [heq]
    exact det_lin_pencil_eq_one hA_det hB₂_det hno_root₂ (z + z₀)
  have hB_ij_zero : B i₀ j₀ = 0 := by
    simp only [B, z₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hA_ij_ne]
    ring
  exact ⟨B, hB_sub, hB_ij_zero, hli_AB, hdet_B_all⟩

/-- **Theorem 1**: Let $L \subset \mathbb{K}P^3$ be a projective line
intersecting $Q(\mathbb{K})$ in a single point. Then $\mathrm{VAL}(L)$ is either of the form
`tangentLineConePos` (`\label{eq_tangent_r}`, with rational $r > 0$, a line
$l \subset Q(\mathbb{C})$ through $p$, and a section $\sigma$ of $\mathcal{S}|_{l \setminus \{p\}}$)
or of the form `tangentLineConeZero` (`\label{eq_tangent_0}`, with a line
$l \subset \mathbb{C}P^3$ tangent to $Q(\mathbb{C})$ at $p$). -/
theorem val_image_tangent_line (L : Projectivization.Subspace PuiseuxC (Mat2 PuiseuxC))
    (hL : IsProjLine PuiseuxC L)
    (htan : ∃ pK : KP3, (L : Set KP3) ∩ quadric PuiseuxC = {pK}) :
    (∃ (r : ℚ) (hr : 0 < r) (l : Projectivization.Subspace ℂ (Mat2 ℂ))
        (p : QuadricC) (σ : QuadricC → CircleBundle),
      IsProjLine ℂ l ∧ (l : Set CP3) ⊆ quadric ℂ ∧ p.1 ∈ l ∧
        (∀ x : QuadricC, x.1 ∈ l → x ≠ p → circleBundleProj (σ x) = x) ∧
        VAL '' (L : Set KP3) = tangentLineConePos r hr l p σ) ∨
    (∃ (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (p : QuadricC),
      IsProjLine ℂ l ∧ (l : Set CP3) ∩ quadric ℂ = {p.1} ∧
        VAL '' (L : Set KP3) = tangentLineConeZero l p) := by
  rcases htan with ⟨pK, hpK_eq⟩
  have hpK_mem : pK ∈ (L : Set KP3) ∩ quadric PuiseuxC := by rw [hpK_eq]; exact rfl
  have hex_ij : ∃ i₀ j₀ : Fin 2, matLead pK.rep i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact matLead_ne_zero pK.rep_ne_zero (Matrix.ext fun i j => h i j)
  rcases hex_ij with ⟨i₀, j₀, hij₀⟩
  have hA_ij_ne : pK.rep i₀ j₀ ≠ 0 :=
    (entry_topExp_and_lead_of_matLead_ne_zero pK.rep_ne_zero hij₀).1
  obtain ⟨B, hB_sub, hB_ij_zero, hli_AB, hdet_B_all⟩ :=
    exists_tangent_line_basis hL hpK_eq i₀ j₀ hA_ij_ne
  set A : Mat2 PuiseuxC := pK.rep
  have hA_ne : A ≠ 0 := pK.rep_ne_zero
  have hA_det : A.det = 0 := (mem_quadric_iff pK).mp hpK_mem.2
  have hA_sub : A ∈ L.submodule := by
    rw [Projectivization.Subspace.mem_submodule_iff L hA_ne, Projectivization.mk_rep]
    exact hpK_mem.1
  have hB_det : B.det = 1 := by simpa using hdet_B_all 0
  have hB_ne : B ≠ 0 := ne_zero_of_det_one hB_det
  have hli_lead : ∀ c₁ c₂ : ℂ, c₁ • matLead A + c₂ • matLead B = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hB0_ij : matLead B i₀ j₀ = 0 := by
      rw [matLead_apply, hB_ij_zero, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
    have hij := congrFun (congrFun h0 i₀) j₀
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, hB0_ij,
      smul_eq_mul, mul_zero, add_zero] at hij
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hij).resolve_right hij₀
    rw [hc₁, zero_smul, zero_add] at h0
    exact ⟨hc₁, (smul_eq_zero.mp h0).resolve_right (matLead_ne_zero hB_ne)⟩
  have hL_eq : L = spanLine2 A B := spanLine2_eq_of_mem_of_isProjLine hL hA_sub hB_sub hli_AB
  set α := matTopExp A
  set r := matTopExp B
  set A₀ := matLead A
  set B₀ := matLead B
  have hA₀_ne : A₀ ≠ 0 := matLead_ne_zero hA_ne
  have hA₀_det : A₀.det = 0 := det_matLead_of_det_zero hA_ne hA_det
  let p : QuadricC := ⟨Projectivization.mk ℂ A₀ hA₀_ne, (mem_quadric_mk_iff hA₀_ne).mpr hA₀_det⟩
  have h1_lead : puiseuxLead (1 : PuiseuxC) = 1 := by
    rw [show (1 : PuiseuxC) = algebraMap ℂ PuiseuxC 1 by simp, puiseuxLead_algebraMap]
  have hsc := fun z : PuiseuxC =>
    topExp_and_lead_sc hA_ne hB_ne hli_lead (s := z) (c := 1) one_ne_zero puiseuxTopExp_one h1_lead
  have hr_nonneg : 0 ≤ r := matTopExp_nonneg_of_det_one hB_det
  by_cases hr : 0 < r
  · left
    have hdet_all : ∀ μ : ℂ, (μ • A₀ + B₀).det = 0 := fun μ => by
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul, zero_add]
        exact det_matLead_of_det_one_of_topExp_pos hB_det hr
      · let z := monomPuiseux μ (r - α)
        have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (r - α)
        have hz_exp : puiseuxTopExp z + α = r := by
          rw [puiseuxTopExp_monomPuiseux hμ]; ring
        obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne hz_exp
        rw [one_smul] at hexp hlead
        rw [puiseuxLead_monomPuiseux] at hlead
        have hd := det_matLead_of_det_one_of_topExp_pos (hdet_B_all z) (hexp ▸ hr)
        rwa [hlead] at hd
    obtain ⟨hl_line, hl_sub, hp_l, hσ_sec, hσ_iff⟩ :=
      spanLine2_quadric_section hli_lead hA₀_det hdet_all
    refine ⟨r, hr, spanLine2 A₀ B₀, p, tangentSection hli_lead hA₀_det hdet_all,
      hl_line, hl_sub, hp_l, hσ_sec, ?_⟩
    ext w
    simp only [Set.mem_image, SetLike.mem_coe]
    dsimp only [tangentLineConePos]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rw [hL_eq] at hxL
      by_cases hxA : x = Projectivization.mk PuiseuxC A hA_ne
      · right; right; rw [hxA, VAL_mk_of_det_zero hA_ne hA_det]
      · obtain ⟨_, hzx⟩ := spanLine_param_away_left hli_AB hA_ne hxL hxA
        set z := spanLineCoord hli_AB hxL 0 / spanLineCoord hli_AB hxL 1
        have hmk_eq : x = Projectivization.mk PuiseuxC (z • A + B)
            (ne_zero_of_det_one (hdet_B_all z)) := hzx.symm
        rw [hmk_eq]
        rcases eq_or_ne z 0 with hz0 | hz_ne
        · left
          obtain ⟨_, hexp, hlead⟩ := (hsc z).1 (Or.inl hz0)
          rw [one_smul] at hexp hlead
          rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hr)]
          obtain ⟨x₀, hx₀_l, hx₀_ne, hx₀_σ⟩ := (hσ_iff (circleBundleMk ((0 : ℂ) • A₀ + B₀)
            (smul_add_right_ne_zero_of_li hli_lead 0) (hdet_all 0))).mpr ⟨0, rfl⟩
          refine ⟨x₀, hx₀_l, hx₀_ne, ?_⟩
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
          · rw [← hx₀_σ, circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
        · rcases lt_trichotomy (puiseuxTopExp z + α) r with hlt | heq | hgt
          · left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).1 (Or.inr hlt)
            rw [one_smul] at hexp hlead
            rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hr)]
            obtain ⟨x₀, hx₀_l, hx₀_ne, hx₀_σ⟩ := (hσ_iff (circleBundleMk ((0 : ℂ) • A₀ + B₀)
              (smul_add_right_ne_zero_of_li hli_lead 0) (hdet_all 0))).mpr ⟨0, rfl⟩
            refine ⟨x₀, hx₀_l, hx₀_ne, ?_⟩
            congr 1
            · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
            · rw [← hx₀_σ, circleBundleMk_eq_iff]
              exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
          · left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne heq
            rw [one_smul] at hexp hlead
            rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hr)]
            set μ := puiseuxLead z
            obtain ⟨x₀, hx₀_l, hx₀_ne, hx₀_σ⟩ := (hσ_iff (circleBundleMk (μ • A₀ + B₀)
              (smul_add_right_ne_zero_of_li hli_lead μ) (hdet_all μ))).mpr ⟨μ, rfl⟩
            refine ⟨x₀, hx₀_l, hx₀_ne, ?_⟩
            congr 1
            · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
            · rw [← hx₀_σ, circleBundleMk_eq_iff]
              exact ⟨1, one_ne_zero, by rw [one_smul, hlead]⟩
          · right; left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).2.2 hz_ne hgt
            rw [one_smul] at hexp hlead
            have hq_pos : 0 < puiseuxTopExp z + α := lt_trans hr hgt
            rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hq_pos)]
            refine ⟨puiseuxTopExp z + α, hgt,
              circleBundleMk (matLead (z • A + B))
                (matLead_ne_zero (ne_zero_of_det_one (hdet_B_all z)))
                (det_matLead_of_det_one_of_topExp_pos (hdet_B_all z) (hexp ▸ hq_pos)), ?_, ?_⟩
            · rw [circleBundleProj_mk]
              apply Subtype.ext
              dsimp only []
              rw [Projectivization.mk_eq_mk_iff]
              exact ⟨Units.mk0 (puiseuxLead z) (puiseuxLead_ne_zero hz_ne), hlead.symm⟩
            · congr 1
              exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
    · rintro (⟨x, hx_l, hx_ne, rfl⟩ | ⟨q, hq, s, hs_proj, rfl⟩ | rfl)
      · obtain ⟨μ, hσ_eq⟩ := (hσ_iff _).mp ⟨x, hx_l, hx_ne, rfl⟩
        by_cases hμ : μ = 0
        · subst hμ
          refine ⟨Projectivization.mk PuiseuxC B hB_ne, ?_, ?_⟩
          · rw [hL_eq]; exact spanLine2_mem_right hB_ne
          · rw [VAL_mk_of_det_one_pos hB_det hr, hσ_eq]
            congr 1
            rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by simp [B₀]⟩
        · let z := monomPuiseux μ (r - α)
          have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (r - α)
          have hz_exp : puiseuxTopExp z + α = r := by rw [puiseuxTopExp_monomPuiseux hμ]; ring
          obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne hz_exp
          rw [one_smul] at hexp hlead
          refine ⟨Projectivization.mk PuiseuxC (z • A + B) (ne_zero_of_det_one (hdet_B_all z)),
            ?_, ?_⟩
          · rw [hL_eq, mk_mem_spanLine2_iff]; exact ⟨z, 1, by simp⟩
          · rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hr), hσ_eq]
            congr 1
            · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
            · rw [circleBundleMk_eq_iff]
              exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · obtain ⟨μ, hμ, rfl⟩ := (circleBundleProj_eq_mk_iff hA₀_ne hA₀_det).mp hs_proj
        let z := monomPuiseux μ (q - α)
        have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (q - α)
        have hz_gt : r < puiseuxTopExp z + α := by
          rw [puiseuxTopExp_monomPuiseux hμ]; linarith
        obtain ⟨_, hexp, hlead⟩ := (hsc z).2.2 hz_ne hz_gt
        rw [one_smul] at hexp hlead
        have hq_pos : 0 < q := lt_trans hr hq
        have hexp_eq : puiseuxTopExp z + α = q := by rw [puiseuxTopExp_monomPuiseux hμ]; ring
        refine ⟨Projectivization.mk PuiseuxC (z • A + B) (ne_zero_of_det_one (hdet_B_all z)),
          ?_, ?_⟩
        · rw [hL_eq, mk_mem_spanLine2_iff]; exact ⟨z, 1, by simp⟩
        · rw [VAL_mk_of_det_one_pos (hdet_B_all z) (by rw [hexp, hexp_eq]; exact hq_pos)]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · refine ⟨Projectivization.mk PuiseuxC A hA_ne, ?_, VAL_mk_of_det_zero hA_ne hA_det⟩
        rw [hL_eq]; exact spanLine2_mem_left hA_ne
  · right
    have hr0 : r = 0 := le_antisymm (le_of_not_gt hr) hr_nonneg
    have hdet_one : ∀ μ : ℂ, (μ • A₀ + B₀).det = 1 := fun μ => by
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul, zero_add]
        exact det_matLead_of_det_one_of_topExp_zero hB_det hr0
      · let z := monomPuiseux μ (-α)
        have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (-α)
        have hz_exp : puiseuxTopExp z + α = r := by
          rw [puiseuxTopExp_monomPuiseux hμ, hr0]; ring
        obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne hz_exp
        rw [one_smul] at hexp hlead
        rw [puiseuxLead_monomPuiseux] at hlead
        have hd := det_matLead_of_det_one_of_topExp_zero (hdet_B_all z) (hexp.trans hr0)
        rwa [hlead] at hd
    obtain ⟨hl_line, hl_inter, hcoam_iff⟩ :=
      spanLine2_tangent_coamoeba hli_lead hA₀_det hdet_one
    refine ⟨spanLine2 A₀ B₀, p, hl_line, hl_inter, ?_⟩
    ext w
    simp only [Set.mem_image, SetLike.mem_coe]
    dsimp only [tangentLineConeZero]
    constructor
    · rintro ⟨x, hxL, rfl⟩
      rw [hL_eq] at hxL
      by_cases hxA : x = Projectivization.mk PuiseuxC A hA_ne
      · right; right; rw [hxA, VAL_mk_of_det_zero hA_ne hA_det]
      · obtain ⟨_, hzx⟩ := spanLine_param_away_left hli_AB hA_ne hxL hxA
        set z := spanLineCoord hli_AB hxL 0 / spanLineCoord hli_AB hxL 1
        have hmk_eq : x = Projectivization.mk PuiseuxC (z • A + B)
            (ne_zero_of_det_one (hdet_B_all z)) := hzx.symm
        rw [hmk_eq]
        rcases eq_or_ne z 0 with hz0 | hz_ne
        · left
          obtain ⟨_, hexp, hlead⟩ := (hsc z).1 (Or.inl hz0)
          rw [one_smul] at hexp hlead
          rw [VAL_mk_of_det_one_zero (hdet_B_all z) (hexp.trans hr0)]
          obtain ⟨x₀, hx₀_l, hx₀_eq⟩ := (hcoam_iff _).mpr ⟨0, rfl⟩
          refine ⟨x₀, hx₀_l, ?_⟩
          congr 1
          rw [← hx₀_eq]
          congr 1
          apply Subtype.ext
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨1, by rw [one_smul, hlead]⟩
        · rcases lt_trichotomy (puiseuxTopExp z + α) r with hlt | heq | hgt
          · left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).1 (Or.inr hlt)
            rw [one_smul] at hexp hlead
            rw [VAL_mk_of_det_one_zero (hdet_B_all z) (hexp.trans hr0)]
            obtain ⟨x₀, hx₀_l, hx₀_eq⟩ := (hcoam_iff _).mpr ⟨0, rfl⟩
            refine ⟨x₀, hx₀_l, ?_⟩
            congr 1
            rw [← hx₀_eq]
            congr 1
            apply Subtype.ext
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨1, by rw [one_smul, hlead]⟩
          · left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne heq
            rw [one_smul] at hexp hlead
            rw [VAL_mk_of_det_one_zero (hdet_B_all z) (hexp.trans hr0)]
            set μ := puiseuxLead z
            obtain ⟨x₀, hx₀_l, hx₀_eq⟩ := (hcoam_iff _).mpr ⟨μ, rfl⟩
            refine ⟨x₀, hx₀_l, ?_⟩
            congr 1
            rw [← hx₀_eq]
            congr 1
            apply Subtype.ext
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨1, by rw [one_smul, hlead]⟩
          · right; left
            obtain ⟨_, hexp, hlead⟩ := (hsc z).2.2 hz_ne hgt
            rw [one_smul] at hexp hlead
            have hq_pos : 0 < puiseuxTopExp z + α := hr0 ▸ hgt
            rw [VAL_mk_of_det_one_pos (hdet_B_all z) (hexp ▸ hq_pos)]
            refine ⟨puiseuxTopExp z + α, hq_pos,
              circleBundleMk (matLead (z • A + B))
                (matLead_ne_zero (ne_zero_of_det_one (hdet_B_all z)))
                (det_matLead_of_det_one_of_topExp_pos (hdet_B_all z) (hexp ▸ hq_pos)), ?_, ?_⟩
            · rw [circleBundleProj_mk]
              apply Subtype.ext
              dsimp only []
              rw [Projectivization.mk_eq_mk_iff]
              exact ⟨Units.mk0 (puiseuxLead z) (puiseuxLead_ne_zero hz_ne), hlead.symm⟩
            · congr 1
              exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) hexp)
    · rintro (⟨x, hx_l, rfl⟩ | ⟨q, hq, s, hs_proj, rfl⟩ | rfl)
      · obtain ⟨μ, hcoam_eq⟩ := (hcoam_iff _).mp ⟨x, hx_l, rfl⟩
        by_cases hμ : μ = 0
        · subst hμ
          refine ⟨Projectivization.mk PuiseuxC B hB_ne, ?_, ?_⟩
          · rw [hL_eq]; exact spanLine2_mem_right hB_ne
          · rw [VAL_mk_of_det_one_zero hB_det hr0, hcoam_eq]
            congr 2
            apply Subtype.ext
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨1, by simp [B₀]⟩
        · let z := monomPuiseux μ (-α)
          have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (-α)
          have hz_exp : puiseuxTopExp z + α = r := by
            rw [puiseuxTopExp_monomPuiseux hμ, hr0]; ring
          obtain ⟨_, hexp, hlead⟩ := (hsc z).2.1 hz_ne hz_exp
          rw [one_smul] at hexp hlead
          refine ⟨Projectivization.mk PuiseuxC (z • A + B) (ne_zero_of_det_one (hdet_B_all z)),
            ?_, ?_⟩
          · rw [hL_eq, mk_mem_spanLine2_iff]; exact ⟨z, 1, by simp⟩
          · rw [VAL_mk_of_det_one_zero (hdet_B_all z) (hexp.trans hr0), hcoam_eq]
            congr 2
            apply Subtype.ext
            rw [Projectivization.mk_eq_mk_iff]
            exact ⟨1, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · obtain ⟨μ, hμ, rfl⟩ := (circleBundleProj_eq_mk_iff hA₀_ne hA₀_det).mp hs_proj
        let z := monomPuiseux μ (q - α)
        have hz_ne : z ≠ 0 := monomPuiseux_ne_zero hμ (q - α)
        have hz_gt : r < puiseuxTopExp z + α := by
          rw [puiseuxTopExp_monomPuiseux hμ, hr0]; linarith
        obtain ⟨_, hexp, hlead⟩ := (hsc z).2.2 hz_ne hz_gt
        rw [one_smul] at hexp hlead
        have hexp_eq : puiseuxTopExp z + α = q := by rw [puiseuxTopExp_monomPuiseux hμ]; ring
        refine ⟨Projectivization.mk PuiseuxC (z • A + B) (ne_zero_of_det_one (hdet_B_all z)),
          ?_, ?_⟩
        · rw [hL_eq, mk_mem_spanLine2_iff]; exact ⟨z, 1, by simp⟩
        · rw [VAL_mk_of_det_one_pos (hdet_B_all z) (by rw [hexp, hexp_eq]; exact hq)]
          congr 1
          · exact Subtype.ext (congrArg (Rat.cast : ℚ → ℝ) (hexp.trans hexp_eq))
          · rw [circleBundleMk_eq_iff]
            exact ⟨1, one_ne_zero, by rw [one_smul, hlead, puiseuxLead_monomPuiseux]⟩
      · refine ⟨Projectivization.mk PuiseuxC A hA_ne, ?_, VAL_mk_of_det_zero hA_ne hA_det⟩
        rw [hL_eq]; exact spanLine2_mem_left hA_ne

end

end Papers.arxiv_2503_10182

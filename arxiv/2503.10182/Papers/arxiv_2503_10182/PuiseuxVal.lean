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

public import Papers.arxiv_2503_10182.ConeVal

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure

/-!
# Puiseux Leading Terms and the $PSL_2$ Phase Valuation `VAL`

This module defines the Puiseux indeterminate power $t^q$, the leading exponent and leading
coefficient for scalars in `PuiseuxC` and for $2 \times 2$ matrices in `Mat2 PuiseuxC`, and the
phase valuation map `VAL : KP3 → ConePoint`, together with its compatibility with the cone picture
bijection `coneEquivCP3`. All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization

public section

/-! ### Scalar Puiseux Leading Exponent and Coefficient -/

/-- The Puiseux monomial $t^q$ (as `HahnSeries.single (-q) 1`, so $t \to \infty$ corresponds to
order $-\infty$). -/
noncomputable def puiseuxT (q : ℚ) : PuiseuxC :=
  TauCeti.puiseuxField.single ℂ (-q) 1

/-- Definitional unfolding of `puiseuxT`. -/
theorem puiseuxT_def (q : ℚ) : puiseuxT q = TauCeti.puiseuxField.single ℂ (-q) 1 := by
  unfold puiseuxT; rfl

/-- Underlying Hahn series of `puiseuxT q`. -/
@[simp]
theorem coe_puiseuxT (q : ℚ) : (puiseuxT q : HahnSeries ℚ ℂ) = HahnSeries.single (-q) 1 := by
  rw [puiseuxT_def, TauCeti.puiseuxField.coe_single]

/-- `puiseuxT q` is nonzero. -/
theorem puiseuxT_ne_zero (q : ℚ) : puiseuxT q ≠ 0 := by
  rw [puiseuxT_def, ne_eq, TauCeti.puiseuxField.single_eq_zero_iff]
  exact one_ne_zero

/-- The top exponent $\alpha \in \mathbb{Q}$ in $x = c t^\alpha + o(t^\alpha)$ (defined as
`-(x : HahnSeries ℚ ℂ).order`). -/
noncomputable def puiseuxTopExp (x : PuiseuxC) : ℚ :=
  -((x : HahnSeries ℚ ℂ).order)

/-- Definitional unfolding of `puiseuxTopExp`. -/
theorem puiseuxTopExp_def (x : PuiseuxC) : puiseuxTopExp x = -((x : HahnSeries ℚ ℂ).order) := by
  unfold puiseuxTopExp; rfl

/-- The leading complex coefficient $c$ in $x = c t^\alpha + o(t^\alpha)$. -/
noncomputable def puiseuxLead (x : PuiseuxC) : ℂ :=
  (x : HahnSeries ℚ ℂ).coeff (-puiseuxTopExp x)

/-- Definitional unfolding of `puiseuxLead`. -/
theorem puiseuxLead_def (x : PuiseuxC) :
    puiseuxLead x = (x : HahnSeries ℚ ℂ).coeff (-puiseuxTopExp x) := by
  unfold puiseuxLead; rfl

/-- `puiseuxLead x` coincides with the Hahn series leading coefficient. -/
theorem puiseuxLead_eq_leadingCoeff (x : PuiseuxC) :
    puiseuxLead x = (x : HahnSeries ℚ ℂ).leadingCoeff := by
  rw [puiseuxLead_def, puiseuxTopExp_def, neg_neg, HahnSeries.leadingCoeff_eq]

private theorem coe_puiseux_ne_zero_iff {x : PuiseuxC} :
    (x : HahnSeries ℚ ℂ) ≠ 0 ↔ x ≠ 0 := by
  simp [ZeroMemClass.coe_eq_zero]

/-- For nonzero $x \in \mathbb{K}$, `puiseuxLead x ≠ 0`. -/
theorem puiseuxLead_ne_zero {x : PuiseuxC} (hx : x ≠ 0) : puiseuxLead x ≠ 0 := by
  rw [puiseuxLead_eq_leadingCoeff, HahnSeries.leadingCoeff_ne_zero]
  exact coe_puiseux_ne_zero_iff.mpr hx

/-- `puiseuxTopExp` of $1$ is $0$. -/
@[simp]
theorem puiseuxTopExp_one : puiseuxTopExp 1 = 0 := by
  rw [puiseuxTopExp_def, OneMemClass.coe_one, HahnSeries.order_one, neg_zero]

/-- `puiseuxTopExp` is additive on products of nonzero elements. -/
theorem puiseuxTopExp_mul {x y : PuiseuxC} (hx : x ≠ 0) (hy : y ≠ 0) :
    puiseuxTopExp (x * y) = puiseuxTopExp x + puiseuxTopExp y := by
  rw [puiseuxTopExp_def, puiseuxTopExp_def, puiseuxTopExp_def, MulMemClass.coe_mul,
    HahnSeries.order_mul (coe_puiseux_ne_zero_iff.mpr hx) (coe_puiseux_ne_zero_iff.mpr hy),
    neg_add]

/-- `puiseuxLead` is multiplicative. -/
@[simp]
theorem puiseuxLead_mul (x y : PuiseuxC) :
    puiseuxLead (x * y) = puiseuxLead x * puiseuxLead y := by
  rw [puiseuxLead_eq_leadingCoeff, puiseuxLead_eq_leadingCoeff, puiseuxLead_eq_leadingCoeff,
    MulMemClass.coe_mul, HahnSeries.leadingCoeff_mul]

/-- `puiseuxTopExp` negates under inversion. -/
theorem puiseuxTopExp_inv {x : PuiseuxC} (hx : x ≠ 0) :
    puiseuxTopExp x⁻¹ = -puiseuxTopExp x := by
  have h1 : puiseuxTopExp (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, puiseuxTopExp_one]
  rw [puiseuxTopExp_mul hx (inv_ne_zero hx)] at h1
  linarith

private theorem hahn_orderTop_eq_coe_order {x : HahnSeries ℚ ℂ} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℚ) := by
  have hne : x.orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.mpr hx
  have hlead : x.coeff x.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx
  have hle : x.orderTop ≤ (x.order : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero hlead
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne
  have hcoeff_u : x.coeff u ≠ 0 := by
    intro h0
    exact HahnSeries.orderTop_ne_of_coeff_eq_zero h0 hu.symm
  have hlead_u : x.leadingCoeff = x.coeff u := by
    rw [HahnSeries.leadingCoeff_of_ne_zero hx]
    congr 1
    exact WithTop.coe_injective (by rw [WithTop.coe_untop, hu])
  have hge : (u : WithTop ℚ) ≤ (x.order : WithTop ℚ) := by rw [hu]; exact hle
  have hge' : u ≤ x.order := WithTop.coe_le_coe.mp hge
  have hle' : x.order ≤ u := by
    have hmem : u ∈ x.support := hcoeff_u
    exact HahnSeries.order_le_of_coeff_ne_zero hcoeff_u
  rw [← hu, le_antisymm hge' hle']

/-- Ultrametric inequality for `puiseuxTopExp` on sums of nonzero elements. -/
theorem puiseuxTopExp_add_le {x y : PuiseuxC} (hxy : x + y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    puiseuxTopExp (x + y) ≤ max (puiseuxTopExp x) (puiseuxTopExp y) := by
  have hmin : min (x : HahnSeries ℚ ℂ).orderTop (y : HahnSeries ℚ ℂ).orderTop ≤
      ((x + y : PuiseuxC) : HahnSeries ℚ ℂ).orderTop := by
    rw [AddMemClass.coe_add]
    exact HahnSeries.min_orderTop_le_orderTop_add
  rw [hahn_orderTop_eq_coe_order (coe_puiseux_ne_zero_iff.mpr hx),
    hahn_orderTop_eq_coe_order (coe_puiseux_ne_zero_iff.mpr hy),
    hahn_orderTop_eq_coe_order (coe_puiseux_ne_zero_iff.mpr hxy),
    ← WithTop.coe_min, WithTop.coe_le_coe] at hmin
  rw [puiseuxTopExp_def, puiseuxTopExp_def, puiseuxTopExp_def]
  rcases le_total (x : HahnSeries ℚ ℂ).order (y : HahnSeries ℚ ℂ).order with h | h
  · rw [min_eq_left h] at hmin
    exact le_trans (neg_le_neg hmin) (le_max_left _ _)
  · rw [min_eq_right h] at hmin
    exact le_trans (neg_le_neg hmin) (le_max_right _ _)

/-- `puiseuxTopExp` of a nonzero single monomial. -/
theorem puiseuxTopExp_single {q : ℚ} {a : ℂ} (ha : a ≠ 0) :
    puiseuxTopExp (TauCeti.puiseuxField.single ℂ q a) = -q := by
  rw [puiseuxTopExp_def, TauCeti.puiseuxField.coe_single, HahnSeries.order_single ha]

/-- `puiseuxLead` of a single monomial. -/
@[simp]
theorem puiseuxLead_single (q : ℚ) (a : ℂ) :
    puiseuxLead (TauCeti.puiseuxField.single ℂ q a) = a := by
  rw [puiseuxLead_eq_leadingCoeff, TauCeti.puiseuxField.coe_single,
    HahnSeries.leadingCoeff_of_single]

/-- `puiseuxTopExp` of `puiseuxT q` is `q`. -/
@[simp]
theorem puiseuxTopExp_puiseuxT (q : ℚ) : puiseuxTopExp (puiseuxT q) = q := by
  rw [puiseuxT_def, puiseuxTopExp_single one_ne_zero, neg_neg]

/-- `puiseuxLead` of `puiseuxT q` is `1`. -/
@[simp]
theorem puiseuxLead_puiseuxT (q : ℚ) : puiseuxLead (puiseuxT q) = 1 := by
  rw [puiseuxT_def, puiseuxLead_single]

private theorem coe_algebraMap_puiseux (c : ℂ) :
    ((algebraMap ℂ PuiseuxC c : PuiseuxC) : HahnSeries ℚ ℂ) = HahnSeries.C c := by
  have hone : TauCeti.puiseuxField.single ℂ 0 1 = (1 : PuiseuxC) := by
    apply Subtype.ext
    rw [TauCeti.puiseuxField.coe_single, OneMemClass.coe_one, HahnSeries.single_zero_one]
  have h := TauCeti.puiseuxField.algebraMap_mul_single c 0 1
  rw [hone, mul_one, mul_one] at h
  rw [h, TauCeti.puiseuxField.coe_single, HahnSeries.C_apply]

/-- `puiseuxTopExp` of a constant in $\mathbb{C}$ is $0$. -/
@[simp]
theorem puiseuxTopExp_algebraMap (c : ℂ) :
    puiseuxTopExp (algebraMap ℂ PuiseuxC c) = 0 := by
  rw [puiseuxTopExp_def, coe_algebraMap_puiseux, HahnSeries.order_C, neg_zero]

/-- `puiseuxLead` of a constant in $\mathbb{C}$ is that constant. -/
@[simp]
theorem puiseuxLead_algebraMap (c : ℂ) :
    puiseuxLead (algebraMap ℂ PuiseuxC c) = c := by
  rw [puiseuxLead_eq_leadingCoeff, coe_algebraMap_puiseux, HahnSeries.C_apply,
    HahnSeries.leadingCoeff_of_single]

/-! ### Matrix Leading Exponent and Leading Matrix -/

private noncomputable def matMinOrderTop (A : Mat2 PuiseuxC) : WithTop ℚ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin 2 × Fin 2 => (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop)

/-- Minimum valuation order among entries of $A \in \mathrm{Mat}_2(\mathbb{K})$ (or $0$ if
$A = 0$). -/
noncomputable def matMinOrder (A : Mat2 PuiseuxC) : ℚ :=
  (matMinOrderTop A).untopD 0

/-- The top exponent $\alpha$ of a matrix
$A = t^\alpha B + o(t^\alpha) \in \mathrm{Mat}_2(\mathbb{K})$. -/
noncomputable def matTopExp (A : Mat2 PuiseuxC) : ℚ :=
  -(matMinOrder A)

/-- Definitional unfolding of `matTopExp`. -/
theorem matTopExp_def (A : Mat2 PuiseuxC) : matTopExp A = -(matMinOrder A) := by
  unfold matTopExp; rfl

/-- The leading complex matrix $B$ in $A = t^\alpha B + o(t^\alpha)$. -/
noncomputable def matLead (A : Mat2 PuiseuxC) : Mat2 ℂ :=
  fun i j => (A i j : HahnSeries ℚ ℂ).coeff (matMinOrder A)

/-- Entrywise evaluation of `matLead`. -/
@[simp]
theorem matLead_apply (A : Mat2 PuiseuxC) (i j : Fin 2) :
    matLead A i j = (A i j : HahnSeries ℚ ℂ).coeff (matMinOrder A) := by
  unfold matLead; rfl

private theorem matMinOrderTop_ne_top {A : Mat2 PuiseuxC} (hA : A ≠ 0) :
    matMinOrderTop A ≠ ⊤ := by
  have hex : ∃ i j : Fin 2, A i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    exact Matrix.ext fun i j => h i j
  rcases hex with ⟨i, j, hij⟩
  intro htop
  have hle : matMinOrderTop A ≤ (A i j : HahnSeries ℚ ℂ).orderTop :=
    Finset.inf'_le (f := fun p : Fin 2 × Fin 2 => (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop)
      (Finset.mem_univ (i, j))
  rw [htop, top_le_iff] at hle
  exact HahnSeries.orderTop_ne_top.mpr (coe_puiseux_ne_zero_iff.mpr hij) hle

private theorem coe_matMinOrder {A : Mat2 PuiseuxC} (hA : A ≠ 0) :
    (matMinOrder A : WithTop ℚ) = matMinOrderTop A := by
  unfold matMinOrder
  cases h : matMinOrderTop A with
  | top => exact absurd h (matMinOrderTop_ne_top hA)
  | coe q => rfl

/-- For nonzero $A$, `matMinOrder A` bounds the `orderTop` of every entry from below. -/
theorem matMinOrder_le_orderTop {A : Mat2 PuiseuxC} (hA : A ≠ 0) (i j : Fin 2) :
    (matMinOrder A : WithTop ℚ) ≤ (A i j : HahnSeries ℚ ℂ).orderTop := by
  rw [coe_matMinOrder hA]
  exact Finset.inf'_le (f := fun p : Fin 2 × Fin 2 => (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop)
    (Finset.mem_univ (i, j))

/-- For nonzero $A$, the leading complex matrix `matLead A` is nonzero. -/
theorem matLead_ne_zero {A : Mat2 PuiseuxC} (hA : A ≠ 0) : matLead A ≠ 0 := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : Fin 2 × Fin 2 => (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop)
  have hord : (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop = (matMinOrder A : WithTop ℚ) := by
    rw [coe_matMinOrder hA]
    exact hp.symm
  intro h0
  have hcoeff : (A p.1 p.2 : HahnSeries ℚ ℂ).coeff (matMinOrder A) = 0 := by
    have := congrFun (congrFun h0 p.1) p.2
    simpa [matLead_apply] using this
  exact HahnSeries.orderTop_ne_of_coeff_eq_zero hcoeff hord

private theorem hahn_coeff_mul_of_le_orderTop {x y : HahnSeries ℚ ℂ} {u v : ℚ}
    (hx : (u : WithTop ℚ) ≤ x.orderTop) (hy : (v : WithTop ℚ) ≤ y.orderTop) :
    (x * y).coeff (u + v) = x.coeff u * y.coeff v := by
  by_cases hxu : x.coeff u = 0
  · have hlt : (u : WithTop ℚ) < x.orderTop :=
      lt_of_le_of_ne hx (HahnSeries.orderTop_ne_of_coeff_eq_zero hxu).symm
    have hlt_mul : ((u + v : ℚ) : WithTop ℚ) < (x * y).orderTop := by
      rw [HahnSeries.orderTop_mul, WithTop.coe_add]
      exact WithTop.add_lt_add_of_lt_of_le (WithTop.coe_ne_top) hlt hy
    have hmul0 : (x * y).coeff (u + v) = 0 := by
      by_contra hne
      exact not_le_of_gt hlt_mul (HahnSeries.orderTop_le_of_coeff_ne_zero hne)
    rw [hmul0, hxu, zero_mul]
  · by_cases hyv : y.coeff v = 0
    · have hlt : (v : WithTop ℚ) < y.orderTop :=
        lt_of_le_of_ne hy (HahnSeries.orderTop_ne_of_coeff_eq_zero hyv).symm
      have hlt_mul : ((u + v : ℚ) : WithTop ℚ) < (x * y).orderTop := by
        rw [HahnSeries.orderTop_mul, WithTop.coe_add]
        exact WithTop.add_lt_add_of_le_of_lt (WithTop.coe_ne_top) hx hlt
      have hmul0 : (x * y).coeff (u + v) = 0 := by
        by_contra hne
        exact not_le_of_gt hlt_mul (HahnSeries.orderTop_le_of_coeff_ne_zero hne)
      rw [hmul0, hyv, mul_zero]
    · have hxeq : x.orderTop = (u : WithTop ℚ) :=
        le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hxu) hx
      have hyeq : y.orderTop = (v : WithTop ℚ) :=
        le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hyv) hy
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, HahnSeries.orderTop_zero] at hxeq; exact WithTop.top_ne_coe hxeq
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, HahnSeries.orderTop_zero] at hyeq; exact WithTop.top_ne_coe hyeq
      have hxyeq : (x * y).orderTop = ((u + v : ℚ) : WithTop ℚ) := by
        rw [HahnSeries.orderTop_mul, hxeq, hyeq, WithTop.coe_add]
      have hxl : x.leadingCoeff = x.coeff u := by
        rw [HahnSeries.leadingCoeff_of_ne_zero hx0]
        congr 1; exact WithTop.coe_injective (by rw [WithTop.coe_untop, hxeq])
      have hyl : y.leadingCoeff = y.coeff v := by
        rw [HahnSeries.leadingCoeff_of_ne_zero hy0]
        congr 1; exact WithTop.coe_injective (by rw [WithTop.coe_untop, hyeq])
      have hxyl : (x * y).leadingCoeff = (x * y).coeff (u + v) := by
        rw [HahnSeries.leadingCoeff_of_ne_zero (mul_ne_zero hx0 hy0)]
        congr 1; exact WithTop.coe_injective (by rw [WithTop.coe_untop, hxyeq])
      rw [← hxyl, HahnSeries.leadingCoeff_mul, hxl, hyl]

private theorem matMinOrder_smul {c : PuiseuxC} {A : Mat2 PuiseuxC} (hc : c ≠ 0) (hA : A ≠ 0) :
    matMinOrder (c • A) = (c : HahnSeries ℚ ℂ).order + matMinOrder A := by
  have hcA : c • A ≠ 0 := smul_ne_zero hc hA
  apply WithTop.coe_injective
  rw [coe_matMinOrder hcA, WithTop.coe_add,
    ← hahn_orderTop_eq_coe_order (coe_puiseux_ne_zero_iff.mpr hc), coe_matMinOrder hA]
  apply le_antisymm
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : Fin 2 × Fin 2 => (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop)
    calc matMinOrderTop (c • A)
        ≤ ((c • A) p.1 p.2 : HahnSeries ℚ ℂ).orderTop :=
          Finset.inf'_le (f := fun q : Fin 2 × Fin 2 => ((c • A) q.1 q.2 : HahnSeries ℚ ℂ).orderTop)
            (Finset.mem_univ p)
      _ = (c : HahnSeries ℚ ℂ).orderTop + (A p.1 p.2 : HahnSeries ℚ ℂ).orderTop := by
          rw [Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul, HahnSeries.orderTop_mul]
      _ = (c : HahnSeries ℚ ℂ).orderTop + matMinOrderTop A := by rw [← hp]; rfl
  · refine Finset.le_inf' Finset.univ_nonempty _ fun p _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul, HahnSeries.orderTop_mul]
    exact add_le_add_right (Finset.inf'_le
      (f := fun q : Fin 2 × Fin 2 => (A q.1 q.2 : HahnSeries ℚ ℂ).orderTop) (Finset.mem_univ p)) _

/-- `matTopExp` adds `puiseuxTopExp c` under nonzero scalar multiplication. -/
theorem matTopExp_smul {c : PuiseuxC} {A : Mat2 PuiseuxC} (hc : c ≠ 0) (hA : A ≠ 0) :
    matTopExp (c • A) = puiseuxTopExp c + matTopExp A := by
  rw [matTopExp_def, matMinOrder_smul hc hA, puiseuxTopExp_def, matTopExp_def, neg_add]

/-- `matLead` scales by `puiseuxLead c` under nonzero scalar multiplication. -/
theorem matLead_smul {c : PuiseuxC} {A : Mat2 PuiseuxC} (hc : c ≠ 0) (hA : A ≠ 0) :
    matLead (c • A) = puiseuxLead c • matLead A := by
  ext i j
  rw [matLead_apply, matMinOrder_smul hc hA, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, MulMemClass.coe_mul, matLead_apply]
  have hc_le : ((c : HahnSeries ℚ ℂ).order : WithTop ℚ) ≤ (c : HahnSeries ℚ ℂ).orderTop := by
    rw [hahn_orderTop_eq_coe_order (coe_puiseux_ne_zero_iff.mpr hc)]
  rw [hahn_coeff_mul_of_le_orderTop hc_le (matMinOrder_le_orderTop hA i j),
    puiseuxLead_def, puiseuxTopExp_def, neg_neg]

/-- `matTopExp` is invariant under negation. -/
@[simp]
theorem matTopExp_neg (A : Mat2 PuiseuxC) : matTopExp (-A) = matTopExp A := by
  by_cases hA : A = 0
  · rw [hA, neg_zero]
  · have hneg : -A = (-1 : PuiseuxC) • A := by simp
    have h1 : puiseuxTopExp (-1 : PuiseuxC) = 0 := by
      have : (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) := by simp
      rw [this, puiseuxTopExp_algebraMap]
    rw [hneg, matTopExp_smul (neg_ne_zero.mpr one_ne_zero) hA, h1, zero_add]

/-- `matLead` commutes with negation. -/
@[simp]
theorem matLead_neg (A : Mat2 PuiseuxC) : matLead (-A) = -matLead A := by
  by_cases hA : A = 0
  · subst hA
    ext i j
    simp [matLead_apply]
  · have hneg : -A = (-1 : PuiseuxC) • A := by simp
    have h1 : puiseuxLead (-1 : PuiseuxC) = -1 := by
      have : (-1 : PuiseuxC) = algebraMap ℂ PuiseuxC (-1) := by simp
      rw [this, puiseuxLead_algebraMap]
    rw [hneg, matLead_smul (neg_ne_zero.mpr one_ne_zero) hA, h1, neg_one_smul]

/-- For nonzero $A$ with minimum entry order $v = \text{matMinOrder}(A)$, the determinant has
`orderTop ≥ 2v` and its coefficient at $2v$ equals `det (matLead A)`. -/
theorem coeff_det_eq_det_matLead {A : Mat2 PuiseuxC} (hA : A ≠ 0) :
    ((2 * matMinOrder A : ℚ) : WithTop ℚ) ≤ (A.det : HahnSeries ℚ ℂ).orderTop ∧
      (A.det : HahnSeries ℚ ℂ).coeff (2 * matMinOrder A) = (matLead A).det := by
  set v := matMinOrder A
  have h00 := matMinOrder_le_orderTop hA 0 0
  have h11 := matMinOrder_le_orderTop hA 1 1
  have h01 := matMinOrder_le_orderTop hA 0 1
  have h10 := matMinOrder_le_orderTop hA 1 0
  have h2v : (2 * v : ℚ) = v + v := two_mul v
  have hdet_coe : (A.det : HahnSeries ℚ ℂ) =
      (A 0 0 : HahnSeries ℚ ℂ) * (A 1 1 : HahnSeries ℚ ℂ) -
        (A 0 1 : HahnSeries ℚ ℂ) * (A 1 0 : HahnSeries ℚ ℂ) := by
    rw [Matrix.det_fin_two, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul]
  refine ⟨?_, ?_⟩
  · rw [hdet_coe, h2v, WithTop.coe_add]
    have hp1 : (v : WithTop ℚ) + (v : WithTop ℚ) ≤
        ((A 0 0 : HahnSeries ℚ ℂ) * (A 1 1 : HahnSeries ℚ ℂ)).orderTop := by
      rw [HahnSeries.orderTop_mul]; exact add_le_add h00 h11
    have hp2 : (v : WithTop ℚ) + (v : WithTop ℚ) ≤
        ((A 0 1 : HahnSeries ℚ ℂ) * (A 1 0 : HahnSeries ℚ ℂ)).orderTop := by
      rw [HahnSeries.orderTop_mul]; exact add_le_add h01 h10
    have hsub := HahnSeries.min_orderTop_le_orderTop_sub
      (x := (A 0 0 : HahnSeries ℚ ℂ) * (A 1 1 : HahnSeries ℚ ℂ))
      (y := (A 0 1 : HahnSeries ℚ ℂ) * (A 1 0 : HahnSeries ℚ ℂ))
    exact le_trans (le_min hp1 hp2) hsub
  · rw [hdet_coe, h2v, HahnSeries.coeff_sub, hahn_coeff_mul_of_le_orderTop h00 h11,
      hahn_coeff_mul_of_le_orderTop h01 h10, Matrix.det_fin_two]
    rfl

/-- If $\det A = 1$, then `0 ≤ matTopExp A`. -/
theorem matTopExp_nonneg_of_det_one {A : Mat2 PuiseuxC} (hdet : A.det = 1) :
    0 ≤ matTopExp A := by
  have hord := (coeff_det_eq_det_matLead (ne_zero_of_det_one hdet)).1
  rw [hdet, OneMemClass.coe_one, HahnSeries.orderTop_one] at hord
  have hle : 2 * matMinOrder A ≤ 0 := WithTop.coe_le_coe.mp hord
  rw [matTopExp_def]
  linarith

/-- If $\det A = 1$ and `matTopExp A = 0`, then `det (matLead A) = 1`. -/
theorem det_matLead_of_det_one_of_topExp_zero {A : Mat2 PuiseuxC} (hdet : A.det = 1)
    (h0 : matTopExp A = 0) : (matLead A).det = 1 := by
  have hmin0 : matMinOrder A = 0 := by rw [matTopExp_def] at h0; linarith
  have hc := (coeff_det_eq_det_matLead (ne_zero_of_det_one hdet)).2
  rw [hdet, hmin0, mul_zero, OneMemClass.coe_one] at hc
  simpa using hc.symm

/-- If $\det A = 1$ and `0 < matTopExp A`, then `det (matLead A) = 0`. -/
theorem det_matLead_of_det_one_of_topExp_pos {A : Mat2 PuiseuxC} (hdet : A.det = 1)
    (hpos : 0 < matTopExp A) : (matLead A).det = 0 := by
  have hne : 2 * matMinOrder A ≠ 0 := by rw [matTopExp_def] at hpos; linarith
  have hc := (coeff_det_eq_det_matLead (ne_zero_of_det_one hdet)).2
  rw [hdet, OneMemClass.coe_one] at hc
  have h1 : (1 : HahnSeries ℚ ℂ).coeff (2 * matMinOrder A) = 0 := by
    rw [HahnSeries.coeff_one]
    simp [hne]
  rw [← hc, h1]

/-- If $A \neq 0$ and $\det A = 0$, then `det (matLead A) = 0`. -/
theorem det_matLead_of_det_zero {A : Mat2 PuiseuxC} (hA : A ≠ 0) (hdet : A.det = 0) :
    (matLead A).det = 0 := by
  have hc := (coeff_det_eq_det_matLead hA).2
  rw [hdet, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at hc
  exact hc.symm

/-! ### The $PSL_2$ Phase Valuation `VAL` -/

private noncomputable def chooseDetOneK {x : KP3} (hx : x ∈ psl2Set PuiseuxC) : Mat2 PuiseuxC :=
  (exists_rep_det_one hx).choose

private theorem chooseDetOneK_ne_zero {x : KP3} (hx : x ∈ psl2Set PuiseuxC) :
    chooseDetOneK hx ≠ 0 :=
  (exists_rep_det_one hx).choose_spec.choose

private theorem chooseDetOneK_det {x : KP3} (hx : x ∈ psl2Set PuiseuxC) :
    (chooseDetOneK hx).det = 1 :=
  (exists_rep_det_one hx).choose_spec.choose_spec.1

private theorem mk_chooseDetOneK {x : KP3} (hx : x ∈ psl2Set PuiseuxC) :
    Projectivization.mk PuiseuxC (chooseDetOneK hx) (chooseDetOneK_ne_zero hx) = x :=
  (exists_rep_det_one hx).choose_spec.choose_spec.2

/-- The $PSL_2$ phase valuation $\mathrm{VAL} : \mathbb{K}P^3 \to \mathrm{ConePoint}$:
for $A = t^\alpha B + o(t^\alpha)$, sends $[A]_{\mathbb{K}^*}$ to
- $(0, \varkappa^\circ(B))$ when $\det A = 1$ and $\alpha = 0$,
- $(\alpha, [B]_{\mathbb{R}^*})$ when $\det A = 1$ and $\alpha > 0$,
- $(\infty, [B]_{\mathbb{C}^*})$ when $\det A = 0$. -/
noncomputable def VAL (x : KP3) : ConePoint := by
  classical
  exact if hx : x ∈ psl2Set PuiseuxC then
    let A := chooseDetOneK hx
    let hA := chooseDetOneK_det hx
    if hpos : 0 < matTopExp A then
      .cyl ⟨(matTopExp A : ℝ), Rat.cast_pos.mpr hpos⟩
        (circleBundleMk (matLead A) (matLead_ne_zero (ne_zero_of_det_one hA))
          (det_matLead_of_det_one_of_topExp_pos hA hpos))
    else
      have h0 : matTopExp A = 0 :=
        le_antisymm (le_of_not_gt hpos) (matTopExp_nonneg_of_det_one hA)
      have hBdet : (matLead A).det = 1 := det_matLead_of_det_one_of_topExp_zero hA h0
      .tip (coamoebaMap ⟨Projectivization.mk ℂ (matLead A) (ne_zero_of_det_one hBdet),
        (mem_psl2Set_mk_iff _).mpr (by rw [hBdet]; exact one_ne_zero)⟩)
  else
    have hdet : x.rep.det = 0 := by
      have hq : x ∈ quadric PuiseuxC := by
        rw [psl2Set_def, Set.mem_compl_iff, not_not] at hx
        exact hx
      exact (mem_quadric_iff x).mp hq
    .base ⟨Projectivization.mk ℂ (matLead x.rep) (matLead_ne_zero x.rep_ne_zero),
      (mem_quadric_mk_iff _).mpr (det_matLead_of_det_zero x.rep_ne_zero hdet)⟩

/-- Evaluation of `VAL` on a point of the quadric $Q(\mathbb{K})$. -/
theorem VAL_mk_of_det_zero {A : Mat2 PuiseuxC} (hA : A ≠ 0) (hdet : A.det = 0) :
    VAL (Projectivization.mk PuiseuxC A hA) =
      .base ⟨Projectivization.mk ℂ (matLead A) (matLead_ne_zero hA),
        (mem_quadric_mk_iff _).mpr (det_matLead_of_det_zero hA hdet)⟩ := by
  classical
  unfold VAL
  have hnot : Projectivization.mk PuiseuxC A hA ∉ psl2Set PuiseuxC := by
    rw [mem_psl2Set_mk_iff, not_not]
    exact hdet
  simp only [hnot, dite_false]
  congr 1
  apply Subtype.ext
  dsimp only
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep PuiseuxC A hA
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (puiseuxLead (c : PuiseuxC)) (puiseuxLead_ne_zero c.ne_zero), ?_⟩
  rw [← hc, Units.smul_def, Units.smul_def, Units.val_mk0, matLead_smul c.ne_zero hA]

/-- Evaluation of `VAL` on a determinant-$1$ point with top exponent $0$. -/
theorem VAL_mk_of_det_one_zero {A : Mat2 PuiseuxC} (hdet : A.det = 1) (h0 : matTopExp A = 0) :
    VAL (Projectivization.mk PuiseuxC A (ne_zero_of_det_one hdet)) =
      .tip (coamoebaMap ⟨Projectivization.mk ℂ (matLead A)
          (ne_zero_of_det_one (det_matLead_of_det_one_of_topExp_zero hdet h0)),
        (mem_psl2Set_mk_iff _).mpr
          (by rw [det_matLead_of_det_one_of_topExp_zero hdet h0]; exact one_ne_zero)⟩) := by
  classical
  unfold VAL
  have hx : Projectivization.mk PuiseuxC A (ne_zero_of_det_one hdet) ∈ psl2Set PuiseuxC :=
    (mem_psl2Set_mk_iff _).mpr (by rw [hdet]; exact one_ne_zero)
  simp only [hx, dite_true]
  rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ (chooseDetOneK_det hx) hdet (mk_chooseDetOneK hx) with
    hB | hB
  · have hpos : ¬ 0 < matTopExp (chooseDetOneK hx) := by rw [hB, h0]; exact lt_irrefl 0
    simp only [hpos, dite_false]
    congr 1
    exact congrArg coamoebaMap (Subtype.ext (by simp [hB]))
  · have hpos : ¬ 0 < matTopExp (chooseDetOneK hx) := by
      rw [hB, matTopExp_neg, h0]; exact lt_irrefl 0
    simp only [hpos, dite_false]
    congr 1
    apply congrArg coamoebaMap
    apply Subtype.ext
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨-1, ?_⟩
    simp [hB]

/-- Evaluation of `VAL` on a determinant-$1$ point with strictly positive top exponent. -/
theorem VAL_mk_of_det_one_pos {A : Mat2 PuiseuxC} (hdet : A.det = 1) (hpos : 0 < matTopExp A) :
    VAL (Projectivization.mk PuiseuxC A (ne_zero_of_det_one hdet)) =
      .cyl ⟨(matTopExp A : ℝ), Rat.cast_pos.mpr hpos⟩
        (circleBundleMk (matLead A) (matLead_ne_zero (ne_zero_of_det_one hdet))
          (det_matLead_of_det_one_of_topExp_pos hdet hpos)) := by
  classical
  unfold VAL
  have hx : Projectivization.mk PuiseuxC A (ne_zero_of_det_one hdet) ∈ psl2Set PuiseuxC :=
    (mem_psl2Set_mk_iff _).mpr (by rw [hdet]; exact one_ne_zero)
  simp only [hx, dite_true]
  rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ (chooseDetOneK_det hx) hdet (mk_chooseDetOneK hx) with
    hB | hB
  · have hp : 0 < matTopExp (chooseDetOneK hx) := by rw [hB]; exact hpos
    simp only [hp, dite_true]
    congr 1
    · exact Subtype.ext (by dsimp only; rw [hB])
    · rw [circleBundleMk_eq_iff]
      exact ⟨1, one_ne_zero, by simp [hB]⟩
  · have hp : 0 < matTopExp (chooseDetOneK hx) := by rw [hB, matTopExp_neg]; exact hpos
    simp only [hp, dite_true]
    have hexp : matTopExp (chooseDetOneK hx) = matTopExp A := by rw [hB, matTopExp_neg]
    congr 1
    · exact Subtype.ext (by dsimp only; rw [hexp])
    · rw [circleBundleMk_eq_iff]
      exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [hB]⟩

/-- For any determinant-$1$ matrix $A$ over $\mathbb{K}$, the leading combination
$e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*$ is nonzero. -/
theorem exp_add_exp_neg_realInvolutionMat_matLead_ne_zero {A : Mat2 PuiseuxC} (hdet : A.det = 1) :
    Real.exp (matTopExp A : ℝ) • matLead A +
      Real.exp (-(matTopExp A : ℝ)) • realInvolutionMat (matLead A) ≠ 0 := by
  by_cases hpos : 0 < matTopExp A
  · exact exp_add_exp_neg_realInvolutionMat_ne_zero (matLead_ne_zero (ne_zero_of_det_one hdet))
      (det_matLead_of_det_one_of_topExp_pos hdet hpos) (matTopExp A : ℝ)
  · have h0 : matTopExp A = 0 :=
      le_antisymm (le_of_not_gt hpos) (matTopExp_nonneg_of_det_one hdet)
    have hBdet : (matLead A).det = 1 := det_matLead_of_det_one_of_topExp_zero hdet h0
    rw [h0, Rat.cast_zero, neg_zero, Real.exp_zero, one_smul, one_smul]
    intro hsum
    have hu := polarUnit_eq_of_det_one hBdet
    rw [hsum, smul_zero] at hu
    exact ne_zero_of_det_one (polarUnit_mem_su2 hBdet).2 hu

/-- Under `coneEquivCP3`, `VAL [A]` of a determinant-$1$ Puiseux matrix
$A = t^\alpha B + o(t^\alpha)$ equals
$[e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*]_{\mathbb{C}^*}$. -/
theorem coneEquivCP3_VAL_mk_of_det_one {A : Mat2 PuiseuxC} (hdet : A.det = 1) :
    coneEquivCP3 (VAL (Projectivization.mk PuiseuxC A (ne_zero_of_det_one hdet))) =
      Projectivization.mk ℂ
        (Real.exp (matTopExp A : ℝ) • matLead A +
          Real.exp (-(matTopExp A : ℝ)) • realInvolutionMat (matLead A))
        (exp_add_exp_neg_realInvolutionMat_matLead_ne_zero hdet) := by
  rw [coneEquivCP3_apply]
  by_cases hpos : 0 < matTopExp A
  · rw [VAL_mk_of_det_one_pos hdet hpos, coneToCP3_cyl_mk]
  · have h0 : matTopExp A = 0 :=
      le_antisymm (le_of_not_gt hpos) (matTopExp_nonneg_of_det_one hdet)
    have hBdet : (matLead A).det = 1 := det_matLead_of_det_one_of_topExp_zero hdet h0
    rw [VAL_mk_of_det_one_zero hdet h0, coneToCP3_tip, coamoebaMap_mk hBdet, psu2ToCP3_su2ToPSU2]
    have htr_pos : 0 < (matLead A * (matLead A)ᴴ).trace.re :=
      trace_mul_conjTranspose_re_pos (ne_zero_of_det_one hBdet)
    have hs_pos : 0 < Real.sqrt ((matLead A * (matLead A)ᴴ).trace.re + 2) :=
      Real.sqrt_pos.mpr (by linarith)
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((Real.sqrt ((matLead A * (matLead A)ᴴ).trace.re + 2) : ℂ)⁻¹)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')), ?_⟩
    dsimp only
    rw [Units.smul_def, Units.val_mk0, h0, Rat.cast_zero, neg_zero, Real.exp_zero, one_smul,
      one_smul, polarUnit_eq_of_det_one hBdet]

end

end Papers.arxiv_2503_10182

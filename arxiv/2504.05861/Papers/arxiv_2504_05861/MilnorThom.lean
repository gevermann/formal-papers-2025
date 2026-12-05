module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Milnor–Thom Component Bound and Coordinate Preparation

This module establishes the real-algebraic component bound and algebraic coordinate tools used in
Section 2.3 of `arXiv:2504.05861`:

1. **Pure-Power Quotient Bound** (`card_commonZeros_purePower_le`): any finite set of common real
   zeros of `X i ^ ℓ i - r i` (`totalDegree (r i) < ℓ i`) has cardinality at most `∏ i, ℓ i`.
2. **Milnor–Thom Theorem** (`card_distinct_components_compl_polyZeroSet_le`): the complement
   `ℝ^D \ Z(f)` of a polynomial of degree `≤ r` has at most `(2 * r + 1) ^ D` connected components.
3. **Weighted Sylvester Resultant Degree Bound** (`totalDegree_resultant_le`) and generic
   invertible linear coordinate change (`exists_invertible_allAxes_monic`).
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 1. Pure-Power Quotient Bound and Calculus of `MvPolynomial.eval` -/

section PurePowerAndCalculus

/-- The box of exponent tuples `{α : Fin D →₀ ℕ | ∀ i, α i < ℓ i}` has finite cardinality
`∏ i, ℓ i` and spans `MvPolynomial (Fin D) ℝ ⧸ Ideal.span {X i ^ ℓ i - r i}` whenever
`totalDegree (r i) < ℓ i`. -/
lemma card_commonZeros_purePower_le {D : ℕ} (ℓ : Fin D → ℕ)
    (r : Fin D → MvPolynomial (Fin D) ℝ)
    (hr : ∀ i : Fin D, (r i).totalDegree < ℓ i)
    (S : Finset (Fin D → ℝ))
    (hS : ∀ x ∈ S, ∀ i : Fin D, MvPolynomial.eval x (MvPolynomial.X i ^ ℓ i - r i) = 0) :
    S.card ≤ ∏ i : Fin D, ℓ i := by
  classical
  let g : Fin D → MvPolynomial (Fin D) ℝ := fun i ↦ MvPolynomial.X i ^ ℓ i - r i
  let I : Ideal (MvPolynomial (Fin D) ℝ) := Ideal.span (Set.range g)
  let mk : MvPolynomial (Fin D) ℝ →ₐ[ℝ] (MvPolynomial (Fin D) ℝ ⧸ I) := Ideal.Quotient.mkₐ ℝ I
  let Box := ∀ i : Fin D, Fin (ℓ i)
  let expOf : Box → (Fin D →₀ ℕ) := fun b ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (b i).1)
  let spanMap : (Box → ℝ) →ₗ[ℝ] (MvPolynomial (Fin D) ℝ ⧸ I) :=
    { toFun := fun c ↦ ∑ b : Box, c b • mk (MvPolynomial.monomial (expOf b) 1)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [Finset.smul_sum, mul_smul] }
  -- Every monomial `mk (monomial α 1)` lies in `LinearMap.range spanMap` by strong induction on
  -- `α.degree`.
  have hmon_mem : ∀ (k : ℕ) (α : Fin D →₀ ℕ), α.degree ≤ k →
      mk (MvPolynomial.monomial α 1) ∈ LinearMap.range spanMap := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hαk
      by_cases hbox : ∀ i : Fin D, α i < ℓ i
      · let b₀ : Box := fun i ↦ ⟨α i, hbox i⟩
        refine ⟨Pi.single b₀ 1, ?_⟩
        dsimp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single b₀]
        · have hexp : expOf b₀ = α := by
            ext i; simp [expOf, b₀]
          simp [hexp]
        · intro b _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ b₀)).elim
      · push Not at hbox
        obtain ⟨i, hi⟩ := hbox
        let α' : Fin D →₀ ℕ := α - Finsupp.single i (ℓ i)
        have hα_eq : α = α' + Finsupp.single i (ℓ i) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [α']; omega
          · simp [α', hji]
        have hmon_mul : MvPolynomial.monomial α (1 : ℝ) =
            MvPolynomial.monomial α' 1 * MvPolynomial.X i ^ ℓ i := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hα_eq]
        have hdecomp : MvPolynomial.monomial α (1 : ℝ) =
            MvPolynomial.monomial α' 1 * g i + MvPolynomial.monomial α' 1 * r i := by
          rw [hmon_mul]; dsimp only [g]; ring
        have hg0 : mk (MvPolynomial.monomial α' 1 * g i) = 0 := by
          rw [map_mul]
          have hgi : mk (g i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          rw [hgi, mul_zero]
        rw [hdecomp, map_add, hg0, zero_add]
        have hr_sum : MvPolynomial.monomial α' (1 : ℝ) * r i =
            ∑ β ∈ (r i).support, (r i).coeff β • MvPolynomial.monomial (α' + β) 1 := by
          conv_lhs => rw [MvPolynomial.as_sum (r i)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial,
            smul_eq_mul, mul_one]
        rw [hr_sum, map_sum]
        refine Submodule.sum_mem _ fun β hβ ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hβdeg : β.degree < ℓ i := lt_of_le_of_lt (MvPolynomial.le_totalDegree hβ) (hr i)
        have hα'_deg : α'.degree + ℓ i = α.degree := by
          have h1 : α.degree = (α' + Finsupp.single i (ℓ i)).degree := congrArg _ hα_eq
          rw [h1, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          have hadd : ∀ j : Fin D, (α' + Finsupp.single i (ℓ i)) j =
              α' j + Finsupp.single i (ℓ i) j := fun j ↦ Finsupp.add_apply _ _ _
          simp_rw [hadd, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hdeg_lt : (α' + β).degree < k := by
          have h1 : (α' + β).degree ≤ α'.degree + β.degree := by
            rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ ↦ le_rfl
          omega
        exact ih (α' + β).degree hdeg_lt (α' + β) le_rfl
  have hspan_surj : Function.Surjective spanMap := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change mk p ∈ LinearMap.range spanMap
    rw [MvPolynomial.as_sum p, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    have hsm : MvPolynomial.monomial α (p.coeff α) =
        p.coeff α • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul]
    exact Submodule.smul_mem _ _ (hmon_mem α.degree α le_rfl)
  -- Evaluation on `S` vanishes on `I`, hence factors as a surjective linear map `(R ⧸ I) →ₗ[ℝ] (S →
  -- ℝ)`.
  have hev_I : ∀ x ∈ S, ∀ p ∈ I, MvPolynomial.eval x p = 0 := by
    intro x hx p hp
    have hle : I ≤ RingHom.ker (MvPolynomial.eval x) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hS x hx i
    exact hle hp
  let evMap : (MvPolynomial (Fin D) ℝ ⧸ I) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun q x ↦ Ideal.Quotient.lift I (MvPolynomial.eval x.1) (hev_I x.1 x.2) q
      map_add' := fun q₁ q₂ ↦ by ext x; simp [map_add]
      map_smul' := fun a q ↦ by
        ext x
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.lift I (MvPolynomial.eval x.1) _
            (Ideal.Quotient.mk I (a • p)) =
          a * Ideal.Quotient.lift I (MvPolynomial.eval x.1) _ (Ideal.Quotient.mk I p)
        simp [Ideal.Quotient.lift_mk, MvPolynomial.smul_eq_C_mul] }
  have hev_surj : Function.Surjective evMap := by
    intro v
    -- Build Lagrange interpolating polynomials `L_x` for each `x ∈ S`.
    have hex_L : ∀ x : S, ∃ L : MvPolynomial (Fin D) ℝ,
        MvPolynomial.eval x.1 L = 1 ∧ ∀ y : S, y ≠ x → MvPolynomial.eval y.1 L = 0 := by
      intro x
      have hdiff : ∀ y ∈ S.erase x.1, ∃ i : Fin D, x.1 i ≠ y i := fun y hy ↦ by
        have hne : x.1 ≠ y := (Finset.ne_of_mem_erase hy).symm
        by_contra hall; push Not at hall; exact hne (funext hall)
      choose idx hidx using fun y : {y // y ∈ S.erase x.1} ↦ hdiff y.1 y.2
      let P : MvPolynomial (Fin D) ℝ :=
        ∏ y ∈ (S.erase x.1).attach, (MvPolynomial.X (idx y) - MvPolynomial.C (y.1 (idx y)))
      have hPx : MvPolynomial.eval x.1 P ≠ 0 := by
        simp only [P, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun y _ ↦ sub_ne_zero.mpr (hidx y)
      refine ⟨MvPolynomial.C (MvPolynomial.eval x.1 P)⁻¹ * P, ?_, ?_⟩
      · simp [inv_mul_cancel₀ hPx]
      · intro y hy
        simp only [map_mul, MvPolynomial.eval_C, P, map_prod, map_sub, MvPolynomial.eval_X]
        have hy_er : y.1 ∈ S.erase x.1 := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hy, y.2⟩
        have hzero : ∏ z ∈ (S.erase x.1).attach, (y.1 (idx z) - z.1 (idx z)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_attach _ ⟨y.1, hy_er⟩) (sub_self _)
        rw [hzero, mul_zero]
    choose L hLx hL0 using hex_L
    refine ⟨mk (∑ x : S, MvPolynomial.C (v x) * L x), ?_⟩
    ext y
    change MvPolynomial.eval y.1 (∑ x : S, MvPolynomial.C (v x) * L x) = v y
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single y]
    · rw [hLx y, mul_one]
    · intro x _ hxy; rw [hL0 x y (Ne.symm hxy), mul_zero]
    · intro h; exact (h (Finset.mem_univ y)).elim
  have hcomp_surj : Function.Surjective (evMap.comp spanMap) := hev_surj.comp hspan_surj
  have hfin := LinearMap.finrank_le_finrank_of_surjective hcomp_surj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
  simpa [Box, Fintype.card_pi, Fintype.card_coe] using hfin

/-- One-variable partial derivative of `MvPolynomial.eval` along coordinate `j`. -/
lemma hasDerivAt_eval_update {D : ℕ} (p : MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) (j : Fin D) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update x j t) p)
      (MvPolynomial.eval x (MvPolynomial.pderiv j p)) (x j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (x j) c
  | add p q hp hq =>
    have hfun : (fun t ↦ MvPolynomial.eval (Function.update x j t) (p + q)) =
        (fun t ↦ MvPolynomial.eval (Function.update x j t) p +
          MvPolynomial.eval (Function.update x j t) q) := by ext t; simp
    rw [hfun, map_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun t ↦ MvPolynomial.eval (Function.update x j t) (p * MvPolynomial.X i)) =
        (fun t ↦ MvPolynomial.eval (Function.update x j t) p *
          Function.update x j t i) := by ext t; simp
    rw [hfun, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
      MvPolynomial.eval_X]
    have hXi : HasDerivAt (fun t ↦ Function.update x j t i)
        (MvPolynomial.eval x ((Pi.single j (1 : MvPolynomial (Fin D) ℝ) :
          Fin D → MvPolynomial (Fin D) ℝ) i)) (x j) := by
      by_cases hij : i = j
      · subst hij
        simpa [Function.update_self] using hasDerivAt_id' (x i)
      · have hupd : (fun t ↦ Function.update x j t i) = fun _ ↦ x i := by
          ext t; exact Function.update_of_ne hij _ _
        rw [hupd, Pi.single_eq_of_ne hij, map_zero]
        exact hasDerivAt_const (x j) (x i)
    have hmul := hp.mul hXi
    simp only [Function.update_eq_self] at hmul
    convert hmul using 1

/-- Smoothness (`ContDiff ℝ ⊤`) of `MvPolynomial.eval · p : (Fin D → ℝ) → ℝ`. -/
lemma contDiff_mvPolynomial_eval {D : ℕ} (p : MvPolynomial (Fin D) ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin D → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa using (contDiff_const (c := c))
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin D → ℝ ↦ x i) :=
      contDiff_apply ℝ (fun _ : Fin D ↦ ℝ) i
    simpa [map_mul, MvPolynomial.eval_X] using hp.mul hX

/-- The Fréchet derivative of `MvPolynomial.eval · p` evaluated on the basis vector
`Pi.single j 1` equals `MvPolynomial.eval x (MvPolynomial.pderiv j p)`. -/
lemma fderiv_mvPolynomial_eval_single {D : ℕ} (p : MvPolynomial (Fin D) ℝ)
    (x : Fin D → ℝ) (j : Fin D) :
    fderiv ℝ (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x (Pi.single j 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv j p) := by
  have hdiff : DifferentiableAt ℝ (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x :=
    (contDiff_mvPolynomial_eval p).differentiable (by simp) x
  have hpath : HasDerivAt (fun t : ℝ ↦ Function.update x j t) (Pi.single j 1) (x j) := by
    have heq : (fun t : ℝ ↦ Function.update x j t) = fun t ↦ x + (t - x j) • Pi.single j 1 := by
      ext t i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x j) 1 (x j) := (hasDerivAt_id (x j)).sub_const (x j)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - x j) • Pi.single j (1 : ℝ))
        ((1 : ℝ) • Pi.single j 1) (x j) := h1.smul_const _
    simpa using h2.const_add x
  have hdiff' : HasFDerivAt (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p)
      (fderiv ℝ (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update x j t) p)
      (fderiv ℝ (fun y : Fin D → ℝ ↦ MvPolynomial.eval y p) x (Pi.single j 1)) (x j) :=
    hdiff'.comp_hasDerivAt (x j) hpath
  exact hcomp.unique (hasDerivAt_eval_update p x j)

/-- Connected components of an open subset of `Fin D → ℝ` are open. -/
lemma isOpen_connectedComponentIn_of_isOpen {D : ℕ} {U : Set (Fin D → ℝ)} (hU : IsOpen U)
    (x : Fin D → ℝ) : IsOpen (connectedComponentIn U x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  have hyU : y ∈ U := connectedComponentIn_subset U x hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  refine ⟨ε, hε, ?_⟩
  have hconn_ball : IsPreconnected (Metric.ball y ε) := (convex_ball y ε).isPreconnected
  have hsub : Metric.ball y ε ⊆ connectedComponentIn U y :=
    hconn_ball.subset_connectedComponentIn (Metric.mem_ball_self hε) hball
  rwa [connectedComponentIn_eq hy]

end PurePowerAndCalculus

/-! ### 2. The Milnor–Thom Theorem (`β₀(ℝ^D \ Z(f)) ≤ (2r + 1)^D`) -/

section MilnorThom

/-- **Milnor–Thom Component Bound**: for any `f : MvPolynomial (Fin D) ℝ` with `f.totalDegree ≤ r`,
any finite set `X` of points in `(polyZeroSet f)ᶜ` lying in pairwise distinct connected components
of `(polyZeroSet f)ᶜ` has cardinality at most `(2 * r + 1) ^ D`. -/
theorem card_distinct_components_compl_polyZeroSet_le {D r : ℕ}
    (f : MvPolynomial (Fin D) ℝ) (hf_deg : f.totalDegree ≤ r)
    (X : Finset (Fin D → ℝ))
    (hX_nz : ∀ x ∈ X, x ∈ (polyZeroSet f)ᶜ)
    (hX_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      connectedComponentIn (polyZeroSet f)ᶜ x ≠ connectedComponentIn (polyZeroSet f)ᶜ y) :
    X.card ≤ (2 * r + 1) ^ D := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · simp only [pow_zero]
    exact Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  let m : ℕ := 2 * r + 2
  have hm_even : Even m := ⟨r + 1, by dsimp [m]; omega⟩
  have hm_pos : 0 < (m : ℝ) := by positivity
  let f2 : MvPolynomial (Fin D) ℝ := f ^ 2
  have hf2_deg : f2.totalDegree ≤ 2 * r := by
    calc f2.totalDegree = (f * f).totalDegree := by dsimp [f2]; rw [sq]
      _ ≤ f.totalDegree + f.totalDegree := MvPolynomial.totalDegree_mul f f
      _ ≤ 2 * r := by omega
  have hf2_pos : ∀ x ∈ X, 0 < MvPolynomial.eval x f2 := fun x hx ↦ by
    have hnz : MvPolynomial.eval x f ≠ 0 := hX_nz x hx
    simpa [f2] using sq_pos_of_ne_zero hnz
  let u : ℝ := 1 +
    X.sup' hXne (fun x ↦ (∑ i : Fin D, (x i) ^ m) / ((m : ℝ) * MvPolynomial.eval x f2))
  have hu_pos : 0 < u := by
    obtain ⟨x₀, hx₀⟩ := hXne
    have hnn : 0 ≤ (∑ i : Fin D, (x₀ i) ^ m) / ((m : ℝ) * MvPolynomial.eval x₀ f2) := by
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ hm_even.pow_nonneg (x₀ i))
        (mul_pos hm_pos (hf2_pos x₀ hx₀)).le
    have hle := Finset.le_sup'
      (fun x ↦ (∑ i : Fin D, (x i) ^ m) / ((m : ℝ) * MvPolynomial.eval x f2)) hx₀
    linarith
  let P : MvPolynomial (Fin D) ℝ :=
    (∑ i : Fin D, MvPolynomial.X i ^ m) - MvPolynomial.C ((m : ℝ) * u) * f2
  have hP_eval : ∀ z : Fin D → ℝ,
      MvPolynomial.eval z P = (∑ i : Fin D, (z i) ^ m) - (m : ℝ) * u * MvPolynomial.eval z f2 := by
    intro z; simp [P]
  have hP_neg : ∀ x ∈ X, MvPolynomial.eval x P < 0 := fun x hx ↦ by
    rw [hP_eval]
    have hsup : (∑ i : Fin D, (x i) ^ m) / ((m : ℝ) * MvPolynomial.eval x f2) < u := by
      have := Finset.le_sup'
        (fun y ↦ (∑ i : Fin D, (y i) ^ m) / ((m : ℝ) * MvPolynomial.eval y f2)) hx
      linarith
    have hden : 0 < (m : ℝ) * MvPolynomial.eval x f2 := mul_pos hm_pos (hf2_pos x hx)
    have hmul := (div_lt_iff₀ hden).mp hsup
    linarith
  have hP_zero_nn : ∀ z ∈ polyZeroSet f, 0 ≤ MvPolynomial.eval z P := fun z hz ↦ by
    rw [hP_eval]
    have hf2z : MvPolynomial.eval z f2 = 0 := by
      simp [f2, show MvPolynomial.eval z f = 0 from hz]
    rw [hf2z, mul_zero, sub_zero]
    exact Finset.sum_nonneg fun i _ ↦ hm_even.pow_nonneg (z i)
  -- Coercivity: outside `[-R, R]^D`, `eval z P ≥ 0`.
  let B : ℝ := ∑ α ∈ f2.support, |f2.coeff α|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := max 1 (Real.sqrt ((m : ℝ) * u * B) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_coercive : ∀ z : Fin D → ℝ, (∃ i : Fin D, R < |z i|) → 0 ≤ MvPolynomial.eval z P := by
    intro z ⟨i₀, hi₀⟩
    have hDne : (Finset.univ : Finset (Fin D)).Nonempty :=
      ⟨⟨0, hDpos⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hDne fun i ↦ |z i|
    obtain ⟨iM, _, hM_eq⟩ := Finset.exists_mem_eq_sup' hDne fun i ↦ |z i|
    have hM_gtR : R < M := lt_of_lt_of_le hi₀ (Finset.le_sup' (fun i ↦ |z i|) (Finset.mem_univ i₀))
    have hM_ge1 : 1 ≤ M := le_trans hR_ge1 hM_gtR.le
    have hM_sq : (m : ℝ) * u * B < M ^ 2 := by
      have hsq_lt : Real.sqrt ((m : ℝ) * u * B) < M := by
        have : Real.sqrt ((m : ℝ) * u * B) + 1 ≤ R := le_max_right _ _
        linarith
      have h1 : Real.sqrt ((m : ℝ) * u * B) ^ 2 < M ^ 2 :=
        pow_lt_pow_left₀ hsq_lt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hf2_le : MvPolynomial.eval z f2 ≤ B * M ^ (2 * r) := by
      rw [MvPolynomial.eval_eq']
      calc ∑ α ∈ f2.support, f2.coeff α * ∏ i : Fin D, (z i) ^ α i
          ≤ ∑ α ∈ f2.support, |f2.coeff α * ∏ i : Fin D, (z i) ^ α i| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ α ∈ f2.support, |f2.coeff α| * ∏ i : Fin D, |z i| ^ α i := by
            refine Finset.sum_congr rfl fun α _ ↦ by rw [abs_mul, Finset.abs_prod]; simp [abs_pow]
        _ ≤ ∑ α ∈ f2.support, |f2.coeff α| * M ^ (2 * r) := by
            refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc ∏ i : Fin D, |z i| ^ α i
                ≤ ∏ i : Fin D, M ^ α i := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                  fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _)
                    (Finset.le_sup' (fun j ↦ |z j|) (Finset.mem_univ i)) _
              _ = M ^ (∑ i : Fin D, α i) := by rw [Finset.prod_pow_eq_pow_sum]
              _ = M ^ α.degree := by rw [Finsupp.degree_eq_sum]
              _ ≤ M ^ (2 * r) := pow_le_pow_right₀ hM_ge1
                  ((MvPolynomial.le_totalDegree hα).trans hf2_deg)
        _ = B * M ^ (2 * r) := by rw [← Finset.sum_mul]
    have hsum_ge : M ^ m ≤ ∑ i : Fin D, (z i) ^ m := by
      have hterm : M ^ m = (z iM) ^ m := by
        dsimp only [M]
        rw [hM_eq, ← abs_pow, abs_of_nonneg (hm_even.pow_nonneg (z iM))]
      rw [hterm]
      exact Finset.single_le_sum (fun i _ ↦ hm_even.pow_nonneg (z i)) (Finset.mem_univ iM)
    rw [hP_eval]
    have hM2r : 0 ≤ M ^ (2 * r) := by positivity
    have hpow_m : M ^ m = M ^ 2 * M ^ (2 * r) := by
      dsimp [m]; rw [← pow_add]; congr 1; omega
    have hprod_le : (m : ℝ) * u * MvPolynomial.eval z f2 ≤ (m : ℝ) * u * B * M ^ (2 * r) := by
      have h1 := mul_le_mul_of_nonneg_left hf2_le (by positivity : 0 ≤ (m : ℝ) * u)
      linarith
    have hprod_lt : (m : ℝ) * u * B * M ^ (2 * r) ≤ M ^ 2 * M ^ (2 * r) :=
      mul_le_mul_of_nonneg_right hM_sq.le hM2r
    linarith
  -- For each `x ∈ X`, find a minimizer `y_x ∈ connectedComponentIn (polyZeroSet f)ᶜ x` of `P`.
  have hopen_compl : IsOpen (polyZeroSet f)ᶜ :=
    (isClosed_eq (MvPolynomial.continuous_eval f) continuous_const).isOpen_compl
  have hex_crit : ∀ x : X, ∃ y ∈ connectedComponentIn (polyZeroSet f)ᶜ x.1,
      ∀ i : Fin D, MvPolynomial.eval y (MvPolynomial.X i ^ (2 * r + 1) -
        MvPolynomial.C u * MvPolynomial.pderiv i f2) = 0 := by
    intro x
    let C := connectedComponentIn (polyZeroSet f)ᶜ x.1
    let K : Set (Fin D → ℝ) := C ∩ {z | MvPolynomial.eval z P ≤ MvPolynomial.eval x.1 P}
    have hK_ne : K.Nonempty := ⟨x.1, mem_connectedComponentIn (hX_nz x.1 x.2),
      show MvPolynomial.eval x.1 P ≤ MvPolynomial.eval x.1 P from le_rfl⟩
    have hK_closed : IsClosed K := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      have hz_sub : MvPolynomial.eval z P ≤ MvPolynomial.eval x.1 P :=
        (isClosed_le (MvPolynomial.continuous_eval P) continuous_const).closure_subset
          (closure_mono Set.inter_subset_right hz)
      have hz_compl : z ∈ (polyZeroSet f)ᶜ := by
        intro hz0
        have := hP_zero_nn z hz0
        linarith [hP_neg x.1 x.2]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_compl z hz_compl
      have hmeet : (Metric.ball z ε ∩ K).Nonempty :=
        Metric.mem_closure_iff.mp hz ε hε |>.imp fun w ⟨hwK, hdw⟩ ↦
          ⟨by rw [Metric.mem_ball, dist_comm]; exact hdw, hwK⟩
      obtain ⟨w, hw_ball, hwC, _⟩ := hmeet
      have hconn_ball : IsPreconnected (Metric.ball z ε) := (convex_ball z ε).isPreconnected
      have hzC : z ∈ C := by
        have hsub : Metric.ball z ε ⊆ connectedComponentIn (polyZeroSet f)ᶜ w :=
          hconn_ball.subset_connectedComponentIn hw_ball hball
        have heq : C = connectedComponentIn (polyZeroSet f)ᶜ w :=
          connectedComponentIn_eq hwC
        exact heq.symm ▸ hsub (Metric.mem_ball_self hε)
      exact ⟨hzC, hz_sub⟩
    have hK_bd : K ⊆ Set.pi Set.univ fun _ : Fin D ↦ Set.Icc (-R) R := by
      intro z ⟨_, hzP⟩ i _
      have hzP' : MvPolynomial.eval z P ≤ MvPolynomial.eval x.1 P := hzP
      have hle : |z i| ≤ R := by
        by_contra hgt
        have := hR_coercive z ⟨i, not_le.mp hgt⟩
        linarith [hP_neg x.1 x.2]
      exact abs_le.mp hle
    have hK_comp : IsCompact K :=
      (isCompact_univ_pi fun _ : Fin D ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_bd
    obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn hK_ne
      (MvPolynomial.continuous_eval P).continuousOn
    refine ⟨y, hyK.1, fun i ↦ ?_⟩
    -- `y` is a local minimum of `z ↦ eval z P` on the open set `C`, hence `pderiv i P` vanishes!
    have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen hopen_compl x.1
    have hloc_min : IsLocalMin (fun t : ℝ ↦ MvPolynomial.eval (Function.update y i t) P) (y i) := by
      have hcont_upd : Continuous (fun t : ℝ ↦ Function.update y i t) :=
        continuous_pi fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using continuous_id'
          · simpa [Function.update_of_ne hji] using continuous_const
      have hpre_open : IsOpen ((fun t : ℝ ↦ Function.update y i t) ⁻¹' C) :=
        hC_open.preimage hcont_upd
      have hmem : y i ∈ (fun t : ℝ ↦ Function.update y i t) ⁻¹' C := by
        simpa [Function.update_eq_self] using hyK.1
      filter_upwards [hpre_open.mem_nhds hmem] with t htC
      rw [Function.update_eq_self]
      by_cases hle : MvPolynomial.eval (Function.update y i t) P ≤ MvPolynomial.eval x.1 P
      · exact hy_min ⟨htC, hle⟩
      · exact le_trans (show MvPolynomial.eval y P ≤ MvPolynomial.eval x.1 P from hyK.2)
          (not_le.mp hle).le
    have hderiv0 : MvPolynomial.eval y (MvPolynomial.pderiv i P) = 0 :=
      hloc_min.hasDerivAt_eq_zero (hasDerivAt_eval_update P y i)
    -- Compute `pderiv i P = C m * (X i ^ (2 * r + 1) - C u * pderiv i f2)`.
    have hpderiv_sum : MvPolynomial.pderiv i (∑ j : Fin D, MvPolynomial.X j ^ m) =
        MvPolynomial.C (m : ℝ) * MvPolynomial.X i ^ (2 * r + 1) := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
        have hm1 : m - 1 = 2 * r + 1 := by omega
        rw [hm1, MvPolynomial.C_eq_natCast]
      · intro j _ hji
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hpderiv_P : MvPolynomial.pderiv i P =
        MvPolynomial.C (m : ℝ) *
          (MvPolynomial.X i ^ (2 * r + 1) - MvPolynomial.C u * MvPolynomial.pderiv i f2) := by
      dsimp only [P]
      rw [map_sub, hpderiv_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.C_mul]
      ring
    rw [hpderiv_P, map_mul, MvPolynomial.eval_C] at hderiv0
    exact (mul_eq_zero.mp hderiv0).resolve_left hm_pos.ne'
  choose y hy_comp hy_eq using hex_crit
  have hy_inj : Function.Injective y := by
    intro x₁ x₂ h
    by_contra hne
    have hce := hX_disj x₁.1 x₁.2 x₂.1 x₂.2 (Subtype.coe_ne_coe.mpr hne)
    have h1 : connectedComponentIn (polyZeroSet f)ᶜ x₁.1 =
        connectedComponentIn (polyZeroSet f)ᶜ (y x₁) := connectedComponentIn_eq (hy_comp x₁)
    have h2 : connectedComponentIn (polyZeroSet f)ᶜ x₂.1 =
        connectedComponentIn (polyZeroSet f)ᶜ (y x₂) := connectedComponentIn_eq (hy_comp x₂)
    rw [h] at h1
    exact hce (h1.trans h2.symm)
  let S : Finset (Fin D → ℝ) := Finset.univ.image y
  have hScard : S.card = X.card := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_coe]
  have hdeg_r : ∀ i : Fin D, (MvPolynomial.C u * MvPolynomial.pderiv i f2).totalDegree <
      2 * r + 1 := by
    intro i
    have hpderiv_le : (MvPolynomial.pderiv i f2).totalDegree ≤ f2.totalDegree := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun α hα ↦ ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hα
      have hmem : α + Finsupp.single i 1 ∈ f2.support :=
        MvPolynomial.mem_support_iff.mpr fun h0 ↦ hα (by rw [h0, zero_mul])
      have hdeg : (α + Finsupp.single i (1 : ℕ)).degree ≤ f2.totalDegree :=
        MvPolynomial.le_totalDegree hmem
      have hadd : (α + Finsupp.single i (1 : ℕ)).degree = α.degree + 1 := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        have h1 : ∀ j : Fin D, (α + Finsupp.single i (1 : ℕ)) j =
            α j + (Finsupp.single i (1 : ℕ)) j :=
          fun j ↦ Finsupp.add_apply _ _ _
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      change α.degree ≤ f2.totalDegree
      omega
    have h1 : (MvPolynomial.C u * MvPolynomial.pderiv i f2).totalDegree ≤ f2.totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact hpderiv_le)
    omega
  have hbound := card_commonZeros_purePower_le (fun _ : Fin D ↦ 2 * r + 1)
    (fun i ↦ MvPolynomial.C u * MvPolynomial.pderiv i f2) hdeg_r S (by
      intro z hz i
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact hy_eq x i)
  simpa [hScard] using hbound

/-- Finite-set version of Milnor–Thom: the set of connected components of `(polyZeroSet f)ᶜ` is
finite of cardinality at most `(2 * r + 1) ^ D`. -/
theorem ncard_components_compl_polyZeroSet_le {D r : ℕ}
    (f : MvPolynomial (Fin D) ℝ) (hf_deg : f.totalDegree ≤ r) :
    ((fun x ↦ connectedComponentIn (polyZeroSet f)ᶜ x) '' (polyZeroSet f)ᶜ).Finite ∧
    ((fun x ↦ connectedComponentIn (polyZeroSet f)ᶜ x) '' (polyZeroSet f)ᶜ).ncard ≤
      (2 * r + 1) ^ D := by
  classical
  let 𝒞 := (fun x ↦ connectedComponentIn (polyZeroSet f)ᶜ x) '' (polyZeroSet f)ᶜ
  have hfin_bound : ∀ F : Finset (Set (Fin D → ℝ)), (F : Set (Set (Fin D → ℝ))) ⊆ 𝒞 →
      F.card ≤ (2 * r + 1) ^ D := by
    intro F hF
    have hpick : ∀ C : F, ∃ x ∈ (polyZeroSet f)ᶜ, connectedComponentIn (polyZeroSet f)ᶜ x = C.1 :=
      fun C ↦ hF C.2
    choose x hx_nz hx_eq using hpick
    have hx_inj : Function.Injective x := fun C₁ C₂ h ↦ Subtype.ext <| by
      rw [← hx_eq C₁, ← hx_eq C₂, h]
    let X : Finset (Fin D → ℝ) := Finset.univ.image x
    have hXcard : X.card = F.card := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_coe]
    rw [← hXcard]
    refine card_distinct_components_compl_polyZeroSet_le f hf_deg X ?_ ?_
    · intro z hz
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hz
      exact hx_nz C
    · intro z₁ hz₁ z₂ hz₂ hne
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hz₂
      rw [hx_eq C₁, hx_eq C₂]
      exact fun h ↦ hne (congrArg x (Subtype.ext h))
  have h𝒞_fin : 𝒞.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((2 * r + 1) ^ D + 1)
    have := hfin_bound F hFsub
    omega
  refine ⟨h𝒞_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card 𝒞 h𝒞_fin]
  exact hfin_bound h𝒞_fin.toFinset (by simp)

end MilnorThom

/-! ### 3. Weighted Sylvester Degree Bound and Linear Change of Coordinates -/

section SylvesterAndCoords

/-- Weighted degree bound for the resultant of two polynomials in `(MvPolynomial (Fin d) ℝ)[X]`:
if `totalDegree (P.coeff t) ≤ m - t` and `totalDegree (Q.coeff t) ≤ n - t` for all `t`, then
`totalDegree (Polynomial.resultant P Q m n) ≤ m * n`. -/
lemma totalDegree_resultant_le {d m n : ℕ}
    (P Q : Polynomial (MvPolynomial (Fin d) ℝ))
    (hP : ∀ t, (P.coeff t).totalDegree ≤ m - t)
    (hQ : ∀ t, (Q.coeff t).totalDegree ≤ n - t) :
    (Polynomial.resultant P Q m n).totalDegree ≤ m * n := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  by_cases hzero : ∏ j : Fin (m + n), Polynomial.sylvester P Q m n (σ j) j = 0
  · rw [hzero, smul_zero, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  have hunit_le : (Equiv.Perm.sign σ •
      ∏ j : Fin (m + n), Polynomial.sylvester P Q m n (σ j) j).totalDegree ≤
      (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (σ j) j).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine hunit_le.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  -- Each factor `(σ j, j)` is nonzero, so `totalDegree + (σ j).1 ≤ weight j`!
  have hfac : ∀ j : Fin (m + n),
      (Polynomial.sylvester P Q m n (σ j) j).totalDegree + (σ j).1 ≤
        j.addCases (fun j₁ : Fin m ↦ n + j₁.1) (fun j₁ : Fin n ↦ m + j₁.1) := by
    intro j
    have hnz : Polynomial.sylvester P Q m n (σ j) j ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hzero j (Finset.mem_univ j)
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hnz ⊢
      split_ifs at hnz with hmem
      · simp only [hmem, ↓reduceIte]
        have h1 := hQ ((σ (Fin.castAdd n j₁)).1 - j₁.1)
        have hlo : j₁.1 ≤ (σ (Fin.castAdd n j₁)).1 := hmem.1
        have hhi : (σ (Fin.castAdd n j₁)).1 ≤ j₁.1 + n := hmem.2
        omega
      · exact (hnz rfl).elim
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hnz ⊢
      split_ifs at hnz with hmem
      · simp only [hmem, ↓reduceIte]
        have h1 := hP ((σ (Fin.natAdd m j₁)).1 - j₁.1)
        have hlo : j₁.1 ≤ (σ (Fin.natAdd m j₁)).1 := hmem.1
        have hhi : (σ (Fin.natAdd m j₁)).1 ≤ j₁.1 + m := hmem.2
        omega
      · exact (hnz rfl).elim
  have hsum_le :
      (∑ j : Fin (m + n), (Polynomial.sylvester P Q m n (σ j) j).totalDegree) +
        (∑ j : Fin (m + n), (σ j).1) ≤
      ∑ j : Fin (m + n), j.addCases (fun j₁ : Fin m ↦ n + j₁.1)
        (fun j₁ : Fin n ↦ m + j₁.1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hfac j
  have hsum_σ : ∑ j : Fin (m + n), (σ j).1 =
      (∑ j₁ : Fin m, j₁.1) + (∑ j₁ : Fin n, (m + j₁.1)) := by
    rw [Equiv.sum_comp σ (fun i : Fin (m + n) ↦ i.1), Fin.sum_univ_add]
    simp
  have hsum_w :
      (∑ j : Fin (m + n), j.addCases (fun j₁ : Fin m ↦ n + j₁.1)
        (fun j₁ : Fin n ↦ m + j₁.1)) =
      (∑ j₁ : Fin m, (n + j₁.1)) + (∑ j₁ : Fin n, (m + j₁.1)) := by
    rw [Fin.sum_univ_add]
    simp
  have hsum_n : ∑ j₁ : Fin m, (n + j₁.1) = m * n + ∑ j₁ : Fin m, j₁.1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum_σ, hsum_w, hsum_n] at hsum_le
  omega

/-- Coordinate-polynomial substitution `p(A x)` for a matrix `A : Matrix (Fin D) (Fin D) ℝ`. -/
noncomputable def substLin {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    MvPolynomial (Fin D) ℝ →ₐ[ℝ] MvPolynomial (Fin D) ℝ :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j

lemma eval_substLin {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (p : MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (substLin A p) = MvPolynomial.eval (A.mulVec x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [substLin]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X]
    congr 1
    simp [substLin, Matrix.mulVec, dotProduct]

lemma totalDegree_substLin_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (p : MvPolynomial (Fin D) ℝ) :
    (substLin A p).totalDegree ≤ p.totalDegree := by
  have hlin_deg : ∀ i : Fin D,
      (∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]))
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
  have hmon : substLin A (MvPolynomial.monomial α (p.coeff α)) =
      MvPolynomial.C (p.coeff α) *
        ∏ i : Fin D, (∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ α i := by
    rw [substLin, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [hmon]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  have hpow_le : ∀ (q : MvPolynomial (Fin D) ℝ) (n : ℕ),
      (q ^ n).totalDegree ≤ n * q.totalDegree := by
    intro q n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ih _)
  have hs1 : ∑ i : Fin D,
      ((∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ α i).totalDegree ≤
      ∑ i : Fin D, α i * (∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree :=
    Finset.sum_le_sum fun i _ ↦ hpow_le _ (α i)
  have hs2 : ∑ i : Fin D,
      α i * (∑ j : Fin D, MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree ≤
      ∑ i : Fin D, α i * 1 :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hlin_deg i)
  have hs3 : ∑ i : Fin D, α i * 1 = α.degree := by simp [Finsupp.degree_eq_sum]
  exact (hs1.trans (hs2.trans hs3.le)).trans (MvPolynomial.le_totalDegree hα)

/-- For any nonzero polynomial `h : MvPolynomial (Fin D) ℝ` of degree `k = h.totalDegree ≥ 1`,
there exists an invertible linear change of coordinates `A : Matrix (Fin D) (Fin D) ℝ` such that
for EVERY coordinate `j : Fin D`, the coefficient of `X j ^ k` in `substLin A h` is a nonzero
constant (hence `substLin A h` has constant degree `k` in every single coordinate!). -/
lemma exists_invertible_allAxes_monic {D : ℕ} {h : MvPolynomial (Fin D) ℝ}
    (hk : 1 ≤ h.totalDegree) :
    ∃ A : Matrix (Fin D) (Fin D) ℝ,
      Function.Bijective A.mulVecLin ∧
      ∀ j : Fin D, (substLin A h).coeff (Finsupp.single j h.totalDegree) ≠ 0 := by
  classical
  let k := h.totalDegree
  let htop : MvPolynomial (Fin D) ℝ := MvPolynomial.homogeneousComponent k h
  have htop_ne : htop ≠ 0 := by
    intro h0
    have hsupp_ne : h.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have : h = 0 := MvPolynomial.support_eq_empty.mp hemp
      rw [this, MvPolynomial.totalDegree_zero] at hk; omega
    obtain ⟨α, hα, hαk⟩ : ∃ α ∈ h.support, α.degree = k := by
      have h1 : k = h.support.sup fun s ↦ s.degree := rfl
      obtain ⟨α, hα, heq⟩ := Finset.exists_mem_eq_sup h.support hsupp_ne (fun s ↦ s.degree)
      exact ⟨α, hα, heq.symm.trans h1.symm⟩
    have hc := congrArg (fun p : MvPolynomial (Fin D) ℝ ↦ p.coeff α) h0
    simp only [htop, MvPolynomial.coeff_homogeneousComponent, hαk, ↓reduceIte,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact (MvPolynomial.mem_support_iff.mp hα) hc
  obtain ⟨v₀, _, hv₀⟩ := exists_eval_ne_zero_of_isOpen htop_ne isOpen_univ Set.univ_nonempty
  -- For each `j`, `t ↦ eval (v₀ + t • Pi.single j 1) htop` is a nonzero univariate polynomial.
  have hfin_bad : ∀ j : Fin D,
      {t : ℝ | MvPolynomial.eval (v₀ + t • Pi.single j 1) htop = 0}.Finite := by
    intro j
    let q : Polynomial ℝ := MvPolynomial.aeval (fun i ↦ Polynomial.C (v₀ i) +
      Polynomial.C ((Pi.single j (1 : ℝ) : Fin D → ℝ) i) * Polynomial.X) htop
    have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (v₀ + t • Pi.single j 1) htop := by
      intro t
      have h1 : Polynomial.eval t q =
          MvPolynomial.eval (fun i ↦ Polynomial.eval t (Polynomial.C (v₀ i) +
            Polynomial.C ((Pi.single j (1 : ℝ) : Fin D → ℝ) i) * Polynomial.X)) htop := by
        dsimp only [q]
        have hcomp : (Polynomial.evalRingHom t).comp
            (MvPolynomial.aeval (R := ℝ) (fun i ↦ Polynomial.C (v₀ i) +
              Polynomial.C ((Pi.single j (1 : ℝ) : Fin D → ℝ) i) * Polynomial.X)).toRingHom =
            MvPolynomial.eval (fun i ↦ Polynomial.eval t (Polynomial.C (v₀ i) +
              Polynomial.C ((Pi.single j (1 : ℝ) : Fin D → ℝ) i) * Polynomial.X)) := by
          apply MvPolynomial.ringHom_ext <;> intro a <;> simp
        exact RingHom.congr_fun hcomp htop
      rw [h1]
      refine congrArg (fun v ↦ MvPolynomial.eval v htop) (funext fun i ↦ ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hq_ne : q ≠ 0 := by
      intro h0
      have := hq_eval 0
      rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
      exact hv₀ this.symm
    refine (q.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    exact (hq_eval t).trans ht
  let Bad : Set ℝ := ({0, -(∑ i : Fin D, v₀ i)} : Set ℝ) ∪
    ⋃ j : Fin D, {t : ℝ | MvPolynomial.eval (v₀ + t • Pi.single j 1) htop = 0}
  have hBad_fin : Bad.Finite :=
    ((Set.finite_singleton _).union (Set.finite_singleton _)).union (Set.finite_iUnion hfin_bad)
  obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hBad_fin).nonempty
  have hc_ne0 : c ≠ 0 := fun h ↦ hc.2 (Or.inl (Or.inl h))
  have hc_sum : c + ∑ i : Fin D, v₀ i ≠ 0 := fun h ↦
    hc.2 (Or.inl (Or.inr (show c = -(∑ i : Fin D, v₀ i) by linarith)))
  have hc_top : ∀ j : Fin D, MvPolynomial.eval (v₀ + c • Pi.single j 1) htop ≠ 0 := fun j h ↦
    hc.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
  let A : Matrix (Fin D) (Fin D) ℝ := fun i j ↦ v₀ i + if i = j then c else 0
  have hA_inj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hrow : ∀ i : Fin D, v₀ i * (∑ j : Fin D, w j) + c * w i = 0 := by
      intro i
      have hi : ∑ j : Fin D, (v₀ i + if i = j then c else 0) * w j = 0 := congrFun hw i
      have hexp : ∑ j : Fin D, (v₀ i + if i = j then c else 0) * w j =
          v₀ i * (∑ j : Fin D, w j) + c * w i := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      linarith
    have hsum0 : ∑ j : Fin D, w j = 0 := by
      have htot : (c + ∑ i : Fin D, v₀ i) * (∑ j : Fin D, w j) = 0 := by
        have h1 : ∑ i : Fin D, (v₀ i * (∑ j : Fin D, w j) + c * w i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hrow i
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h1
        linarith
      exact (mul_eq_zero.mp htot).resolve_left hc_sum
    ext i
    have hi := hrow i
    rw [hsum0, mul_zero, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc_ne0
  refine ⟨A, ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩, fun j ↦ ?_⟩
  -- Evaluate `substLin A h` along `t • Pi.single j 1` to extract the coeff of `X j ^ k`!
  let col_j : Fin D → ℝ := v₀ + c • Pi.single j 1
  have hcol : ∀ t : ℝ, A.mulVec (t • Pi.single j 1) = t • col_j := by
    intro t; ext i
    simp only [Matrix.mulVec, dotProduct, A, Pi.smul_apply, smul_eq_mul, col_j, Pi.add_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij]; ring
    · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  let q₁ : Polynomial ℝ := MvPolynomial.aeval (fun i ↦
    if i = j then Polynomial.X else (0 : Polynomial ℝ)) (substLin A h)
  have hq₁_eval : ∀ t : ℝ, q₁.eval t = MvPolynomial.eval (t • col_j) h := by
    intro t
    have h1 : q₁.eval t = MvPolynomial.eval (t • Pi.single j 1) (substLin A h) := by
      dsimp only [q₁]
      have hcomp : (Polynomial.evalRingHom t).comp
          (MvPolynomial.aeval (R := ℝ) fun i ↦
            if i = j then Polynomial.X else (0 : Polynomial ℝ)).toRingHom =
          MvPolynomial.eval (t • Pi.single j 1) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp
        · intro i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
      exact RingHom.congr_fun hcomp (substLin A h)
    rw [h1, eval_substLin, hcol]
  have hq₁_coeff : q₁.coeff k = (substLin A h).coeff (Finsupp.single j k) := by
    have h1 : q₁ = ∑ α ∈ (substLin A h).support,
        Polynomial.C ((substLin A h).coeff α) *
          ∏ i : Fin D, (if i = j then Polynomial.X else (0 : Polynomial ℝ)) ^ α i := by
      conv_lhs => dsimp only [q₁]; rw [MvPolynomial.as_sum (substLin A h), map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [h1, Polynomial.finsetSum_coeff]
    by_cases hmem : Finsupp.single j k ∈ (substLin A h).support
    · rw [Finset.sum_eq_single (Finsupp.single j k)]
      · have hprod : ∏ i : Fin D,
            (if i = j then Polynomial.X else (0 : Polynomial ℝ)) ^ (Finsupp.single j k) i =
            Polynomial.X ^ k := by
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hprod, Polynomial.coeff_C_mul_X_pow]; simp
      · intro α _ hne
        by_cases hother : ∃ i : Fin D, i ≠ j ∧ α i ≠ 0
        · obtain ⟨i, hij, hαi⟩ := hother
          have h0 : ∏ r : Fin D,
              (if r = j then Polynomial.X else (0 : Polynomial ℝ)) ^ α r = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, zero_pow hαi])
          rw [h0, mul_zero, Polynomial.coeff_zero]
        · push Not at hother
          have hαj_ne : α j ≠ k := by
            intro heq; apply hne; ext i
            by_cases hij : i = j
            · subst hij; simp [heq]
            · simp [hother i hij, Finsupp.single_eq_of_ne hij]
          have hprod : ∏ r : Fin D,
              (if r = j then Polynomial.X else (0 : Polynomial ℝ)) ^ α r = Polynomial.X ^ α j := by
            rw [Finset.prod_eq_single j]
            · simp
            · intro r _ hrj; simp [hother r hrj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hprod, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hαj_ne]
      · intro h; exact (h hmem).elim
    · have hc0 : (substLin A h).coeff (Finsupp.single j k) = 0 :=
        MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hne : α ≠ Finsupp.single j k := fun h ↦ hmem (h ▸ hα)
      by_cases hother : ∃ i : Fin D, i ≠ j ∧ α i ≠ 0
      · obtain ⟨i, hij, hαi⟩ := hother
        have h0 : ∏ r : Fin D,
            (if r = j then Polynomial.X else (0 : Polynomial ℝ)) ^ α r = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, zero_pow hαi])
        rw [h0, mul_zero, Polynomial.coeff_zero]
      · push Not at hother
        have hαj_ne : α j ≠ k := by
          intro heq; apply hne; ext i
          by_cases hij : i = j
          · subst hij; simp [heq]
          · simp [hother i hij, Finsupp.single_eq_of_ne hij]
        have hprod : ∏ r : Fin D,
            (if r = j then Polynomial.X else (0 : Polynomial ℝ)) ^ α r = Polynomial.X ^ α j := by
          rw [Finset.prod_eq_single j]
          · simp
          · intro r _ hrj; simp [hother r hrj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hprod, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hαj_ne]
  -- Also compute `q₁.coeff k` directly from `t ↦ eval (t • col_j) h` = `eval col_j htop`!
  let q₂ : Polynomial ℝ :=
    ∑ α ∈ h.support, Polynomial.C (h.coeff α * ∏ i : Fin D, (col_j i) ^ α i) *
      Polynomial.X ^ α.degree
  have hq₂_eval : ∀ t : ℝ, q₂.eval t = MvPolynomial.eval (t • col_j) h := by
    intro t
    rw [MvPolynomial.eval_eq']
    simp only [q₂, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    ring
  have hq_eq : q₁ = q₂ := by
    apply Polynomial.funext
    intro t; rw [hq₁_eval t, hq₂_eval t]
  have hq₂_coeff : q₂.coeff k = MvPolynomial.eval col_j htop := by
    rw [Polynomial.finsetSum_coeff]
    have htop_eval : MvPolynomial.eval col_j htop =
        ∑ α ∈ h.support, if α.degree = k then h.coeff α * ∏ i : Fin D, (col_j i) ^ α i else 0 := by
      rw [MvPolynomial.eval_eq']
      have hsub : htop.support ⊆ h.support := fun α hα ↦ by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα with hd
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> simp
      · intro α _ hnot
        have : htop.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [MvPolynomial.coeff_homogeneousComponent] at this
        split_ifs at this with hd
        · simp [this]
        · simp [hd]
    rw [htop_eval]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : α.degree = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [← hq₁_coeff, hq_eq, hq₂_coeff]
  exact hc_top j

end SylvesterAndCoords

end

end Papers.arxiv_2504_05861

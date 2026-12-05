module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Dong, Zijian Xu, "Large grid subsets
   without many cospherical points", arXiv:2506.18113, https://arxiv.org/abs/2506.18113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2506_18113.Defs
public import Papers.arxiv_2506_18113.LagrangeSystem

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2506_18113.Polynomials
import Papers.arxiv_2506_18113.PrimeProgression

/-!
# Parametric Rational Curves over $\mathbb{F}_p$ and Main Grid Extremal Theorems

This module formalizes the finite-field parametric rational curve constructions $\gamma$ and
$\widetilde{\gamma}$ over $\mathbb{Z}/p\mathbb{Z}$ and proves the main linear lower bounds for
subsets of the $d$-dimensional lattice cube $[n]^d$ avoiding coplanar and cospherical
configurations from Zichao Dong and Zijian Xu, *Large grid subsets without many cospherical points*
(`arXiv:2506.18113v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.18113».rationalCurvePoint`, `Papers.«arxiv-2506.18113».rationalCurveDomain`,
  `Papers.«arxiv-2506.18113».rationalCurveImage`: the rational curve
  $\gamma(t) = (f_1(t)/h(t), \dots, f_d(t)/h(t))$ over $\mathbb{Z}/p\mathbb{Z}$ on
  $\{t : h(t) \ne 0\}$ and its image in $(\mathbb{Z}/p\mathbb{Z})^d$.
* `Papers.«arxiv-2506.18113».restrictedCurveDomain`,
  `Papers.«arxiv-2506.18113».restrictedCurveImage`: the restricted rational curve
  $\widetilde{\gamma}$ over $\{t \in \mathbb{Z}/p\mathbb{Z} :
  t^{-1} \in \{\overline{1}, \dots, \overline{\lfloor(p-1)/(d+1)\rfloor}\},\, h(t) \ne 0\}$.
* `Papers.«arxiv-2506.18113».avoidsModHyperplane_rationalCurveImage`,
  `Papers.«arxiv-2506.18113».avoidsModSphere_rationalCurveImage`,
  `Papers.«arxiv-2506.18113».card_le_card_image_rationalCurvePoint_add_one`,
  `Papers.«arxiv-2506.18113».avoidsModHyperplane_restrictedCurveImage`: hyperplane, sphere,
  at-most-one self-intersection, and Vieta reciprocal-sum bounds on $\gamma$ and
  $\widetilde{\gamma}$.
* `Papers.«arxiv-2506.18113».exists_modSet_avoids_d_add_two`,
  `Papers.«arxiv-2506.18113».exists_modSet_avoids_d_add_one_d_add_two`: finite-field point sets in
  $(\mathbb{Z}/p\mathbb{Z})^d$ of sizes $\ge p - d - 2$ and $\ge \lfloor(p-1)/(d+1)\rfloor - d - 2$
  avoiding $(d+2, d+2)$ and $(d+1, d+2)$ hyperplane/sphere configurations.
* `Papers.«arxiv-2506.18113».max_zero_sub_exSphere_isLittleO`,
  `Papers.«arxiv-2506.18113».exists_isLittleO_sub_le_exSphere`,
  `Papers.«arxiv-2506.18113».eventually_one_sub_mul_le_exSphere`: the main $(d+2, d+2)$ lower bound
  $\mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2) \ge n - o(n)$ for every $d \ge 2$.
* `Papers.«arxiv-2506.18113».max_zero_div_sub_exPlaneSphere_isLittleO`,
  `Papers.«arxiv-2506.18113».exists_isLittleO_div_sub_le_exPlaneSphere`,
  `Papers.«arxiv-2506.18113».eventually_inv_sub_mul_le_exPlaneSphere`: the main $(d+1, d+2)$ lower
  bound $\mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}}) \ge
  \frac{n}{d+1} - o(n)$ for every $d \ge 2$.
* `Papers.«arxiv-2506.18113».exists_modSet_two_thirteen`,
  `Papers.«arxiv-2506.18113».exists_modSet_three_twentynine`,
  `Papers.«arxiv-2506.18113».exSphere_two_two_four`,
  `Papers.«arxiv-2506.18113».avoidsCoplanar_gridDiamond`,
  `Papers.«arxiv-2506.18113».not_avoidsCospherical_gridDiamond`: concrete intended-domain witnesses
  and small-grid benchmarks.

## Source correspondence

* `ex_plane_sphere.tex`, Section 1 (`\label{thm:d+2_d+2}` and
  `\label{thm:d+1_d+2}`, lines 184–195).
* `ex_plane_sphere.tex`, Section 3 (`\label{sec:proof}`, lines
  353–388).
-/

public section

open Asymptotics Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2506_18113

/-! ### 1. Parametric Curves $\gamma$ and $\widetilde{\gamma}$ over $\mathbb{Z}/p\mathbb{Z}$ -/

/-- The point at parameter $t \in \mathbb{Z}/p\mathbb{Z}$ on the rational curve defined by numerator
polynomials $f_1, \dots, f_d$ and denominator polynomial $h$, with $i$-th coordinate
$f_i(t) \cdot h(t)^{-1}$ (equal to $f_i(t) / h(t)$ over prime fields). -/
noncomputable def rationalCurvePoint {d p : ℕ} (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) (t : ZMod p) : Fin d → ZMod p :=
  fun i ↦ (f i).eval t * (h.eval t)⁻¹

/-- Unfolding lemma for `rationalCurvePoint`. -/
theorem rationalCurvePoint_def {d p : ℕ} (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) (t : ZMod p) :
    rationalCurvePoint f h t = fun i ↦ (f i).eval t * (h.eval t)⁻¹ := by rfl

/-- Coordinate evaluation of `rationalCurvePoint`. -/
@[simp, grind =]
theorem rationalCurvePoint_apply {d p : ℕ} (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) (t : ZMod p) (i : Fin d) :
    rationalCurvePoint f h t i = (f i).eval t * (h.eval t)⁻¹ := by rfl

/-- Over a prime field $\mathbb{Z}/p\mathbb{Z}$, the $i$-th coordinate of `rationalCurvePoint`
equals the field quotient `(f i).eval t / h.eval t`. -/
theorem rationalCurvePoint_eq_div {d p : ℕ} [Fact p.Prime] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) (t : ZMod p) (i : Fin d) :
    rationalCurvePoint f h t i = (f i).eval t / h.eval t :=
  (div_eq_mul_inv _ _).symm

/-- The regular parameter domain $\{t \in \mathbb{Z}/p\mathbb{Z} : h(t) \ne 0\}$ of the rational
curve with denominator $h$. -/
noncomputable def rationalCurveDomain {p : ℕ} [NeZero p]
    (h : Polynomial (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter (fun t ↦ h.eval t ≠ 0)

/-- Unfolding lemma for `rationalCurveDomain`. -/
theorem rationalCurveDomain_def {p : ℕ} [NeZero p] (h : Polynomial (ZMod p)) :
    rationalCurveDomain h = Finset.univ.filter (fun t ↦ h.eval t ≠ 0) := by rfl

/-- Membership characterization for `rationalCurveDomain`. -/
@[simp, grind =]
theorem mem_rationalCurveDomain_iff {p : ℕ} [NeZero p] {h : Polynomial (ZMod p)}
    {t : ZMod p} : t ∈ rationalCurveDomain h ↔ h.eval t ≠ 0 := by
  simp [rationalCurveDomain]

/-- The image in $(\mathbb{Z}/p\mathbb{Z})^d$ of the full rational curve $\gamma$ over
`rationalCurveDomain h`. -/
noncomputable def rationalCurveImage {d p : ℕ} [NeZero p] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) : Finset (Fin d → ZMod p) :=
  (rationalCurveDomain h).image (rationalCurvePoint f h)

/-- Unfolding lemma for `rationalCurveImage`. -/
theorem rationalCurveImage_def {d p : ℕ} [NeZero p] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) :
    rationalCurveImage f h = (rationalCurveDomain h).image (rationalCurvePoint f h) := by rfl

/-- Membership characterization for `rationalCurveImage`. -/
@[simp, grind =]
theorem mem_rationalCurveImage_iff {d p : ℕ} [NeZero p] {f : Fin d → Polynomial (ZMod p)}
    {h : Polynomial (ZMod p)} {x : Fin d → ZMod p} :
    x ∈ rationalCurveImage f h ↔ ∃ t : ZMod p, h.eval t ≠ 0 ∧ rationalCurvePoint f h t = x := by
  simp [rationalCurveImage]

/-- The restricted parameter domain
$\{t \in \mathbb{Z}/p\mathbb{Z} :
t^{-1} \in \{\overline{1}, \dots, \overline{\lfloor(p-1)/(d+1)\rfloor}\},\, h(t) \ne 0\}$
used in the $(d+1, d+2)$ construction $\widetilde{\gamma}$. -/
noncomputable def restrictedCurveDomain {p : ℕ} [NeZero p] (d : ℕ)
    (h : Polynomial (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter (fun t : ZMod p ↦
    t⁻¹ ∈ (Finset.Icc 1 ((p - 1) / (d + 1))).image (Nat.cast : ℕ → ZMod p) ∧ h.eval t ≠ 0)

/-- Unfolding lemma for `restrictedCurveDomain`. -/
theorem restrictedCurveDomain_def {p : ℕ} [NeZero p] (d : ℕ) (h : Polynomial (ZMod p)) :
    restrictedCurveDomain d h = Finset.univ.filter (fun t : ZMod p ↦
      t⁻¹ ∈ (Finset.Icc 1 ((p - 1) / (d + 1))).image (Nat.cast : ℕ → ZMod p) ∧ h.eval t ≠ 0) := by
  rfl

/-- Membership characterization for `restrictedCurveDomain`. -/
@[simp, grind =]
theorem mem_restrictedCurveDomain_iff {p : ℕ} [NeZero p] {d : ℕ} {h : Polynomial (ZMod p)}
    {t : ZMod p} :
    t ∈ restrictedCurveDomain d h ↔
      t⁻¹ ∈ (Finset.Icc 1 ((p - 1) / (d + 1))).image (Nat.cast : ℕ → ZMod p) ∧ h.eval t ≠ 0 := by
  simp [restrictedCurveDomain]

/-- The image in $(\mathbb{Z}/p\mathbb{Z})^d$ of the restricted rational curve $\widetilde{\gamma}$
over `restrictedCurveDomain d h`. -/
noncomputable def restrictedCurveImage {d p : ℕ} [NeZero p] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) : Finset (Fin d → ZMod p) :=
  (restrictedCurveDomain d h).image (rationalCurvePoint f h)

/-- Unfolding lemma for `restrictedCurveImage`. -/
theorem restrictedCurveImage_def {d p : ℕ} [NeZero p] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) :
    restrictedCurveImage f h = (restrictedCurveDomain d h).image (rationalCurvePoint f h) := by rfl

/-- Membership characterization for `restrictedCurveImage`. -/
@[simp, grind =]
theorem mem_restrictedCurveImage_iff {d p : ℕ} [NeZero p] {f : Fin d → Polynomial (ZMod p)}
    {h : Polynomial (ZMod p)} {x : Fin d → ZMod p} :
    x ∈ restrictedCurveImage f h ↔
      ∃ t ∈ restrictedCurveDomain d h, rationalCurvePoint f h t = x := by
  simp [restrictedCurveImage]

/-- Every parameter in `restrictedCurveDomain d h` belongs to `rationalCurveDomain h`. -/
theorem restrictedCurveDomain_subset {p : ℕ} [NeZero p] (d : ℕ) (h : Polynomial (ZMod p)) :
    restrictedCurveDomain d h ⊆ rationalCurveDomain h :=
  fun _ ht ↦ mem_rationalCurveDomain_iff.mpr (mem_restrictedCurveDomain_iff.mp ht).2

/-- The restricted curve image `restrictedCurveImage f h` is contained in
`rationalCurveImage f h`. -/
theorem restrictedCurveImage_subset {d p : ℕ} [NeZero p] (f : Fin d → Polynomial (ZMod p))
    (h : Polynomial (ZMod p)) :
    restrictedCurveImage f h ⊆ rationalCurveImage f h :=
  Finset.image_subset_image (restrictedCurveDomain_subset d h)

/-! ### 2. Hyperplane and Sphere Intersection Bounds on $\gamma$ -/

private lemma eq_zero_of_linearCombination_eq_zero {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h))
    {cf : Fin d → ZMod p} {cg ch : ZMod p}
    (hsum : (∑ i : Fin d, C (cf i) * f i) + C cg * g + C ch * h = 0) :
    cf = 0 ∧ cg = 0 ∧ ch = 0 := by
  let v : Fin (d + 1 + 1) → Polynomial (ZMod p) := Fin.snoc (Fin.snoc f g) h
  let c : Fin (d + 1 + 1) → ZMod p := Fin.snoc (Fin.snoc cf cg) ch
  have hc0 : ∑ k : Fin (d + 1 + 1), c k • v k = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simpa only [c, v, Fin.snoc_castSucc, Fin.snoc_last, Polynomial.smul_eq_C_mul] using hsum
  have hall := Fintype.linearIndependent_iff.mp h_indep c hc0
  exact ⟨funext fun i ↦ by simpa [c] using hall i.castSucc.castSucc,
    by simpa [c] using hall (Fin.last d).castSucc,
    by simpa [c] using hall (Fin.last (d + 1))⟩

private lemma natDegree_linearCombination_le {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (cf : Fin d → ZMod p) (cg ch : ZMod p) :
    ((∑ i : Fin d, C (cf i) * f i) + C cg * g + C ch * h).natDegree ≤ d + 1 := by
  have hf_le : (∑ i : Fin d, C (cf i) * f i).natDegree ≤ d + 1 :=
    (Polynomial.natDegree_sum_le Finset.univ _).trans <| Finset.sup_le fun i _ ↦
      (Polynomial.natDegree_C_mul_le (cf i) (f i)).trans <| by
        rw [Polynomial.natDegree_eq_of_degree_eq_some (hf_deg i)]; omega
  have hg_le : (C cg * g).natDegree ≤ d + 1 :=
    (Polynomial.natDegree_C_mul_le cg g).trans <| by
      rw [Polynomial.natDegree_eq_of_degree_eq_some hg_deg]; omega
  have hh_le : (C ch * h).natDegree ≤ d + 1 :=
    (Polynomial.natDegree_C_mul_le ch h).trans <| by
      rw [Polynomial.natDegree_eq_of_degree_eq_some hh_deg]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hf_le hg_le)) hh_le)

private lemma card_filter_eval_eq_zero_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {P : Polynomial F} (hP : P ≠ 0) (S : Finset F) :
    (S.filter (fun t ↦ P.eval t = 0)).card ≤ P.natDegree := by
  have hsub : S.filter (fun t ↦ P.eval t = 0) ⊆ P.roots.toFinset := fun t ht ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (Finset.mem_filter.mp ht).2)
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))

private lemma eval_hyperplane_poly_eq_zero {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {h : Polynomial (ZMod p)}
    {a : Fin d → ZMod p} {b t : ZMod p} (ht : h.eval t ≠ 0)
    (hmem : rationalCurvePoint f h t ∈ modHyperplane a b) :
    ((∑ i : Fin d, C (a i) * f i) + C b * h).eval t = 0 := by
  rw [mem_modHyperplane_iff] at hmem
  have hmul : ((∑ i : Fin d, a i * rationalCurvePoint f h t i) + b) * h.eval t = 0 := by
    rw [hmem, zero_mul]
  rw [add_mul, Finset.sum_mul] at hmul
  have hsum_eq : (∑ i : Fin d, a i * rationalCurvePoint f h t i * h.eval t) =
      ∑ i : Fin d, a i * (f i).eval t :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [rationalCurvePoint_apply, mul_assoc, inv_mul_cancel_right₀ ht]
  rw [hsum_eq] at hmul
  simpa [eval_add, eval_mul, eval_C, eval_finsetSum] using hmul

/-- Any modular hyperplane $\sum_i a_i x_i + b = 0$ with $a \ne 0$ pulls back along
`rationalCurvePoint f h` to at most $d + 1$ parameters in `rationalCurveDomain h`. -/
theorem card_rationalCurveDomain_filter_modHyperplane_le {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h))
    {a : Fin d → ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ((rationalCurveDomain h).filter
      (fun t ↦ rationalCurvePoint f h t ∈ modHyperplane a b)).card ≤ d + 1 := by
  let P : Polynomial (ZMod p) := (∑ i : Fin d, C (a i) * f i) + C b * h
  have hP_eq : P = (∑ i : Fin d, C (a i) * f i) + C 0 * g + C b * h := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦
    ha (eq_zero_of_linearCombination_eq_zero h_indep (hP_eq ▸ h0)).1
  have hP_deg : P.natDegree ≤ d + 1 := by
    rw [hP_eq]; exact natDegree_linearCombination_le hf_deg hg_deg hh_deg a 0 b
  have hsub : (rationalCurveDomain h).filter
      (fun t ↦ rationalCurvePoint f h t ∈ modHyperplane a b) ⊆
      (rationalCurveDomain h).filter (fun t ↦ P.eval t = 0) := fun t ht ↦ by
    rcases Finset.mem_filter.mp ht with ⟨ht_dom, ht_plane⟩
    exact Finset.mem_filter.mpr
      ⟨ht_dom, eval_hyperplane_poly_eq_zero (mem_rationalCurveDomain_iff.mp ht_dom) ht_plane⟩
  exact (Finset.card_le_card hsub).trans
    ((card_filter_eval_eq_zero_le_natDegree hP_ne _).trans hP_deg)

/-- The full rational curve image `rationalCurveImage f h` avoids $d + 2$ points on every modular
hyperplane in $(\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem avoidsModHyperplane_rationalCurveImage {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h)) :
    AvoidsModHyperplane (d + 2) (rationalCurveImage f h) := by
  rw [avoidsModHyperplane_iff]; intro a b ha
  rw [rationalCurveImage_def, Finset.filter_image]
  exact Nat.lt_succ_of_le <| Finset.card_image_le.trans
    (card_rationalCurveDomain_filter_modHyperplane_le hf_deg hg_deg hh_deg h_indep ha b)

private lemma eval_sphere_poly_eq_zero {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (h_id : ∑ i : Fin d, (f i) ^ 2 = g * h)
    {μ : Fin d → ZMod p} {μ₀ t : ZMod p} (ht : h.eval t ≠ 0)
    (hmem : rationalCurvePoint f h t ∈ modSphere μ μ₀) :
    (g + (∑ i : Fin d, C (μ i) * f i) + C μ₀ * h).eval t = 0 := by
  rw [mem_modSphere_iff] at hmem
  have hmul : ((∑ i : Fin d, (rationalCurvePoint f h t i) ^ 2) +
      (∑ i : Fin d, μ i * rationalCurvePoint f h t i) + μ₀) * (h.eval t) ^ 2 = 0 := by
    rw [hmem, zero_mul]
  have hsq_sum : (∑ i : Fin d, (rationalCurvePoint f h t i) ^ 2) * (h.eval t) ^ 2 =
      g.eval t * h.eval t := by
    rw [Finset.sum_mul]
    have h1 : (∑ i : Fin d, (rationalCurvePoint f h t i) ^ 2 * (h.eval t) ^ 2) =
        ∑ i : Fin d, ((f i).eval t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [rationalCurvePoint_apply, ← mul_pow, inv_mul_cancel_right₀ ht]
    have h2 : ∑ i : Fin d, ((f i).eval t) ^ 2 = g.eval t * h.eval t := by
      simpa [eval_finsetSum, eval_pow, eval_mul] using congr_arg (Polynomial.eval t) h_id
    exact h1.trans h2
  have hlin_sum : (∑ i : Fin d, μ i * rationalCurvePoint f h t i) * (h.eval t) ^ 2 =
      (∑ i : Fin d, μ i * (f i).eval t) * h.eval t := by
    rw [sq, ← mul_assoc, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [rationalCurvePoint_apply, mul_assoc, inv_mul_cancel_right₀ ht]
  have hprod0 : (g.eval t + (∑ i : Fin d, μ i * (f i).eval t) + μ₀ * h.eval t) * h.eval t = 0 := by
    rw [add_mul, add_mul, hsq_sum, hlin_sum] at hmul; linear_combination hmul
  simpa [eval_add, eval_mul, eval_C, eval_finsetSum] using (mul_eq_zero.mp hprod0).resolve_right ht

/-- Any modular sphere $\sum_i x_i^2 + \sum_i \mu_i x_i + \mu_0 = 0$ pulls back along
`rationalCurvePoint f h` to at most $d + 1$ parameters in `rationalCurveDomain h`. -/
theorem card_rationalCurveDomain_filter_modSphere_le {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (h_id : ∑ i : Fin d, (f i) ^ 2 = g * h)
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h))
    (μ : Fin d → ZMod p) (μ₀ : ZMod p) :
    ((rationalCurveDomain h).filter
      (fun t ↦ rationalCurvePoint f h t ∈ modSphere μ μ₀)).card ≤ d + 1 := by
  let Q : Polynomial (ZMod p) := g + (∑ i : Fin d, C (μ i) * f i) + C μ₀ * h
  have hQ_eq : Q = (∑ i : Fin d, C (μ i) * f i) + C 1 * g + C μ₀ * h := by simp [Q, add_comm]
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    one_ne_zero (eq_zero_of_linearCombination_eq_zero h_indep (hQ_eq ▸ h0)).2.1
  have hQ_deg : Q.natDegree ≤ d + 1 := by
    rw [hQ_eq]; exact natDegree_linearCombination_le hf_deg hg_deg hh_deg μ 1 μ₀
  have hsub : (rationalCurveDomain h).filter
      (fun t ↦ rationalCurvePoint f h t ∈ modSphere μ μ₀) ⊆
      (rationalCurveDomain h).filter (fun t ↦ Q.eval t = 0) := fun t ht ↦ by
    rcases Finset.mem_filter.mp ht with ⟨ht_dom, ht_sph⟩
    exact Finset.mem_filter.mpr
      ⟨ht_dom, eval_sphere_poly_eq_zero h_id (mem_rationalCurveDomain_iff.mp ht_dom) ht_sph⟩
  exact (Finset.card_le_card hsub).trans
    ((card_filter_eval_eq_zero_le_natDegree hQ_ne _).trans hQ_deg)

/-- The full rational curve image `rationalCurveImage f h` avoids $d + 2$ points on every modular
sphere in $(\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem avoidsModSphere_rationalCurveImage {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (h_id : ∑ i : Fin d, (f i) ^ 2 = g * h)
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h)) :
    AvoidsModSphere (d + 2) (rationalCurveImage f h) := by
  rw [avoidsModSphere_iff]; intro μ μ₀
  rw [rationalCurveImage_def, Finset.filter_image]
  exact Nat.lt_succ_of_le <| Finset.card_image_le.trans
    (card_rationalCurveDomain_filter_modSphere_le h_id hf_deg hg_deg hh_deg h_indep μ μ₀)

/-- The restricted rational curve image `restrictedCurveImage f h` avoids $d + 2$ points on every
modular sphere in $(\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem avoidsModSphere_restrictedCurveImage {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (h_id : ∑ i : Fin d, (f i) ^ 2 = g * h)
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h)) :
    AvoidsModSphere (d + 2) (restrictedCurveImage f h) :=
  (avoidsModSphere_rationalCurveImage h_id hf_deg hg_deg hh_deg h_indep).subset
    (restrictedCurveImage_subset f h)

/-! ### 3. Self-Intersection Bound, Domain Sizes, and Vieta Avoidance on $\widetilde{\gamma}$ -/

private lemma exists_modHyperplane_containing_of_card_le {d p : ℕ} (hd : 1 ≤ d) [Fact p.Prime]
    (Y : Finset (Fin d → ZMod p)) (hY : Y.card ≤ d) :
    ∃ (a : Fin d → ZMod p) (b : ZMod p), a ≠ 0 ∧ ∀ y ∈ Y, y ∈ modHyperplane a b := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    exact ⟨Pi.single i₀ 1, 0, fun ha0 ↦ by simpa [i₀] using congr_fun ha0 i₀,
      fun _ hy ↦ False.elim (Finset.notMem_empty _ hy)⟩
  · let Y' : Finset (Fin d → ZMod p) := Y.erase y₀
    have hY'_card : Y'.card < d := by
      have hc : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hy₀
      have hpos : 1 ≤ Y.card := Finset.one_le_card.mpr ⟨y₀, hy₀⟩
      omega
    let L : (Fin d → ZMod p) →ₗ[ZMod p] (Y' → ZMod p) :=
      { toFun := fun a y ↦ ∑ i : Fin d, a i * (y.1 i - y₀ i)
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }
    have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
      omega
    obtain ⟨a, ha_ker, ha_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hnot_inj)
    refine ⟨a, -∑ i : Fin d, a i * y₀ i, ha_ne, fun y hy ↦ ?_⟩
    rw [mem_modHyperplane_iff]
    by_cases hyy₀ : y = y₀
    · rw [hyy₀, add_neg_cancel]
    · have hLa : ∑ i : Fin d, a i * (y i - y₀ i) = 0 :=
        congr_fun (LinearMap.mem_ker.mp ha_ker) ⟨y, Finset.mem_erase.mpr ⟨hyy₀, hy⟩⟩
      have hcalc : (∑ i : Fin d, a i * y i) + (-∑ i : Fin d, a i * y₀ i) =
          ∑ i : Fin d, a i * (y i - y₀ i) := by
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcalc, hLa]

private lemma exists_subset_card_eq_image_le {α β : Type*} [DecidableEq β]
    {Dom D : Finset α} {γ : α → β} {d : ℕ} (hd : 2 ≤ d)
    (hDom : d + 2 ≤ Dom.card) (hD_sub : D ⊆ Dom) (hD : (D.image γ).card + 2 ≤ D.card) :
    ∃ T ⊆ Dom, T.card = d + 2 ∧ (T.image γ).card ≤ d := by
  classical
  let F : Finset (Finset α) := D.powerset.filter (fun K ↦ (K.image γ).card + 2 ≤ K.card)
  obtain ⟨K, hKF, hK_min⟩ := Finset.exists_min_image F Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hD⟩⟩
  rcases Finset.mem_filter.mp hKF with ⟨hKD_pow, hK_ge⟩
  have hK_dom : K ⊆ Dom := (Finset.mem_powerset.mp hKD_pow).trans hD_sub
  have hK_eq : K.card = (K.image γ).card + 2 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have himg : ((K.erase t).image γ).card ≤ (K.image γ).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset t K))
    have hcard_er := Finset.card_erase_of_mem ht
    have hmin_er := hK_min (K.erase t) <| Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset t K).trans (Finset.mem_powerset.mp hKD_pow)),
        by omega⟩
    omega
  have hfiber_ge2 : ∀ y ∈ K.image γ, 2 ≤ (K.filter (fun t ↦ γ t = y)).card := by
    intro y hy
    obtain ⟨t, htK, rfl⟩ := Finset.mem_image.mp hy
    by_contra! hlt
    have hnotMem : γ t ∉ (K.erase t).image γ := fun hmem_img ↦ by
      obtain ⟨s, hs_er, hst⟩ := Finset.mem_image.mp hmem_img
      have hpair : ({t, s} : Finset α) ⊆ K.filter (fun u ↦ γ u = γ t) := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨htK, rfl⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs_er, hst⟩
      have h2_le : 2 ≤ (K.filter (fun u ↦ γ u = γ t)).card := by
        simpa [Finset.card_pair (Finset.mem_erase.mp hs_er).1.symm] using Finset.card_le_card hpair
      omega
    have himg_eq : (K.image γ).card = ((K.erase t).image γ).card + 1 := by
      conv_lhs => rw [← Finset.insert_erase htK, Finset.image_insert]
      exact Finset.card_insert_of_notMem hnotMem
    have hcard_er := Finset.card_erase_of_mem htK
    have hmin_er := hK_min (K.erase t) <| Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset t K).trans (Finset.mem_powerset.mp hKD_pow)),
        by omega⟩
    omega
  have hsum : 2 * (K.image γ).card ≤ K.card := by
    rw [Finset.card_eq_sum_card_image γ K]
    exact (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
      2 * (K.image γ).card = ∑ _y ∈ K.image γ, 2).trans_le (Finset.sum_le_sum hfiber_ge2)
  have hsdiff_card : d + 2 - K.card ≤ (Dom \ K).card := by
    rw [Finset.card_sdiff_of_subset hK_dom]; omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hsdiff_card
  refine ⟨K ∪ E, Finset.union_subset hK_dom (hE_sub.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Disjoint.mono_right hE_sub disjoint_sdiff_self_right),
      hE_card]; omega
  · rw [Finset.image_union]
    have h1 := Finset.card_union_le (K.image γ) (E.image γ)
    have h2 : (E.image γ).card ≤ E.card := Finset.card_image_le
    omega

private lemma two_mul_add_three_le_of_factorial_lt {d p : ℕ} (hd : 2 ≤ d)
    (hp_gt : (d + 1).factorial < p) : 2 * d + 3 ≤ p := by
  by_cases hd2 : d = 2
  · subst hd2; have hfac : (2 + 1).factorial = 6 := by decide
    omega
  · have h6 : 6 ≤ d.factorial := by simpa [Nat.factorial] using Nat.factorial_le (by omega : 3 ≤ d)
    have hfac : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
    nlinarith

/-- Lower bound $p - (d + 1) \le |\mathrm{rationalCurveDomain}\,h|$ when $\deg h = d + 1$. -/
theorem sub_le_card_rationalCurveDomain {d p : ℕ} [Fact p.Prime] {h : Polynomial (ZMod p)}
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ)) :
    p - (d + 1) ≤ (rationalCurveDomain h).card := by
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hh_deg; exact WithBot.bot_ne_coe hh_deg
  have hh_ndeg : h.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some hh_deg
  set Z : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p ↦ h.eval t = 0)
  have hZ : Z.card ≤ d + 1 :=
    (card_filter_eval_eq_zero_le_natDegree hh_ne Finset.univ).trans_eq hh_ndeg
  have hdom_eq : rationalCurveDomain h = Finset.univ \ Z := by ext t; simp [rationalCurveDomain, Z]
  rw [hdom_eq, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, ZMod.card]
  exact Nat.sub_le_sub_left hZ p

/-- **At-most-one self-intersection bound**: for $d \ge 2$ and $2 d + 3 \le p$, every parameter
subset $D \subseteq \mathrm{rationalCurveDomain}\,h$ loses at most one element under
`rationalCurvePoint f h`, i.e., $|D| \le |\gamma(D)| + 1$. -/
theorem card_le_card_image_rationalCurvePoint_add_one {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp : 2 * d + 3 ≤ p) {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h))
    {D : Finset (ZMod p)} (hD : D ⊆ rationalCurveDomain h) :
    D.card ≤ (D.image (rationalCurvePoint f h)).card + 1 := by
  by_contra! hgt
  have hdom_ge : d + 2 ≤ (rationalCurveDomain h).card := by
    have h1 := sub_le_card_rationalCurveDomain hh_deg; omega
  obtain ⟨T, hT_dom, hT_card, hT_img⟩ := exists_subset_card_eq_image_le hd hdom_ge hD hgt
  obtain ⟨a, b, ha_ne, hab⟩ := exists_modHyperplane_containing_of_card_le (by omega : 1 ≤ d)
    (T.image (rationalCurvePoint f h)) hT_img
  have hT_sub : T ⊆ (rationalCurveDomain h).filter
      (fun t ↦ rationalCurvePoint f h t ∈ modHyperplane a b) := fun t ht ↦
    Finset.mem_filter.mpr ⟨hT_dom ht, hab _ (Finset.mem_image_of_mem _ ht)⟩
  have hle := (Finset.card_le_card hT_sub).trans
    (card_rationalCurveDomain_filter_modHyperplane_le hf_deg hg_deg hh_deg h_indep ha_ne b)
  omega

/-- The full rational curve image `rationalCurveImage f h` has cardinality at least
$p - d - 2$. -/
theorem sub_le_card_rationalCurveImage {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp : 2 * d + 3 ≤ p) {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h)) :
    p - d - 2 ≤ (rationalCurveImage f h).card := by
  have hdom := sub_le_card_rationalCurveDomain hh_deg
  have himg := card_le_card_image_rationalCurvePoint_add_one hd hp hf_deg hg_deg hh_deg h_indep
    (Finset.Subset.refl (rationalCurveDomain h))
  rw [← rationalCurveImage_def] at himg; omega

private lemma val_inv_mem_Icc_of_mem_restrictedCurveDomain {d p : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod p)} {t : ZMod p} (ht : t ∈ restrictedCurveDomain d h) :
    1 ≤ (t⁻¹).val ∧ (t⁻¹).val ≤ (p - 1) / (d + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases Finset.mem_image.mp (mem_restrictedCurveDomain_iff.mp ht).1 with ⟨m, hm, hmt⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  have hmp : m < p := lt_of_le_of_lt (hm2.trans (Nat.div_le_self (p - 1) (d + 1))) (by omega)
  have hval : (t⁻¹).val = m := by rw [← hmt, ZMod.val_natCast_of_lt hmp]
  exact ⟨hval ▸ hm1, hval ▸ hm2⟩

private lemma zero_notMem_restrictedCurveDomain {d p : ℕ} [Fact p.Prime]
    (h : Polynomial (ZMod p)) : (0 : ZMod p) ∉ restrictedCurveDomain d h := fun h0 ↦ by
  have h1 := (val_inv_mem_Icc_of_mem_restrictedCurveDomain h0).1; simp at h1

/-- Lower bound $\lfloor(p-1)/(d+1)\rfloor - (d + 1) \le |\mathrm{restrictedCurveDomain}\,d\,h|$
when $\deg h = d + 1$. -/
theorem div_sub_le_card_restrictedCurveDomain {d p : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod p)} (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ)) :
    (p - 1) / (d + 1) - (d + 1) ≤ (restrictedCurveDomain d h).card := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set m : ℕ := (p - 1) / (d + 1)
  set I : Finset (ZMod p) := (Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod p)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 m : Set ℕ) := fun a ha b hb hab ↦ by
    have ha_lt : a < p :=
      lt_of_le_of_lt ((Finset.mem_Icc.mp ha).2.trans (Nat.div_le_self _ _)) (by omega)
    have hb_lt : b < p :=
      lt_of_le_of_lt ((Finset.mem_Icc.mp hb).2.trans (Nat.div_le_self _ _)) (by omega)
    have hv := congr_arg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; exact Nat.add_sub_cancel m 1
  set U : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p ↦ t⁻¹ ∈ I)
  have hU_eq : U = I.image Inv.inv := by
    ext t; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ht ↦ ⟨t⁻¹, ht, inv_inv t⟩, fun ⟨x, hx, hxt⟩ ↦ hxt ▸ (inv_inv x).symm ▸ hx⟩
  have hU_card : U.card = m := by
    rw [hU_eq, Finset.card_image_of_injective I inv_injective, hI_card]
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hh_deg; exact WithBot.bot_ne_coe hh_deg
  have hh_ndeg : h.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some hh_deg
  set Z : Finset (ZMod p) := U.filter (fun t : ZMod p ↦ h.eval t = 0)
  have hZ : Z.card ≤ d + 1 := (card_filter_eval_eq_zero_le_natDegree hh_ne U).trans_eq hh_ndeg
  have hdom_eq : restrictedCurveDomain d h = U \ Z := by
    ext t
    simp only [mem_restrictedCurveDomain_iff, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, U, Z]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hz⟩ ↦ h2 hz⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hz ↦ h2 ⟨h1, hz⟩⟩⟩
  rw [hdom_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ U), hU_card]
  exact Nat.sub_le_sub_left hZ m

/-- The restricted rational curve image `restrictedCurveImage f h` has cardinality at least
$\lfloor(p-1)/(d+1)\rfloor - d - 2$. -/
theorem div_sub_le_card_restrictedCurveImage {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp : 2 * d + 3 ≤ p) {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h)) :
    (p - 1) / (d + 1) - d - 2 ≤ (restrictedCurveImage f h).card := by
  have hdom := div_sub_le_card_restrictedCurveDomain (d := d) hh_deg
  have himg := card_le_card_image_rationalCurvePoint_add_one hd hp hf_deg hg_deg hh_deg h_indep
    (restrictedCurveDomain_subset d h)
  rw [← restrictedCurveImage_def] at himg; omega

/-- **Vieta hyperplane avoidance on $\widetilde{\gamma}$**: when $f_1, \dots, f_d$ and $h$ are nice
polynomials (vanishing linear coefficient), `restrictedCurveImage f h` avoids $d + 1$ points on
every modular hyperplane in $(\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem avoidsModHyperplane_restrictedCurveImage {d p : ℕ} [Fact p.Prime]
    {f : Fin d → Polynomial (ZMod p)} {g h : Polynomial (ZMod p)}
    (hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ))
    (hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ))
    (hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ))
    (h_indep : LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h))
    (hf_nice : ∀ i : Fin d, IsNicePoly (f i)) (hh_nice : IsNicePoly h) :
    AvoidsModHyperplane (d + 1) (restrictedCurveImage f h) := by
  classical
  have hp_prime : p.Prime := Fact.out
  rw [avoidsModHyperplane_iff]; intro a b ha
  by_contra! hge
  rw [restrictedCurveImage_def, Finset.filter_image] at hge
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (hge.trans Finset.card_image_le)
  let P : Polynomial (ZMod p) := (∑ i : Fin d, C (a i) * f i) + C b * h
  have hP_eq : P = (∑ i : Fin d, C (a i) * f i) + C 0 * g + C b * h := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦
    ha (eq_zero_of_linearCombination_eq_zero h_indep (hP_eq ▸ h0)).1
  have hP_nice : IsNicePoly P :=
    (IsNicePoly.sum fun i _ ↦ IsNicePoly.C_mul (a i) (hf_nice i)).add (IsNicePoly.C_mul b hh_nice)
  have hP_deg : P.natDegree ≤ s.card := by
    rw [hs_card, hP_eq]; exact natDegree_linearCombination_le hf_deg hg_deg hh_deg a 0 b
  have hs_restr : s ⊆ restrictedCurveDomain d h := hs_sub.trans (Finset.filter_subset _ _)
  have h0_notMem : (0 : ZMod p) ∉ s :=
    fun h0 ↦ zero_notMem_restrictedCurveDomain h (hs_restr h0)
  have hroots : ∀ t ∈ s, P.eval t = 0 := fun t ht ↦ by
    rcases Finset.mem_filter.mp (hs_sub ht) with ⟨ht_dom, ht_plane⟩
    exact eval_hyperplane_poly_eq_zero (mem_restrictedCurveDomain_iff.mp ht_dom).2 ht_plane
  have hsum_inv :=
    IsNicePoly.sum_inv_eq_zero_of_eval_eq_zero hP_ne hP_nice h0_notMem hroots hP_deg
  let M : ℕ := ∑ t ∈ s, (t⁻¹).val
  have hM_cast : (M : ZMod p) = 0 := by
    dsimp only [M]; rw [Nat.cast_sum]; simpa only [ZMod.natCast_zmod_val] using hsum_inv
  have hM_pos : 0 < M := by
    have h1 : d + 1 ≤ M :=
      (by rw [Finset.sum_const, smul_eq_mul, mul_one, hs_card] : d + 1 = ∑ _t ∈ s, 1).trans_le
        (Finset.sum_le_sum fun t ht ↦
          (val_inv_mem_Icc_of_mem_restrictedCurveDomain (hs_restr ht)).1)
    omega
  have hM_lt_p : M < p := by
    have hle : M ≤ (d + 1) * ((p - 1) / (d + 1)) :=
      (Finset.sum_le_sum fun t ht ↦
        (val_inv_mem_Icc_of_mem_restrictedCurveDomain (hs_restr ht)).2).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, hs_card])
    have hmul_div : (d + 1) * ((p - 1) / (d + 1)) ≤ p - 1 := Nat.mul_div_le (p - 1) (d + 1)
    have hp2 : 2 ≤ p := hp_prime.two_le
    omega
  exact absurd (Nat.le_of_dvd hM_pos ((ZMod.natCast_eq_zero_iff M p).mp hM_cast)) (by omega)

/-- **Finite-field $(d+2, d+2)$ curve construction**: for every integer $d \ge 2$ and prime
$p \equiv 1 \pmod{4}$ with $(d + 1)! < p$, there exists $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ of
cardinality at least $p - d - 2$ avoiding $d + 2$ points on every modular hyperplane and every
modular sphere. -/
theorem exists_modSet_avoids_d_add_two {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (d + 1).factorial < p) :
    ∃ S : Finset (Fin d → ZMod p),
      p - d - 2 ≤ S.card ∧ AvoidsModHyperplane (d + 2) S ∧ AvoidsModSphere (d + 2) S := by
  obtain ⟨f, g, h, h_id, hf_deg, hg_deg, hh_deg, h_indep, _, _⟩ :=
    exists_lagrange_polynomials hd hp_mod hp_gt
  have hp_ge := two_mul_add_three_le_of_factorial_lt hd hp_gt
  exact ⟨rationalCurveImage f h,
    sub_le_card_rationalCurveImage hd hp_ge hf_deg hg_deg hh_deg h_indep,
    avoidsModHyperplane_rationalCurveImage hf_deg hg_deg hh_deg h_indep,
    avoidsModSphere_rationalCurveImage h_id hf_deg hg_deg hh_deg h_indep⟩

/-- **Finite-field $(d+1, d+2)$ curve construction**: for every integer $d \ge 2$ and prime
$p \equiv 1 \pmod{4}$ with $(d + 1)! < p$, there exists $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ of
cardinality at least $\lfloor(p-1)/(d+1)\rfloor - d - 2$ avoiding $d + 1$ points on every modular
hyperplane and $d + 2$ points on every modular sphere. -/
theorem exists_modSet_avoids_d_add_one_d_add_two {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (d + 1).factorial < p) :
    ∃ S : Finset (Fin d → ZMod p),
      (p - 1) / (d + 1) - d - 2 ≤ S.card ∧
        AvoidsModHyperplane (d + 1) S ∧ AvoidsModSphere (d + 2) S := by
  obtain ⟨f, g, h, h_id, hf_deg, hg_deg, hh_deg, h_indep, hf_nice, hh_nice⟩ :=
    exists_nice_polynomials hd hp_mod hp_gt
  have hp_ge := two_mul_add_three_le_of_factorial_lt hd hp_gt
  exact ⟨restrictedCurveImage f h,
    div_sub_le_card_restrictedCurveImage hd hp_ge hf_deg hg_deg hh_deg h_indep,
    avoidsModHyperplane_restrictedCurveImage hf_deg hg_deg hh_deg h_indep hf_nice hh_nice,
    avoidsModSphere_restrictedCurveImage h_id hf_deg hg_deg hh_deg h_indep⟩

/-! ### 4. Main Grid Extremal Theorems -/

private lemma tendsto_nextPrimeModFourOne_succ_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (nextPrimeModFourOne (n + 1) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 1) := by
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ (nextPrimeModFourOne (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 1) :=
    tendsto_nextPrimeModFourOne_div_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have hmul : Filter.Tendsto
      (fun n : ℕ ↦ ((nextPrimeModFourOne (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        (((n + 1 : ℕ) : ℝ) / (n : ℝ))) Filter.atTop (𝓝 1) := by simpa using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hnp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_mul_div_cancel₀ hnp.ne']

private lemma tendsto_div_nextPrimeModFourOne_succ_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (nextPrimeModFourOne (n + 1) : ℝ))
      Filter.atTop (𝓝 1) := by
  simpa only [inv_one, Function.comp_def, inv_div] using
    tendsto_nextPrimeModFourOne_succ_div_atTop.inv₀ one_ne_zero

private lemma max_zero_mul_sub_isLittleO_of_eventually_le {c : ℝ} {F L : ℕ → ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop, L n ≤ F n)
    (htend : Filter.Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) Filter.atTop (𝓝 c)) :
    (fun n : ℕ ↦ max 0 (c * (n : ℝ) - F n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ c - L n / (n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).sub htend
  have hdiff : Filter.Tendsto (fun n : ℕ ↦ max 0 (c - L n / (n : ℝ))) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  have hquot : Filter.Tendsto (fun n : ℕ ↦ max 0 (c * (n : ℝ) - F n) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hdiff
    · exact Eventually.of_forall fun n ↦ div_nonneg (le_max_left _ _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1, hle] with n hn hLn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      refine max_le (mul_nonneg (le_max_left _ _) hn_pos.le) ?_
      have h3 := mul_le_mul_of_nonneg_right (le_max_right 0 (c - L n / (n : ℝ))) hn_pos.le
      have h4 : (c - L n / (n : ℝ)) * (n : ℝ) = c * (n : ℝ) - L n := by
        rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
      linarith
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop 1, hquot.eventually (Metric.ball_mem_nhds 0 hε)] with n hn hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (le_max_left _ _) hn_pos.le), div_lt_iff₀ hn_pos] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs, abs_of_nonneg hn_pos.le]
  exact hb.le

/-- **Main diagonal grid extremal theorem** ($o(n)$ form): for every integer $d \ge 2$,
$\max(0, n - \mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2)) = o(n)$ as $n \to \infty$, i.e.,
$\mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2) \ge n - o(n)$. -/
theorem max_zero_sub_exSphere_isLittleO {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ max 0 ((n : ℝ) - (exSphere d n (d + 2) : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  let P : ℕ → ℕ := fun n ↦ nextPrimeModFourOne (n + 1)
  let L : ℕ → ℝ := fun n ↦ ((n : ℝ) / (P n : ℝ)) ^ d * ((P n - d - 2 : ℕ) : ℝ)
  have hle : ∀ᶠ n : ℕ in Filter.atTop, L n ≤ (exSphere d n (d + 2) : ℝ) := by
    filter_upwards [eventually_ge_atTop (d + 1).factorial] with n hn
    let _ : Fact (P n).Prime := ⟨prime_nextPrimeModFourOne (n + 1)⟩
    have hnp : n < P n := Nat.lt_of_succ_le (le_nextPrimeModFourOne (n + 1))
    obtain ⟨S, hScard, hplane, hsphere⟩ := exists_modSet_avoids_d_add_two hd
      (nextPrimeModFourOne_mod_four (n + 1)) (lt_of_le_of_lt hn hnp)
    have hcard_r : ((P n - d - 2 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard
    exact (mul_le_mul_of_nonneg_left hcard_r (by positivity)).trans
      (le_exSphere_of_modSet (by omega) hnp (by omega) S hplane hsphere)
  have hnum : Filter.Tendsto (fun n : ℕ ↦ ((P n - d - 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 1) := by
    have hsub : Filter.Tendsto
        (fun n : ℕ ↦ (P n : ℝ) / (n : ℝ) - ((d + 2 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_nextPrimeModFourOne_succ_div_atTop.sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (d + 2))] with n hn
    have hp_ge : d + 2 ≤ P n :=
      ((le_max_right 1 (d + 2)).trans hn).trans (Nat.le_succ n |>.trans (le_nextPrimeModFourOne _))
    rw [Nat.sub_sub, Nat.cast_sub hp_ge, sub_div]
  have htend : Filter.Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) Filter.atTop (𝓝 1) := by
    have hprod : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / (P n : ℝ)) ^ d * (((P n - d - 2 : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 1) := by
      simpa using (tendsto_div_nextPrimeModFourOne_succ_atTop.pow d).mul hnum
    exact hprod.congr' (Eventually.of_forall fun n ↦ by dsimp only [L]; ring)
  simpa only [one_mul] using max_zero_mul_sub_isLittleO_of_eventually_le hle htend

/-- **Main diagonal grid extremal theorem** (explicit error-term form): for every integer $d \ge 2$,
there exists $e \colon \mathbb{N} \to \mathbb{R}$ with $e(n) = o(n)$ such that
$n - e(n) \le \mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2)$ for all $n$. -/
theorem exists_isLittleO_sub_le_exSphere {d : ℕ} (hd : 2 ≤ d) :
    ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (n : ℝ) - err n ≤ (exSphere d n (d + 2) : ℝ) :=
  ⟨fun n ↦ max 0 ((n : ℝ) - (exSphere d n (d + 2) : ℝ)), max_zero_sub_exSphere_isLittleO hd,
    fun n ↦ by linarith [le_max_right (0 : ℝ) ((n : ℝ) - (exSphere d n (d + 2) : ℝ))]⟩

/-- **Main diagonal grid extremal theorem** ($\varepsilon$-eventual form): for every integer
$d \ge 2$ and every $\varepsilon > 0$, $(1 - \varepsilon) n \le
\mathrm{ex}_{\mathrm{sphere}}([n]^d; d+2)$ holds for all sufficiently large $n$. -/
theorem eventually_one_sub_mul_le_exSphere {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * (n : ℝ) ≤ (exSphere d n (d + 2) : ℝ) := by
  filter_upwards [(max_zero_sub_exSphere_isLittleO hd).bound hε] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at hn
  linarith [(le_max_right 0 ((n : ℝ) - (exSphere d n (d + 2) : ℝ))).trans hn]

/-- **Main asymmetric grid extremal theorem** ($o(n)$ form): for every integer $d \ge 2$,
$\max(0, \frac{n}{d+1} - \mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}})) =
o(n)$ as $n \to \infty$, i.e.,
$\mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}}) \ge \frac{n}{d+1} - o(n)$. -/
theorem max_zero_div_sub_exPlaneSphere_isLittleO {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ max 0 ((n : ℝ) / (d + 1 : ℝ) - (exPlaneSphere d n (d + 1) (d + 2) : ℝ)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let P : ℕ → ℕ := fun n ↦ nextPrimeModFourOne (n + 1)
  let L : ℕ → ℝ :=
    fun n ↦ ((n : ℝ) / (P n : ℝ)) ^ d * (((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ)
  have hle : ∀ᶠ n : ℕ in Filter.atTop, L n ≤ (exPlaneSphere d n (d + 1) (d + 2) : ℝ) := by
    filter_upwards [eventually_ge_atTop (d + 1).factorial] with n hn
    let _ : Fact (P n).Prime := ⟨prime_nextPrimeModFourOne (n + 1)⟩
    have hnp : n < P n := Nat.lt_of_succ_le (le_nextPrimeModFourOne (n + 1))
    obtain ⟨S, hScard, hplane, hsphere⟩ := exists_modSet_avoids_d_add_one_d_add_two hd
      (nextPrimeModFourOne_mod_four (n + 1)) (lt_of_le_of_lt hn hnp)
    have hcard_r : (((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hScard
    exact (mul_le_mul_of_nonneg_left hcard_r (by positivity)).trans
      (le_exPlaneSphere_of_modSet (by omega) hnp (by omega) (by omega) (by omega) S hplane hsphere)
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ (((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (1 / (d + 1 : ℝ))) := by
    have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    have hupp_lim : Filter.Tendsto (fun n : ℕ ↦ ((P n : ℝ) / (n : ℝ)) / (d + 1 : ℝ))
        Filter.atTop (𝓝 (1 / (d + 1 : ℝ))) :=
      tendsto_nextPrimeModFourOne_succ_div_atTop.div_const (d + 1 : ℝ)
    have hlow_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((P n : ℝ) / (n : ℝ)) / (d + 1 : ℝ) - (d + 3 : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 (1 / (d + 1 : ℝ))) := by
      simpa using hupp_lim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 ((d + 2) * (d + 1)))] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
      have hp_ge : (d + 2) * (d + 1) + 1 ≤ P n :=
        (Nat.succ_le_succ ((le_max_right _ _).trans hn)).trans (le_nextPrimeModFourOne (n + 1))
      have hp_d1 : d + 1 ≤ P n := by nlinarith
      have hdiv_ge : d + 2 ≤ (P n - 1) / (d + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmod_lt : (P n - 1) % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
      have hdiv_mod := Nat.div_add_mod (P n - 1) (d + 1)
      have hnat_lb : P n - (d + 1) ≤ (d + 1) * ((P n - 1) / (d + 1)) := by omega
      have hreal_lb : (P n : ℝ) - (d + 1 : ℝ) ≤
          (d + 1 : ℝ) * (((P n - 1) / (d + 1) : ℕ) : ℝ) := by
        have h1 : ((P n - (d + 1) : ℕ) : ℝ) ≤
            (((d + 1) * ((P n - 1) / (d + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat_lb
        rw [Nat.cast_sub hp_d1, Nat.cast_mul] at h1; push_cast at h1; exact h1
      have hq_lb : (P n : ℝ) / (d + 1 : ℝ) - (d + 3 : ℝ) ≤
          (((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ) := by
        have hdiv_r : (P n : ℝ) / (d + 1 : ℝ) - 1 ≤ (((P n - 1) / (d + 1) : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hd1_pos]; linarith
        rw [Nat.sub_sub, Nat.cast_sub hdiv_ge]; push_cast; linarith
      simpa only [sub_div, div_right_comm] using div_le_div_of_nonneg_right hq_lb hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : (P n - 1) / (d + 1) - d - 2 ≤ (P n - 1) / (d + 1) := by
        rw [Nat.sub_sub]; exact Nat.sub_le _ _
      have hnat_ub : ((P n - 1) / (d + 1) - d - 2) * (d + 1) ≤ P n :=
        (Nat.mul_le_mul_right (d + 1) h1).trans
          ((Nat.div_mul_le_self (P n - 1) (d + 1)).trans (Nat.sub_le (P n) 1))
      have hq_ub : (((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ) ≤ (P n : ℝ) / (d + 1 : ℝ) := by
        rw [le_div_iff₀ hd1_pos]; exact_mod_cast hnat_ub
      simpa only [div_right_comm] using div_le_div_of_nonneg_right hq_ub hn_pos.le
  have htend : Filter.Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) Filter.atTop (𝓝 (1 / (d + 1 : ℝ))) := by
    have hprod : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / (P n : ℝ)) ^ d *
          ((((P n - 1) / (d + 1) - d - 2 : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 (1 / (d + 1 : ℝ))) := by
      simpa using (tendsto_div_nextPrimeModFourOne_succ_atTop.pow d).mul hnum
    exact hprod.congr' (Eventually.of_forall fun n ↦ by dsimp only [L]; ring)
  refine (max_zero_mul_sub_isLittleO_of_eventually_le hle htend).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun n ↦ by dsimp only; rw [one_div_mul_eq_div]

/-- **Main asymmetric grid extremal theorem** (explicit error-term form): for every integer
$d \ge 2$, there exists $e \colon \mathbb{N} \to \mathbb{R}$ with $e(n) = o(n)$ such that
$\frac{n}{d+1} - e(n) \le \mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}})$ for
all $n$. -/
theorem exists_isLittleO_div_sub_le_exPlaneSphere {d : ℕ} (hd : 2 ≤ d) :
    ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (n : ℝ) / (d + 1 : ℝ) - err n ≤ (exPlaneSphere d n (d + 1) (d + 2) : ℝ) :=
  ⟨fun n ↦ max 0 ((n : ℝ) / (d + 1 : ℝ) - (exPlaneSphere d n (d + 1) (d + 2) : ℝ)),
    max_zero_div_sub_exPlaneSphere_isLittleO hd,
    fun n ↦ by
      linarith
        [le_max_right (0 : ℝ) ((n : ℝ) / (d + 1 : ℝ) - (exPlaneSphere d n (d + 1) (d + 2) : ℝ))]⟩

/-- **Main asymmetric grid extremal theorem** ($\varepsilon$-eventual form): for every integer
$d \ge 2$ and every $\varepsilon > 0$,
$(\frac{1}{d+1} - \varepsilon) n \le
\mathrm{ex}([n]^d; (d+1)_{\mathrm{plane}}, (d+2)_{\mathrm{sphere}})$ holds for all sufficiently
large $n$. -/
theorem eventually_inv_sub_mul_le_exPlaneSphere {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / (d + 1 : ℝ) - ε) * (n : ℝ) ≤ (exPlaneSphere d n (d + 1) (d + 2) : ℝ) := by
  filter_upwards [(max_zero_div_sub_exPlaneSphere_isLittleO hd).bound hε] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at hn
  have hle : (n : ℝ) / (d + 1 : ℝ) - (exPlaneSphere d n (d + 1) (d + 2) : ℝ) ≤ ε * (n : ℝ) :=
    (le_max_right _ _).trans hn
  have hdiv : (1 / (d + 1 : ℝ) - ε) * (n : ℝ) = (n : ℝ) / (d + 1 : ℝ) - ε * (n : ℝ) := by ring
  linarith

/-! ### 5. Intended-Domain Non-Vacuity Witnesses and Small-Grid Benchmarks -/

/-- Concrete intended-domain witness at $(d, p) = (2, 13)$: there exists a nice polynomial tuple
$(f_1, f_2, g, h)$ over $\mathbb{Z}/13\mathbb{Z}$ and a subset $S \subseteq
(\mathbb{Z}/13\mathbb{Z})^2$ of size at least $9$ avoiding $4$ collinear and $4$ concyclic
points. -/
theorem exists_modSet_two_thirteen :
    (∃ (f : Fin 2 → Polynomial (ZMod 13)) (g h : Polynomial (ZMod 13)),
      (∑ i : Fin 2, (f i) ^ 2 = g * h) ∧ (∀ i : Fin 2, (f i).degree = (2 : WithBot ℕ)) ∧
      g.degree = (1 : WithBot ℕ) ∧ h.degree = (3 : WithBot ℕ) ∧
      LinearIndependent (ZMod 13) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin 2, IsNicePoly (f i)) ∧ IsNicePoly h) ∧
    (∃ S : Finset (Fin 2 → ZMod 13),
      9 ≤ S.card ∧ AvoidsModHyperplane 4 S ∧ AvoidsModSphere 4 S) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨exists_nice_polynomials (d := 2) (p := 13) le_rfl (by decide) (by decide),
    exists_modSet_avoids_d_add_two (d := 2) (p := 13) le_rfl (by decide) (by decide)⟩

/-- Concrete intended-domain witness at $(d, p) = (3, 29)$: there exists a nice polynomial tuple
$(f_1, f_2, f_3, g, h)$ over $\mathbb{Z}/29\mathbb{Z}$ and a subset $S \subseteq
(\mathbb{Z}/29\mathbb{Z})^3$ of size at least $24$ avoiding $5$ coplanar and $5$ cospherical
points. -/
theorem exists_modSet_three_twentynine :
    (∃ (f : Fin 3 → Polynomial (ZMod 29)) (g h : Polynomial (ZMod 29)),
      (∑ i : Fin 3, (f i) ^ 2 = g * h) ∧ (∀ i : Fin 3, (f i).degree = (3 : WithBot ℕ)) ∧
      g.degree = (2 : WithBot ℕ) ∧ h.degree = (4 : WithBot ℕ) ∧
      LinearIndependent (ZMod 29) (Fin.snoc (Fin.snoc f g) h) ∧
      (∀ i : Fin 3, IsNicePoly (f i)) ∧ IsNicePoly h) ∧
    (∃ S : Finset (Fin 3 → ZMod 29),
      24 ≤ S.card ∧ AvoidsModHyperplane 5 S ∧ AvoidsModSphere 5 S) := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact ⟨exists_nice_polynomials (d := 3) (p := 29) (by decide) (by decide) (by decide),
    exists_modSet_avoids_d_add_two (d := 3) (p := 29) (by decide) (by decide) (by decide)⟩

/-- Concrete intended-domain witness for the restricted curve at $(d, p) = (2, 29)$: there exists
$S \subseteq (\mathbb{Z}/29\mathbb{Z})^2$ of size at least $5$ avoiding $3$ collinear and $4$
concyclic points. -/
theorem exists_modSet_two_twentynine_three_four :
    ∃ S : Finset (Fin 2 → ZMod 29),
      5 ≤ S.card ∧ AvoidsModHyperplane 3 S ∧ AvoidsModSphere 4 S := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact exists_modSet_avoids_d_add_one_d_add_two (d := 2) (p := 29) le_rfl (by decide) (by decide)

/-- Exact benchmark evaluation on the $2 \times 2$ planar grid $[2]^2$: all $4$ vertices of $[2]^2$
lie on the circle $(x_1 - 3/2)^2 + (x_2 - 3/2)^2 = 1/2$, while every $3$-point subset avoids $4$
collinear and $4$ concyclic points, so $\mathrm{ex}_{\mathrm{sphere}}([2]^2; 4) = 3$. -/
theorem exSphere_two_two_four : exSphere 2 2 4 = 3 := by
  classical
  have hcosph_all :
      EuclideanGeometry.Cospherical (gridCube 2 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hne : (gridCube 2 2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, card_gridCube]; decide
    rw [cospherical_iff_exists_quad_eq hne]
    refine ⟨fun _ ↦ -3, 4, fun x hx ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_gridCube_iff.mp hx
    have hcoord : ∀ i : Fin 2, (v i : ℝ) ^ 2 + (-3 : ℝ) * (v i : ℝ) + 2 = 0 := fun i ↦ by
      have hi := hv i
      rcases (by omega : v i = 1 ∨ v i = 2) with h | h <;> simp [h] <;> norm_num
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [gridPoint_apply]; linarith [hcoord 0, hcoord 1]
  refine le_antisymm ?_ ?_
  · rw [exSphere_def, exPlaneSphere_def]
    refine Finset.sup_le fun A hA ↦ ?_
    rcases Finset.mem_filter.mp hA with ⟨hApow, _, hAsphere⟩
    by_contra! hgt
    have hAeq : A = gridCube 2 2 :=
      Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hApow) (by rw [card_gridCube]; omega)
    exact avoidsCospherical_iff.mp hAsphere (gridCube 2 2) (hAeq ▸ le_rfl)
      (by rw [card_gridCube]; decide) hcosph_all
  · let p₀ : EuclideanSpace ℝ (Fin 2) := gridPoint (fun _ ↦ 1)
    have hp₀ : p₀ ∈ gridCube 2 2 :=
      mem_gridCube_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, one_le_two⟩, rfl⟩
    let A : Finset (EuclideanSpace ℝ (Fin 2)) := (gridCube 2 2).erase p₀
    have hAcard : A.card = 3 := by rw [Finset.card_erase_of_mem hp₀, card_gridCube]; norm_num
    have hav_plane : AvoidsCoplanar 4 A := avoidsCoplanar_iff.mpr fun T hTA hT ↦ by
      have hle := Finset.card_le_card hTA; omega
    have hav_sphere : AvoidsCospherical 4 A := avoidsCospherical_iff.mpr fun T hTA hT ↦ by
      have hle := Finset.card_le_card hTA; omega
    rw [← hAcard]
    exact le_exSphere_of_subset (Finset.erase_subset p₀ (gridCube 2 2)) hav_plane hav_sphere

/-- The $4$-point diamond $\{(1, 2), (2, 1), (2, 3), (3, 2)\} \subseteq [3]^2$, used as a benchmark
separating `AvoidsCoplanar 3` from `AvoidsCospherical 4`. -/
noncomputable def gridDiamond : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {gridPoint ![1, 2], gridPoint ![2, 1], gridPoint ![2, 3], gridPoint ![3, 2]}

/-- Unfolding lemma for `gridDiamond`. -/
theorem gridDiamond_def :
    gridDiamond =
      {gridPoint ![1, 2], gridPoint ![2, 1], gridPoint ![2, 3], gridPoint ![3, 2]} := by rfl

/-- The diamond `gridDiamond` is a $4$-element subset of `gridCube 2 3`. -/
theorem gridDiamond_subset_and_card :
    gridDiamond ⊆ gridCube 2 3 ∧ gridDiamond.card = 4 := by
  have hsub : gridDiamond ⊆ gridCube 2 3 := by
    intro x hx; simp only [gridDiamond_def, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact mem_gridCube_iff.mpr ⟨_, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, rfl⟩
  have hne0 : ∀ (u v : Fin 2 → ℕ), u 0 ≠ v 0 → gridPoint u ≠ gridPoint v :=
    fun u v h0 heq ↦ h0 (congr_fun (gridPoint_injective heq) 0)
  have hne1 : ∀ (u v : Fin 2 → ℕ), u 1 ≠ v 1 → gridPoint u ≠ gridPoint v :=
    fun u v h1 heq ↦ h1 (congr_fun (gridPoint_injective heq) 1)
  have hc : gridDiamond.card = 4 := by
    rw [gridDiamond_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne0 ![2, 3] ![3, 2] (by simp)]
    · simp [hne1 ![2, 1] ![2, 3] (by simp), hne0 ![2, 1] ![3, 2] (by simp)]
    · simp [hne0 ![1, 2] ![2, 1] (by simp), hne0 ![1, 2] ![2, 3] (by simp),
        hne0 ![1, 2] ![3, 2] (by simp)]
  exact ⟨hsub, hc⟩

/-- The $4$-point diamond `gridDiamond` in $[3]^2$ has no $3$ collinear points
(`AvoidsCoplanar 3`). -/
theorem avoidsCoplanar_gridDiamond : AvoidsCoplanar 3 gridDiamond := by
  classical
  let p₁ := gridPoint ![1, 2]
  let p₂ := gridPoint ![2, 1]
  let p₃ := gridPoint ![2, 3]
  let p₄ := gridPoint ![3, 2]
  rw [avoidsCoplanar_iff]; intro T hT hTcard hline
  obtain ⟨a, b, ha_ne, hab⟩ := (liesInHyperplane_iff_exists_linear_eq (by decide : 1 ≤ 2)).mp hline
  have heq_of_mem : ∀ {v : Fin 2 → ℕ}, gridPoint v ∈ T →
      a 0 * (v 0 : ℝ) + a 1 * (v 1 : ℝ) + b = 0 := fun hv ↦ by
    simpa [Fin.sum_univ_two, gridPoint_apply] using hab _ hv
  have elim3 : ∀ {u v w : Fin 2 → ℕ},
      gridPoint u ∈ T → gridPoint v ∈ T → gridPoint w ∈ T →
      ((u 0 : ℝ) - v 0) * ((u 1 : ℝ) - w 1) ≠ ((u 0 : ℝ) - w 0) * ((u 1 : ℝ) - v 1) →
      a 0 = 0 ∧ a 1 = 0 := fun {u v w} hu hv hw hdet ↦ by
    have eu := heq_of_mem hu; have ev := heq_of_mem hv; have ew := heq_of_mem hw
    have h1 : a 0 * ((u 0 : ℝ) - v 0) + a 1 * ((u 1 : ℝ) - v 1) = 0 := by linarith
    have h2 : a 0 * ((u 0 : ℝ) - w 0) + a 1 * ((u 1 : ℝ) - w 1) = 0 := by linarith
    have hd_ne : ((u 0 : ℝ) - v 0) * ((u 1 : ℝ) - w 1) -
        ((u 0 : ℝ) - w 0) * ((u 1 : ℝ) - v 1) ≠ 0 := sub_ne_zero.mpr hdet
    have ha0 : a 0 * (((u 0 : ℝ) - v 0) * ((u 1 : ℝ) - w 1) -
        ((u 0 : ℝ) - w 0) * ((u 1 : ℝ) - v 1)) = 0 := by
      linear_combination ((u 1 : ℝ) - w 1) * h1 - ((u 1 : ℝ) - v 1) * h2
    have ha1 : a 1 * (((u 0 : ℝ) - v 0) * ((u 1 : ℝ) - w 1) -
        ((u 0 : ℝ) - w 0) * ((u 1 : ℝ) - v 1)) = 0 := by
      linear_combination ((u 0 : ℝ) - v 0) * h2 - ((u 0 : ℝ) - w 0) * h1
    exact ⟨(mul_eq_zero.mp ha0).resolve_right hd_ne, (mul_eq_zero.mp ha1).resolve_right hd_ne⟩
  have hp_mem : p₁ ∈ gridDiamond ∧ p₂ ∈ gridDiamond ∧ p₃ ∈ gridDiamond ∧ p₄ ∈ gridDiamond := by
    simp [gridDiamond_def, p₁, p₂, p₃, p₄]
  have not_two_miss : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ gridDiamond → y ∈ gridDiamond → x ≠ y → x ∉ T → y ∉ T → False :=
    fun {x y} hxD hyD hxy hxT hyT ↦ by
      have hsub2 : T ⊆ (gridDiamond.erase x).erase y := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzy ↦ hyT (hzy ▸ hz),
          Finset.mem_erase.mpr ⟨fun hzx ↦ hxT (hzx ▸ hz), hT hz⟩⟩
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyD⟩),
        Finset.card_erase_of_mem hxD, gridDiamond_subset_and_card.2] at hle; omega
  have h12 : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂] using congr_fun (gridPoint_injective h) 0
  have h13 : p₁ ≠ p₃ := fun h ↦ by simpa [p₁, p₃] using congr_fun (gridPoint_injective h) 0
  have h14 : p₁ ≠ p₄ := fun h ↦ by simpa [p₁, p₄] using congr_fun (gridPoint_injective h) 0
  have h23 : p₂ ≠ p₃ := fun h ↦ by simpa [p₂, p₃] using congr_fun (gridPoint_injective h) 1
  have h24 : p₂ ≠ p₄ := fun h ↦ by simpa [p₂, p₄] using congr_fun (gridPoint_injective h) 0
  have h34 : p₃ ≠ p₄ := fun h ↦ by simpa [p₃, p₄] using congr_fun (gridPoint_injective h) 0
  have h_a_zero : a 0 = 0 ∧ a 1 = 0 := by
    by_cases hp₁ : p₁ ∈ T
    · by_cases hp₂ : p₂ ∈ T
      · by_cases hp₃ : p₃ ∈ T
        · exact elim3 hp₁ hp₂ hp₃ (by simp; norm_num)
        · have hp₄ : p₄ ∈ T := by
            by_contra h; exact not_two_miss hp_mem.2.2.1 hp_mem.2.2.2 h34 hp₃ h
          exact elim3 hp₁ hp₂ hp₄ (by simp; norm_num)
      · have hp₃ : p₃ ∈ T := by by_contra h; exact not_two_miss hp_mem.2.1 hp_mem.2.2.1 h23 hp₂ h
        have hp₄ : p₄ ∈ T := by by_contra h; exact not_two_miss hp_mem.2.1 hp_mem.2.2.2 h24 hp₂ h
        exact elim3 hp₁ hp₃ hp₄ (by simp; norm_num)
    · have hp₂ : p₂ ∈ T := by by_contra h; exact not_two_miss hp_mem.1 hp_mem.2.1 h12 hp₁ h
      have hp₃ : p₃ ∈ T := by by_contra h; exact not_two_miss hp_mem.1 hp_mem.2.2.1 h13 hp₁ h
      have hp₄ : p₄ ∈ T := by by_contra h; exact not_two_miss hp_mem.1 hp_mem.2.2.2 h14 hp₁ h
      exact elim3 hp₂ hp₃ hp₄ (by simp; norm_num)
  exact ha_ne (funext <| Fin.forall_fin_two.mpr h_a_zero)

/-- All $4$ vertices of `gridDiamond` lie at Euclidean distance $1$ from $(2, 2)$, so `gridDiamond`
fails `AvoidsCospherical 4`. -/
theorem not_avoidsCospherical_gridDiamond : ¬ AvoidsCospherical 4 gridDiamond := by
  intro hav
  refine avoidsCospherical_iff.mp hav gridDiamond le_rfl gridDiamond_subset_and_card.2 ?_
  refine ⟨WithLp.toLp 2 ![2, 2], 1, fun x hx ↦ ?_⟩
  have hsq : dist x (WithLp.toLp 2 ![2, 2]) ^ 2 = 1 ^ 2 := by
    have h4 : x = gridPoint ![1, 2] ∨ x = gridPoint ![2, 1] ∨
        x = gridPoint ![2, 3] ∨ x = gridPoint ![3, 2] := by
      rw [Finset.mem_coe, gridDiamond_def] at hx
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    rcases h4 with h | h | h | h <;>
      · rw [h]
        change ((gridPoint _ 0 - (2 : ℝ)) ^ 2 + (gridPoint _ 1 - (2 : ℝ)) ^ 2) = 1 ^ 2
        simp [gridPoint_apply]; norm_num
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

end Papers.arxiv_2506_18113

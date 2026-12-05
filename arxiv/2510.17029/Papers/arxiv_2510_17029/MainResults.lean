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

public import PaperLib.RingTheory.Ideal.Waldschmidt
public import Papers.arxiv_2510_17029.BoroczkyOrbits
public import Papers.arxiv_2510_17029.D6OrbitIdeals

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Main Results on the Planar Böröczky Configuration

This module formalizes Section 4 of `arXiv:2510.17029` under standard Lean axioms, building on
the $D_6$-invariant theory (`D6Invariants`, `D6OrbitIdeals`), the planar configuration geometry
(`BoroczkyGeometry`, `BoroczkyOrbits`), and the symbolic-power / Waldschmidt-constant API
(`PaperLib.RingTheory.Ideal.Waldschmidt`):

* Finite point-ideal presentation of $I_n$ and symbolic power membership
  (`boroczkyIdeal_eq_iInf`, `mem_boroczkyIdeal_minimalSymbolicPow_iff`,
  `boroczkyLineProduct_mem_minimalSymbolicPow_three`, `boroczkyIdeal_ne_bot`,
  `boroczkyIdeal_ne_top`).
* Primality and pairwise non-divisibility of the Böröczky lines (`boroczkyLine_prime`,
  `boroczkyLine_not_dvd_of_ne`), the inductive symbolic-degree lower bound
  `mul_le_three_mul_deg_of_mem_minimalSymbolicPow`, and the exact Waldschmidt constant
  $\widehat{\alpha}(I_n) = n / 3$ for $12 \le n$ with $6 \mid n$
  (`waldschmidtConstant_boroczkyIdeal`, `tendsto_initialDegree_boroczkyIdeal_div`).
* Existence of a skew-invariant element of degree $d + 3$ in $I_n$ via the rank-nullity bound on
  the weighted projective evaluation map (`minSkewDegreeParam`, `minSkewDegreeParam_iff`,
  `smallest_skewInvariant_in_boroczkyIdeal`), the resulting bounds
  $n / 3 \le \alpha(I_n) \le d + 3$ (`boroczkyIdeal_initialDegree_bounds`), and the exact value
  $\alpha(I_{12}) = 5$ (`minSkewDegreeParam_twelve`, `initialDegree_boroczkyIdeal_twelve`).
* Uniqueness of the line product $\prod_{j = 0}^{n - 1} L_j$ as a generator of the degree-$n$
  piece $(I_n^{(3)})_n$ and its alternating-sign $D_6$-representation
  (`initialDegree_boroczkyIdeal_minimalSymbolicPow_three`,
  `boroczkyLineProduct_dvd_of_mem_minimalSymbolicPow_three`,
  `boroczkyLineProduct_unique_in_symbolicPow_three`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every projective point ideal `pointIdeal P` is prime. -/
scoped instance instIsPrimePointIdeal (P : ProjPlane) : (pointIdeal P).IsPrime := by
  rw [pointIdeal_def]
  exact MvPolynomial.isPrime_homogEvalIdeal P.rep

/-! ### 1. Private algebraic and order-of-vanishing helpers -/

private lemma projPlane_rep_not_smul {P Q : ProjPlane} (hPQ : P ≠ Q) :
    ¬ ∃ c : ℂ, P.rep = c • Q.rep := by
  rintro ⟨c, hc⟩
  apply hPQ
  have hmk : Projectivization.mk ℂ P.rep P.rep_ne_zero =
      Projectivization.mk ℂ Q.rep Q.rep_ne_zero := by
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc.symm⟩
  simpa only [Projectivization.mk_rep] using hmk

private lemma insertNth_two_one (w : Fin 2 → ℂ) :
    Fin.insertNth (2 : Fin 3) (1 : ℂ) w = ![w 0, w 1, 1] := by
  ext i
  fin_cases i <;> rfl

private lemma succAbove_two_div_one (w : Fin 2 → ℂ) :
    (fun j : Fin 2 ↦ (![w 0, w 1, 1] : Fin 3 → ℂ) ((2 : Fin 3).succAbove j) /
      (![w 0, w 1, 1] : Fin 3 → ℂ) 2) = w := by
  ext j
  fin_cases j
  · change w 0 / 1 = w 0; simp
  · change w 1 / 1 = w 1; simp

private lemma mem_symbolicPow_pointIdeal_affineEmbed_iff {d : ℕ} {F : CoordRing}
    (hF : F.IsHomogeneous d) (w : Fin 2 → ℂ) (m : ℕ) :
    F ∈ (pointIdeal (affineEmbed w)).symbolicPow m ↔
      (m : ℕ∞) ≤ (TauCeti.dehomogenize 2 F).orderAt w := by
  let v : Fin 3 → ℂ := ![w 0, w 1, 1]
  have hv2 : v 2 ≠ 0 := by simp [v]
  have hid : pointIdeal (affineEmbed w) = (MvPolynomial.homogEvalIdeal v).toIdeal := by
    rw [affineEmbed_def, pointIdeal_mk]
  have hsym : F ∈ (pointIdeal (affineEmbed w)).symbolicPow m ↔
      F ∈ (MvPolynomial.homogEvalIdeal v).toIdeal.symbolicPow m := by
    simp only [Ideal.mem_symbolicPow_iff, hid]
  rw [hsym, MvPolynomial.mem_symbolicPow_homogEvalIdeal_iff_orderAt hF v 2 hv2 m,
    succAbove_two_div_one w]

private lemma dehomogenize_two_boroczkyLineForm (α : ℝ) :
    TauCeti.dehomogenize 2 (boroczkyLineForm α) =
      C (Real.sin (α / 2) : ℂ) * X 0 + C (Real.cos (α / 2) : ℂ) * X 1 -
        C (Real.sin (3 * α / 2) : ℂ) := by
  rw [boroczkyLineForm_def, xPoly_def, yPoly_def, zPoly_def]
  simp only [map_sub, map_add, map_mul]
  have hC : ∀ c : ℂ, TauCeti.dehomogenize (2 : Fin 3) (C c) = C c := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have h0 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 0) = X 0 := by
    rw [TauCeti.dehomogenize_X]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ MvPolynomial (Fin 2) ℂ) 2 1 X 0
  have h1 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 1) = X 1 := by
    rw [TauCeti.dehomogenize_X]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ MvPolynomial (Fin 2) ℂ) 2 1 X 1
  have h2 : TauCeti.dehomogenize (R := ℂ) (2 : Fin 3) (X 2) = 1 := by
    simp
  rw [hC, hC, hC, h0, h1, h2, mul_one]

private lemma orderAt_dehomogenize_boroczkyLine (n : ℕ) (j : Fin n) (w : Fin 2 → ℂ)
    [Decidable (vanishesAt (affineEmbed w) (boroczkyLine n j))] :
    (TauCeti.dehomogenize 2 (boroczkyLine n j)).orderAt w =
      if vanishesAt (affineEmbed w) (boroczkyLine n j) then 1 else 0 := by
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
  have hdeh : TauCeti.dehomogenize 2 (boroczkyLine n j) =
      C (Real.sin (α / 2) : ℂ) * X 0 + C (Real.cos (α / 2) : ℂ) * X 1 -
        C (Real.sin (3 * α / 2) : ℂ) := by
    rw [boroczkyLine_def]; exact dehomogenize_two_boroczkyLineForm α
  have hev_iff : MvPolynomial.eval w (TauCeti.dehomogenize 2 (boroczkyLine n j)) = 0 ↔
      vanishesAt (affineEmbed w) (boroczkyLine n j) := by
    rw [TauCeti.eval_dehomogenize, insertNth_two_one, affineEmbed_def,
      vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_boroczkyLine n j)]
  split_ifs with hv
  · have hev0 : MvPolynomial.eval w (TauCeti.dehomogenize 2 (boroczkyLine n j)) = 0 :=
      hev_iff.mpr hv
    by_cases hs : Real.sin (α / 2) = 0
    · have hc : Real.cos (α / 2) ≠ 0 := by
        intro hc0
        have hsc := Real.sin_sq_add_cos_sq (α / 2)
        rw [hs, hc0] at hsc; norm_num at hsc
      refine MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hev0 (i := 1) ?_
      rw [hdeh, map_sub, map_add, pderiv_C, pderiv_C_mul, pderiv_C_mul,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_self]
      simp only [mul_zero, mul_one, zero_add, sub_zero, eval_C]
      exact Complex.ofReal_ne_zero.mpr hc
    · refine MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hev0 (i := 0) ?_
      rw [hdeh, map_sub, map_add, pderiv_C, pderiv_C_mul, pderiv_C_mul,
        pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp only [mul_one, mul_zero, add_zero, sub_zero, eval_C]
      exact Complex.ofReal_ne_zero.mpr hs
  · exact MvPolynomial.orderAt_eq_zero_iff.mpr (mt hev_iff.mp hv)

private lemma orderAt_dehomogenize_prod_boroczkyLine (n : ℕ) (S : Finset (Fin n))
    (w : Fin 2 → ℂ)
    [DecidablePred fun j : Fin n ↦ vanishesAt (affineEmbed w) (boroczkyLine n j)] :
    (TauCeti.dehomogenize 2 (∏ j ∈ S, boroczkyLine n j)).orderAt w =
      ((S.filter fun j ↦ vanishesAt (affineEmbed w) (boroczkyLine n j)).card : ℕ∞) := by
  rw [map_prod, MvPolynomial.orderAt_prod]
  simp only [orderAt_dehomogenize_boroczkyLine, Finset.sum_boole]

private lemma orderAt_dehomogenize_boroczkyLineProduct (n : ℕ) {w : Fin 2 → ℂ}
    (hw : affineEmbed w ∈ boroczkyTriplePoints n) :
    (TauCeti.dehomogenize 2 (boroczkyLineProduct n)).orderAt w = 3 := by
  classical
  rw [boroczkyLineProduct_def, orderAt_dehomogenize_prod_boroczkyLine]
  have hmult := lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints hw
  rw [lineMultiplicity_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hmult
  have hfeq : (Finset.univ.filter fun j : Fin n ↦ vanishesAt (affineEmbed w) (boroczkyLine n j)) =
      (Set.toFinite {j : Fin n | vanishesAt (affineEmbed w) (boroczkyLine n j)}).toFinset := by
    ext j; simp
  rw [hfeq, hmult]; rfl

private lemma homogeneousComponent_eq_zero_of_ne {m k : ℕ} {f : CoordRing}
    (hf : f.IsHomogeneous m) (hne : m ≠ k) :
    homogeneousComponent k f = 0 := by
  ext s
  have hz : (0 : CoordRing).coeff s = 0 := by simp
  rw [coeff_homogeneousComponent, hz]
  split_ifs with hs
  · exact hf.coeff_eq_zero (by rw [hs]; exact hne.symm)
  · rfl

private lemma homogeneousComponent_add_mul {a d : ℕ} {P Q : CoordRing}
    (hP : P.IsHomogeneous a) :
    homogeneousComponent (a + d) (P * Q) = P * homogeneousComponent d Q := by
  conv_lhs => rw [← sum_homogeneousComponent Q, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single d]
  · exact homogeneousComponent_eq_self (hP.mul (homogeneousComponent_isHomogeneous d Q))
  · intro j _ hjd
    exact homogeneousComponent_eq_zero_of_ne (hP.mul (homogeneousComponent_isHomogeneous j Q))
      (by omega)
  · intro hd
    have h0 : homogeneousComponent d Q = 0 := by
      have hlt : Q.totalDegree < d := by
        simp only [Finset.mem_range, not_lt] at hd; omega
      ext s
      have hz : (0 : CoordRing).coeff s = 0 := by simp
      rw [coeff_homogeneousComponent, hz]
      split_ifs with hs
      · by_contra hne
        have hle : s.degree ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        omega
      · rfl
    rw [h0, mul_zero, map_zero]

private lemma isHomogeneous_of_mul_eq {a b : ℕ} {P Q R : CoordRing}
    (hP : P.IsHomogeneous a) (hP0 : P ≠ 0) (hR : R.IsHomogeneous b) (heq : R = P * Q) :
    (Q = 0 ∨ a ≤ b) ∧ Q.IsHomogeneous (b - a) := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · exact ⟨Or.inl rfl, isHomogeneous_zero _ _ _⟩
  · have hzero : ∀ d : ℕ, a + d ≠ b → homogeneousComponent d Q = 0 := fun d hne ↦ by
      have hmul : P * homogeneousComponent d Q = 0 := by
        rw [← homogeneousComponent_add_mul hP, ← heq]
        exact homogeneousComponent_eq_zero_of_ne hR hne.symm
      exact (mul_eq_zero.mp hmul).resolve_left hP0
    have hex : ∃ d ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent d Q ≠ 0 := by
      by_contra h
      push Not at h
      exact hQ0 (by rw [← sum_homogeneousComponent Q]; exact Finset.sum_eq_zero h)
    rcases hex with ⟨d₀, _, hd₀⟩
    have hab : a + d₀ = b := by
      by_contra hne
      exact hd₀ (hzero d₀ hne)
    have hQeq : Q = homogeneousComponent (b - a) Q := by
      conv_lhs => rw [← sum_homogeneousComponent Q]
      rw [Finset.sum_eq_single (b - a)]
      · intro j _ hj
        exact hzero j (by omega)
      · intro hnot
        have h0 : homogeneousComponent (b - a) Q = 0 := by
          have hlt : Q.totalDegree < b - a := by
            simp only [Finset.mem_range, not_lt] at hnot; omega
          ext s
          have hz : (0 : CoordRing).coeff s = 0 := by simp
          rw [coeff_homogeneousComponent, hz]
          split_ifs with hs
          · by_contra hne
            have hle : s.degree ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
            omega
          · rfl
        rw [h0]
    refine ⟨Or.inr (by omega), ?_⟩
    rw [hQeq]
    exact homogeneousComponent_isHomogeneous (b - a) Q

private lemma eq_C_of_isHomogeneous_zero {f : CoordRing} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) := by
  conv_lhs => rw [← homogeneousComponent_eq_self hf]
  rw [homogeneousComponent_zero]

/-! ### 2. Ideal presentation of $I_n$ and membership in $I_n^{(3)}$ -/

/-- The defining ideal $I_n$ of $\mathcal{B}_n$ equals the finite intersection of the projective
point-evaluation ideals $\mathfrak{p}_P$ over $P \in \mathcal{B}_n$. -/
theorem boroczkyIdeal_eq_iInf (n : ℕ) :
    boroczkyIdeal n =
      ⨅ P : boroczkyTriplePoints n, (MvPolynomial.homogEvalIdeal P.1.rep).toIdeal := by
  rw [boroczkyIdeal_def, setIdeal_def, iInf_subtype']
  congr 1; funext P; exact pointIdeal_def P.1

/-- Membership in the $m$-th symbolic power $I_n^{(m)}$ is equivalent to membership in
$\mathfrak{p}_P^{(m)}$ at every triple point $P \in \mathcal{B}_n$. -/
theorem mem_boroczkyIdeal_minimalSymbolicPow_iff (n m : ℕ) (f : CoordRing) :
    f ∈ (boroczkyIdeal n).minimalSymbolicPow m ↔
      ∀ P ∈ boroczkyTriplePoints n, f ∈ (pointIdeal P).symbolicPow m := by
  have _ : Finite (boroczkyTriplePoints n) := (boroczkyTriplePoints_finite n).to_subtype
  rw [boroczkyIdeal_eq_iInf n,
    MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff
      (fun P : boroczkyTriplePoints n ↦ P.1.rep_ne_zero)
      (fun P Q hPQ ↦ projPlane_rep_not_smul (Subtype.coe_ne_coe.mpr hPQ))]
  constructor
  · intro h P hP
    have h' := h ⟨P, hP⟩
    simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using h'
  · intro h ⟨P, hP⟩
    have h' := h P hP
    simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using h'

/-- The product $\prod_{j = 0}^{n - 1} L_j$ of all $n$ lines in $\mathcal{L}_n$ lies in the third
symbolic power $I_n^{(3)}$. -/
theorem boroczkyLineProduct_mem_minimalSymbolicPow_three (n : ℕ) :
    boroczkyLineProduct n ∈ (boroczkyIdeal n).minimalSymbolicPow 3 := by
  rw [mem_boroczkyIdeal_minimalSymbolicPow_iff]
  intro P hP
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp (boroczkyTriplePoints_subset_affineChartU2 n hP)
  rw [mem_symbolicPow_pointIdeal_affineEmbed_iff (isHomogeneous_boroczkyLineProduct n) w 3,
    orderAt_dehomogenize_boroczkyLineProduct n hP]
  exact le_rfl

/-- The line product $\prod_{j = 0}^{n - 1} L_j$ belongs to the defining ideal $I_n$. -/
theorem boroczkyLineProduct_mem_boroczkyIdeal (n : ℕ) :
    boroczkyLineProduct n ∈ boroczkyIdeal n := by
  rw [mem_boroczkyIdeal_iff]
  intro P hP
  obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp (boroczkyTriplePoints_subset_affineChartU2 n hP)
  have hmem : boroczkyLineProduct n ∈ (pointIdeal (affineEmbed w)).symbolicPow 1 := by
    rw [mem_symbolicPow_pointIdeal_affineEmbed_iff (isHomogeneous_boroczkyLineProduct n) w 1,
      orderAt_dehomogenize_boroczkyLineProduct n hP]
    exact by decide
  rw [Ideal.symbolicPow_one, mem_pointIdeal_iff] at hmem
  exact hmem

/-- The defining ideal $I_n$ is nonzero. -/
theorem boroczkyIdeal_ne_bot (n : ℕ) : boroczkyIdeal n ≠ ⊥ :=
  fun h ↦ boroczkyLineProduct_ne_zero n (by
    have hmem := boroczkyLineProduct_mem_boroczkyIdeal n
    rwa [h, Ideal.mem_bot] at hmem)

/-- The initial degree $\alpha(I_n)$ is finite. -/
theorem boroczkyIdeal_initialDegree_ne_top (n : ℕ) :
    (boroczkyIdeal n).initialDegree stdGrading ≠ ⊤ :=
  (Ideal.initialDegree_ne_top_iff_of_isHomogeneous (isHomogeneous_boroczkyIdeal n)).mpr
    (boroczkyIdeal_ne_bot n)

/-- Whenever $n \ge 3$ and $3 \mid n$, the ideal $I_n$ is proper (since the origin lies in
$\mathcal{B}_n$). -/
theorem boroczkyIdeal_ne_top {n : ℕ} (hn : 3 ≤ n) (h3 : 3 ∣ n) :
    boroczkyIdeal n ≠ ⊤ := by
  intro htop
  have h1 : (1 : CoordRing) ∈ boroczkyIdeal n := htop ▸ Submodule.mem_top
  have hv := (mem_boroczkyIdeal_iff n 1).mp h1 (affineEmbed 0)
    (origin_mem_boroczkyTriplePoints hn h3)
  rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_one _ _)] at hv
  simp at hv

/-! ### 3. Primality of Böröczky lines and Waldschmidt constant (`thm: Waldschmit Const n/3`) -/

private noncomputable def boroczkyLineEquiv (α : ℝ) : CoordRing ≃ₐ[ℂ] CoordRing :=
  let s : ℂ := Real.sin (α / 2)
  let c : ℂ := Real.cos (α / 2)
  let t : ℂ := Real.sin (3 * α / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    change ((Real.sin (α / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (α / 2) : ℝ) : ℂ) ^ 2 = 1
    exact_mod_cast Real.sin_sq_add_cos_sq (α / 2)
  have hC : C s * C s + C c * C c = (1 : CoordRing) := by
    rw [← map_mul, ← map_mul, ← map_add, ← pow_two, ← pow_two, hsc, map_one]
  let fwd : Fin 3 → CoordRing :=
    ![C s * X 0 + C c * X 1 - C t * X 2, -C c * X 0 + C s * X 1, X 2]
  let bwd : Fin 3 → CoordRing :=
    ![C s * (X 0 + C t * X 2) - C c * X 1, C c * (X 0 + C t * X 2) + C s * X 1, X 2]
  AlgEquiv.ofAlgHom (aeval fwd) (aeval bwd)
    (algHom_ext fun i ↦ by
      fin_cases i
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval fwd (C s * (X 0 + C t * X 2) - C c * X 1) = X 0
        simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        change C s * ((C s * X 0 + C c * X 1 - C t * X 2) + C t * X 2) -
          C c * (-C c * X 0 + C s * X 1) = X 0
        linear_combination X 0 * hC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval fwd (C c * (X 0 + C t * X 2) + C s * X 1) = X 1
        simp only [map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        change C c * ((C s * X 0 + C c * X 1 - C t * X 2) + C t * X 2) +
          C s * (-C c * X 0 + C s * X 1) = X 1
        linear_combination X 1 * hC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval fwd (X 2) = X 2
        rw [aeval_X]; rfl)
    (algHom_ext fun i ↦ by
      fin_cases i
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval bwd (C s * X 0 + C c * X 1 - C t * X 2) = X 0
        simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        change C s * (C s * (X 0 + C t * X 2) - C c * X 1) +
          C c * (C c * (X 0 + C t * X 2) + C s * X 1) - C t * X 2 = X 0
        linear_combination (X 0 + C t * X 2) * hC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval bwd (-C c * X 0 + C s * X 1) = X 1
        simp only [map_add, map_mul, map_neg, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        change -C c * (C s * (X 0 + C t * X 2) - C c * X 1) +
          C s * (C c * (X 0 + C t * X 2) + C s * X 1) = X 1
        linear_combination X 1 * hC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
        change aeval bwd (X 2) = X 2
        rw [aeval_X]; rfl)

/-- Every Böröczky line $L_j$ is a prime element of $\mathbb{C}[x, y, z]$. -/
theorem boroczkyLine_prime {n : ℕ} (j : Fin n) : Prime (boroczkyLine n j) := by
  let α : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
  have heq : boroczkyLineEquiv α (X 0) = boroczkyLine n j := by
    rw [boroczkyLine_def, boroczkyLineForm_def, xPoly_def, yPoly_def, zPoly_def]
    simp [boroczkyLineEquiv, α]
  rw [← heq]
  exact (MulEquiv.prime_iff (boroczkyLineEquiv α)).mpr
    (MvPolynomial.prime_X (R := ℂ) (i := (0 : Fin 3)))

/-- Distinct Böröczky lines $L_i$ and $L_j$ ($i \ne j$) do not divide one another. -/
theorem boroczkyLine_not_dvd_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ boroczkyLine n i ∣ boroczkyLine n j := by
  rintro ⟨q, hq⟩
  have hq_hom := (isHomogeneous_of_mul_eq (isHomogeneous_boroczkyLine n i)
    (boroczkyLine_ne_zero n i) (isHomogeneous_boroczkyLine n j) hq).2
  set c : ℂ := q.coeff 0
  have hqC : q = C c := eq_C_of_isHomogeneous_zero hq_hom
  have hlin := (Fintype.linearIndependent_iff.mp (boroczkyLine_linearIndependent hij))
    ![c, -1] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.smul_eq_C_mul]
      rw [hq, hqC, map_neg, map_one]; ring) 1
  simp at hlin

private lemma prod_boroczkyLine_dvd_of_forall_dvd {n : ℕ} {S : Finset (Fin n)} {G : CoordRing}
    (h : ∀ i ∈ S, boroczkyLine n i ∣ G) :
    (∏ i ∈ S, boroczkyLine n i) ∣ G := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨Q, hQ⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ha_prime := boroczkyLine_prime a
    have ha_dvd : boroczkyLine n a ∣ (∏ i ∈ S, boroczkyLine n i) * Q :=
      hQ ▸ h a (Finset.mem_insert_self a S)
    rcases ha_prime.dvd_or_dvd ha_dvd with hprod | hQ_dvd
    · exfalso
      have hmem : ∃ b ∈ S, boroczkyLine n a ∣ boroczkyLine n b := by
        clear hQ ha_dvd ih h
        induction S using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty] at hprod
          exact absurd (isUnit_of_dvd_one hprod) ha_prime.not_isUnit
        | insert b S' hb ih' =>
          rw [Finset.prod_insert hb] at hprod
          rcases ha_prime.dvd_or_dvd hprod with hab | hS'
          · exact ⟨b, Finset.mem_insert_self b S', hab⟩
          · obtain ⟨c, hc, hac⟩ := ih' (fun hm ↦ ha (Finset.mem_insert_of_mem hm)) hS'
            exact ⟨c, Finset.mem_insert_of_mem hc, hac⟩
      obtain ⟨b, hbS, hab⟩ := hmem
      exact boroczkyLine_not_dvd_of_ne (show a ≠ b from fun heq ↦ ha (heq ▸ hbS)) hab
    · obtain ⟨Q', rfl⟩ := hQ_dvd
      exact ⟨Q', by rw [hQ]; ring⟩

private lemma initialDegree_minimalSymbolicPow_ne_top (n m : ℕ) :
    ((boroczkyIdeal n).minimalSymbolicPow m).initialDegree stdGrading ≠ ⊤ := by
  refine (Ideal.initialDegree_ne_top_iff_of_isHomogeneous
    ((isHomogeneous_boroczkyIdeal n).minimalSymbolicPow m)).mpr ?_
  intro hbot
  have hpow : boroczkyLineProduct n ^ m ∈ (boroczkyIdeal n).minimalSymbolicPow m :=
    Ideal.pow_le_minimalSymbolicPow (boroczkyIdeal n) m
      (Ideal.pow_mem_pow (boroczkyLineProduct_mem_boroczkyIdeal n) m)
  rw [hbot, Ideal.mem_bot] at hpow
  exact pow_ne_zero m (boroczkyLineProduct_ne_zero n) hpow

/-- Key inductive degree lower bound for `thm: Waldschmit Const n/3`: for $n \ge 12$ with
$6 \mid n$, every nonzero homogeneous $G \in I_n^{(m)}$ of degree $d$ satisfies
$m n \le 3 d$. -/
theorem mul_le_three_mul_deg_of_mem_minimalSymbolicPow {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n)
    {m d : ℕ} {G : CoordRing} (hG_hom : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hG_mem : G ∈ (boroczkyIdeal n).minimalSymbolicPow m) :
    m * n ≤ 3 * d := by
  induction m using Nat.strong_induction_on generalizing d G with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · omega
    · by_contra hcontra
      push Not at hcontra
      have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
      have heven : Even n := by rcases h6 with ⟨k, rfl⟩; exact ⟨3 * k, by ring⟩
      have h3div : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
      have hd_lt : d < (n / 3) * m := by nlinarith
      have hdvd_line : ∀ i : Fin n, boroczkyLine n i ∣ G := by
        intro i
        have hfin := triplePointsOnLine_finite n i
        have hcard : n / 3 ≤ hfin.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact card_triplePointsOnLine_ge_div_three (by omega : 8 ≤ n) heven i
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
        refine MvPolynomial.linearForm_dvd_of_mem_symbolicPow
          (isHomogeneous_boroczkyLine n i) (boroczkyLine_ne_zero n i) hG_hom
          (S := S) (v := fun P : ProjPlane ↦ P.rep) (m := fun _ ↦ m)
          (fun P _ ↦ P.rep_ne_zero)
          (fun P _ Q _ hPQ ↦ projPlane_rep_not_smul hPQ)
          (fun P hP ↦ ?_)
          (fun P hP ↦ ?_)
          (by rw [Finset.sum_const, smul_eq_mul, hS_card]; exact hd_lt)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp (hS_sub hP))).2
          exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep
            (isHomogeneous_boroczkyLine n i)).mp ((vanishesAt_def P _).mp hPi)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp (hS_sub hP))).1
          have hmem := (mem_boroczkyIdeal_minimalSymbolicPow_iff n m G).mp hG_mem P hPi
          simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using hmem
      have hdvd_prod : boroczkyLineProduct n ∣ G := by
        rw [boroczkyLineProduct_def]
        exact prod_boroczkyLine_dvd_of_forall_dvd fun i _ ↦ hdvd_line i
      obtain ⟨G', hG'⟩ := hdvd_prod
      have hG'0 : G' ≠ 0 := fun h0 ↦ hG0 (by rw [hG', h0, mul_zero])
      have hmul_hom := isHomogeneous_of_mul_eq (isHomogeneous_boroczkyLineProduct n)
        (boroczkyLineProduct_ne_zero n) hG_hom hG'
      have hnd : n ≤ d := hmul_hom.1.resolve_left hG'0
      have hG'_hom : G'.IsHomogeneous (d - n) := hmul_hom.2
      by_cases hm3 : m ≤ 3
      · nlinarith
      · have hG'_mem : G' ∈ (boroczkyIdeal n).minimalSymbolicPow (m - 3) := by
          rw [mem_boroczkyIdeal_minimalSymbolicPow_iff]
          intro P hP
          obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp
            (boroczkyTriplePoints_subset_affineChartU2 n hP)
          rw [mem_symbolicPow_pointIdeal_affineEmbed_iff hG'_hom w (m - 3)]
          have hG_ord : (m : ℕ∞) ≤ (TauCeti.dehomogenize 2 G).orderAt w :=
            (mem_symbolicPow_pointIdeal_affineEmbed_iff hG_hom w m).mp
              ((mem_boroczkyIdeal_minimalSymbolicPow_iff n m G).mp hG_mem _ hP)
          rw [hG', map_mul, MvPolynomial.orderAt_mul,
            orderAt_dehomogenize_boroczkyLineProduct n hP] at hG_ord
          have hm_eq : (m : ℕ∞) = (3 : ℕ∞) + ((m - 3 : ℕ) : ℕ∞) := by
            exact_mod_cast (show m = 3 + (m - 3) by omega)
          rw [hm_eq] at hG_ord
          exact (WithTop.add_le_add_iff_left (by simp : (3 : ℕ∞) ≠ ⊤)).mp hG_ord
        have hih := ih (m - 3) (by omega) hG'_hom hG'0 hG'_mem
        have h1 : (m - 3) * n + 3 * n = m * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : 3 * (d - n) + 3 * n = 3 * d := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hnd]
        omega

/-- Lower bound $\alpha(I_n^{(m)}) \ge m n / 3$ for all $m \in \mathbb{N}$ when $12 \le n$ and
$6 \mid n$. -/
theorem boroczkyIdeal_initialDegree_minimalSymbolicPow_ge {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n)
    (m : ℕ) :
    (m : ℝ) * (n : ℝ) / 3 ≤
      ((((boroczkyIdeal n).minimalSymbolicPow m).initialDegree stdGrading).toNat : ℝ) := by
  set d : ℕ := (((boroczkyIdeal n).minimalSymbolicPow m).initialDegree stdGrading).toNat
  have hd_eq : ((boroczkyIdeal n).minimalSymbolicPow m).initialDegree stdGrading = (d : ℕ∞) :=
    (ENat.natCast_toNat (initialDegree_minimalSymbolicPow_ne_top n m)).symm
  obtain ⟨G, hG_mem, hG_hom, hG0⟩ :=
    Ideal.exists_mem_graded_ne_zero_of_initialDegree_eq hd_eq
  have hmul : m * n ≤ 3 * d := mul_le_three_mul_deg_of_mem_minimalSymbolicPow hn h6
    ((MvPolynomial.mem_homogeneousSubmodule d G).mp hG_hom) hG0 hG_mem
  have hmulR : (m : ℝ) * (n : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast hmul
  linarith

/-- **Theorem `Waldschmit Const n/3`**: For any $n \ge 12$ with $6 \mid n$, the Waldschmidt
constant of the Böröczky ideal $I_n$ equals $\widehat{\alpha}(I_n) = n / 3$. -/
theorem waldschmidtConstant_boroczkyIdeal {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    (boroczkyIdeal n).waldschmidtConstant stdGrading = (n : ℝ) / 3 := by
  refine le_antisymm ?_ ?_
  · have h3_le : ((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading ≤ (n : ℕ∞) :=
      Ideal.initialDegree_le_of_mem (boroczkyLineProduct_mem_minimalSymbolicPow_three n)
        ((MvPolynomial.mem_homogeneousSubmodule n _).mpr (isHomogeneous_boroczkyLineProduct n))
        (boroczkyLineProduct_ne_zero n)
    have htoNat : (((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading).toNat ≤ n :=
      ENat.toNat_le_of_le_natCast h3_le
    have hdiv := Ideal.waldschmidtConstant_le_div stdGrading (boroczkyIdeal n)
      (by decide : (3 : ℕ) ≠ 0)
    have hleR :
        ((((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading).toNat : ℝ) ≤ n := by
      exact_mod_cast htoNat
    calc (boroczkyIdeal n).waldschmidtConstant stdGrading
        ≤ ((((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading).toNat : ℝ) /
            ((3 : ℕ) : ℝ) := hdiv
      _ ≤ (n : ℝ) / 3 := by norm_num; linarith
  · rw [Ideal.le_waldschmidtConstant_iff]
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr hm)
    have hge := boroczkyIdeal_initialDegree_minimalSymbolicPow_ge hn h6 m
    rw [le_div_iff₀ hm_pos]
    linarith

/-- Limit form of `thm: Waldschmit Const n/3`:
$\lim_{m \to \infty} \alpha(I_n^{(m)}) / m = n / 3$ for $n \ge 12$ with $6 \mid n$. -/
theorem tendsto_initialDegree_boroczkyIdeal_div {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ((((boroczkyIdeal n).minimalSymbolicPow m).initialDegree stdGrading).toNat : ℝ) /
          (m : ℝ))
      Filter.atTop (nhds ((n : ℝ) / 3)) := by
  rw [← waldschmidtConstant_boroczkyIdeal hn h6]
  exact Ideal.tendsto_initialDegree_minimalSymbolicPow_div
    (isHomogeneous_boroczkyIdeal n) (boroczkyIdeal_ne_bot n)

/-! ### 4. Skew-invariant degree bound (`prop: smallest inv`, `cor: bounds on In`) and
$\alpha(I_{12}) = 5$ -/

/-- Existence of a degree $d$ whose invariant graded piece $S_d$ has dimension strictly exceeding
the number of size-$6$ orbits in $\mathcal{B}_n$. -/
lemma exists_minSkewDegreeParam (n : ℕ) :
    ∃ d : ℕ, (boroczkyOrbitsOfSize n 6).ncard < Module.finrank ℂ (invariantGrade d) := by
  refine ⟨2 * (boroczkyOrbitsOfSize n 6).ncard, ?_⟩
  rw [finrank_invariantGrade]
  set r : ℕ := (boroczkyOrbitsOfSize n 6).ncard
  have hle : 12 * r ≤ (2 * r) ^ 2 + 6 * (2 * r) := by nlinarith
  have hdiv : r ≤ ((2 * r) ^ 2 + 6 * (2 * r)) / 12 := by omega
  omega

/-- The minimal degree parameter $d$ of `prop: smallest inv`, namely the least $d \in \mathbb{N}$
such that $s_d = \dim_{\mathbb{C}} S_d > \mathcal{O}_6(n)$. -/
noncomputable def minSkewDegreeParam (n : ℕ) : ℕ :=
  Nat.find (exists_minSkewDegreeParam n)

lemma minSkewDegreeParam_def (n : ℕ) :
    minSkewDegreeParam n = Nat.find (exists_minSkewDegreeParam n) := by
  unfold minSkewDegreeParam; rfl

lemma minSkewDegreeParam_spec (n : ℕ) :
    (boroczkyOrbitsOfSize n 6).ncard <
      Module.finrank ℂ (invariantGrade (minSkewDegreeParam n)) := by
  rw [minSkewDegreeParam_def]
  exact Nat.find_spec (exists_minSkewDegreeParam n)

lemma minSkewDegreeParam_min {n d : ℕ} (hd : d < minSkewDegreeParam n) :
    Module.finrank ℂ (invariantGrade d) ≤ (boroczkyOrbitsOfSize n 6).ncard := by
  rw [minSkewDegreeParam_def] at hd
  exact Nat.le_of_not_lt (Nat.find_min (exists_minSkewDegreeParam n) hd)

/-- Equivalence of the defining threshold of `minSkewDegreeParam n` with `eq: sd > pts`:
$s_d - (n - 6)^2 / 36 \ge 1 \iff \lfloor d^2 / 12 + d / 2 \rfloor \ge (n - 6)^2 / 36$, together
with minimality of $d = \mathrm{minSkewDegreeParam}(n)$. -/
theorem minSkewDegreeParam_iff {n d : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    d = minSkewDegreeParam n ↔
      (((n - 6) ^ 2 / 36 : ℕ) ≤ (d ^ 2 + 6 * d) / 12 ∧
        ∀ d' < d, (d' ^ 2 + 6 * d') / 12 < (n - 6) ^ 2 / 36) := by
  have hcard := (card_boroczkyOrbitsOfSize_six_of_six_dvd hn h6).1
  have hcond : ∀ k : ℕ,
      (boroczkyOrbitsOfSize n 6).ncard < Module.finrank ℂ (invariantGrade k) ↔
        (n - 6) ^ 2 / 36 ≤ (k ^ 2 + 6 * k) / 12 := fun k ↦ by
    rw [hcard, finrank_invariantGrade]; omega
  rw [minSkewDegreeParam_def, eq_comm, Nat.find_eq_iff]
  simp only [hcond, not_le]

/-- Floor-function equivalence for `eq: sd > pts`: for $6 \le n$ with $6 \mid n$,
$(n - 6)^2 / 36 \le (d^2 + 6 d) / 12 \iff (n - 6)^2 / 36 \le \lfloor d^2 / 12 + d / 2 \rfloor$. -/
theorem minSkewDegreeParam_floor_iff {n d : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    (n - 6) ^ 2 / 36 ≤ (d ^ 2 + 6 * d) / 12 ↔
      ((n : ℝ) - 6) ^ 2 / 36 ≤ (⌊(d : ℝ) ^ 2 / 12 + (d : ℝ) / 2⌋ : ℝ) := by
  have hdiv36 := (card_boroczkyOrbitsOfSize_six_of_six_dvd hn h6).2
  have hfloor : (((d ^ 2 + 6 * d) / 12 : ℕ) : ℤ) = ⌊(d : ℝ) ^ 2 / 12 + (d : ℝ) / 2⌋ := by
    have hf := finrank_invariantGrade_eq_floor d
    rw [finrank_invariantGrade, Nat.cast_add, Nat.cast_one,
      Int.floor_add_one] at hf
    omega
  have hlhs : (((n - 6) ^ 2 / 36 : ℕ) : ℝ) = ((n : ℝ) - 6) ^ 2 / 36 := by
    rcases hdiv36 with ⟨q, hq⟩
    have hq_div : (n - 6) ^ 2 / 36 = q := by rw [hq, Nat.mul_div_right _ (by decide : 0 < 36)]
    rw [hq_div]
    have hqR : (((n - 6 : ℕ) : ℝ)) ^ 2 = 36 * (q : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_sub hn] at hqR
    push_cast at hqR; linarith
  have hrhs : (((d ^ 2 + 6 * d) / 12 : ℕ) : ℝ) = (⌊(d : ℝ) ^ 2 / 12 + (d : ℝ) / 2⌋ : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), hfloor]
  rw [← hlhs, ← hrhs]
  exact_mod_cast Iff.rfl

private lemma boroczkyOrbitsOfSize_finite (n k : ℕ) : (boroczkyOrbitsOfSize n k).Finite := by
  refine ((boroczkyTriplePoints_finite n).image d6ProjOrbit).subset fun O hO ↦ ?_
  rcases mem_boroczkyOrbitsOfSize_iff.mp hO with ⟨P, hP, rfl, -⟩
  exact ⟨P, hP, rfl⟩

/-- **Proposition `prop: smallest inv`**: For $n \ge 6$ with $6 \mid n$, letting
$d = \mathrm{minSkewDegreeParam}(n)$, the ideal $I_n$ contains a nonzero homogeneous
skew-invariant polynomial $H = p \cdot F$ of degree $d + 3$. -/
theorem smallest_skewInvariant_in_boroczkyIdeal {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    ∃ H : CoordRing,
      H ∈ boroczkyIdeal n ∧ H ≠ 0 ∧ H.IsHomogeneous (minSkewDegreeParam n + 3) ∧
        IsSkewInvariant H := by
  classical
  set d : ℕ := minSkewDegreeParam n
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
  have hfin6 := boroczkyOrbitsOfSize_finite n 6
  let I6 : Finset (Set ProjPlane) := hfin6.toFinset
  have hrep : ∀ O : I6, ∃ w : Fin 2 → ℂ,
      affineEmbed w ∈ boroczkyTriplePoints n ∧ O.1 = d6ProjOrbit (affineEmbed w) := fun O ↦ by
    rcases mem_boroczkyOrbitsOfSize_iff.mp (hfin6.mem_toFinset.mp O.2) with ⟨P, hP, hOeq, -⟩
    obtain ⟨w, rfl⟩ := mem_affineChartU2_iff.mp (boroczkyTriplePoints_subset_affineChartU2 n hP)
    exact ⟨w, hP, hOeq⟩
  let wRep : I6 → (Fin 2 → ℂ) := fun O ↦ (hrep O).choose
  have hwRep_orbit : ∀ O : I6, O.1 = d6ProjOrbit (affineEmbed (wRep O)) :=
    fun O ↦ (hrep O).choose_spec.2
  let ev : invariantGrade d →ₗ[ℂ] (I6 → ℂ) :=
    { toFun := fun f O ↦ MvPolynomial.eval ![wRep O 0, wRep O 1, 1] f.1
      map_add' := fun f g ↦ by ext O; simp
      map_smul' := fun c f ↦ by ext O; simp }
  have hfin_pos : 0 < Module.finrank ℂ (invariantGrade d) := by
    rw [finrank_invariantGrade]; omega
  have _ : Module.Finite ℂ (invariantGrade d) := Module.finite_of_finrank_pos hfin_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange_le : Module.finrank ℂ (LinearMap.range ev) ≤ (boroczkyOrbitsOfSize n 6).ncard := by
    calc Module.finrank ℂ (LinearMap.range ev)
        ≤ Module.finrank ℂ (I6 → ℂ) := Submodule.finrank_le (LinearMap.range ev)
      _ = Fintype.card I6 := Module.finrank_pi ℂ
      _ = I6.card := Fintype.card_coe I6
      _ = (boroczkyOrbitsOfSize n 6).ncard := (Set.ncard_eq_toFinset_card _ hfin6).symm
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ev) := by
    have hspec : (boroczkyOrbitsOfSize n 6).ncard < Module.finrank ℂ (invariantGrade d) :=
      minSkewDegreeParam_spec n
    omega
  have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨⟨F, hF_grade⟩, hF_ker, hF_ne_sub⟩ := (Submodule.ne_bot_iff (LinearMap.ker ev)).mp hker_ne
  have hF0 : F ≠ 0 := fun h0 ↦ hF_ne_sub (Subtype.ext h0)
  obtain ⟨hF_inv, hF_hom⟩ := mem_invariantGrade_iff.mp hF_grade
  refine ⟨pPoly * F, ?_, mul_ne_zero pPoly_ne_zero hF0,
    by simpa only [add_comm 3 d] using isHomogeneous_pPoly.mul hF_hom,
    (isSkewInvariant_iff_exists_mul_pPoly _).mpr ⟨F, hF_inv, rfl⟩⟩
  rw [mem_boroczkyIdeal_iff]
  intro P hP
  have hP_U2 : P ∈ affineChartU2 := boroczkyTriplePoints_subset_affineChartU2 n hP
  rcases d6ProjOrbit_ncard_mem (by omega : 3 ≤ n) h3 hP with h1 | h3c | h6c
  · have hP0 : P = affineEmbed 0 := (card_d6ProjOrbit_eq_one_iff hP_U2).mp h1
    have hp_van : vanishesAt P pPoly := by
      rw [hP0, affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ isHomogeneous_pPoly,
        eval_pPoly]
      simp
    exact (mem_pointIdeal_iff P (pPoly * F)).mp
      ((pointIdeal P).mul_mem_right F ((mem_pointIdeal_iff P pPoly).mpr hp_van))
  · have hp_van : vanishesAt P pPoly :=
      orbit_three_subset_vanishing_pPoly hP_U2 h3c P
        (mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one P⟩)
    exact (mem_pointIdeal_iff P (pPoly * F)).mp
      ((pointIdeal P).mul_mem_right F ((mem_pointIdeal_iff P pPoly).mpr hp_van))
  · have hO_mem : d6ProjOrbit P ∈ I6 :=
      hfin6.mem_toFinset.mpr (mem_boroczkyOrbitsOfSize_iff.mpr ⟨P, hP, rfl, h6c⟩)
    let O : I6 := ⟨d6ProjOrbit P, hO_mem⟩
    have hev0 : MvPolynomial.eval ![wRep O 0, wRep O 1, 1] F = 0 :=
      congr_fun (LinearMap.mem_ker.mp hF_ker) O
    have hF_rep : vanishesAt (affineEmbed (wRep O)) F := by
      rw [affineEmbed_def, vanishesAt_mk_iff_of_isHomogeneous _ _ hF_hom]
      exact hev0
    have hP_in_rep : P ∈ d6ProjOrbit (affineEmbed (wRep O)) := by
      rw [← hwRep_orbit O]
      exact mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one P⟩
    have hF_van : vanishesAt P F :=
      (vanishesAt_invariant_iff_forall_orbit hF_inv hF_hom (affineEmbed (wRep O))).mp
        hF_rep P hP_in_rep
    exact (mem_pointIdeal_iff P (pPoly * F)).mp
      ((pointIdeal P).mul_mem_left pPoly ((mem_pointIdeal_iff P F).mpr hF_van))

/-- Upper bound $\alpha(I_n) \le \mathrm{minSkewDegreeParam}(n) + 3$ in $\mathbb{N}_\infty$. -/
theorem boroczkyIdeal_initialDegree_le {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    (boroczkyIdeal n).initialDegree stdGrading ≤ ((minSkewDegreeParam n + 3 : ℕ) : ℕ∞) := by
  obtain ⟨H, hH_mem, hH0, hH_hom, -⟩ := smallest_skewInvariant_in_boroczkyIdeal hn h6
  exact Ideal.initialDegree_le_of_mem hH_mem
    ((MvPolynomial.mem_homogeneousSubmodule _ H).mpr hH_hom) hH0

/-- **Corollary `cor: bounds on In` (real form)**: For $n \ge 12$ with $6 \mid n$,
$n / 3 \le \alpha(I_n) \le \mathrm{minSkewDegreeParam}(n) + 3$. -/
theorem boroczkyIdeal_initialDegree_bounds {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    (n : ℝ) / 3 ≤ (((boroczkyIdeal n).initialDegree stdGrading).toNat : ℝ) ∧
      (((boroczkyIdeal n).initialDegree stdGrading).toNat : ℝ) ≤
        (minSkewDegreeParam n + 3 : ℝ) := by
  constructor
  · rw [← waldschmidtConstant_boroczkyIdeal hn h6]
    exact Ideal.waldschmidtConstant_le_initialDegree (boroczkyIdeal_initialDegree_ne_top n)
  · have hle : ((boroczkyIdeal n).initialDegree stdGrading).toNat ≤ minSkewDegreeParam n + 3 :=
      ENat.toNat_le_of_le_natCast (boroczkyIdeal_initialDegree_le (by omega) h6)
    exact_mod_cast hle

/-- **Corollary `cor: bounds on In` ($\mathbb{N}_\infty$ form)**: For $n \ge 12$ with $6 \mid n$,
$n / 3 \le \alpha(I_n) \le \mathrm{minSkewDegreeParam}(n) + 3$. -/
theorem boroczkyIdeal_initialDegree_bounds_enat {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    ((n / 3 : ℕ) : ℕ∞) ≤ (boroczkyIdeal n).initialDegree stdGrading ∧
      (boroczkyIdeal n).initialDegree stdGrading ≤ ((minSkewDegreeParam n + 3 : ℕ) : ℕ∞) := by
  refine ⟨?_, boroczkyIdeal_initialDegree_le (by omega) h6⟩
  have hlow := (boroczkyIdeal_initialDegree_bounds hn h6).1
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
  have hdivR : ((n / 3 : ℕ) : ℝ) = (n : ℝ) / 3 := by
    rcases h3 with ⟨k, rfl⟩
    simp only [Nat.mul_div_right _ (by decide : 0 < 3), Nat.cast_mul, Nat.cast_ofNat]; ring
  have hnat : n / 3 ≤ ((boroczkyIdeal n).initialDegree stdGrading).toNat := by
    exact_mod_cast hdivR.symm ▸ hlow
  rw [← ENat.natCast_toNat (boroczkyIdeal_initialDegree_ne_top n)]
  exact Nat.cast_le.mpr hnat

/-- For $n = 12$, the minimal skew-invariant parameter is $d = 2$ (yielding $4 \le \alpha(I_{12})
\le 5$). -/
theorem minSkewDegreeParam_twelve : minSkewDegreeParam 12 = 2 := by
  symm
  rw [minSkewDegreeParam_iff (by decide : 6 ≤ 12) (by decide : 6 ∣ 12)]
  refine ⟨by decide, fun d' hd' ↦ ?_⟩
  interval_cases d' <;> decide

/-- Remark (`eq: bnds I12`): The exact initial degree of $I_{12}$ is $\alpha(I_{12}) = 5$. -/
theorem initialDegree_boroczkyIdeal_twelve :
    (boroczkyIdeal 12).initialDegree stdGrading = 5 := by
  refine le_antisymm ?_ ?_
  · have hle := boroczkyIdeal_initialDegree_le (by decide : 6 ≤ 12) (by decide : 6 ∣ 12)
    rw [minSkewDegreeParam_twelve] at hle
    exact hle
  · rw [Ideal.le_initialDegree_iff]
    intro d hd F hF_mem hF_hom
    have hd5 : d < 5 := by exact_mod_cast hd
    have hF_hom' : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF_hom
    by_contra hF0
    have hdvd_refl : ∀ i : Fin 12, i.val ∉ ({2, 6, 10} : Finset ℕ) → boroczkyLine 12 i ∣ F := by
      intro i hi
      have hfin := triplePointsOnLine_finite 12 i
      have hcard : hfin.toFinset.card = 5 := by
        rw [← Set.ncard_eq_toFinset_card _ hfin, card_triplePointsOnLine_twelve i]
        simp [hi]
      refine MvPolynomial.linearForm_dvd_of_mem_symbolicPow
        (isHomogeneous_boroczkyLine 12 i) (boroczkyLine_ne_zero 12 i) hF_hom'
        (S := hfin.toFinset) (v := fun P : ProjPlane ↦ P.rep) (m := fun _ ↦ 1)
        (fun P _ ↦ P.rep_ne_zero)
        (fun P _ Q _ hPQ ↦ projPlane_rep_not_smul hPQ)
        (fun P hP ↦ ?_)
        (fun P hP ↦ ?_)
        (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]; exact hd5)
      · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)).2
        exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep
          (isHomogeneous_boroczkyLine 12 i)).mp ((vanishesAt_def P _).mp hPi)
      · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)).1
        rw [Ideal.symbolicPow_one]
        have hmem := (mem_boroczkyIdeal_iff 12 F).mp hF_mem P hPi
        exact (vanishesAt_def P F).mp hmem
    let R3 : Finset (Fin 12) := {⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩}
    have hR3_dvd : (∏ i ∈ R3, boroczkyLine 12 i) ∣ F :=
      prod_boroczkyLine_dvd_of_forall_dvd fun i hi ↦ by
        simp only [R3, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> exact hdvd_refl _ (by decide)
    have hR3_prod : (∏ i ∈ R3, boroczkyLine 12 i) = (-(1 / 4 : ℂ)) • pPoly := by
      have hprod : (∏ i ∈ R3, boroczkyLine 12 i) =
          boroczkyLine 12 ⟨0, by decide⟩ * boroczkyLine 12 ⟨4, by decide⟩ *
            boroczkyLine 12 ⟨8, by decide⟩ := by
        have h0 : (⟨0, by decide⟩ : Fin 12) ∉
            ({⟨4, by decide⟩, ⟨8, by decide⟩} : Finset (Fin 12)) := by decide
        have h4 : (⟨4, by decide⟩ : Fin 12) ∉ ({⟨8, by decide⟩} : Finset (Fin 12)) := by decide
        simp only [R3, Finset.prod_insert h0, Finset.prod_insert h4, Finset.prod_singleton]
        ring
      rw [hprod]
      simpa using boroczkyLine_refl_prod_eq_pPoly (by decide : 3 ≤ 12) (by decide : 3 ∣ 12)
    have hp_dvd : pPoly ∣ F := by
      obtain ⟨q, hq⟩ := hR3_dvd
      rw [hR3_prod, MvPolynomial.smul_eq_C_mul] at hq
      exact ⟨C (-(1 / 4 : ℂ)) * q, by rw [hq]; ring⟩
    obtain ⟨l, hl⟩ := hp_dvd
    have hl0 : l ≠ 0 := fun h0 ↦ hF0 (by rw [hl, h0, mul_zero])
    have hl_mul := isHomogeneous_of_mul_eq isHomogeneous_pPoly pPoly_ne_zero hF_hom' hl
    have hd3 : 3 ≤ d := hl_mul.1.resolve_left hl0
    have hl_hom : l.IsHomogeneous (d - 3) := hl_mul.2
    have hcard6 : (boroczkyOrbitsOfSize 12 6).ncard = 1 :=
      (card_boroczkyOrbitsOfSize_six_of_six_dvd (by decide : 6 ≤ 12) (by decide : 6 ∣ 12)).1
    have hne6 : (boroczkyOrbitsOfSize 12 6).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hne6 with ⟨O, hO⟩
    rcases mem_boroczkyOrbitsOfSize_iff.mp hO with ⟨P, hP, rfl, h6P⟩
    have hP_U2 : P ∈ affineChartU2 := boroczkyTriplePoints_subset_affineChartU2 12 hP
    have hl_orbit : l ∈ setIdeal (d6ProjOrbit P) := by
      rw [mem_setIdeal_iff]
      intro Q hQ
      obtain ⟨g, rfl⟩ := mem_d6ProjOrbit_iff.mp hQ
      have hQ_tri : d6ProjEquiv g P ∈ boroczkyTriplePoints 12 :=
        d6ProjEquiv_mem_boroczkyTriplePoints (by decide : 3 ≤ 12) (by decide : 3 ∣ 12) g hP
      have hF_Q : pPoly * l ∈ pointIdeal (d6ProjEquiv g P) := by
        rw [← hl, mem_pointIdeal_iff]
        exact (mem_boroczkyIdeal_iff 12 F).mp hF_mem _ hQ_tri
      have hp_not : pPoly ∉ pointIdeal (d6ProjEquiv g P) := by
        rw [mem_pointIdeal_iff]
        exact orbit_six_not_vanishesAt_pPoly hP_U2 h6P _
          (mem_d6ProjOrbit_iff.mpr ⟨g, rfl⟩)
      exact (mem_pointIdeal_iff _ l).mp
        (((instIsPrimePointIdeal _).mem_or_mem hF_Q).resolve_left hp_not)
    rcases (by omega : d = 3 ∨ d = 4) with rfl | rfl
    · have hlC : l = C (l.coeff 0) := eq_C_of_isHomogeneous_zero hl_hom
      have hlP : vanishesAt P l :=
        (mem_setIdeal_iff _ l).mp hl_orbit P (mem_d6ProjOrbit_iff.mpr ⟨1, d6ProjEquiv_one P⟩)
      rw [hlC, vanishesAt_def,
        MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_C _ _),
        eval_C] at hlP
      exact hl0 (by rw [hlC, hlP, map_zero])
    · exact hl0 (no_linearForm_in_orbit_six hP_U2 h6P hl_hom hl_orbit)

/-! ### 5. Uniqueness of the line product in $(I_n^{(3)})_n$ (`thm: prod lines Unique`) -/

/-- Part 1 of `thm: prod lines Unique`: For $n \ge 12$ with $6 \mid n$, the initial degree of the
third symbolic power $I_n^{(3)}$ is exactly $\alpha(I_n^{(3)}) = n$. -/
theorem initialDegree_boroczkyIdeal_minimalSymbolicPow_three {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    ((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading = n := by
  refine le_antisymm ?_ ?_
  · exact Ideal.initialDegree_le_of_mem (boroczkyLineProduct_mem_minimalSymbolicPow_three n)
      ((MvPolynomial.mem_homogeneousSubmodule n _).mpr (isHomogeneous_boroczkyLineProduct n))
      (boroczkyLineProduct_ne_zero n)
  · rw [Ideal.le_initialDegree_iff]
    intro d hd G hG_mem hG_hom
    have hdn : d < n := by exact_mod_cast hd
    by_contra hG0
    have hmul := mul_le_three_mul_deg_of_mem_minimalSymbolicPow hn h6
      ((MvPolynomial.mem_homogeneousSubmodule d G).mp hG_hom) hG0 hG_mem
    omega

/-- Key divisibility step for `thm: prod lines Unique`: for $n \ge 12$ with $6 \mid n$, every
homogeneous polynomial $G \in I_n^{(3)}$ of degree $n$ is divisible by $\prod_{j = 0}^{n - 1} L_j$.
-/
theorem boroczkyLineProduct_dvd_of_mem_minimalSymbolicPow_three {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n)
    {G : CoordRing} (hG_hom : G.IsHomogeneous n)
    (hG_mem : G ∈ (boroczkyIdeal n).minimalSymbolicPow 3) :
    boroczkyLineProduct n ∣ G := by
  rcases eq_or_ne G 0 with rfl | hG0
  · exact dvd_zero _
  · have hcases : n = 12 ∨ 18 ≤ n := by rcases h6 with ⟨k, rfl⟩; omega
    rcases hcases with rfl | hn18
    · let tang : Finset (Fin 12) :=
        Finset.univ.filter fun i : Fin 12 ↦ i.val ∈ ({2, 6, 10} : Finset ℕ)
      let nonTang : Finset (Fin 12) :=
        Finset.univ.filter fun i : Fin 12 ↦ i.val ∉ ({2, 6, 10} : Finset ℕ)
      have hdisj : Disjoint nonTang tang := by decide
      have hunion : nonTang ∪ tang = Finset.univ := by decide
      have hcard_nonTang : nonTang.card = 9 := by decide
      have hprod_split : boroczkyLineProduct 12 =
          (∏ i ∈ nonTang, boroczkyLine 12 i) * (∏ i ∈ tang, boroczkyLine 12 i) := by
        rw [boroczkyLineProduct_def, ← hunion, Finset.prod_union hdisj]
      have hdvd_nonTang : ∀ i ∈ nonTang, boroczkyLine 12 i ∣ G := by
        intro i hi
        have hi_not : i.val ∉ ({2, 6, 10} : Finset ℕ) :=
          (Finset.mem_filter.mp hi).2
        have hfin := triplePointsOnLine_finite 12 i
        have hcard : hfin.toFinset.card = 5 := by
          rw [← Set.ncard_eq_toFinset_card _ hfin, card_triplePointsOnLine_twelve i]
          simp [hi_not]
        refine MvPolynomial.linearForm_dvd_of_mem_symbolicPow
          (isHomogeneous_boroczkyLine 12 i) (boroczkyLine_ne_zero 12 i) hG_hom
          (S := hfin.toFinset) (v := fun P : ProjPlane ↦ P.rep) (m := fun _ ↦ 3)
          (fun P _ ↦ P.rep_ne_zero)
          (fun P _ Q _ hPQ ↦ projPlane_rep_not_smul hPQ)
          (fun P hP ↦ ?_)
          (fun P hP ↦ ?_)
          (by rw [Finset.sum_const, smul_eq_mul, hcard]; decide)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)).2
          exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep
            (isHomogeneous_boroczkyLine 12 i)).mp ((vanishesAt_def P _).mp hPi)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)).1
          have hmem := (mem_boroczkyIdeal_minimalSymbolicPow_iff 12 3 G).mp hG_mem P hPi
          simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using hmem
      obtain ⟨Q, hGQ⟩ := prod_boroczkyLine_dvd_of_forall_dvd hdvd_nonTang
      have hL'_hom : (∏ i ∈ nonTang, boroczkyLine 12 i).IsHomogeneous 9 := by
        simpa [hcard_nonTang] using MvPolynomial.IsHomogeneous.prod nonTang
          (fun i ↦ boroczkyLine 12 i) (fun _ ↦ 1) (fun i _ ↦ isHomogeneous_boroczkyLine 12 i)
      have hL'0 : (∏ i ∈ nonTang, boroczkyLine 12 i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ boroczkyLine_ne_zero 12 i
      have hQ_hom : Q.IsHomogeneous 3 :=
        (isHomogeneous_of_mul_eq hL'_hom hL'0 hG_hom hGQ).2
      have hdvd_tang : ∀ t ∈ tang, boroczkyLine 12 t ∣ Q := by
        intro t ht
        have ht_in : t.val ∈ ({2, 6, 10} : Finset ℕ) := (Finset.mem_filter.mp ht).2
        have hfin := triplePointsOnLine_finite 12 t
        have hcard : hfin.toFinset.card = 4 := by
          rw [← Set.ncard_eq_toFinset_card _ hfin, card_triplePointsOnLine_twelve t]
          simp [ht_in]
        refine MvPolynomial.linearForm_dvd_of_mem_symbolicPow
          (isHomogeneous_boroczkyLine 12 t) (boroczkyLine_ne_zero 12 t) hQ_hom
          (S := hfin.toFinset) (v := fun P : ProjPlane ↦ P.rep) (m := fun _ ↦ 1)
          (fun P _ ↦ P.rep_ne_zero)
          (fun P _ Q _ hPQ ↦ projPlane_rep_not_smul hPQ)
          (fun P hP ↦ ?_)
          (fun P hP ↦ ?_)
          (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]; decide)
        · have hPt := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)).2
          exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep
            (isHomogeneous_boroczkyLine 12 t)).mp ((vanishesAt_def P _).mp hPt)
        · have hPt := mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp hP)
          obtain ⟨w, hw⟩ := mem_affineChartU2_iff.mp
            (boroczkyTriplePoints_subset_affineChartU2 12 hPt.1)
          have hG_ord : (3 : ℕ∞) ≤ (TauCeti.dehomogenize 2 G).orderAt w := by
            have hmem := (mem_boroczkyIdeal_minimalSymbolicPow_iff 12 3 G).mp hG_mem P hPt.1
            rw [← hw] at hmem
            exact (mem_symbolicPow_pointIdeal_affineEmbed_iff hG_hom w 3).mp hmem
          classical
          rw [hGQ, map_mul, MvPolynomial.orderAt_mul,
            orderAt_dehomogenize_prod_boroczkyLine 12 nonTang w] at hG_ord
          have hsum_card :
              (nonTang.filter fun i ↦ vanishesAt (affineEmbed w) (boroczkyLine 12 i)).card +
                (tang.filter fun i ↦ vanishesAt (affineEmbed w) (boroczkyLine 12 i)).card = 3 := by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj), ← Finset.filter_union, hunion]
            have hmult := lineMultiplicity_eq_three_of_mem_boroczkyTriplePoints (hw ▸ hPt.1)
            rw [lineMultiplicity_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at hmult
            have hfeq :
                (Finset.univ.filter fun i : Fin 12 ↦
                  vanishesAt (affineEmbed w) (boroczkyLine 12 i)) =
                (Set.toFinite {i : Fin 12 |
                  vanishesAt (affineEmbed w) (boroczkyLine 12 i)}).toFinset := by
              ext i; simp
            rw [hfeq, hmult]
          have htang_pos :
              1 ≤ (tang.filter fun i ↦ vanishesAt (affineEmbed w) (boroczkyLine 12 i)).card := by
            refine Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hw ▸ hPt.2⟩⟩
          set cNT : ℕ :=
            (nonTang.filter fun i ↦ vanishesAt (affineEmbed w) (boroczkyLine 12 i)).card
          have hcNT_le : cNT ≤ 2 := by omega
          have hQ_ord : (1 : ℕ∞) ≤ (TauCeti.dehomogenize 2 Q).orderAt w := by
            have h3_ge : ((cNT + 1 : ℕ) : ℕ∞) ≤ (3 : ℕ∞) := by
              exact_mod_cast (by omega : cNT + 1 ≤ 3)
            have hle := h3_ge.trans hG_ord
            rw [Nat.cast_add, Nat.cast_one] at hle
            exact (WithTop.add_le_add_iff_left (by simp : (cNT : ℕ∞) ≠ ⊤)).mp hle
          have hQ_sym : Q ∈ (pointIdeal (affineEmbed w)).symbolicPow 1 :=
            (mem_symbolicPow_pointIdeal_affineEmbed_iff hQ_hom w 1).mpr hQ_ord
          rw [hw] at hQ_sym
          simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using hQ_sym
      obtain ⟨R₀, hQR⟩ := prod_boroczkyLine_dvd_of_forall_dvd hdvd_tang
      exact ⟨R₀, by rw [hGQ, hQR, hprod_split]; ring⟩
    · have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) h6
      have heven : Even n := by rcases h6 with ⟨k, rfl⟩; exact ⟨3 * k, by ring⟩
      have h3div : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
      have hdvd_line : ∀ i : Fin n, boroczkyLine n i ∣ G := by
        intro i
        have hfin := triplePointsOnLine_finite n i
        have hcard : n / 3 + 1 ≤ hfin.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact card_triplePointsOnLine_ge_div_three_add_one (by omega : 14 ≤ n) heven i
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
        refine MvPolynomial.linearForm_dvd_of_mem_symbolicPow
          (isHomogeneous_boroczkyLine n i) (boroczkyLine_ne_zero n i) hG_hom
          (S := S) (v := fun P : ProjPlane ↦ P.rep) (m := fun _ ↦ 3)
          (fun P _ ↦ P.rep_ne_zero)
          (fun P _ Q _ hPQ ↦ projPlane_rep_not_smul hPQ)
          (fun P hP ↦ ?_)
          (fun P hP ↦ ?_)
          (by rw [Finset.sum_const, smul_eq_mul, hS_card]; omega)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp (hS_sub hP))).2
          exact (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous P.rep
            (isHomogeneous_boroczkyLine n i)).mp ((vanishesAt_def P _).mp hPi)
        · have hPi := (mem_triplePointsOnLine_iff.mp (hfin.mem_toFinset.mp (hS_sub hP))).1
          have hmem := (mem_boroczkyIdeal_minimalSymbolicPow_iff n 3 G).mp hG_mem P hPi
          simpa only [Ideal.mem_symbolicPow_iff, pointIdeal_def] using hmem
      rw [boroczkyLineProduct_def]
      exact prod_boroczkyLine_dvd_of_forall_dvd fun i _ ↦ hdvd_line i

/-- Every homogeneous polynomial $G \in I_n^{(3)}$ of degree $n$ ($12 \le n$, $6 \mid n$) is a
scalar multiple of $\prod_{j = 0}^{n - 1} L_j$. -/
theorem exists_C_mul_boroczkyLineProduct_of_mem_minimalSymbolicPow_three {n : ℕ} (hn : 12 ≤ n)
    (h6 : 6 ∣ n) {G : CoordRing} (hG_hom : G.IsHomogeneous n)
    (hG_mem : G ∈ (boroczkyIdeal n).minimalSymbolicPow 3) :
    ∃ c : ℂ, G = MvPolynomial.C c * boroczkyLineProduct n := by
  obtain ⟨q, hq⟩ := boroczkyLineProduct_dvd_of_mem_minimalSymbolicPow_three hn h6 hG_hom hG_mem
  have hq_hom := (isHomogeneous_of_mul_eq (isHomogeneous_boroczkyLineProduct n)
    (boroczkyLineProduct_ne_zero n) hG_hom hq).2
  set c : ℂ := q.coeff 0
  have hqC : q = C c := eq_C_of_isHomogeneous_zero (by simpa using hq_hom)
  exact ⟨c, by rw [hq, hqC, mul_comm]⟩

/-- **Proposition `thm: prod lines Unique`**: For any $n \ge 12$ with $6 \mid n$:
1. $\alpha(I_n^{(3)}) = n$;
2. the degree-$n$ graded piece $(I_n^{(3)})_n$ equals
   $\mathrm{Span}_{\mathbb{C}}\{\prod_{j=0}^{n-1} L_j\}$;
3. $\dim_{\mathbb{C}} (I_n^{(3)})_n = 1$;
4. every element of $(I_n^{(3)})_n$ is skew-invariant, i.e., $(I_n^{(3)})_n$ carries the
   alternating-sign representation of $D_6$. -/
theorem boroczkyLineProduct_unique_in_symbolicPow_three {n : ℕ} (hn : 12 ≤ n) (h6 : 6 ∣ n) :
    ((boroczkyIdeal n).minimalSymbolicPow 3).initialDegree stdGrading = n ∧
      (((boroczkyIdeal n).minimalSymbolicPow 3).restrictScalars ℂ ⊓ stdGrading n) =
        Submodule.span ℂ {boroczkyLineProduct n} ∧
      Module.finrank ℂ
          ((((boroczkyIdeal n).minimalSymbolicPow 3).restrictScalars ℂ ⊓ stdGrading n) :
            Submodule ℂ CoordRing) = 1 ∧
      ∀ G ∈ ((boroczkyIdeal n).minimalSymbolicPow 3).restrictScalars ℂ ⊓ stdGrading n,
        IsSkewInvariant G := by
  have hspan :
      (((boroczkyIdeal n).minimalSymbolicPow 3).restrictScalars ℂ ⊓ stdGrading n) =
        Submodule.span ℂ {boroczkyLineProduct n} := by
    refine le_antisymm ?_ ?_
    · intro G hG
      obtain ⟨hG_mem, hG_hom⟩ := hG
      obtain ⟨c, rfl⟩ := exists_C_mul_boroczkyLineProduct_of_mem_minimalSymbolicPow_three hn h6
        ((MvPolynomial.mem_homogeneousSubmodule n G).mp hG_hom) hG_mem
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨boroczkyLineProduct_mem_minimalSymbolicPow_three n,
        (MvPolynomial.mem_homogeneousSubmodule n _).mpr (isHomogeneous_boroczkyLineProduct n)⟩
  refine ⟨initialDegree_boroczkyIdeal_minimalSymbolicPow_three hn h6, hspan, ?_, ?_⟩
  · rw [hspan]
    exact finrank_span_singleton (boroczkyLineProduct_ne_zero n)
  · intro G hG
    rw [hspan, Submodule.mem_span_singleton] at hG
    rcases hG with ⟨c, rfl⟩
    have hskew := isSkewInvariant_boroczkyLineProduct (by omega : 3 ≤ n)
      (dvd_trans (by decide : 3 ∣ 6) h6)
    rw [isSkewInvariant_iff] at hskew ⊢
    intro g
    rw [map_smul, hskew g, smul_comm]

end Papers.arxiv_2510_17029

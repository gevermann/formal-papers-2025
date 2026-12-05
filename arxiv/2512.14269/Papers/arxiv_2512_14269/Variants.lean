module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14269.Defs
public import Papers.arxiv_2512_14269.Delineability
public import Papers.arxiv_2512_14269.LevelwiseSCC
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Approximation Variants (Section 4)

This module formalizes Section 4 (`sec:variants`) of Promies, Nalbach, Ábrahám, and Wagner,
*More is Less: Adding Polynomials for Faster Explanations in NLSAT* (`arXiv:2512.14269`): the
simple linear approach with minimal-bit-size rational selection, the exact and rational Taylor
variants, the piecewise linear interpolation variant, and the *Roots Outside the Cell* transitive
resultant selector.

## Main definitions

* `Papers.arxiv_2512_14269.linearPoly`, `ratBitSize`: the simple linear auxiliary polynomial
  `x_{j+1} - c` (`main.tex:525, 808`) and rational bit-size `⌊log₂|num|⌋ + ⌊log₂ den⌋`
  (`main.tex:812`).
* `Papers.arxiv_2512_14269.taylorApproxReal`, `taylorApproxRat`: exact shifted first-order
  Taylor polynomial (`main.tex:820`) and rational Taylor approximation (`main.tex:833`).
* `Papers.arxiv_2512_14269.pwlPiecePoly`, `pwlRootFn`: piecewise linear boundary polynomials
  `p_*^{(ℓ)}` (`main.tex:852`) and the glued continuous piecewise linear root function
  (`main.tex:851-853`).
* `Papers.arxiv_2512_14269.outsideRootSelector`: sound resultant selector implementing the
  *Roots Outside the Cell* transitive replacement (`main.tex:936-942, 982`).

## Main results

* `Papers.arxiv_2512_14269.polyResultant_linearPoly_left`,
  `Papers.arxiv_2512_14269.degreeOf_polyResultant_linearPoly_le`: linear resultant substitution
  identity and coordinatewise degree bound (`main.tex:526`).
* `Papers.arxiv_2512_14269.exists_rational_between_avoiding_roots`,
  `Papers.arxiv_2512_14269.exists_min_ratBitSize_between`: existence of root-avoiding rationals
  (`main.tex:527`) and minimal-bit-size rationals (`main.tex:812-813`).
* `Papers.arxiv_2512_14269.eval_taylorApproxReal_at_shift`,
  `Papers.arxiv_2512_14269.pderiv_taylorApproxReal_eq`: vanishing and exact gradient matching of
  the shifted Taylor approximation (`main.tex:825`).
* `Papers.arxiv_2512_14269.continuous_pwlRootFn`, `Papers.arxiv_2512_14269.pwlRootFn_apply`:
  continuity and exact support-point interpolation for the piecewise linear variant
  (`main.tex:851-853`).
* `Papers.arxiv_2512_14269.outsideRootSelector_isSound`: soundness of transitive resultant
  replacement via an outside linear separator (`main.tex:936-942`).
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Simple Approach: Linear Polynomials, Substitution Resultants & Bit Size
(`main.tex:525-527, 807-814`) -/

/-- The simple linear auxiliary polynomial `p_* = x_{j+1} - c ∈ ℚ[x₁, …, x_{j+1}]`
(`main.tex:525, 808`). -/
noncomputable def linearPoly {j : ℕ} (c : ℚ) : Poly (j + 1) :=
  MvPolynomial.X (Fin.last j) - MvPolynomial.C c

/-- Univariate view of `linearPoly c`: `X - C (C c)`. -/
theorem toUnivPoly_linearPoly {j : ℕ} (c : ℚ) :
    toUnivPoly j (linearPoly c) = Polynomial.X - Polynomial.C (MvPolynomial.C c) := by
  simp only [linearPoly, map_sub, toUnivPoly_X_last, toUnivPoly_C]

/-- Evaluation of `linearPoly c = x_{j+1} - c` at `r ∈ ℝ^{j+1}`. -/
theorem evalReal_linearPoly {j : ℕ} (c : ℚ) (r : Fin (j + 1) → ℝ) :
    evalReal (linearPoly c) r = r (Fin.last j) - (c : ℝ) := by
  simp only [linearPoly, evalReal_sub, evalReal_X, evalReal_C]

/-- `linearPoly c` has degree `1` in the top variable `x_{j+1}`. -/
@[simp]
theorem degInLast_linearPoly {j : ℕ} (c : ℚ) : degInLast (linearPoly (j := j) c) = 1 := by
  rw [← natDegree_toUnivPoly, toUnivPoly_linearPoly, Polynomial.natDegree_X_sub_C]

private lemma degreeOf_sub_le_aux {i : ℕ} (k : Fin i) (p q : Poly i) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le k p (-q)).trans (max_le_max le_rfl ?_)
  rw [show -q = MvPolynomial.C (-1 : ℚ) * q by simp]
  exact MvPolynomial.degreeOf_C_mul_le q k (-1)

/-- `linearPoly c` has coordinatewise degree `0` in all lower variables `k.castSucc`. -/
@[simp]
theorem degreeOf_linearPoly_castSucc {j : ℕ} (c : ℚ) (k : Fin j) :
    (linearPoly (j := j) c).degreeOf k.castSucc = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le_aux k.castSucc _ _).trans (max_le ?_ (by simp))
  rw [MvPolynomial.degreeOf_X]
  simp [(Fin.castSucc_lt_last k).ne]

/-- `linearPoly c` has coordinatewise degree `≤ 1` in every variable. -/
theorem degreeOf_linearPoly_le {j : ℕ} (c : ℚ) (k : Fin (j + 1)) :
    (linearPoly (j := j) c).degreeOf k ≤ 1 := by
  refine (degreeOf_sub_le_aux k _ _).trans (max_le ?_ (by simp))
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

/-- `linearPoly c` is always top-level (`degInLast = 1 > 0`). -/
theorem isTopLevel_linearPoly {j : ℕ} (c : ℚ) : IsTopLevel (linearPoly (j := j) c) :=
  isTopLevel_iff.mpr (by rw [degInLast_linearPoly]; exact Nat.zero_lt_one)

/-- Over any base point `r ∈ ℝʲ`, the fiber of `linearPoly c` is `X - C (c : ℝ)`. -/
theorem substLower_linearPoly {j : ℕ} (c : ℚ) (r : Fin j → ℝ) :
    substLower (linearPoly c) r = Polynomial.X - Polynomial.C (c : ℝ) := by
  rw [substLower_eq_map, toUnivPoly_linearPoly, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp

/-- Over any base point `r ∈ ℝʲ`, the unique real root of `linearPoly c` is `c`. -/
@[simp]
theorem realRoots_linearPoly {j : ℕ} (c : ℚ) (r : Fin j → ℝ) :
    realRoots (linearPoly c) r = {(c : ℝ)} := by
  ext t
  rw [mem_realRoots_iff_isRoot, substLower_linearPoly, Polynomial.IsRoot, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, Set.mem_singleton_iff]

/-- `linearPoly c` is never nullified over any base point `r ∈ ℝʲ`. -/
theorem not_isNullified_linearPoly {j : ℕ} (c : ℚ) (r : Fin j → ℝ) :
    ¬ IsNullified (linearPoly c) r := by
  intro hnull
  have h1 : (c : ℝ) + 1 ∈ realRoots (linearPoly c) r := by
    rw [isNullified_iff.mp hnull]
    trivial
  rw [realRoots_linearPoly, Set.mem_singleton_iff] at h1
  linarith

/-- `linearPoly c` is delineable over every subset `S ⊆ ℝʲ` (in particular every cell). -/
theorem isDelineableOn_linearPoly {j : ℕ} (c : ℚ) (S : Set (Fin j → ℝ)) :
    IsDelineableOn (linearPoly c) S := by
  rw [isDelineableOn_iff]
  refine ⟨?_, 1, fun _ _ ↦ (c : ℝ), fun _ ↦ 1, fun _ ↦ continuous_const,
    fun _ a b hab ↦ absurd (Subsingleton.elim a b) hab.ne, fun r ↦ ?_, fun l r ↦ ?_⟩
  · intro h0
    have hdeg := degInLast_linearPoly (j := j) c
    rw [h0, ← natDegree_toUnivPoly, map_zero, Polynomial.natDegree_zero] at hdeg
    exact Nat.zero_ne_one hdeg
  · rw [realRoots_linearPoly]
    ext x
    simp
  · rw [substLower_linearPoly]
    exact Polynomial.rootMultiplicity_X_sub_C_self

/-- **Linear resultant substitution identity (left, `main.tex:526`)**: the resultant of
`p_* = x_{j+1} - c` with any `q ∈ ℚ[x₁, …, x_{j+1}]` equals substituting `c` for `x_{j+1}` in `q`.
-/
theorem polyResultant_linearPoly_left {j : ℕ} (c : ℚ) (q : Poly (j + 1)) :
    polyResultant (linearPoly c) q = (toUnivPoly j q).eval (MvPolynomial.C c) := by
  rw [polyResultant_eq_resultant, toUnivPoly_linearPoly, Polynomial.resultant,
    Polynomial.natDegree_X_sub_C]
  exact Polynomial.resultant_X_sub_C_left _ _ (MvPolynomial.C c) le_rfl

/-- **Linear resultant substitution identity (right, `main.tex:526`)**: `res[q, x_{j+1} - c]`
equals `(-1)^{deg_{x_{j+1}}[q]}` times the substitution of `c` for `x_{j+1}` in `q`. -/
theorem polyResultant_linearPoly_right {j : ℕ} (q : Poly (j + 1)) (c : ℚ) :
    polyResultant q (linearPoly c) =
      (-1) ^ degInLast q * (toUnivPoly j q).eval (MvPolynomial.C c) := by
  rw [polyResultant_eq_resultant, toUnivPoly_linearPoly, Polynomial.resultant,
    Polynomial.natDegree_X_sub_C, ← natDegree_toUnivPoly]
  exact Polynomial.resultant_X_sub_C_right _ _ (MvPolynomial.C c) le_rfl

/-- Evaluating `res_{x_{j+1}}[x_{j+1} - c, q]` at `r ∈ ℝʲ` equals `q(r, c)` (`main.tex:526`). -/
theorem evalReal_polyResultant_linearPoly_left {j : ℕ} (c : ℚ) (q : Poly (j + 1))
    (r : Fin j → ℝ) :
    evalReal (polyResultant (linearPoly c) q) r = evalReal q (Fin.snoc r (c : ℝ)) := by
  rw [polyResultant_linearPoly_left, ← eval_substLower, substLower_eq_map]
  have hev := Polynomial.hom_eval₂ (toUnivPoly j q) (RingHom.id (Poly j))
    (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r) (MvPolynomial.C c)
  rw [RingHom.comp_id] at hev
  rw [evalReal_eq_eval₂]
  change (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) r) ((toUnivPoly j q).eval (MvPolynomial.C c)) = _
  rw [Polynomial.eval, hev, Polynomial.eval_map]
  simp

/-- **Linear resultant degree bound (`main.tex:526`)**: the coordinatewise degree of
`res_{x_{j+1}}[x_{j+1} - c, q]` in every lower variable `x_k` is bounded by `deg_{x_k}[q]`. -/
theorem degreeOf_polyResultant_linearPoly_le {j : ℕ} (c : ℚ) (q : Poly (j + 1)) (k : Fin j) :
    (polyResultant (linearPoly c) q).degreeOf k ≤ q.degreeOf k.castSucc := by
  have h := degreeOf_polyResultant_le (linearPoly c) q k
  rw [degInLast_linearPoly, degreeOf_linearPoly_castSucc, one_mul, zero_mul, add_zero] at h
  exact h

/-- **Root-avoiding rational choice (`main.tex:527`)**: for any finite set `P` of polynomials
non-nullified over `r ∈ ℝʲ` and any nonempty open interval `(a, b)`, there exists `c ∈ ℚ ∩ (a, b)`
not equal to any root of any `p ∈ P` over `r`, so `res_{x_{j+1}}[x_{j+1} - c, p](r) ≠ 0` for all
`p ∈ P`. -/
theorem exists_rational_between_avoiding_roots {j : ℕ} (P : Finset (Poly (j + 1)))
    (r : Fin j → ℝ) (hnn : ∀ p ∈ P, ¬ IsNullified p r) {a b : ℝ} (hab : a < b) :
    ∃ c : ℚ, a < (c : ℝ) ∧ (c : ℝ) < b ∧
      ∀ p ∈ P, evalReal (polyResultant (linearPoly c) p) r ≠ 0 := by
  let U : Set ℝ := ⋃ p ∈ P, realRoots p r
  have hU_fin : U.Finite := by
    refine P.finite_toSet.biUnion fun p hp ↦ ?_
    have hne : substLower p r ≠ 0 := (isNullified_iff_substLower_eq_zero p r).not.mp (hnn p hp)
    refine ((substLower p r).roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    rw [mem_realRoots_iff_isRoot] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hx
  -- Construct an infinite strictly decreasing sequence of rationals inside `(a, b)`
  let step : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b} → {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b} :=
    fun ⟨q, hqa, hqb⟩ ↦
      let h := exists_rat_btwn hqa
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.trans hqb⟩
  have hstep_lt : ∀ x, ((step x).1 : ℝ) < (x.1 : ℝ) := fun ⟨q, hqa, _⟩ ↦
    (Classical.choose_spec (exists_rat_btwn hqa)).2
  let x0 : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b} :=
    let h := exists_rat_btwn hab
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  let f : ℕ → {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b} := fun k ↦ step^[k] x0
  have hf_anti : StrictAnti (fun k ↦ ((f k).1 : ℝ)) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      simpa [f, Function.iterate_succ_apply'] using hstep_lt (f k)
  have hrange_inf : (Set.range (fun k ↦ ((f k).1 : ℝ))).Infinite :=
    Set.infinite_range_of_injective hf_anti.injective
  have hnot_sub : ¬ (Set.range (fun k ↦ ((f k).1 : ℝ)) ⊆ U) :=
    fun hsub ↦ hrange_inf (hU_fin.subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨k, rfl⟩, hkU⟩ := hnot_sub
  refine ⟨(f k).1, (f k).2.1, (f k).2.2, fun p hp hres0 ↦ hkU ?_⟩
  rw [evalReal_polyResultant_linearPoly_left] at hres0
  refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower]
  exact hres0

/-- Bit-size measure `⌊log₂ |num|⌋ + ⌊log₂ den⌋` of a rational number `q = num / den`
(`main.tex:812`). -/
def ratBitSize (q : ℚ) : ℕ :=
  Nat.log 2 q.num.natAbs + Nat.log 2 q.den

/-- **Minimal-bit-size rational selection (`main.tex:812-813`)**: every nonempty open interval
`(a, b) ⊆ ℝ` contains a rational `c ∈ (a, b)` minimizing `ratBitSize` (as selected by the
Stern–Brocot search). -/
theorem exists_min_ratBitSize_between {a b : ℝ} (hab : a < b) :
    ∃ c : ℚ, a < (c : ℝ) ∧ (c : ℝ) < b ∧
      ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < b → ratBitSize c ≤ ratBitSize q := by
  classical
  have hex : ∃ n : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ ratBitSize q = n := by
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    exact ⟨ratBitSize q, q, hqa, hqb, rfl⟩
  let nMin := Nat.find hex
  obtain ⟨c, hca, hcb, hcsize⟩ := Nat.find_spec hex
  refine ⟨c, hca, hcb, fun q hqa hqb ↦ ?_⟩
  rw [hcsize]
  exact Nat.find_min' hex ⟨q, hqa, hqb, rfl⟩

/-! ### Taylor Variant (`main.tex:817-837`) -/

/-- Exact shifted first-order Taylor polynomial (`main.tex:820`):
`p_* = (∂p/∂x_{j+1})(r) · (x_{j+1} - c) + ∑_{k < j} (∂p/∂x_k)(r) · (x_k - r_k)`. -/
noncomputable def taylorApproxReal {j : ℕ} (p : Poly (j + 1)) (r : Fin (j + 1) → ℝ) (c : ℝ) :
    MvPolynomial (Fin (j + 1)) ℝ :=
  MvPolynomial.C (MvPolynomial.eval r (MvPolynomial.pderiv (Fin.last j) (polyToReal p))) *
      (MvPolynomial.X (Fin.last j) - MvPolynomial.C c) +
    ∑ k : Fin j,
      MvPolynomial.C (MvPolynomial.eval r (MvPolynomial.pderiv k.castSucc (polyToReal p))) *
        (MvPolynomial.X k.castSucc - MvPolynomial.C (r k.castSucc))

/-- Vanishing at the shifted root `(r_{[j]}, c)` (`main.tex:825`):
`p_*(r_{[j]}, c) = 0`. -/
theorem eval_taylorApproxReal_at_shift {j : ℕ} (p : Poly (j + 1)) (r : Fin (j + 1) → ℝ) (c : ℝ) :
    MvPolynomial.eval (Fin.snoc (Fin.init r) c) (taylorApproxReal p r c) = 0 := by
  simp only [taylorApproxReal, map_add, map_mul, map_sub, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Fin.snoc_last, sub_self, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.init_def, sub_self, mul_zero]

/-- Exact gradient match at `(r_{[j]}, c)` (`main.tex:825`):
`(∂p_*/∂x_k)(r_{[j]}, c) = (∂p/∂x_k)(r)` for every `k : Fin (j + 1)`. -/
theorem pderiv_taylorApproxReal_eq {j : ℕ} (p : Poly (j + 1)) (r : Fin (j + 1) → ℝ) (c : ℝ)
    (k : Fin (j + 1)) :
    MvPolynomial.eval (Fin.snoc (Fin.init r) c)
        (MvPolynomial.pderiv k (taylorApproxReal p r c)) =
      MvPolynomial.eval r (MvPolynomial.pderiv k (polyToReal p)) := by
  have hpd_lin : ∀ (k' : Fin (j + 1)) (a : ℝ) (m : Fin (j + 1)) (b : ℝ),
      MvPolynomial.pderiv k' (MvPolynomial.C a * (MvPolynomial.X m - MvPolynomial.C b)) =
        if m = k' then MvPolynomial.C a else 0 := by
    intro k' a m b
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, map_sub,
      MvPolynomial.pderiv_C, sub_zero, smul_eq_mul]
    by_cases hmk : m = k'
    · subst hmk
      simp
    · rw [MvPolynomial.pderiv_X_of_ne hmk, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hmk]
  unfold taylorApproxReal
  rw [map_add, map_sum, hpd_lin]
  refine Fin.lastCases ?_ ?_ k
  · simp only [↓reduceIte, map_add, MvPolynomial.eval_C, map_sum]
    have hsum0 : ∑ m : Fin j, MvPolynomial.eval (Fin.snoc (Fin.init r) c)
        (MvPolynomial.pderiv (Fin.last j)
          (MvPolynomial.C (MvPolynomial.eval r (MvPolynomial.pderiv m.castSucc (polyToReal p))) *
            (MvPolynomial.X m.castSucc - MvPolynomial.C (r m.castSucc)))) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hpd_lin, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_lt_last m).ne), map_zero]
    rw [hsum0, add_zero]
  · intro i
    have hne : Fin.last j ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, map_sum]
    have hterm : ∀ m : Fin j,
        MvPolynomial.eval (Fin.snoc (Fin.init r) c)
          (MvPolynomial.pderiv i.castSucc
            (MvPolynomial.C (MvPolynomial.eval r (MvPolynomial.pderiv m.castSucc (polyToReal p))) *
              (MvPolynomial.X m.castSucc - MvPolynomial.C (r m.castSucc)))) =
          if m = i then MvPolynomial.eval r (MvPolynomial.pderiv i.castSucc (polyToReal p))
          else 0 := fun m ↦ by
      rw [hpd_lin]
      by_cases hmi : m = i
      · subst hmi; simp
      · have hne' : m.castSucc ≠ i.castSucc := fun h ↦ hmi (Fin.castSucc_inj.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmi), map_zero]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
    simp

/-- Rational Taylor approximation (`main.tex:833`): uses rational gradient approximations `g_k ∈ ℚ`
and omits summands where the base sample coordinate `s_k` is irrational (`sRat k = none`). -/
noncomputable def taylorApproxRat {j : ℕ} (sRat : Fin j → Option ℚ) (g : Fin (j + 1) → ℚ)
    (c : ℚ) : Poly (j + 1) :=
  MvPolynomial.C (g (Fin.last j)) * (MvPolynomial.X (Fin.last j) - MvPolynomial.C c) +
    ∑ k : Fin j,
      match sRat k with
      | some q => MvPolynomial.C (g k.castSucc) * (MvPolynomial.X k.castSucc - MvPolynomial.C q)
      | none => 0

/-- When `r ∈ ℝʲ` matches every rational coordinate recorded in `sRat`, `taylorApproxRat` vanishes
at `(r, c)` (`main.tex:833`). -/
theorem evalReal_taylorApproxRat_eq_zero {j : ℕ} (sRat : Fin j → Option ℚ)
    (g : Fin (j + 1) → ℚ) (c : ℚ) (r : Fin j → ℝ)
    (hmatch : ∀ k q, sRat k = some q → r k = (q : ℝ)) :
    evalReal (taylorApproxRat sRat g c) (Fin.snoc r (c : ℝ)) = 0 := by
  simp only [taylorApproxRat, evalReal_add, evalReal_mul, evalReal_sub, evalReal_C, evalReal_X,
    evalReal_sum, Fin.snoc_last, sub_self, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases hk : sRat k with
  | none => simp
  | some q =>
    simp only [evalReal_mul, evalReal_sub, evalReal_C, evalReal_X, Fin.snoc_castSucc,
      hmatch k q hk, sub_self, mul_zero]

/-- Whenever `g (Fin.last j) ≠ 0`, `taylorApproxRat` has degree `1` in `x_{j+1}` and is
non-nullified over every `r ∈ ℝʲ` (`main.tex:833`). -/
theorem degInLast_taylorApproxRat {j : ℕ} (sRat : Fin j → Option ℚ) (g : Fin (j + 1) → ℚ)
    (c : ℚ) (hg : g (Fin.last j) ≠ 0) :
    degInLast (taylorApproxRat sRat g c) = 1 := by
  let tail : Poly j := ∑ k : Fin j,
    match sRat k with
    | some q => MvPolynomial.C (g k.castSucc) * (MvPolynomial.X k - MvPolynomial.C q)
    | none => 0
  have h1 : toUnivPoly j (taylorApproxRat sRat g c) =
      Polynomial.C (MvPolynomial.C (g (Fin.last j))) *
        (Polynomial.X + Polynomial.C (MvPolynomial.C (-c) +
          MvPolynomial.C (g (Fin.last j))⁻¹ * tail)) := by
    have htail : toUnivPoly j (∑ k : Fin j,
        match sRat k with
        | some q => MvPolynomial.C (g k.castSucc) * (MvPolynomial.X k.castSucc - MvPolynomial.C q)
        | none => 0) = Polynomial.C tail := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases sRat k with
      | none => simp
      | some q =>
        simp only [map_mul, map_sub, toUnivPoly_C, toUnivPoly_X_castSucc]
    unfold taylorApproxRat
    rw [map_add, map_mul, map_sub, toUnivPoly_C, toUnivPoly_C, toUnivPoly_X_last, htail]
    rw [mul_add, ← Polynomial.C_mul]
    have hcoeff : MvPolynomial.C (g (Fin.last j)) *
        (MvPolynomial.C (-c) + MvPolynomial.C (g (Fin.last j))⁻¹ * tail) =
        -(MvPolynomial.C (g (Fin.last j)) * MvPolynomial.C c) + tail := by
      have hinv : (MvPolynomial.C (g (Fin.last j)) : Poly j) *
          MvPolynomial.C (g (Fin.last j))⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hg, map_one]
      calc MvPolynomial.C (g (Fin.last j)) *
              (MvPolynomial.C (-c) + MvPolynomial.C (g (Fin.last j))⁻¹ * tail)
          = MvPolynomial.C (g (Fin.last j)) * MvPolynomial.C (-c) +
              (MvPolynomial.C (g (Fin.last j)) * MvPolynomial.C (g (Fin.last j))⁻¹) * tail := by
              ring
        _ = -(MvPolynomial.C (g (Fin.last j)) * MvPolynomial.C c) + tail := by
              rw [hinv, one_mul, map_neg]; ring
    rw [hcoeff]
    simp only [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul]
    ring
  have hne : (MvPolynomial.C (g (Fin.last j)) : Poly j) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval₂ (RingHom.id ℚ) (fun _ ↦ 0)) h0
    simp [hg] at this
  rw [← natDegree_toUnivPoly, h1, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X_add_C]

/-- Every coordinatewise degree of `taylorApproxRat` is at most `1` (so it satisfies the linear
auxiliary-polynomial condition of `terminates_of_dynamicLinearCriteria`, `main.tex:798, 833`). -/
theorem degreeOf_taylorApproxRat_le {j : ℕ} (sRat : Fin j → Option ℚ) (g : Fin (j + 1) → ℚ)
    (c : ℚ) (k : Fin (j + 1)) :
    (taylorApproxRat sRat g c).degreeOf k ≤ 1 := by
  refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact degreeOf_linearPoly_le c k
  · refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    cases sRat m with
    | none => simp
    | some q =>
      refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
      rw [MvPolynomial.degreeOf_C, zero_add]
      refine (degreeOf_sub_le_aux k _ _).trans (max_le ?_ (by simp))
      rw [MvPolynomial.degreeOf_X]
      split_ifs <;> omega

/-- Partial derivatives of `taylorApproxRat` match `g` on `x_{j+1}` and on all rational coordinates
`sRat k = some q` (`main.tex:833`). -/
theorem pderiv_taylorApproxRat_last {j : ℕ} (sRat : Fin j → Option ℚ) (g : Fin (j + 1) → ℚ)
    (c : ℚ) :
    MvPolynomial.pderiv (Fin.last j) (taylorApproxRat sRat g c) =
      MvPolynomial.C (g (Fin.last j)) := by
  unfold taylorApproxRat
  rw [map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, map_sub,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C, sub_zero, smul_eq_mul, mul_one, map_sum]
  have hsum : ∑ k : Fin j, MvPolynomial.pderiv (Fin.last j)
      (match sRat k with
        | some q => MvPolynomial.C (g k.castSucc) * (MvPolynomial.X k.castSucc - MvPolynomial.C q)
        | none => 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases sRat k with
    | none => simp
    | some q =>
      rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, map_sub,
        MvPolynomial.pderiv_X_of_ne (Fin.castSucc_lt_last k).ne, MvPolynomial.pderiv_C, sub_zero,
        smul_zero]
  rw [hsum, add_zero]

/-! ### Piecewise Linear Variant (`main.tex:838-862`) -/

/-- A single linear boundary piece connecting `(u, d₀, d'₀)` and `(u, d₁, d'₁)` (`main.tex:852`):
`p_*^{(ℓ)} = (d₁ - d₀)(x_{j+2} - d'₀) - (d'₁ - d'₀)(x_{j+1} - d₀)`. -/
noncomputable def pwlPiecePoly {j : ℕ} (d₀ d₁ d'₀ d'₁ : ℚ) : Poly (j + 2) :=
  MvPolynomial.C (d₁ - d₀) * (MvPolynomial.X (Fin.last (j + 1)) - MvPolynomial.C d'₀) -
    MvPolynomial.C (d'₁ - d'₀) * (MvPolynomial.X (Fin.last j).castSucc - MvPolynomial.C d₀)

/-- Left-endpoint interpolation: `p_*^{(ℓ)}(u, d₀, d'₀) = 0` (`main.tex:851-852`). -/
theorem evalReal_pwlPiecePoly_left {j : ℕ} (d₀ d₁ d'₀ d'₁ : ℚ) (u : Fin j → ℝ) :
    evalReal (pwlPiecePoly d₀ d₁ d'₀ d'₁) (Fin.snoc (Fin.snoc u (d₀ : ℝ)) (d'₀ : ℝ)) = 0 := by
  simp only [pwlPiecePoly, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X, Fin.snoc_last,
    Fin.snoc_castSucc, sub_self, mul_zero]

/-- Right-endpoint interpolation: `p_*^{(ℓ)}(u, d₁, d'₁) = 0` (`main.tex:851-852`). -/
theorem evalReal_pwlPiecePoly_right {j : ℕ} (d₀ d₁ d'₀ d'₁ : ℚ) (u : Fin j → ℝ) :
    evalReal (pwlPiecePoly d₀ d₁ d'₀ d'₁) (Fin.snoc (Fin.snoc u (d₁ : ℝ)) (d'₁ : ℝ)) = 0 := by
  simp only [pwlPiecePoly, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X, Fin.snoc_last,
    Fin.snoc_castSucc]
  push_cast
  ring

/-- Affine value on a single segment `[d₀, d₁]` connecting `(d₀, d'₀)` to `(d₁, d'₁)`. -/
noncomputable def pwlSegVal (d₀ d₁ d'₀ d'₁ : ℚ) (x : ℝ) : ℝ :=
  (d'₀ : ℝ) + ((d'₁ - d'₀ : ℝ) / (d₁ - d₀ : ℝ)) * (x - (d₀ : ℝ))

/-- Exact root of `pwlPiecePoly d₀ d₁ d'₀ d'₁` over `(u, x)` when `d₀ ≠ d₁` (`main.tex:852`). -/
theorem realRoots_pwlPiecePoly {j : ℕ} {d₀ d₁ : ℚ} (hd : d₀ ≠ d₁) (d'₀ d'₁ : ℚ)
    (u : Fin j → ℝ) (x : ℝ) :
    realRoots (pwlPiecePoly d₀ d₁ d'₀ d'₁) (Fin.snoc u x) = {pwlSegVal d₀ d₁ d'₀ d'₁ x} := by
  have hne : (d₁ : ℝ) - (d₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.symm)
  ext t
  rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower, Set.mem_singleton_iff]
  simp only [pwlPiecePoly, pwlSegVal, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X,
    Fin.snoc_last, Fin.snoc_castSucc]
  push_cast
  constructor
  · intro h
    have hmul : ((d₁ : ℝ) - (d₀ : ℝ)) * (t - (d'₀ : ℝ)) =
        ((d'₁ : ℝ) - (d'₀ : ℝ)) * (x - (d₀ : ℝ)) := by linarith
    have hdiv : t - (d'₀ : ℝ) =
        (((d'₁ : ℝ) - (d'₀ : ℝ)) / ((d₁ : ℝ) - (d₀ : ℝ))) * (x - (d₀ : ℝ)) := by
      field_simp [hne]
      linarith
    linarith
  · rintro rfl
    field_simp [hne]
    ring

/-- Every coordinatewise degree of `pwlPiecePoly` is at most `1`. -/
theorem degreeOf_pwlPiecePoly_le {j : ℕ} (d₀ d₁ d'₀ d'₁ : ℚ) (k : Fin (j + 2)) :
    (pwlPiecePoly (j := j) d₀ d₁ d'₀ d'₁).degreeOf k ≤ 1 := by
  refine (degreeOf_sub_le_aux k _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    exact degreeOf_linearPoly_le d'₀ k
  · refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (degreeOf_sub_le_aux k _ _).trans (max_le ?_ (by simp))
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> omega

/-- Glued piecewise linear root function over `m + 2` support points `d 0 < … < d (m + 1)` with
under-approximated values `d' 0, …, d' (m + 1)` (`main.tex:851-853`). -/
noncomputable def pwlRootFn : {m : ℕ} → (Fin (m + 2) → ℚ) → (Fin (m + 2) → ℚ) → ℝ → ℝ
  | 0, d, d', x => pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x
  | _ + 1, d, d', x =>
      if x ≤ (d 1 : ℝ) then pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x
      else pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ) x

private lemma pwlSegVal_left (d₀ d₁ d'₀ d'₁ : ℚ) :
    pwlSegVal d₀ d₁ d'₀ d'₁ (d₀ : ℝ) = (d'₀ : ℝ) := by
  simp [pwlSegVal]

private lemma pwlSegVal_right {d₀ d₁ : ℚ} (hd : d₀ ≠ d₁) (d'₀ d'₁ : ℚ) :
    pwlSegVal d₀ d₁ d'₀ d'₁ (d₁ : ℝ) = (d'₁ : ℝ) := by
  have hne : (d₁ : ℝ) - (d₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.symm)
  simp only [pwlSegVal]
  field_simp [hne]
  ring

/-- Exact support-point interpolation (`main.tex:851`): for strictly increasing support points
`d 0 < … < d (m + 1)`, `pwlRootFn d d' (d ℓ) = d' ℓ` for every `ℓ`. -/
theorem pwlRootFn_apply :
    ∀ {m : ℕ} (d d' : Fin (m + 2) → ℚ), StrictMono d →
      ∀ ℓ : Fin (m + 2), pwlRootFn d d' (d ℓ : ℝ) = (d' ℓ : ℝ)
  | 0, d, d', hd, ℓ => by
    fin_cases ℓ
    · exact pwlSegVal_left _ _ _ _
    · exact pwlSegVal_right (hd (by decide : (0 : Fin 2) < 1)).ne _ _
  | m + 1, d, d', hd, ℓ => by
    have h01 : (0 : Fin (m + 3)) < 1 := show (0 : Fin (m + 3)).val < (1 : Fin (m + 3)).val by simp
    refine Fin.cases ?_ ?_ ℓ
    · conv_lhs => unfold pwlRootFn
      have hle : (d 0 : ℝ) ≤ (d 1 : ℝ) := by exact_mod_cast (hd h01).le
      simp only [hle, ↓reduceIte]
      exact pwlSegVal_left _ _ _ _
    · intro k
      refine Fin.cases ?_ ?_ k
      · conv_lhs => unfold pwlRootFn
        have h1eq : (0 : Fin (m + 2)).succ = (1 : Fin (m + 3)) := rfl
        rw [h1eq]
        simp only [le_refl, ↓reduceIte]
        exact pwlSegVal_right (hd h01).ne _ _
      · intro r
        conv_lhs => unfold pwlRootFn
        have hlt : (d 1 : ℝ) < (d r.succ.succ : ℝ) := by
          have h1 : (1 : Fin (m + 3)) < r.succ.succ := by
            change 1 < r.val + 1 + 1; omega
          exact_mod_cast hd h1
        have hnot : ¬ (d r.succ.succ : ℝ) ≤ (d 1 : ℝ) := not_le.mpr hlt
        simp only [hnot, ↓reduceIte]
        have hd' : StrictMono (fun i : Fin (m + 2) ↦ d i.succ) :=
          fun a b hab ↦ hd (Fin.succ_lt_succ_iff.mpr hab)
        exact pwlRootFn_apply (fun i ↦ d i.succ) (fun i ↦ d' i.succ) hd' r.succ

/-- Continuity of the glued piecewise linear root function (`main.tex:851-853`). -/
theorem continuous_pwlRootFn :
    ∀ {m : ℕ} (d d' : Fin (m + 2) → ℚ), StrictMono d → Continuous (pwlRootFn d d')
  | 0, d, d', _ => by
    change Continuous (fun x ↦ pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x)
    unfold pwlSegVal
    fun_prop
  | m + 1, d, d', hd => by
    have h01 : (0 : Fin (m + 3)) < 1 := show (0 : Fin (m + 3)).val < (1 : Fin (m + 3)).val by simp
    change Continuous (fun x ↦ if x ≤ (d 1 : ℝ) then pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x
      else pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ) x)
    have hd' : StrictMono (fun i : Fin (m + 2) ↦ d i.succ) :=
      fun a b hab ↦ hd (Fin.succ_lt_succ_iff.mpr hab)
    have hcont1 : Continuous (pwlSegVal (d 0) (d 1) (d' 0) (d' 1)) := by
      unfold pwlSegVal; fun_prop
    have hcont2 : Continuous (pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ)) :=
      continuous_pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ) hd'
    refine Continuous.if_le hcont1 hcont2 continuous_id continuous_const fun x hx ↦ ?_
    rw [hx, pwlSegVal_right (hd h01).ne]
    exact (pwlRootFn_apply (fun i ↦ d i.succ) (fun i ↦ d' i.succ) hd' 0).symm

/-- On every segment `[d ℓ, d (ℓ + 1)]`, the glued function `pwlRootFn` is a root of the
corresponding linear piece polynomial `pwlPiecePoly` (`main.tex:852-853`). -/
theorem evalReal_pwlPiecePoly_pwlRootFn {j : ℕ} :
    ∀ {m : ℕ} (d d' : Fin (m + 2) → ℚ), StrictMono d →
      ∀ (ℓ : Fin (m + 1)) (u : Fin j → ℝ) (x : ℝ),
        (d ℓ.castSucc : ℝ) ≤ x → x ≤ (d ℓ.succ : ℝ) →
        evalReal (pwlPiecePoly (d ℓ.castSucc) (d ℓ.succ) (d' ℓ.castSucc) (d' ℓ.succ))
          (Fin.snoc (Fin.snoc u x) (pwlRootFn d d' x)) = 0
  | 0, d, d', hd, ℓ, u, x, _, _ => by
    fin_cases ℓ
    have hmem : pwlRootFn d d' x ∈ realRoots (pwlPiecePoly (d 0) (d 1) (d' 0) (d' 1))
        (Fin.snoc u x) := by
      rw [realRoots_pwlPiecePoly (hd (by decide : (0 : Fin 2) < 1)).ne]
      rfl
    exact (eval_substLower _ _ _).symm.trans ((mem_realRoots_iff_isRoot _ _ _).mp hmem)
  | m + 1, d, d', hd, ℓ, u, x, hlo, hhi => by
    have h01 : (0 : Fin (m + 3)) < 1 := show (0 : Fin (m + 3)).val < (1 : Fin (m + 3)).val by simp
    refine Fin.cases ?_ ?_ ℓ hlo hhi
    · intro _ hhi
      have heq : pwlRootFn d d' x = pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x := by
        conv_lhs => unfold pwlRootFn
        have hhi' : x ≤ (d 1 : ℝ) := hhi
        simp only [hhi', ↓reduceIte]
      rw [heq]
      have hmem : pwlSegVal (d 0) (d 1) (d' 0) (d' 1) x ∈
          realRoots (pwlPiecePoly (d 0) (d 1) (d' 0) (d' 1)) (Fin.snoc u x) := by
        rw [realRoots_pwlPiecePoly (hd h01).ne]
        rfl
      exact (eval_substLower _ _ _).symm.trans ((mem_realRoots_iff_isRoot _ _ _).mp hmem)
    · intro k hlo hhi
      have hd' : StrictMono (fun i : Fin (m + 2) ↦ d i.succ) :=
        fun a b hab ↦ hd (Fin.succ_lt_succ_iff.mpr hab)
      have h1_le : (d 1 : ℝ) ≤ (d k.succ.castSucc : ℝ) := by
        have hle : (1 : Fin (m + 3)) ≤ k.succ.castSucc := by
          change 1 ≤ k.val + 1; omega
        exact_mod_cast hd.monotone hle
      have heq : pwlRootFn d d' x =
          pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ) x := by
        conv_lhs => unfold pwlRootFn
        split_ifs with hle
        · have hx1 : x = (d 1 : ℝ) := le_antisymm hle (h1_le.trans hlo)
          rw [hx1, pwlSegVal_right (hd h01).ne]
          exact (pwlRootFn_apply (fun i ↦ d i.succ) (fun i ↦ d' i.succ) hd' 0).symm
        · rfl
      rw [heq]
      exact evalReal_pwlPiecePoly_pwlRootFn (fun i ↦ d i.succ) (fun i ↦ d' i.succ) hd' k u x
        hlo hhi

/-! ### Roots Outside the Cell: Transitive Resultant Replacement (`main.tex:936-942, 982`) -/

private noncomputable def rootValOf {j : ℕ} (r : Fin j → ℝ) (ξ : IndexedRootExpr j) : ℝ :=
  (ξ.eval r).getD 0

private lemma eval_eq_some_rootValOf {j : ℕ} {B : Finset (Poly (j + 1))} {r : Fin j → ℝ}
    {ξ : IndexedRootExpr j} (hξ : ξ ∈ irExp B r) :
    ξ.eval r = some (rootValOf r ξ) := by
  have hne := (mem_irExp_iff.mp hξ).2
  cases h : ξ.eval r with
  | none => exact absurd h hne
  | some v => simp [rootValOf, h]

/-- Transitive resultant replacement for an outside linear separator (`main.tex:936-942, 982`):
given a base selector `sel`, whenever `sel` would select a pair `(ξ₁, ξ₂)` of two non-linear
polynomials (`1 < degInLast`) with `ξ₁(r) < ξ₂(r)` and `irExp B r` contains a linear root
`ξ_*` (`degInLast ξ_*.poly = 1`) strictly separating them (`ξ₁(r) < ξ_*(r) < ξ₂(r)`),
`outsideRootSelector sel` replaces the single expensive pair `(ξ₁, ξ₂)` by the two cheap linear
pairs `(ξ₁, ξ_*)` and `(ξ_*, ξ₂)`. -/
noncomputable def outsideRootPairs (sel : ResultantSelector) {j : ℕ}
    (B : Finset (Poly (j + 1))) (r : Fin j → ℝ) (I : SymbolicInterval j) :
    Finset (IndexedRootExpr j × IndexedRootExpr j) := by
  classical
  let R := irExp B r
  exact (sel.pairs B r I).biUnion fun e ↦
    let lo := if rootValOf r e.1 ≤ rootValOf r e.2 then e.1 else e.2
    let hi := if rootValOf r e.1 ≤ rootValOf r e.2 then e.2 else e.1
    if hsep : 1 < degInLast lo.poly ∧ 1 < degInLast hi.poly ∧
        ∃ ξ ∈ R, degInLast ξ.poly = 1 ∧
          rootValOf r lo < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r hi then
      let ξ := Classical.choose hsep.2.2
      {(lo, ξ), (ξ, hi)}
    else
      {e}

/-- Sound resultant selector implementing *Roots Outside the Cell* (`main.tex:936-942, 982`). -/
noncomputable def outsideRootSelector (sel : ResultantSelector) : ResultantSelector where
  pairs := @outsideRootPairs sel

/-- **Soundness of Roots Outside the Cell (`main.tex:937-939`)**: replacing any direct resultant
between two nonlinear roots by two resultants through an intermediate linear separator preserves
`ResultantSelector.IsSound`, hence `levelwiseSCC (outsideRootSelector sel)` and
`apxSCC (outsideRootSelector sel)` remain sound (`levelwiseSCC_correct`, `apxSCC_correct`). -/
theorem outsideRootSelector_isSound {sel : ResultantSelector} (hsel : sel.IsSound) :
    (outsideRootSelector sel).IsSound := by
  classical
  intro j B r I
  obtain ⟨hmem, hsec, hlow, hupp, hsect⟩ := hsel B r I
  let E := sel.pairs B r I
  let pairImg : IndexedRootExpr j × IndexedRootExpr j →
      Finset (IndexedRootExpr j × IndexedRootExpr j) := fun e ↦
    let lo := if rootValOf r e.1 ≤ rootValOf r e.2 then e.1 else e.2
    let hi := if rootValOf r e.1 ≤ rootValOf r e.2 then e.2 else e.1
    if hsep : 1 < degInLast lo.poly ∧ 1 < degInLast hi.poly ∧
        ∃ ξ ∈ irExp B r, degInLast ξ.poly = 1 ∧
          rootValOf r lo < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r hi then
      let ξ := Classical.choose hsep.2.2
      {(lo, ξ), (ξ, hi)}
    else
      {e}
  let E' := outsideRootPairs sel B r I
  have hE'_eq : E' = E.biUnion pairImg := rfl
  have hmem' : ∀ p ∈ E', p.1 ∈ irExp B r ∧ p.2 ∈ irExp B r := by
    intro p hp
    rw [hE'_eq, Finset.mem_biUnion] at hp
    obtain ⟨e, heE, hpe⟩ := hp
    have he := hmem e heE
    dsimp only [pairImg] at hpe
    set lo := if rootValOf r e.1 ≤ rootValOf r e.2 then e.1 else e.2
    set hi := if rootValOf r e.1 ≤ rootValOf r e.2 then e.2 else e.1
    have hloR : lo ∈ irExp B r := by
      dsimp only [lo]; split_ifs <;> (first | exact he.1 | exact he.2)
    have hhiR : hi ∈ irExp B r := by
      dsimp only [hi]; split_ifs <;> (first | exact he.2 | exact he.1)
    by_cases hsep : 1 < degInLast lo.poly ∧ 1 < degInLast hi.poly ∧
        ∃ ξ ∈ irExp B r, degInLast ξ.poly = 1 ∧
          rootValOf r lo < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r hi
    · rw [dite_eq_left_of_eq_true (eq_true hsep)] at hpe
      set ξ := Classical.choose hsep.2.2
      have hξR : ξ ∈ irExp B r := (Classical.choose_spec hsep.2.2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
      rcases hpe with rfl | rfl
      · exact ⟨hloR, hξR⟩
      · exact ⟨hξR, hhiR⟩
    · rw [dite_eq_right_of_eq_false (eq_false hsep), Finset.mem_singleton] at hpe
      exact hpe ▸ he
  -- Helper: given `e = (u, w) ∈ E` with ordered endpoints `a, b` (`a ≤ b` at `r`), either `e ∈ E'`
  -- or `E'` contains `(a, ξ)` and `(ξ, b)` for a strict separator `ξ` with `a < ξ < b` at `r`.
  have hedge_cases : ∀ {a b : IndexedRootExpr j} {v₁ v₂ : ℝ},
      ((a, b) ∈ E ∨ (b, a) ∈ E) →
      a.eval r = some v₁ → b.eval r = some v₂ → v₁ ≤ v₂ →
      ((a, b) ∈ E' ∨ (b, a) ∈ E') ∨
      ∃ ξ ∈ irExp B r, (a, ξ) ∈ E' ∧ (ξ, b) ∈ E' ∧
        v₁ < rootValOf r ξ ∧ rootValOf r ξ < v₂ := by
    intro a b v₁ v₂ hmemE hva hvb hle
    have hra : rootValOf r a = v₁ := by simp [rootValOf, hva]
    have hrb : rootValOf r b = v₂ := by simp [rootValOf, hvb]
    rcases hmemE with hab | hba
    · have hsub : pairImg (a, b) ⊆ E' := hE'_eq ▸ Finset.subset_biUnion_of_mem pairImg hab
      dsimp only [pairImg] at hsub
      have hle_rv : rootValOf r a ≤ rootValOf r b := by rw [hra, hrb]; exact hle
      simp only [hle_rv, ↓reduceIte] at hsub
      by_cases hsep : 1 < degInLast a.poly ∧ 1 < degInLast b.poly ∧
          ∃ ξ ∈ irExp B r, degInLast ξ.poly = 1 ∧
            rootValOf r a < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r b
      · rw [dite_eq_left_of_eq_true (eq_true hsep)] at hsub
        set ξ := Classical.choose hsep.2.2
        obtain ⟨hξR, -, hlt1, hlt2⟩ := Classical.choose_spec hsep.2.2
        exact Or.inr ⟨ξ, hξR, hsub (Finset.mem_insert_self _ _),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          by linarith [hra, hlt1], by linarith [hrb, hlt2]⟩
      · rw [dite_eq_right_of_eq_false (eq_false hsep)] at hsub
        exact Or.inl (Or.inl (hsub (Finset.mem_singleton_self _)))
    · have hsub : pairImg (b, a) ⊆ E' := hE'_eq ▸ Finset.subset_biUnion_of_mem pairImg hba
      dsimp only [pairImg] at hsub
      by_cases hba_le : rootValOf r b ≤ rootValOf r a
      · have heq : v₁ = v₂ := le_antisymm hle (by rwa [hra, hrb] at hba_le)
        simp only [hba_le, ↓reduceIte] at hsub
        have hnot_sep : ¬ (1 < degInLast b.poly ∧ 1 < degInLast a.poly ∧
            ∃ ξ ∈ irExp B r, degInLast ξ.poly = 1 ∧
              rootValOf r b < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r a) := by
          rintro ⟨-, -, ξ, -, -, h1, h2⟩
          linarith [hra, hrb, heq, h1, h2]
        rw [dite_eq_right_of_eq_false (eq_false hnot_sep)] at hsub
        exact Or.inl (Or.inr (hsub (Finset.mem_singleton_self _)))
      · simp only [hba_le, ↓reduceIte] at hsub
        by_cases hsep : 1 < degInLast a.poly ∧ 1 < degInLast b.poly ∧
            ∃ ξ ∈ irExp B r, degInLast ξ.poly = 1 ∧
              rootValOf r a < rootValOf r ξ ∧ rootValOf r ξ < rootValOf r b
        · rw [dite_eq_left_of_eq_true (eq_true hsep)] at hsub
          set ξ := Classical.choose hsep.2.2
          obtain ⟨hξR, -, hlt1, hlt2⟩ := Classical.choose_spec hsep.2.2
          exact Or.inr ⟨ξ, hξR, hsub (Finset.mem_insert_self _ _),
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            by linarith [hra, hlt1], by linarith [hrb, hlt2]⟩
        · rw [dite_eq_right_of_eq_false (eq_false hsep)] at hsub
          exact Or.inl (Or.inr (hsub (Finset.mem_singleton_self _)))
  have hle_lift : ∀ {a b}, DirectLeStep E r a b → WeakChain E' r a b := by
    intro a b ⟨hrel, v₁, v₂, hv₁, hv₂, hle⟩
    rcases hrel with hpoly | hmemE
    · exact Relation.ReflTransGen.single ⟨Or.inl hpoly, v₁, v₂, hv₁, hv₂, hle⟩
    · rcases hedge_cases hmemE hv₁ hv₂ hle with hkeep | ⟨ξ, hξR, h1, h2, hlt1, hlt2⟩
      · exact Relation.ReflTransGen.single ⟨Or.inr hkeep, v₁, v₂, hv₁, hv₂, hle⟩
      · have hξev := eval_eq_some_rootValOf hξR
        exact (Relation.ReflTransGen.single
          ⟨Or.inr (Or.inl h1), v₁, rootValOf r ξ, hv₁, hξev, hlt1.le⟩).trans
          (Relation.ReflTransGen.single
            ⟨Or.inr (Or.inl h2), rootValOf r ξ, v₂, hξev, hv₂, hlt2.le⟩)
  have hweak_lift : ∀ {a b}, WeakChain E r a b → WeakChain E' r a b := fun h ↦
    h.trans_induction_on (fun _ ↦ Relation.ReflTransGen.refl) (fun hstep ↦ hle_lift hstep)
      (fun _ _ h1 h2 ↦ h1.trans h2)
  have hlt_lift : ∀ {a b}, DirectLtStep E r a b → StrictChain E' r a b := by
    intro a b ⟨hrel, v₁, v₂, hv₁, hv₂, hlt⟩
    rcases hrel with hpoly | hmemE
    · exact ⟨a, b, .refl, ⟨Or.inl hpoly, v₁, v₂, hv₁, hv₂, hlt⟩, .refl⟩
    · rcases hedge_cases hmemE hv₁ hv₂ hlt.le with hkeep | ⟨ξ, hξR, h1, h2, hlt1, hlt2⟩
      · exact ⟨a, b, .refl, ⟨Or.inr hkeep, v₁, v₂, hv₁, hv₂, hlt⟩, .refl⟩
      · have hξev := eval_eq_some_rootValOf hξR
        exact ⟨a, ξ, .refl, ⟨Or.inr (Or.inl h1), v₁, rootValOf r ξ, hv₁, hξev, hlt1⟩,
          Relation.ReflTransGen.single
            ⟨Or.inr (Or.inl h2), rootValOf r ξ, v₂, hξev, hv₂, hlt2.le⟩⟩
  have hstrict_lift : ∀ {a b}, StrictChain E r a b → StrictChain E' r a b := by
    rintro a b ⟨x, y, hax, hxy, hyb⟩
    obtain ⟨u, w, hxu, huw, hwy⟩ := hlt_lift hxy
    exact ⟨u, w, (hweak_lift hax).trans hxu, huw, hwy.trans (hweak_lift hyb)⟩
  have heq_lift : ∀ {a b}, EqChain E r a b → EqChain E' r a b := by
    intro a b h
    refine h.trans_induction_on (fun _ ↦ .refl) (fun {x y} hstep ↦ ?_)
      (fun _ _ h1 h2 ↦ h1.trans h2)
    obtain ⟨hrel, v, hvx, hvy⟩ := hstep
    refine Relation.ReflTransGen.single ⟨?_, v, hvx, hvy⟩
    rcases hrel with hpoly | hmemE
    · exact Or.inl hpoly
    · rcases hedge_cases hmemE hvx hvy le_rfl with hkeep | ⟨ξ, -, -, -, h1, h2⟩
      · exact Or.inr hkeep
      · linarith
  refine ⟨hmem', ?_, ?_, ?_, ?_⟩
  · intro ξ hI hξ ξ' hξ' v v' hv hv'
    obtain ⟨h1, h2, h3⟩ := hsec ξ hI hξ ξ' hξ' v v' hv hv'
    exact ⟨fun heq ↦ heq_lift (h1 heq), fun hlt ↦ hstrict_lift (h2 hlt),
      fun hlt ↦ hstrict_lift (h3 hlt)⟩
  · intro ξ hI hξ ξ' hξ' v v' hv hv' hle
    exact hweak_lift (hlow ξ hI hξ ξ' hξ' v v' hv hv' hle)
  · intro ξ hI hξ ξ' hξ' v v' hv hv' hle
    exact hweak_lift (hupp ξ hI hξ ξ' hξ' v v' hv hv' hle)
  · intro lo hi hI hlo hhi u w hu hw hlt
    obtain ⟨hstr, hside⟩ := hsect lo hi hI hlo hhi u w hu hw hlt
    refine ⟨hstrict_lift hstr, fun ξ' hξ' v' hv' ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hside ξ' hξ' v' hv'
    exact ⟨fun hle ↦ hweak_lift (h1 hle), fun hle ↦ hweak_lift (h2 hle)⟩

/-- **Top-level interval invariance under outside root insertion (`main.tex:940`)**: adding a
polynomial whose roots over `Fin.init s` all lie strictly above an existing upper bound `hi` leaves
the upper-bound value of `selectInterval` unchanged (no root appears between `s_j` and `hi(r)`).
-/
theorem selectInterval_upper_preserved_of_outside_root {j : ℕ} (B : Finset (Poly (j + 1)))
    (s : Fin (j + 1) → ℝ) {hi : IndexedRootExpr j} {w : ℝ}
    (hI : selectInterval B s = .upper hi) (hhi : hi.eval (Fin.init s) = some w)
    {pStar : Poly (j + 1)} (hpStar : ∀ v ∈ realRoots pStar (Fin.init s), w < v) :
    ∀ {ξ : IndexedRootExpr j} {v : ℝ},
      ξ ∈ irExp (insert pStar B) (Fin.init s) → ξ.eval (Fin.init s) = some v → w ≤ v := by
  intro ξ v hξ hv
  have hmem := (mem_irExp_iff.mp hξ).1
  rcases Finset.mem_insert.mp hmem with rfl | hB
  · exact (hpStar v (IndexedRootExpr.mem_realRoots_of_eval_eq_some hv).2).le
  · have hξB : ξ ∈ irExp B (Fin.init s) := mem_irExp_iff.mpr ⟨hB, by rw [hv]; simp⟩
    exact (selectInterval_spec B s).2.2.2.2.1 hi hI ξ hξB w v hhi hv

end Papers.arxiv_2512_14269

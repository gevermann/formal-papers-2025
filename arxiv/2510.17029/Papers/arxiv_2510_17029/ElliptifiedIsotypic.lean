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
public import Papers.arxiv_2510_17029.ElliptifiedCerts

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $S_3$-Isotypic Decomposition and Dimension Bounds for the Elliptified Böröczky Ideal

This module sets up the homogeneous defining ideal $I_{E6}$ of the $48$ triple intersection points
$\mathcal{B}_{E6}$ of the Elliptified Böröczky line arrangement $\mathcal{L}$, the degree-$18$ line
product $F_{E6}$, and the $S_3$-isotypic decomposition machinery used in Section 5
(`main.tex:762–766`) and Appendix A (`main.tex:834–841`) of `arXiv:2510.17029`.

1. $F_{E6}$ is homogeneous of degree $18$ and vanishes to order $3$ at each of the $48$ triple
   points of $\mathcal{B}_{E6}$, so $F_{E6} \in I_{E6}^{(3)}$
   (`e6LineProd_mem_minimalSymbolicPow_three`).
2. The $S_3$-action `s3Act` and isotypic projectors `projSym`, `projAlt`, `projWp` decompose every
   graded piece $(I_{E6})_d$ into symmetric, alternating, and two copies of the standard
   representation, with explicit finite spanning sets indexed by `symTriples d`, `altTriples d`,
   and `wpTriples d`.
3. Combining rank-nullity on each isotypic component with the modulo-$31$ full-rank certificates
   from `ElliptifiedCerts` yields the general dimension upper bound `finrank_e6Ideal_deg_le` and
   shows $(I_{E6})_d = 0$ for all $d \le 7$ (`eq_zero_of_mem_e6Ideal_of_le_seven`).

All results are proved under standard Lean axioms.

## Main declarations

* `e6Ideal`, `e6Ideal_def`, `e6Ideal_eq_iInf_tripleRaw`, `e6Ideal_isHomogeneous`,
  `mem_e6Ideal_iff_of_isHomogeneous`.
* `e6LineProd`, `e6LineProd_def`, `isHomogeneous_e6LineProd`,
  `e6LineProd_mem_minimalSymbolicPow_three`.
* `e6MonPoly`, `s3Act`, `projSym`, `projAlt`, `projWp` and their equivariance/evaluation lemmas.
* `linearIndependent_of_eval_det_ne_zero`, `finrank_e6Ideal_deg_le`,
  `eq_zero_of_mem_e6Ideal_of_le_seven`, and the triple-count lemmas in degrees $7, 8, 9, 10$.

## Source correspondence

Corresponds to Section 5 (`main.tex:762–766`) and Appendix A (`main.tex:834–841`) of
`main.tex` (`arXiv:2510.17029`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. The defining ideal $I_{E6}$, the line product $F_{E6}$, and $F_{E6} \in I_{E6}^{(3)}$ -/

/-- The homogeneous defining ideal $I_{E6}$ of the $48$ triple intersection points
$\mathcal{B}_{E6} \subset \mathbb{P}^2_K$. -/
noncomputable def e6Ideal {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) : Ideal (MvPolynomial (Fin 3) K) :=
  ⨅ P ∈ e6TriplePoints hs ht, (MvPolynomial.homogEvalIdeal P.rep).toIdeal

lemma e6Ideal_def {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6Ideal hs ht = ⨅ P ∈ e6TriplePoints hs ht, (MvPolynomial.homogEvalIdeal P.rep).toIdeal := by
  unfold e6Ideal; rfl

/-- The degree-$18$ product $F_{E6} = \prod_{k=0}^{17} L_k$ of the $18$ unique lines of
$\mathcal{L}$. -/
noncomputable def e6LineProd {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) : MvPolynomial (Fin 3) K :=
  ∏ k : Fin 18, e6UniqueLine hs ht k

lemma e6LineProd_def {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6LineProd hs ht = ∏ k : Fin 18, e6UniqueLine hs ht k := by
  unfold e6LineProd; rfl

/-- The product of the $18$ unique lines of $\mathcal{L}$ is homogeneous of degree $18$. -/
theorem isHomogeneous_e6LineProd {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (e6LineProd hs ht).IsHomogeneous 18 := by
  rw [e6LineProd_def]
  have hprod :
      (∏ k : Fin 18, e6UniqueLine hs ht k).IsHomogeneous (∑ _k : Fin 18, 1) := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin 18)) ?_ ?_
    · simp [MvPolynomial.isHomogeneous_one]
    · intro a S ha hS
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (isHomogeneous_e6UniqueLine hs ht a).mul hS
  simpa using hprod

private lemma homogEvalIdeal_tripleProj_rep {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (r : Fin 48) :
    MvPolynomial.homogEvalIdeal (e6TripleProj hs ht r).rep =
      MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r)) := by
  have hmk := Projectivization.mk_rep (e6TripleProj hs ht r)
  have hmk' :
      Projectivization.mk K (e6TripleProj hs ht r).rep (Projectivization.rep_ne_zero _) =
        Projectivization.mk K (liftVec hs ht (e6TripleRaw r))
          (liftVec_ne_zero_of_mod31 hs ht (e6TripleRaw_mod31_ne_zero r)) :=
    hmk.trans (e6TripleProj_eq_mk hs ht r)
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk' with ⟨a, ha⟩
  rw [← ha, Units.smul_def]
  exact MvPolynomial.homogEvalIdeal_smul _ a.ne_zero

/-- The defining ideal $I_{E6}$ equals the finite intersection of homogeneous point-evaluation
ideals over the $48$ explicit lifted vectors `liftVec hs ht (e6TripleRaw r)`. -/
lemma e6Ideal_eq_iInf_tripleRaw {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6Ideal hs ht =
      ⨅ r : Fin 48, (MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r))).toIdeal := by
  rw [e6Ideal_def, e6TriplePoints_eq_range]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ ?_
    rw [← homogEvalIdeal_tripleProj_rep hs ht r]
    exact iInf₂_le (e6TripleProj hs ht r) ⟨r, rfl⟩
  · refine le_iInf₂ fun P hP ↦ ?_
    rcases hP with ⟨r, rfl⟩
    rw [homogEvalIdeal_tripleProj_rep hs ht r]
    exact iInf_le _ r

/-- The defining ideal $I_{E6}$ is homogeneous for the standard total-degree grading. -/
theorem e6Ideal_isHomogeneous {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    (e6Ideal hs ht).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) K) := by
  rw [e6Ideal_eq_iInf_tripleRaw]
  exact Ideal.IsHomogeneous.iInf fun r ↦ (MvPolynomial.homogEvalIdeal _).isHomogeneous

lemma mem_e6Ideal_iff_of_isHomogeneous {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) :
    f ∈ e6Ideal hs ht ↔ ∀ r : Fin 48, eval (liftVec hs ht (e6TripleRaw r)) f = 0 := by
  rw [e6Ideal_eq_iInf_tripleRaw, Ideal.mem_iInf]
  refine forall_congr' fun r ↦ ?_
  exact MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ hf

private lemma liftVec_tripleRaw_nonprop {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : Fin 48) (hij : i ≠ j) :
    ¬ ∃ c : K, liftVec hs ht (e6TripleRaw i) = c • liftVec hs ht (e6TripleRaw j) := by
  rintro ⟨c, hc⟩
  have hi := liftVec_ne_zero_of_mod31 hs ht (e6TripleRaw_mod31_ne_zero i)
  have hproj : e6TripleProj hs ht i = e6TripleProj hs ht j := by
    rw [e6TripleProj_eq_mk, e6TripleProj_eq_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨c, hc.symm⟩
  exact hij (e6TripleProj_injective hs ht hproj)

/-- The product $F_{E6}$ of the $18$ unique lines lies in the third symbolic power $I_{E6}^{(3)}$.
-/
theorem e6LineProd_mem_minimalSymbolicPow_three {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6LineProd hs ht ∈ (e6Ideal hs ht).minimalSymbolicPow 3 := by
  rw [e6Ideal_eq_iInf_tripleRaw,
    MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff
      (fun r ↦ liftVec_ne_zero_of_mod31 hs ht (e6TripleRaw_mod31_ne_zero r))
      (liftVec_tripleRaw_nonprop hs ht)]
  intro r
  apply Ideal.pow_le_symbolicPow
  let S : Finset (Fin 18) :=
    Finset.univ.filter fun k : Fin 18 ↦ e6Dot (e6UniqueLineRaw k) (e6TripleRaw r) = 0
  have hScard : S.card = 3 := e6TripleRaw_inc_card r
  have hsplit :
      e6LineProd hs ht =
        (∏ k ∈ S, e6UniqueLine hs ht k) * ∏ k ∈ Sᶜ, e6UniqueLine hs ht k := by
    rw [e6LineProd_def, ← Finset.prod_mul_prod_compl S]
  rw [hsplit]
  refine Ideal.mul_mem_right _ _ ?_
  have hpow :
      (∏ k ∈ S, e6UniqueLine hs ht k) ∈
        (MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r))).toIdeal ^ S.card := by
    have hmem : ∀ k ∈ S,
        e6UniqueLine hs ht k ∈
          (MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r))).toIdeal := by
      intro k hk
      have hdot : e6Dot (e6UniqueLineRaw k) (e6TripleRaw r) = 0 := (Finset.mem_filter.mp hk).2
      rw [HomogeneousIdeal.mem_iff,
        MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _
          (isHomogeneous_e6UniqueLine hs ht k),
        e6UniqueLine_def, eval_e6LinearForm_liftVec, hdot, map_zero]
    have hgen : ∀ T : Finset (Fin 18),
        (∀ k ∈ T, e6UniqueLine hs ht k ∈
          (MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r))).toIdeal) →
        (∏ k ∈ T, e6UniqueLine hs ht k) ∈
          (MvPolynomial.homogEvalIdeal (liftVec hs ht (e6TripleRaw r))).toIdeal ^ T.card := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Ideal.mul_mem_mul (hT a (Finset.mem_insert_self a s))
          (ih fun k hk ↦ hT k (Finset.mem_insert_of_mem hk))
    exact hgen S hmem
  rwa [hScard] at hpow

/-! ### 2. $S_3$-action on $K[x_0, x_1, x_2]$, projectors, and isotypic spanning sets -/

/-- The trivariate monomial $x_0^a x_1^b x_2^c$ corresponding to exponent triple $(a, b, c)$. -/
noncomputable def e6MonPoly (K : Type*) [CommRing K] (m : ℕ × ℕ × ℕ) :
    MvPolynomial (Fin 3) K :=
  X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2

@[simp]
lemma e6MonPoly_apply (K : Type*) [CommRing K] (m : ℕ × ℕ × ℕ) :
    e6MonPoly K m = X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 := by
  unfold e6MonPoly; rfl

lemma isHomogeneous_e6MonPoly (K : Type*) [CommRing K] (m : ℕ × ℕ × ℕ) :
    (e6MonPoly K m).IsHomogeneous (m.1 + m.2.1 + m.2.2) := by
  rw [e6MonPoly_apply]
  exact ((isHomogeneous_X_pow (0 : Fin 3) m.1).mul (isHomogeneous_X_pow (1 : Fin 3) m.2.1)).mul
    (isHomogeneous_X_pow (2 : Fin 3) m.2.2)

lemma eval_e6MonPoly_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    eval (liftVec hs ht v) (e6MonPoly K m) = e6Lift hs ht (evalMonE6 v m) := by
  simp [e6MonPoly_apply, evalMonE6_def]

/-- The $K$-linear action of $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ on $K[x_0, x_1, x_2]$ by
variable permutation. -/
noncomputable def s3Act {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 3)) :
    MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  (MvPolynomial.rename (R := K) π).toLinearMap

lemma s3Act_apply {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 3))
    (f : MvPolynomial (Fin 3) K) :
    s3Act π f = MvPolynomial.rename π f := by
  unfold s3Act; rfl

lemma s3Act_one {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    s3Act (1 : Equiv.Perm (Fin 3)) f = f := by
  simp [s3Act_apply, MvPolynomial.rename_id]

lemma s3Act_mul {K : Type*} [CommRing K] (π₁ π₂ : Equiv.Perm (Fin 3))
    (f : MvPolynomial (Fin 3) K) :
    s3Act (π₁ * π₂) f = s3Act π₁ (s3Act π₂ f) := by
  simp only [s3Act_apply]
  change MvPolynomial.rename (π₁ ∘ π₂) f = MvPolynomial.rename π₁ (MvPolynomial.rename π₂ f)
  exact (MvPolynomial.rename_rename π₂ π₁ f).symm

lemma s3Act_mul_poly {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 3))
    (p q : MvPolynomial (Fin 3) K) :
    s3Act π (p * q) = s3Act π p * s3Act π q := by
  rw [s3Act_apply, s3Act_apply, s3Act_apply, map_mul]

lemma eval_s3Act {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 3))
    (v : Fin 3 → K) (f : MvPolynomial (Fin 3) K) :
    eval v (s3Act π f) = eval (s3VecAction π v) f := by
  rw [s3Act_apply, MvPolynomial.eval_rename]
  rfl

lemma eval_s3Act_liftVec {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3))
    (v : Fin 3 → E6Int) (f : MvPolynomial (Fin 3) K) :
    eval (liftVec hs ht v) (s3Act π f) = eval (liftVec hs ht (s3VecAction π v)) f := by
  rw [eval_s3Act]
  refine congr_arg (fun u ↦ eval u f) ?_
  ext i
  change liftVec hs ht v (π i) = liftVec hs ht (s3VecAction π v) i
  rw [liftVec_apply, liftVec_apply]
  rfl

lemma isHomogeneous_s3Act {K : Type*} [CommRing K] (π : Equiv.Perm (Fin 3))
    {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    (s3Act π f).IsHomogeneous d := by
  rw [s3Act_apply]
  exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hf

lemma s3Act_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (π : Equiv.Perm (Fin 3))
    {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hmem : f ∈ e6Ideal hs ht) :
    s3Act π f ∈ e6Ideal hs ht := by
  rw [mem_e6Ideal_iff_of_isHomogeneous hs ht (isHomogeneous_s3Act π hf)]
  intro r
  have hP : s3ProjAction π (e6TripleProj hs ht r) ∈ e6TriplePoints hs ht :=
    s3ProjAction_mem_e6TriplePoints hs ht π (by
      rw [e6TriplePoints_eq_range]; exact ⟨r, rfl⟩)
  rw [e6TriplePoints_eq_range] at hP
  rcases hP with ⟨r', hr'⟩
  rw [e6TripleProj_eq_mk, e6TripleProj_eq_mk, s3ProjAction_mk,
    Projectivization.mk_eq_mk_iff] at hr'
  rcases hr' with ⟨a, ha⟩
  have hv : eval (liftVec hs ht (e6TripleRaw r')) f = 0 :=
    (mem_e6Ideal_iff_of_isHomogeneous hs ht hf).mp hmem r'
  rw [eval_s3Act]
  have hsmul : s3VecAction π (liftVec hs ht (e6TripleRaw r)) =
      (a⁻¹ : Kˣ).val • liftVec hs ht (e6TripleRaw r') := by
    have hinv := congr_arg (fun x ↦ a⁻¹ • x) ha
    simpa [Units.smul_def] using hinv
  rw [hsmul, hf.eval_smul, hv, mul_zero]

private lemma cycPerm_zero : cycPerm 0 = 1 := by decide
private lemma cycPerm_one : cycPerm 1 = 2 := by decide
private lemma cycPerm_two : cycPerm 2 = 0 := by decide
private lemma swap02Perm_zero : swap02Perm 0 = 2 := by decide
private lemma swap02Perm_one : swap02Perm 1 = 1 := by decide
private lemma swap02Perm_two : swap02Perm 2 = 0 := by decide

private lemma cycPerm_cube : cycPerm * cycPerm * cycPerm = 1 := by decide
private lemma swap02Perm_sq : swap02Perm * swap02Perm = 1 := by decide
private lemma swap02_mul_cyc : swap02Perm * cycPerm = cycPerm * cycPerm * swap02Perm := by decide
private lemma swap02_mul_cyc2 :
    swap02Perm * (cycPerm * cycPerm) = cycPerm * swap02Perm := by decide

lemma s3Act_cyc_e6MonPoly (K : Type*) [CommRing K] (a b c : ℕ) :
    s3Act cycPerm (e6MonPoly K (a, b, c)) = e6MonPoly K (c, a, b) := by
  simp only [s3Act_apply, e6MonPoly_apply, map_mul, map_pow, MvPolynomial.rename_X,
    cycPerm_zero, cycPerm_one, cycPerm_two]
  ring

lemma s3Act_cyc2_e6MonPoly (K : Type*) [CommRing K] (a b c : ℕ) :
    s3Act (cycPerm * cycPerm) (e6MonPoly K (a, b, c)) = e6MonPoly K (b, c, a) := by
  rw [s3Act_mul, s3Act_cyc_e6MonPoly, s3Act_cyc_e6MonPoly]

lemma s3Act_swp_e6MonPoly (K : Type*) [CommRing K] (a b c : ℕ) :
    s3Act swap02Perm (e6MonPoly K (a, b, c)) = e6MonPoly K (c, b, a) := by
  simp only [s3Act_apply, e6MonPoly_apply, map_mul, map_pow, MvPolynomial.rename_X,
    swap02Perm_zero, swap02Perm_one, swap02Perm_two]
  ring

/-- The unnormalized symmetric $S_3$-projector $\sum_{\pi \in S_3} \pi$. -/
noncomputable def projSym (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  LinearMap.id + s3Act cycPerm + s3Act (cycPerm * cycPerm) + s3Act swap02Perm +
    s3Act (cycPerm * swap02Perm) + s3Act (cycPerm * cycPerm * swap02Perm)

/-- The unnormalized alternating $S_3$-projector $\sum_{\pi \in S_3} \mathrm{sgn}(\pi)\,\pi$. -/
noncomputable def projAlt (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  (LinearMap.id + s3Act cycPerm + s3Act (cycPerm * cycPerm)) -
    (s3Act swap02Perm + s3Act (cycPerm * swap02Perm) + s3Act (cycPerm * cycPerm * swap02Perm))

/-- The unnormalized projector onto the $\langle \mathrm{swap}_{02} \rangle$-fixed line in the
$2$-dimensional standard representation of $S_3$. -/
noncomputable def projWp (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  (2 : K) • (LinearMap.id + s3Act swap02Perm) -
    (s3Act cycPerm + s3Act (cycPerm * swap02Perm) + s3Act (cycPerm * cycPerm) +
      s3Act (cycPerm * cycPerm * swap02Perm))

lemma projSym_apply {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projSym K f =
      f + s3Act cycPerm f + s3Act (cycPerm * cycPerm) f + s3Act swap02Perm f +
        s3Act (cycPerm * swap02Perm) f + s3Act (cycPerm * cycPerm * swap02Perm) f := by
  unfold projSym; rfl

lemma projAlt_apply {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projAlt K f =
      (f + s3Act cycPerm f + s3Act (cycPerm * cycPerm) f) -
        (s3Act swap02Perm f + s3Act (cycPerm * swap02Perm) f +
          s3Act (cycPerm * cycPerm * swap02Perm) f) := by
  unfold projAlt; rfl

lemma projWp_apply {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projWp K f =
      (2 : K) • (f + s3Act swap02Perm f) -
        (s3Act cycPerm f + s3Act (cycPerm * swap02Perm) f + s3Act (cycPerm * cycPerm) f +
          s3Act (cycPerm * cycPerm * swap02Perm) f) := by
  unfold projWp; rfl

private lemma eval_projSym_e6MonPoly {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    eval (liftVec hs ht v) (projSym K (e6MonPoly K m)) = e6Lift hs ht (evalSymE6 v m) := by
  simp only [projSym_apply, evalSymE6_def, map_add, eval_s3Act_liftVec, eval_e6MonPoly_liftVec]
  rw [show s3VecAction 1 v = v from rfl]

private lemma eval_projAlt_e6MonPoly {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    eval (liftVec hs ht v) (projAlt K (e6MonPoly K m)) = e6Lift hs ht (evalAltE6 v m) := by
  simp only [projAlt_apply, evalAltE6_def, map_sub, map_add, eval_s3Act_liftVec,
    eval_e6MonPoly_liftVec]
  rw [show s3VecAction 1 v = v from rfl]

private lemma eval_projWp_e6MonPoly {K : Type*} [Field K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    eval (liftVec hs ht v) (projWp K (e6MonPoly K m)) = e6Lift hs ht (evalWpE6 v m) := by
  simp only [projWp_apply, evalWpE6_def, map_sub, map_add, map_mul, map_ofNat, smul_eq_C_mul,
    eval_s3Act_liftVec, eval_e6MonPoly_liftVec]
  rw [show s3VecAction 1 v = v from rfl]

private lemma isHomogeneous_projSym {K : Type*} [CommRing K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    (projSym K f).IsHomogeneous d := by
  rw [projSym_apply]
  exact ((((hf.add (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf)).add
    (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf)

private lemma isHomogeneous_projAlt {K : Type*} [CommRing K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    (projAlt K f).IsHomogeneous d := by
  rw [projAlt_apply]
  exact ((hf.add (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf)).sub
    (((isHomogeneous_s3Act _ hf).add (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf))

private lemma isHomogeneous_projWp {K : Type*} [CommRing K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    (projWp K f).IsHomogeneous d := by
  rw [projWp_apply, smul_eq_C_mul]
  refine ((hf.add (isHomogeneous_s3Act _ hf)).C_mul (2 : K)).sub ?_
  exact (((isHomogeneous_s3Act _ hf).add (isHomogeneous_s3Act _ hf)).add
    (isHomogeneous_s3Act _ hf)).add (isHomogeneous_s3Act _ hf)

private lemma projSym_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hmem : f ∈ e6Ideal hs ht) :
    projSym K f ∈ e6Ideal hs ht := by
  rw [projSym_apply]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.add_mem _ hmem (s3Act_mem_e6Ideal hs ht _ hf hmem))
    (s3Act_mem_e6Ideal hs ht _ hf hmem)) (s3Act_mem_e6Ideal hs ht _ hf hmem))
    (s3Act_mem_e6Ideal hs ht _ hf hmem)) (s3Act_mem_e6Ideal hs ht _ hf hmem)

private lemma projAlt_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hmem : f ∈ e6Ideal hs ht) :
    projAlt K f ∈ e6Ideal hs ht := by
  rw [projAlt_apply]
  exact Ideal.sub_mem _
    (Ideal.add_mem _ (Ideal.add_mem _ hmem (s3Act_mem_e6Ideal hs ht _ hf hmem))
      (s3Act_mem_e6Ideal hs ht _ hf hmem))
    (Ideal.add_mem _ (Ideal.add_mem _ (s3Act_mem_e6Ideal hs ht _ hf hmem)
      (s3Act_mem_e6Ideal hs ht _ hf hmem)) (s3Act_mem_e6Ideal hs ht _ hf hmem))

private lemma projWp_mem_e6Ideal {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hmem : f ∈ e6Ideal hs ht) :
    projWp K f ∈ e6Ideal hs ht := by
  rw [projWp_apply]
  refine Ideal.sub_mem _ ?_ ?_
  · rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ hmem (s3Act_mem_e6Ideal hs ht _ hf hmem))
  · exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (s3Act_mem_e6Ideal hs ht _ hf hmem) (s3Act_mem_e6Ideal hs ht _ hf hmem))
      (s3Act_mem_e6Ideal hs ht _ hf hmem)) (s3Act_mem_e6Ideal hs ht _ hf hmem)

private lemma projSym_s3Act_cyc {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projSym K (s3Act cycPerm f) = projSym K f := by
  simp only [projSym_apply, ← s3Act_mul, cycPerm_cube, s3Act_one]
  have h1 : cycPerm * swap02Perm * cycPerm = swap02Perm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * cycPerm = cycPerm * swap02Perm := by decide
  rw [swap02_mul_cyc, h1, h2]
  ring

private lemma projSym_s3Act_swp {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projSym K (s3Act swap02Perm f) = projSym K f := by
  simp only [projSym_apply, ← s3Act_mul, swap02Perm_sq, s3Act_one]
  have h1 : cycPerm * swap02Perm * swap02Perm = cycPerm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * swap02Perm = cycPerm * cycPerm := by decide
  rw [h1, h2]
  ring

lemma projAlt_s3Act_cyc {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projAlt K (s3Act cycPerm f) = projAlt K f := by
  simp only [projAlt_apply, ← s3Act_mul, cycPerm_cube, s3Act_one]
  have h1 : cycPerm * swap02Perm * cycPerm = swap02Perm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * cycPerm = cycPerm * swap02Perm := by decide
  rw [swap02_mul_cyc, h1, h2]
  ring

private lemma projAlt_s3Act_swp {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projAlt K (s3Act swap02Perm f) = -projAlt K f := by
  simp only [projAlt_apply, ← s3Act_mul, swap02Perm_sq, s3Act_one]
  have h1 : cycPerm * swap02Perm * swap02Perm = cycPerm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * swap02Perm = cycPerm * cycPerm := by decide
  rw [h1, h2]
  ring

private lemma projWp_s3Act_swp {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projWp K (s3Act swap02Perm f) = projWp K f := by
  simp only [projWp_apply, ← s3Act_mul, swap02Perm_sq, s3Act_one, smul_eq_C_mul]
  have h1 : cycPerm * swap02Perm * swap02Perm = cycPerm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * swap02Perm = cycPerm * cycPerm := by decide
  rw [h1, h2]
  ring

private lemma projWp_cyc_sum {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    projWp K f + projWp K (s3Act cycPerm f) + projWp K (s3Act (cycPerm * cycPerm) f) = 0 := by
  simp only [projWp_apply, ← s3Act_mul, cycPerm_cube, s3Act_one, smul_eq_C_mul, map_ofNat]
  have h1 : cycPerm * swap02Perm * cycPerm = swap02Perm := by decide
  have h2 : cycPerm * cycPerm * swap02Perm * cycPerm = cycPerm * swap02Perm := by decide
  have h3 : cycPerm * (cycPerm * cycPerm) = 1 := by decide
  have h4 : cycPerm * cycPerm * (cycPerm * cycPerm) = cycPerm := by decide
  have h5 : cycPerm * swap02Perm * (cycPerm * cycPerm) = cycPerm * cycPerm * swap02Perm := by decide
  have h6 : cycPerm * cycPerm * swap02Perm * (cycPerm * cycPerm) = swap02Perm := by decide
  rw [swap02_mul_cyc, swap02_mul_cyc2, h1, h2, h3, h4, h5, h6, s3Act_one]
  ring

private lemma eighteen_smul_eq_isotypic {K : Type*} [CommRing K] (f : MvPolynomial (Fin 3) K) :
    (18 : K) • f =
      (3 : K) • projSym K f + (3 : K) • projAlt K f + (2 : K) • projWp K f +
        (2 : K) • s3Act cycPerm (projWp K (s3Act (cycPerm * cycPerm) f)) +
        (2 : K) • s3Act (cycPerm * cycPerm) (projWp K (s3Act cycPerm f)) := by
  have h2act (π : Equiv.Perm (Fin 3)) (p : MvPolynomial (Fin 3) K) :
      s3Act π (2 * p) = 2 * s3Act π p := by
    rw [s3Act_mul_poly, s3Act_apply, map_ofNat]
  simp only [projSym_apply, projAlt_apply, projWp_apply, map_sub, map_add, h2act,
    ← s3Act_mul, smul_eq_C_mul, map_ofNat]
  have h1 : cycPerm * (cycPerm * cycPerm) = 1 := by decide
  have h2 : cycPerm * (swap02Perm * (cycPerm * cycPerm)) = cycPerm * cycPerm * swap02Perm := by
    decide
  have h3 : cycPerm * (cycPerm * (cycPerm * cycPerm)) = cycPerm := by decide
  have h4 : cycPerm * (cycPerm * swap02Perm * (cycPerm * cycPerm)) = swap02Perm := by decide
  have h5 : cycPerm * (cycPerm * cycPerm * (cycPerm * cycPerm)) = cycPerm * cycPerm := by decide
  have h6 : cycPerm * (cycPerm * cycPerm * swap02Perm * (cycPerm * cycPerm)) =
      cycPerm * swap02Perm := by decide
  have h7 : cycPerm * cycPerm * cycPerm = 1 := by decide
  have h8 : cycPerm * cycPerm * (swap02Perm * cycPerm) = cycPerm * swap02Perm := by decide
  have h9 : cycPerm * cycPerm * (cycPerm * cycPerm) = cycPerm := by decide
  have h10 : cycPerm * cycPerm * (cycPerm * swap02Perm * cycPerm) =
      cycPerm * cycPerm * swap02Perm := by decide
  have h11 : cycPerm * cycPerm * (cycPerm * cycPerm * cycPerm) = cycPerm * cycPerm := by decide
  have h12 : cycPerm * cycPerm * (cycPerm * cycPerm * swap02Perm * cycPerm) = swap02Perm := by
    decide
  rw [h3, h11, h1, h2, h4, h5, h6, h7, h8, h9, h10, h12, s3Act_one]
  ring

private lemma eq_zero_of_isotypic_zero {K : Type*} [Field K] [CharZero K]
    {f : MvPolynomial (Fin 3) K}
    (hsym : projSym K f = 0) (halt : projAlt K f = 0)
    (hwp0 : projWp K f = 0) (hwp2 : projWp K (s3Act (cycPerm * cycPerm) f) = 0) :
    f = 0 := by
  have hwp1 : projWp K (s3Act cycPerm f) = 0 := by
    have hsum := projWp_cyc_sum f
    rw [hwp0, hwp2, zero_add, add_zero] at hsum
    exact hsum
  have h18 := eighteen_smul_eq_isotypic f
  rw [hsym, halt, hwp0, hwp2, hwp1, smul_zero, map_zero, map_zero, smul_zero, add_zero, add_zero,
    add_zero, add_zero] at h18
  have hne : (18 : K) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h18).resolve_left hne

/-! #### Explicit finite spanning sets for `V_Sym d`, `V_Alt d`, and `V_Wp d` -/

/-- All exponent triples $(a, b, c) \in \mathbb{N}^3$ of total degree $a + b + c = d$. -/
def triplesOfDeg (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun p ↦ p.1 + p.2 ≤ d).image
    fun p ↦ (p.1, p.2, d - p.1 - p.2)

private lemma mem_triplesOfDeg_iff {d : ℕ} {m : ℕ × ℕ × ℕ} :
    m ∈ triplesOfDeg d ↔ m.1 + m.2.1 + m.2.2 = d := by
  rcases m with ⟨a, b, c⟩
  simp only [triplesOfDeg, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨_, _⟩, hle⟩, rfl, rfl, rfl⟩; omega
  · intro h; refine ⟨(a, b), ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl, by omega⟩

/-- Exponent triples $(a, b, c)$ of degree $d$ with $a \le b \le c$, indexing the symmetric
spanning set. -/
def symTriples (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triplesOfDeg d).filter fun m ↦ m.1 ≤ m.2.1 ∧ m.2.1 ≤ m.2.2

/-- Exponent triples $(a, b, c)$ of degree $d$ with $a < b < c$, indexing the alternating
spanning set. -/
def altTriples (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triplesOfDeg d).filter fun m ↦ m.1 < m.2.1 ∧ m.2.1 < m.2.2

/-- Exponent triples $(a, b, c)$ of degree $d$ with $a < c$ and $a \le b$, indexing the standard
representation spanning set. -/
def wpTriples (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triplesOfDeg d).filter fun m ↦ m.1 < m.2.2 ∧ m.1 ≤ m.2.1

private lemma triplesOfDeg_pair_inj {d : ℕ} {m₁ m₂ : ℕ × ℕ × ℕ}
    (h₁ : m₁ ∈ triplesOfDeg d) (h₂ : m₂ ∈ triplesOfDeg d)
    (heq : (⟨m₁.1, m₁.2.1⟩ : Σ _ : ℕ, ℕ) = ⟨m₂.1, m₂.2.1⟩) : m₁ = m₂ := by
  rcases m₁ with ⟨a₁, b₁, c₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂⟩
  have hs₁ : a₁ + b₁ + c₁ = d := mem_triplesOfDeg_iff.mp h₁
  have hs₂ : a₂ + b₂ + c₂ = d := mem_triplesOfDeg_iff.mp h₂
  cases heq
  have hc : c₁ = c₂ := by omega
  subst hc
  rfl

private lemma symTriples_card_eq_sum (d : ℕ) :
    (symTriples d).card =
      ∑ a ∈ Finset.range (d / 3 + 1), ((d - a) / 2 + 1 - a) := by
  have hbij :
      (symTriples d).card =
        ((Finset.range (d / 3 + 1)).sigma fun a ↦ Finset.Icc a ((d - a) / 2)).card := by
    refine Finset.card_bij (fun m _ ↦ ⟨m.1, m.2.1⟩) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hdeg, h1, h2⟩
      have hsum := mem_triplesOfDeg_iff.mp hdeg
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      exact triplesOfDeg_pair_inj (Finset.mem_filter.mp hm₁).1 (Finset.mem_filter.mp hm₂).1 heq
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨(p.1, p.2, d - p.1 - p.2), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨mem_triplesOfDeg_iff.mpr (by dsimp only; omega), hp.2.1, by dsimp only; omega⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.card_Icc]

private lemma altTriples_card_eq_sum (d : ℕ) :
    (altTriples d).card =
      ∑ a ∈ Finset.range (d / 3 + 1), ((d - a - 1) / 2 - a) := by
  have hbij :
      (altTriples d).card =
        ((Finset.range (d / 3 + 1)).sigma fun a ↦ Finset.Icc (a + 1) ((d - a - 1) / 2)).card := by
    refine Finset.card_bij (fun m _ ↦ ⟨m.1, m.2.1⟩) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hdeg, h1, h2⟩
      have hsum := mem_triplesOfDeg_iff.mp hdeg
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      exact triplesOfDeg_pair_inj (Finset.mem_filter.mp hm₁).1 (Finset.mem_filter.mp hm₂).1 heq
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨(p.1, p.2, d - p.1 - p.2), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨mem_triplesOfDeg_iff.mpr (by dsimp only; omega),
          by dsimp only; omega, by dsimp only; omega⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.card_Icc]
  omega

private lemma wpTriples_card_eq_sum (d : ℕ) :
    (wpTriples d).card =
      ∑ a ∈ Finset.range (d / 3 + 1), (d - 3 * a) := by
  have hbij :
      (wpTriples d).card =
        ((Finset.range (d / 3 + 1)).sigma fun a ↦ Finset.Ico a (d - 2 * a)).card := by
    refine Finset.card_bij (fun m _ ↦ ⟨m.1, m.2.1⟩) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hdeg, h1, h2⟩
      have hsum := mem_triplesOfDeg_iff.mp hdeg
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      exact triplesOfDeg_pair_inj (Finset.mem_filter.mp hm₁).1 (Finset.mem_filter.mp hm₂).1 heq
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      refine ⟨(p.1, p.2, d - p.1 - p.2), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨mem_triplesOfDeg_iff.mpr (by dsimp only; omega), by dsimp only; omega, hp.2.1⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Nat.card_Ico]
  omega

lemma symTriples_card_7 : (symTriples 7).card = 8 := by rw [symTriples_card_eq_sum]; decide
lemma altTriples_card_7 : (altTriples 7).card = 4 := by rw [altTriples_card_eq_sum]; decide
lemma wpTriples_card_7 : (wpTriples 7).card = 12 := by rw [wpTriples_card_eq_sum]; decide
lemma symTriples_card_8 : (symTriples 8).card = 10 := by rw [symTriples_card_eq_sum]; decide
lemma altTriples_card_8 : (altTriples 8).card = 5 := by rw [altTriples_card_eq_sum]; decide
lemma wpTriples_card_8 : (wpTriples 8).card = 15 := by rw [wpTriples_card_eq_sum]; decide
lemma symTriples_card_9 : (symTriples 9).card = 12 := by rw [symTriples_card_eq_sum]; decide
lemma altTriples_card_9 : (altTriples 9).card = 7 := by rw [altTriples_card_eq_sum]; decide
lemma wpTriples_card_9 : (wpTriples 9).card = 18 := by rw [wpTriples_card_eq_sum]; decide
lemma symTriples_card_10 : (symTriples 10).card = 14 := by rw [symTriples_card_eq_sum]; decide
lemma altTriples_card_10 : (altTriples 10).card = 8 := by rw [altTriples_card_eq_sum]; decide
lemma wpTriples_card_10 : (wpTriples 10).card = 22 := by rw [wpTriples_card_eq_sum]; decide

private lemma homogeneous_mem_span_e6MonPoly (K : Type*) [CommRing K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) :
    f ∈ Submodule.span K (e6MonPoly K '' (triplesOfDeg d : Set (ℕ × ℕ × ℕ))) := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = d := by
    have hd := hf (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hd
  have hmon : MvPolynomial.monomial s (f.coeff s) = (f.coeff s) • e6MonPoly K (s 0, s 1, s 2) := by
    rw [MvPolynomial.monomial_eq, smul_eq_C_mul, e6MonPoly_apply,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rw [hmon]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨(s 0, s 1, s 2), Finset.mem_coe.mpr (mem_triplesOfDeg_iff.mpr hdeg), rfl⟩

private lemma projSym_e6MonPoly_mem_span (K : Type*) [CommRing K] {d : ℕ}
    {m : ℕ × ℕ × ℕ} (hm : m.1 + m.2.1 + m.2.2 = d) :
    projSym K (e6MonPoly K m) ∈
      Submodule.span K ((fun p ↦ projSym K (e6MonPoly K p)) ''
        (symTriples d : Set (ℕ × ℕ × ℕ))) := by
  rcases m with ⟨a, b, c⟩
  dsimp only at hm
  have hmem (u v w : ℕ) (hsum : u + v + w = d) (huv : u ≤ v) (hvw : v ≤ w) :
      projSym K (e6MonPoly K (u, v, w)) ∈
        Submodule.span K ((fun p ↦ projSym K (e6MonPoly K p)) ''
          (symTriples d : Set (ℕ × ℕ × ℕ))) :=
    Submodule.subset_span ⟨(u, v, w),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_triplesOfDeg_iff.mpr hsum, huv, hvw⟩), rfl⟩
  have hcyc (x y z : ℕ) :
      projSym K (e6MonPoly K (x, y, z)) = projSym K (e6MonPoly K (z, x, y)) := by
    rw [← projSym_s3Act_cyc, s3Act_cyc_e6MonPoly]
  have hswp (x y z : ℕ) :
      projSym K (e6MonPoly K (x, y, z)) = projSym K (e6MonPoly K (z, y, x)) := by
    rw [← projSym_s3Act_swp, s3Act_swp_e6MonPoly]
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact hmem a b c hm hab hbc
  · exact hmem a b c hm hab hbc
  · rw [hswp, hcyc]; exact hmem a c b (by omega) hac hcb
  · rw [hcyc]; exact hmem c a b (by omega) hca hab
  · rw [hcyc, hswp]; exact hmem b a c (by omega) hba hac
  · rw [hcyc, hcyc]; exact hmem b c a (by omega) hbc hca
  · rw [hcyc, hswp]; exact hmem b a c (by omega) hba hac
  · rw [hswp]; exact hmem c b a (by omega) hcb hba

private lemma projAlt_e6MonPoly_eq_zero_of_eq (K : Type*) [CommRing K] {a b c : ℕ}
    (h : a = b ∨ b = c ∨ a = c) :
    projAlt K (e6MonPoly K (a, b, c)) = 0 := by
  have h0 : s3Act (cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) = e6MonPoly K (a, c, b) := by
    rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc_e6MonPoly]
  have h1 : s3Act (cycPerm * cycPerm * swap02Perm) (e6MonPoly K (a, b, c)) =
      e6MonPoly K (b, a, c) := by
    rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc2_e6MonPoly]
  simp only [projAlt_apply, s3Act_cyc_e6MonPoly, s3Act_cyc2_e6MonPoly, s3Act_swp_e6MonPoly, h0, h1]
  rcases h with rfl | rfl | rfl <;> ring

private lemma projAlt_e6MonPoly_mem_span (K : Type*) [CommRing K] {d : ℕ}
    {m : ℕ × ℕ × ℕ} (hm : m.1 + m.2.1 + m.2.2 = d) :
    projAlt K (e6MonPoly K m) ∈
      Submodule.span K ((fun p ↦ projAlt K (e6MonPoly K p)) ''
        (altTriples d : Set (ℕ × ℕ × ℕ))) := by
  rcases m with ⟨a, b, c⟩
  dsimp only at hm
  by_cases heq : a = b ∨ b = c ∨ a = c
  · rw [projAlt_e6MonPoly_eq_zero_of_eq K heq]; exact Submodule.zero_mem _
  push Not at heq
  rcases heq with ⟨hab_ne, hbc_ne, hac_ne⟩
  have hmem (u v w : ℕ) (hsum : u + v + w = d) (huv : u < v) (hvw : v < w) :
      projAlt K (e6MonPoly K (u, v, w)) ∈
        Submodule.span K ((fun p ↦ projAlt K (e6MonPoly K p)) ''
          (altTriples d : Set (ℕ × ℕ × ℕ))) :=
    Submodule.subset_span ⟨(u, v, w),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_triplesOfDeg_iff.mpr hsum, huv, hvw⟩), rfl⟩
  have hcyc (x y z : ℕ) :
      projAlt K (e6MonPoly K (x, y, z)) = projAlt K (e6MonPoly K (z, x, y)) := by
    rw [← projAlt_s3Act_cyc, s3Act_cyc_e6MonPoly]
  have hswp (x y z : ℕ) :
      projAlt K (e6MonPoly K (x, y, z)) = -projAlt K (e6MonPoly K (z, y, x)) := by
    rw [← neg_neg (projAlt K (e6MonPoly K (x, y, z))), ← projAlt_s3Act_swp, s3Act_swp_e6MonPoly]
  rcases lt_or_gt_of_ne hab_ne with hab | hba <;>
    rcases lt_or_gt_of_ne hbc_ne with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac_ne with hac | hca
  · exact hmem a b c hm hab hbc
  · omega
  · rw [hswp, hcyc]; exact Submodule.neg_mem _ (hmem a c b (by omega) hac hcb)
  · rw [hcyc]; exact hmem c a b (by omega) hca hab
  · rw [hcyc, hswp]; exact Submodule.neg_mem _ (hmem b a c (by omega) hba hac)
  · rw [hcyc, hcyc]; exact hmem b c a (by omega) hbc hca
  · omega
  · rw [hswp]; exact Submodule.neg_mem _ (hmem c b a (by omega) hcb hba)

private lemma projWp_e6MonPoly_mem_span (K : Type*) [CommRing K] {d : ℕ}
    {m : ℕ × ℕ × ℕ} (hm : m.1 + m.2.1 + m.2.2 = d) :
    projWp K (e6MonPoly K m) ∈
      Submodule.span K ((fun p ↦ projWp K (e6MonPoly K p)) ''
        (wpTriples d : Set (ℕ × ℕ × ℕ))) := by
  rcases m with ⟨a, b, c⟩
  dsimp only at hm
  have hmem (u v w : ℕ) (hsum : u + v + w = d) (huw : u < w) (huv : u ≤ v) :
      projWp K (e6MonPoly K (u, v, w)) ∈
        Submodule.span K ((fun p ↦ projWp K (e6MonPoly K p)) ''
          (wpTriples d : Set (ℕ × ℕ × ℕ))) :=
    Submodule.subset_span ⟨(u, v, w),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_triplesOfDeg_iff.mpr hsum, huw, huv⟩), rfl⟩
  have hswp (x y z : ℕ) :
      projWp K (e6MonPoly K (x, y, z)) = projWp K (e6MonPoly K (z, y, x)) := by
    rw [← projWp_s3Act_swp, s3Act_swp_e6MonPoly]
  have hsum_eq (x y z : ℕ) :
      projWp K (e6MonPoly K (x, y, z)) =
        -projWp K (e6MonPoly K (z, x, y)) - projWp K (e6MonPoly K (y, z, x)) := by
    have hs := projWp_cyc_sum (e6MonPoly K (x, y, z))
    rw [s3Act_cyc_e6MonPoly, s3Act_cyc2_e6MonPoly] at hs
    linear_combination hs
  by_cases h1 : a < c ∧ a ≤ b
  · exact hmem a b c hm h1.1 h1.2
  · by_cases h2 : c < a ∧ c ≤ b
    · rw [hswp]; exact hmem c b a (by omega) h2.1 h2.2
    · by_cases hac : a = c
      · subst hac
        rcases lt_trichotomy a b with hab | rfl | hba
        · rw [hsum_eq, hswp b a a]
          exact Submodule.sub_mem _ (Submodule.neg_mem _ (hmem a a b (by omega) hab le_rfl))
            (hmem a a b (by omega) hab le_rfl)
        · have hzero : projWp K (e6MonPoly K (a, a, a)) = 0 := by
            have h0 : s3Act (cycPerm * swap02Perm) (e6MonPoly K (a, a, a)) =
                e6MonPoly K (a, a, a) := by
              rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc_e6MonPoly]
            have h1' : s3Act (cycPerm * cycPerm * swap02Perm) (e6MonPoly K (a, a, a)) =
                e6MonPoly K (a, a, a) := by
              rw [s3Act_mul, s3Act_swp_e6MonPoly, s3Act_cyc2_e6MonPoly]
            simp only [projWp_apply, s3Act_cyc_e6MonPoly, s3Act_cyc2_e6MonPoly,
              s3Act_swp_e6MonPoly, h0, h1', smul_eq_C_mul, map_ofNat]
            ring
          rw [hzero]; exact Submodule.zero_mem _
        · rw [hsum_eq, hswp a a b]
          exact Submodule.sub_mem _ (Submodule.neg_mem _ (hmem b a a (by omega) hba hba.le))
            (hmem b a a (by omega) hba hba.le)
      · have hba : b < a := by omega
        have hbc : b < c := by omega
        rw [hsum_eq, hswp c a b]
        exact Submodule.sub_mem _
          (Submodule.neg_mem _ (hmem b a c (by omega) hbc hba.le))
          (hmem b c a (by omega) hba hbc.le)

/-! ### 3. Rank-nullity dimension bounds and vanishing in degrees $\le 7$ -/

/-- A family of $n$ polynomials whose evaluation matrix on $n$ points has nonzero determinant is
linearly independent over $K$. -/
lemma linearIndependent_of_eval_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (pts : Fin n → Fin 3 → K) (funs : Fin n → MvPolynomial (Fin 3) K)
    (hdet : (Matrix.of fun i j ↦ eval (pts i) (funs j)).det ≠ 0) :
    LinearIndependent K funs := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ eval (pts i) (funs j)
  have hmul : M.mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    have hi := congr_arg (eval (pts i)) hc
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_zero] at hi
    simpa [mul_comm] using hi
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hvec : c = 0 := by
    have := congr_arg (M⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  intro j; exact congr_fun hvec j

private lemma finrank_ideal_inter_span_le {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)
    (d M n : ℕ) (S : Finset (MvPolynomial (Fin 3) K))
    (hScard : S.card ≤ M)
    (pts : Fin n → Fin 48) (funs : Fin n → MvPolynomial (Fin 3) K)
    (hfuns_mem : ∀ j, funs j ∈ Submodule.span K (S : Set (MvPolynomial (Fin 3) K)))
    (hdet : (Matrix.of fun i j ↦
      eval (liftVec hs ht (e6TripleRaw (pts i))) (funs j)).det ≠ 0) :
    Module.finrank K
      (↥((e6Ideal hs ht).restrictScalars K ⊓
        MvPolynomial.homogeneousSubmodule (Fin 3) K d ⊓
        Submodule.span K (S : Set (MvPolynomial (Fin 3) K)))) ≤ M - n := by
  let V : Submodule K (MvPolynomial (Fin 3) K) := Submodule.span K (S : Set _)
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K S.finite_toSet
  let ev : V →ₗ[K] (Fin n → K) :=
    { toFun := fun f i ↦ eval (liftVec hs ht (e6TripleRaw (pts i))) f.1
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp [smul_eq_C_mul] }
  let W : Submodule K V :=
    ((e6Ideal hs ht).restrictScalars K ⊓
      MvPolynomial.homogeneousSubmodule (Fin 3) K d).comap V.subtype
  have hW_le_ker : W ≤ LinearMap.ker ev := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext i
    exact (mem_e6Ideal_iff_of_isHomogeneous hs ht hf.2).mp hf.1 (pts i)
  have hW_iso :
      Module.finrank K
        (↥((e6Ideal hs ht).restrictScalars K ⊓
          MvPolynomial.homogeneousSubmodule (Fin 3) K d ⊓ V)) = Module.finrank K W := by
    let e : ↥((e6Ideal hs ht).restrictScalars K ⊓
        MvPolynomial.homogeneousSubmodule (Fin 3) K d ⊓ V) ≃ₗ[K] W :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  have hlin : LinearIndependent K fun j : Fin n ↦ ev ⟨funs j, hfuns_mem j⟩ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Mmat : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ eval (liftVec hs ht (e6TripleRaw (pts i))) (funs j)
    have hmul : Mmat.mulVec c = 0 := by
      ext i
      have hi := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ev,
        LinearMap.coe_mk, AddHom.coe_mk] at hi
      simpa [Matrix.mulVec, dotProduct, Mmat, mul_comm] using hi
    have hunit : IsUnit Mmat.det := isUnit_iff_ne_zero.mpr hdet
    have hvec : c = 0 := by
      have := congr_arg (Mmat⁻¹.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mmat hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    intro j; exact congr_fun hvec j
  have hrange : n ≤ Module.finrank K (LinearMap.range ev) := by
    let g : Fin n → LinearMap.range ev := fun j ↦ ⟨ev ⟨funs j, hfuns_mem j⟩, ⟨_, rfl⟩⟩
    have hlin' : LinearIndependent K g := hlin.of_comp (LinearMap.range ev).subtype
    have hle := hlin'.fintype_card_le_finrank
    simpa using hle
  have hV_le : Module.finrank K V ≤ M := by
    have h1 := finrank_span_le_card (R := K) (S : Set (MvPolynomial (Fin 3) K))
    have h2 : (S : Set (MvPolynomial (Fin 3) K)).toFinset.card = S.card := by simp
    exact (h1.trans_eq h2).trans hScard
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hW_le : Module.finrank K W ≤ Module.finrank K (LinearMap.ker ev) :=
    Submodule.finrank_mono hW_le_ker
  rw [hW_iso]
  omega

/-- General $S_3$-isotypic rank-nullity bound on the $K$-dimension of the degree-$d$ homogeneous
component $(I_{E6})_d$ from full-rank evaluation certificates in each isotypic piece. -/
lemma finrank_e6Ideal_deg_le {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (d mSym mAlt mWp nSym nAlt nWp : ℕ)
    (hSymCard : (symTriples d).card ≤ mSym)
    (hAltCard : (altTriples d).card ≤ mAlt)
    (hWpCard : (wpTriples d).card ≤ mWp)
    (hSymCert : ∃ (pts : Fin nSym → Fin 48) (mons : Fin nSym → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = d) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalSymE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0)
    (hAltCert : ∃ (pts : Fin nAlt → Fin 48) (mons : Fin nAlt → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = d) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalAltE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0)
    (hWpCert : ∃ (pts : Fin nWp → Fin 48) (mons : Fin nWp → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = d) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalWpE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0) :
    FiniteDimensional K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K d)) ∧
    Module.finrank K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K d)) ≤
      (mSym - nSym) + (mAlt - nAlt) + 2 * (mWp - nWp) := by
  classical
  let Id := (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K d
  let SSym := (symTriples d).image fun m ↦ projSym K (e6MonPoly K m)
  let SAlt := (altTriples d).image fun m ↦ projAlt K (e6MonPoly K m)
  let SWp := (wpTriples d).image fun m ↦ projWp K (e6MonPoly K m)
  let VSym := Submodule.span K (SSym : Set (MvPolynomial (Fin 3) K))
  let VAlt := Submodule.span K (SAlt : Set (MvPolynomial (Fin 3) K))
  let VWp := Submodule.span K (SWp : Set (MvPolynomial (Fin 3) K))
  have : FiniteDimensional K VSym := FiniteDimensional.span_of_finite K SSym.finite_toSet
  have : FiniteDimensional K VAlt := FiniteDimensional.span_of_finite K SAlt.finite_toSet
  have : FiniteDimensional K VWp := FiniteDimensional.span_of_finite K SWp.finite_toSet
  have hSym_coe : (SSym : Set (MvPolynomial (Fin 3) K)) =
      (fun p ↦ projSym K (e6MonPoly K p)) '' (symTriples d : Set (ℕ × ℕ × ℕ)) := by
    simp [SSym]
  have hAlt_coe : (SAlt : Set (MvPolynomial (Fin 3) K)) =
      (fun p ↦ projAlt K (e6MonPoly K p)) '' (altTriples d : Set (ℕ × ℕ × ℕ)) := by
    simp [SAlt]
  have hWp_coe : (SWp : Set (MvPolynomial (Fin 3) K)) =
      (fun p ↦ projWp K (e6MonPoly K p)) '' (wpTriples d : Set (ℕ × ℕ × ℕ)) := by
    simp [SWp]
  have hSym_mem : ∀ {f : MvPolynomial (Fin 3) K}, f.IsHomogeneous d → projSym K f ∈ VSym := by
    intro f hf
    have hspan := homogeneous_mem_span_e6MonPoly K hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨m, hm, rfl⟩
      rw [show VSym = Submodule.span K ((fun p ↦ projSym K (e6MonPoly K p)) ''
        (symTriples d : Set (ℕ × ℕ × ℕ))) by simp only [VSym, hSym_coe]]
      exact projSym_e6MonPoly_mem_span K (mem_triplesOfDeg_iff.mp (Finset.mem_coe.mp hm))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hAlt_mem : ∀ {f : MvPolynomial (Fin 3) K}, f.IsHomogeneous d → projAlt K f ∈ VAlt := by
    intro f hf
    have hspan := homogeneous_mem_span_e6MonPoly K hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨m, hm, rfl⟩
      rw [show VAlt = Submodule.span K ((fun p ↦ projAlt K (e6MonPoly K p)) ''
        (altTriples d : Set (ℕ × ℕ × ℕ))) by simp only [VAlt, hAlt_coe]]
      exact projAlt_e6MonPoly_mem_span K (mem_triplesOfDeg_iff.mp (Finset.mem_coe.mp hm))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hWp_mem : ∀ {f : MvPolynomial (Fin 3) K}, f.IsHomogeneous d → projWp K f ∈ VWp := by
    intro f hf
    have hspan := homogeneous_mem_span_e6MonPoly K hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨m, hm, rfl⟩
      rw [show VWp = Submodule.span K ((fun p ↦ projWp K (e6MonPoly K p)) ''
        (wpTriples d : Set (ℕ × ℕ × ℕ))) by simp only [VWp, hWp_coe]]
      exact projWp_e6MonPoly_mem_span K (mem_triplesOfDeg_iff.mp (Finset.mem_coe.mp hm))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  let ISym := Id ⊓ VSym
  let IAlt := Id ⊓ VAlt
  let IWp := Id ⊓ VWp
  have : FiniteDimensional K ISym :=
    Submodule.finiteDimensional_of_le (inf_le_right : ISym ≤ VSym)
  have : FiniteDimensional K IAlt :=
    Submodule.finiteDimensional_of_le (inf_le_right : IAlt ≤ VAlt)
  have : FiniteDimensional K IWp :=
    Submodule.finiteDimensional_of_le (inf_le_right : IWp ≤ VWp)
  let Φ : Id →ₗ[K] (ISym × IAlt × IWp × IWp) :=
    { toFun := fun f ↦
        (⟨projSym K f.1, ⟨projSym_mem_e6Ideal hs ht f.2.2 f.2.1,
            isHomogeneous_projSym f.2.2⟩, hSym_mem f.2.2⟩,
         ⟨projAlt K f.1, ⟨projAlt_mem_e6Ideal hs ht f.2.2 f.2.1,
            isHomogeneous_projAlt f.2.2⟩, hAlt_mem f.2.2⟩,
         ⟨projWp K f.1, ⟨projWp_mem_e6Ideal hs ht f.2.2 f.2.1,
            isHomogeneous_projWp f.2.2⟩, hWp_mem f.2.2⟩,
         ⟨projWp K (s3Act (cycPerm * cycPerm) f.1),
          ⟨projWp_mem_e6Ideal hs ht (isHomogeneous_s3Act _ f.2.2)
            (s3Act_mem_e6Ideal hs ht _ f.2.2 f.2.1),
           isHomogeneous_projWp (isHomogeneous_s3Act _ f.2.2)⟩,
          hWp_mem (isHomogeneous_s3Act _ f.2.2)⟩)
      map_add' := fun f g ↦ by
        ext <;> simp [map_add]
      map_smul' := fun c f ↦ by
        ext <;> simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : projSym K f.1 = 0 := congr_arg (fun x ↦ x.1.1) hf
    have h2 : projAlt K f.1 = 0 := congr_arg (fun x ↦ x.2.1.1) hf
    have h3 : projWp K f.1 = 0 := congr_arg (fun x ↦ x.2.2.1.1) hf
    have h4 : projWp K (s3Act (cycPerm * cycPerm) f.1) = 0 := congr_arg (fun x ↦ x.2.2.2.1) hf
    exact Subtype.ext (eq_zero_of_isotypic_zero h1 h2 h3 h4)
  have hFD : FiniteDimensional K Id := FiniteDimensional.of_injective Φ hΦ_inj
  have hfin_le : Module.finrank K Id ≤
      Module.finrank K ISym + Module.finrank K IAlt + 2 * Module.finrank K IWp := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    simp only [Module.finrank_prod] at h1
    omega
  rcases hSymCert with ⟨ptsS, monsS, hdegS, hdetS⟩
  have hISym_le : Module.finrank K ISym ≤ mSym - nSym :=
    finrank_ideal_inter_span_le hs ht d mSym nSym SSym
      (Finset.card_image_le.trans hSymCard) ptsS (fun j ↦ projSym K (e6MonPoly K (monsS j)))
      (fun j ↦ by
        rw [hSym_coe]; exact projSym_e6MonPoly_mem_span K (hdegS j))
      (by simpa only [eval_projSym_e6MonPoly] using hdetS)
  rcases hAltCert with ⟨ptsA, monsA, hdegA, hdetA⟩
  have hIAlt_le : Module.finrank K IAlt ≤ mAlt - nAlt :=
    finrank_ideal_inter_span_le hs ht d mAlt nAlt SAlt
      (Finset.card_image_le.trans hAltCard) ptsA (fun j ↦ projAlt K (e6MonPoly K (monsA j)))
      (fun j ↦ by
        rw [hAlt_coe]; exact projAlt_e6MonPoly_mem_span K (hdegA j))
      (by simpa only [eval_projAlt_e6MonPoly] using hdetA)
  rcases hWpCert with ⟨ptsW, monsW, hdegW, hdetW⟩
  have hIWp_le : Module.finrank K IWp ≤ mWp - nWp :=
    finrank_ideal_inter_span_le hs ht d mWp nWp SWp
      (Finset.card_image_le.trans hWpCard) ptsW (fun j ↦ projWp K (e6MonPoly K (monsW j)))
      (fun j ↦ by
        rw [hWp_coe]; exact projWp_e6MonPoly_mem_span K (hdegW j))
      (by simpa only [eval_projWp_e6MonPoly] using hdetW)
  refine ⟨hFD, ?_⟩
  change Module.finrank K Id ≤ (mSym - nSym) + (mAlt - nAlt) + 2 * (mWp - nWp)
  omega

/-- The defining ideal $I_{E6}$ contains no nonzero homogeneous polynomial of degree $\le 7$. -/
theorem eq_zero_of_mem_e6Ideal_of_le_seven {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {d : ℕ} (hd : d ≤ 7)
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hmem : f ∈ e6Ideal hs ht) :
    f = 0 := by
  have h7 := finrank_e6Ideal_deg_le hs ht 7 8 4 12 8 4 12
    symTriples_card_7.le altTriples_card_7.le wpTriples_card_7.le
    (exists_deg7Sym_det_ne_zero hs ht) (exists_deg7Alt_det_ne_zero hs ht)
    (exists_deg7Wp_det_ne_zero hs ht)
  have hrank0 :
      Module.finrank K
        (↥((e6Ideal hs ht).restrictScalars K ⊓
          MvPolynomial.homogeneousSubmodule (Fin 3) K 7)) = 0 := by
    omega
  have : FiniteDimensional K
      (↥((e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 7)) :=
    h7.1
  have hbot :
      (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 7 = ⊥ :=
    Submodule.finrank_eq_zero.mp hrank0
  have hmul_hom : (X 0 ^ (7 - d) * f).IsHomogeneous 7 := by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin 3) (7 - d)).mul hf
    rwa [Nat.sub_add_cancel hd] at this
  have hmul_mem :
      X 0 ^ (7 - d) * f ∈
        (e6Ideal hs ht).restrictScalars K ⊓ MvPolynomial.homogeneousSubmodule (Fin 3) K 7 :=
    ⟨Ideal.mul_mem_left _ _ hmem, hmul_hom⟩
  rw [hbot, Submodule.mem_bot] at hmul_mem
  have hX0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ (7 - d) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
  exact (mul_eq_zero.mp hmul_mem).resolve_left hX0

end Papers.arxiv_2510_17029

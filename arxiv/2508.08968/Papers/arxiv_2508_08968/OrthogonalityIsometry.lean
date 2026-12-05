module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2508_08968.UniformityNorms

/-!
# Orthogonality of Characters and Fourier Isometry

Formalization of Section 4 ("Orthogonality and Isometry"), Section 1 Parseval specializations,
and the Section 5 signed-dual identity (`main.tex` line 739) of Martin Niepel's *Parseval-type
identities for Gowers uniformity norms in finite abelian groups* (`arXiv:2508.08968v1`) under
standard Lean axioms.

## Main declarations

* `charFnCube`, `char_mul_conj_eq_sub_left`, `char_mul_conj_eq_sub_right`,
  `multDeriv_charFnCube_split`, `multDeriv_charFnCube_split_cube`,
  `cubeInnerProd_charFnCube_split`: character-cube evaluation, character-pair identities,
  Proposition `\ref{prop:charsplit}`, and Corollary `\ref{cor:split}`.
* `cubeInnerProd_charFnCube_of_mem`, `cubeInnerProd_charFnCube_of_notMem`,
  `HasExactCubeDegree`, `existsUnique_hasExactCubeDegree`, `orthogonality_lemma`,
  `lem_orth_step_degree_drop_example`, `signedDualSubgroup_higherDegreeCube`:
  Lemma `\ref{lem:orth}` (Orthogonality Lemma), coordinate degree-drop witness, and signed-dual
  subgroup identity $\mathcal{P}^{A,l}(G)^{\perp_{\mathrm{sign}}} =
  \mathcal{P}^{A,|A|-l-1}(\widehat{G})$.
* `fourierCube`, `cubeInnerProd_eq_dualCubeInnerProd_fourierCube`,
  `cubeInnerProd_eq_dualCubeInnerProd_fourierCube_via_poisson`, `parseval_gowers_innerProd`:
  Theorem `\ref{thm:f=fhat}` (`\eqref{ParsId}`) via Section 4 Fourier inversion and via
  Section 5 higher-order Poisson summation.
* `uNorm_eq_dualUNorm_fourierCoeff`, `fourierUniformityLinearEquiv`,
  `norm_fourierUniformityLinearEquiv`, `fourierUniformityIsometryEquiv`,
  `isometry_fourierUniformityLinearEquiv`: Corollary 4.6 Fourier isometry.
* `parseval_innerProd_fin_one_zero`, `parseval_uNorm_fin_one_zero`,
  `gowersNorm_two_eq_fourier_l4`, `uNorm_fin_three_one_eq_dualUNorm`,
  `gowersNorm_three_eq_dualUNorm`, `gowersNorm_three_eq_sqrt_card_mul_gowersNorm_fourierCoeff`,
  `dualUNorm_zero_eq_lp`, `uNorm_fin_pred_eq_dual_lp`, `uNorm_fin_succ_le_pred`,
  `gowersNorm_three_zmod3_indicator_nonvacuous`: Section 1 specializations, Remark 4.7 norm
  monotonicity, and non-vacuity on $\mathbb{Z}/3\mathbb{Z}$.

## Source correspondence

* `main.tex`:
  * Section 1, eqs. `\eqref{ParsId}` and `(1.2)` (lines 55–63): `parseval_gowers_innerProd`,
    `parseval_innerProd_fin_one_zero`, `parseval_uNorm_fin_one_zero`,
    `gowersNorm_two_eq_fourier_l4`, `uNorm_fin_three_one_eq_dualUNorm`,
    `gowersNorm_three_eq_dualUNorm`,
    `gowersNorm_three_eq_sqrt_card_mul_gowersNorm_fourierCoeff`.
  * Proposition `\ref{prop:charsplit}` & Corollary `\ref{cor:split}` (lines 548–603):
    `charFnCube`, `char_mul_conj_eq_sub_left`, `char_mul_conj_eq_sub_right`,
    `multDeriv_charFnCube_split`, `multDeriv_charFnCube_split_cube`,
    `cubeInnerProd_charFnCube_split`.
  * Lemma `\ref{lem:orth}` & Section 5 line 739 (lines 611–662, 739):
    `cubeInnerProd_charFnCube_of_mem`, `cubeInnerProd_charFnCube_of_notMem`,
    `HasExactCubeDegree`, `existsUnique_hasExactCubeDegree`, `orthogonality_lemma`,
    `signedDualSubgroup_higherDegreeCube`.
  * Theorem `\ref{thm:f=fhat}`, Corollary 4.6 & Remark 4.7 (lines 672–703): `fourierCube`,
    `cubeInnerProd_eq_dualCubeInnerProd_fourierCube`, `uNorm_eq_dualUNorm_fourierCoeff`,
    `fourierUniformityLinearEquiv`, `fourierUniformityIsometryEquiv`,
    `isometry_fourierUniformityLinearEquiv`, `dualUNorm_zero_eq_lp`,
    `uNorm_fin_pred_eq_dual_lp`, `uNorm_fin_succ_le_pred`.

## Formalization Notes

* In `main.tex` lines 653–656 (inductive step of Lemma `\ref{lem:orth}` in
  `arXiv:2508.08968v1`), for $P$ of exact degree $k$ and arbitrary $i \in A$, $\delta_i P$ can
  have exact degree strictly below $k - 1$ (see `lem_orth_step_degree_drop_example`). Lemma
  `\ref{lem:orth}` itself holds unchanged via subgroup-membership induction on
  $P \in \mathcal{P}^{A, |A|-l-1}(\widehat{G})$.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Character Cubes, Pair Identities, and Splitting (Proposition 4.1 & Corollary 4.2) -/

section CharacterSplitting

/-- Function cube associated to an $A$-cube of additive characters $P : \{0,1\}^A \to \widehat{G}$,
sending $(\omega, x)$ to $P(\omega)(x)$. -/
def charFnCube {A G : Type*} [AddCommGroup G] (P : (A → Bool) → AddChar G ℂ) :
    (A → Bool) → G → ℂ := fun ω x ↦ P ω x

theorem charFnCube_def {A G : Type*} [AddCommGroup G] (P : (A → Bool) → AddChar G ℂ) :
    charFnCube P = fun ω x ↦ P ω x := by rfl

@[simp, grind =] theorem charFnCube_apply {A G : Type*} [AddCommGroup G]
    (P : (A → Bool) → AddChar G ℂ) (ω : A → Bool) (x : G) :
    charFnCube P ω x = P ω x := by rfl

@[simp] theorem charFnCube_zero {A G : Type*} [AddCommGroup G] :
    charFnCube (0 : (A → Bool) → AddChar G ℂ) = fun _ _ ↦ 1 := by ext ω x; simp

/-- Left character-pair factorization:
$\chi_\alpha(a)\,\overline{\chi_\beta(b)} = \chi_\alpha(a - b)\,(\chi_\alpha - \chi_\beta)(b)$. -/
theorem char_mul_conj_eq_sub_left {G : Type*} [AddCommGroup G] [Finite G]
    (χα χβ : AddChar G ℂ) (a b : G) :
    χα a * starRingEnd ℂ (χβ b) = χα (a - b) * (χα - χβ) b := by
  have h1 : χα (a - b) = χα a * χα (-b) := by rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  have h2 : (χα - χβ) b = χα b * starRingEnd ℂ (χβ b) := by
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
      AddChar.inv_apply_eq_conj]
  have h3 : χα (-b) * χα b = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [h1, h2]
  calc χα a * starRingEnd ℂ (χβ b)
      = χα a * (χα (-b) * χα b) * starRingEnd ℂ (χβ b) := by rw [h3, mul_one]
    _ = (χα a * χα (-b)) * (χα b * starRingEnd ℂ (χβ b)) := by ring

/-- Right character-pair factorization:
$\chi_\alpha(a)\,\overline{\chi_\beta(b)} = (\chi_\alpha - \chi_\beta)(a)\,\chi_\beta(a - b)$. -/
theorem char_mul_conj_eq_sub_right {G : Type*} [AddCommGroup G] [Finite G]
    (χα χβ : AddChar G ℂ) (a b : G) :
    χα a * starRingEnd ℂ (χβ b) = (χα - χβ) a * χβ (a - b) := by
  have h1 : (χα - χβ) a = χα a * χβ (-a) := by
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply]
  have h2 : χβ (a - b) = χβ a * starRingEnd ℂ (χβ b) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  have h3 : χβ (-a) * χβ a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [h1, h2]
  calc χα a * starRingEnd ℂ (χβ b)
      = χα a * (χβ (-a) * χβ a) * starRingEnd ℂ (χβ b) := by rw [h3, mul_one]
    _ = (χα a * χβ (-a)) * (χβ a * starRingEnd ℂ (χβ b)) := by ring

/-- Coordinate factorization of the multiplicative discrete derivative of a character cube:
$\overline{\Delta}^A_p(P) = \overline{\Delta}^{A \setminus \{i\}}_{\delta_i p}(P \circ s_i^0)\,
\overline{\Delta}^{A \setminus \{i\}}_{p \circ s_i^1}(\delta_i P)$. -/
theorem multDeriv_charFnCube_split {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (i : A) (p : (A → Bool) → G) (P : (A → Bool) → AddChar G ℂ) :
    multDeriv p (charFnCube P) =
      multDeriv (boundaryCoord i p) (charFnCube (faceRestrict i false P)) *
        multDeriv (faceRestrict i true p) (charFnCube (boundaryCoord i P)) := by
  rw [multDeriv_split_coord i p (charFnCube P), multDeriv_apply, multDeriv_apply,
    map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ ↦ ?_
  have hconj : ∀ (b : Bool) (z : ℂ),
      starRingEnd ℂ (signConj b z) = signConj b (starRingEnd ℂ z) :=
    fun b z ↦ by cases b <;> simp
  rw [hconj, ← signConj_mul, ← signConj_mul]
  refine congrArg (signConj (weightOdd ω')) ?_
  simp only [charFnCube_apply, faceRestrict_apply, boundaryCoord_apply]
  exact char_mul_conj_eq_sub_left (P (faceIncl i false ω')) (P (faceIncl i true ω'))
    (p (faceIncl i false ω')) (p (faceIncl i true ω'))

/-- Degree-preserving form of character-cube multiplicative derivative splitting for
$p \in \mathcal{P}^{A,l}(G)$. -/
theorem multDeriv_charFnCube_split_cube {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (i : A) (l : ℤ) (p : higherDegreeCube A l G)
    (P : (A → Bool) → AddChar G ℂ) :
    multDeriv p.1 (charFnCube P) =
      multDeriv (boundaryCoordCube i l p).1 (charFnCube (faceRestrict i false P)) *
        multDeriv (faceRestrictCube i true l p).1 (charFnCube (boundaryCoord i P)) :=
  multDeriv_charFnCube_split i p.1 P

/-- Multiplicativity of `p ↦ multDeriv p (charFnCube P)` with respect to point-cube addition. -/
theorem multDeriv_add_pt_charFnCube {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]
    (p q : (A → Bool) → G) (P : (A → Bool) → AddChar G ℂ) :
    multDeriv (p + q) (charFnCube P) = multDeriv p (charFnCube P) * multDeriv q (charFnCube P) := by
  rw [multDeriv_apply, multDeriv_apply, multDeriv_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ ↦ ?_
  rw [charFnCube_apply, charFnCube_apply, charFnCube_apply, Pi.add_apply,
    AddChar.map_add_eq_mul, signConj_mul]

/-- Splitting of the $2^{|A|}$-ary inner product of a character cube along coordinate `i`:
$\langle P \rangle_{A,l} = \langle \delta_i P \rangle_{A \setminus \{i\}, l}\,
\langle P \circ s_i^0 \rangle_{A \setminus \{i\}, l-1}$. -/
theorem cubeInnerProd_charFnCube_split {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (i : A) (l : ℤ) (P : (A → Bool) → AddChar G ℂ) :
    cubeInnerProd l (charFnCube P) =
      cubeInnerProd l (charFnCube (boundaryCoord i P)) *
        cubeInnerProd (l - 1) (charFnCube (faceRestrict i false P)) := by
  classical
  let H := higherDegreeCube A l G
  let H₁ := higherDegreeCube {a : A // a ≠ i} l G
  let H₂ := higherDegreeCube {a : A // a ≠ i} (l - 1) G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype H₁ := Fintype.ofFinite H₁
  let _ : Fintype H₂ := Fintype.ofFinite H₂
  have heq : 𝔼 p : H, multDeriv p.1 (charFnCube P) =
      𝔼 q : H₁ × H₂, multDeriv q.1.1 (charFnCube (boundaryCoord i P)) *
        multDeriv q.2.1 (charFnCube (faceRestrict i false P)) :=
    Fintype.expect_equiv (higherDegreeCubeDecompEquiv i l).toEquiv _ _ fun p ↦ by
      rw [multDeriv_charFnCube_split_cube i l p P, mul_comm]; rfl
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, heq,
    ← Finset.univ_product_univ, Finset.expect_product]
  dsimp only
  rw [← Fintype.expect_mul_expect, cubeInnerProd_apply, cubeInnerProd_apply,
    subgroupExpect_eq_fintype_expect, subgroupExpect_eq_fintype_expect]

end CharacterSplitting

/-! ### Orthogonality Lemma (Lemma 4.3) and Signed Dual of Higher-Degree Cubes -/

section Orthogonality

private lemma cubeInnerProd_charFnCube_of_le_neg_one {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] {l : ℤ} (hl : l ≤ -1) (P : (A → Bool) → AddChar G ℂ) :
    cubeInnerProd l (charFnCube P) = 1 := by
  have hcongr : subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (charFnCube P)) =
      subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (fun _ _ ↦ (1 : ℂ))) :=
    subgroupExpect_congr (higherDegreeCube A l G) fun p hp ↦ by
      rw [higherDegreeCube_of_le_neg_one hl, AddSubgroup.mem_bot] at hp
      subst hp; rw [multDeriv_const_one, multDeriv_apply]
      exact Finset.prod_eq_one fun ω _ ↦ by simp
  rw [cubeInnerProd_apply, hcongr, ← cubeInnerProd_apply, cubeInnerProd_const_one]

private theorem cubeInnerProd_charFnCube_of_mem_aux {G : Type*} [AddCommGroup G] [Finite G] :
    ∀ (n : ℕ) (A : Type*) [Fintype A] [DecidableEq A], Fintype.card A = n →
      ∀ (l : ℤ) (P : (A → Bool) → AddChar G ℂ),
        P ∈ higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ) →
          cubeInnerProd l (charFnCube P) = 1
  | 0, A, _, _, hcard, l, P, hP => by
      by_cases hl : l ≤ -1
      · exact cubeInnerProd_charFnCube_of_le_neg_one hl P
      · rw [higherDegreeCube_of_le_neg_one (by omega), AddSubgroup.mem_bot] at hP
        subst hP; rw [charFnCube_zero, cubeInnerProd_const_one]
  | n + 1, A, _, _, hcard, l, P, hP => by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
      have hcard' : Fintype.card {a : A // a ≠ i} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i); rw [Fintype.card_option] at h; omega
      have hδ : boundaryCoord i P ∈ higherDegreeCube {a : A // a ≠ i}
          ((Fintype.card {a : A // a ≠ i} : ℤ) - l - 1) (AddChar G ℂ) := by
        convert boundaryCoord_mem_higherDegreeCube (i := i) hP using 2; omega
      have h₀ : faceRestrict i false P ∈ higherDegreeCube {a : A // a ≠ i}
          ((Fintype.card {a : A // a ≠ i} : ℤ) - (l - 1) - 1) (AddChar G ℂ) := by
        convert faceRestrict_mem_higherDegreeCube (i := i) (b := false) hP using 2; omega
      rw [cubeInnerProd_charFnCube_split i l P,
        cubeInnerProd_charFnCube_of_mem_aux n {a : A // a ≠ i} hcard' l (boundaryCoord i P) hδ,
        cubeInnerProd_charFnCube_of_mem_aux n {a : A // a ≠ i} hcard' (l - 1)
          (faceRestrict i false P) h₀, mul_one]

/-- Positive half of character-cube orthogonality: if
$P \in \mathcal{P}^{A, |A|-l-1}(\widehat{G})$, then $\langle P \rangle_{A, l} = 1$. -/
theorem cubeInnerProd_charFnCube_of_mem {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) {P : (A → Bool) → AddChar G ℂ}
    (hP : P ∈ higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ)) :
    cubeInnerProd l (charFnCube P) = 1 :=
  cubeInnerProd_charFnCube_of_mem_aux (Fintype.card A) A rfl l P hP

private theorem cubeInnerProd_charFnCube_of_notMem_aux {G : Type*} [AddCommGroup G] [Finite G] :
    ∀ (n : ℕ) (A : Type*) [Fintype A] [DecidableEq A], Fintype.card A = n →
      ∀ (l : ℤ) (P : (A → Bool) → AddChar G ℂ),
        P ∉ higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ) →
          cubeInnerProd l (charFnCube P) = 0
  | 0, A, _, _, hcard, l, P, hP => by
      have hl : 0 ≤ l := by
        by_contra hlt
        exact hP (by rw [higherDegreeCube_top_of_card_le (by omega)]; exact AddSubgroup.mem_top P)
      let _ : IsEmpty A := Fintype.card_eq_zero_iff.mp hcard
      let _ : Fintype G := Fintype.ofFinite G
      classical
      have heq_ip : cubeInnerProd l (charFnCube P) = cubeInnerProd 0 (charFnCube P) := by
        rw [cubeInnerProd_apply, cubeInnerProd_apply,
          higherDegreeCube_top_of_card_le (by omega : (Fintype.card A : ℤ) ≤ l),
          higherDegreeCube_top_of_card_le (by omega : (Fintype.card A : ℤ) ≤ 0)]
      have hne0 : P ≠ 0 := fun h0 ↦ hP (by subst h0; exact zero_mem _)
      have hχ : P (fun _ ↦ false) ≠ 0 := fun h0 ↦ hne0 (funext fun ω ↦ by
        rw [show ω = fun _ ↦ false from funext fun a ↦ IsEmpty.elim ‹IsEmpty A› a, h0]; rfl)
      rw [heq_ip, cubeInnerProd_empty_zero]
      simp_rw [charFnCube_apply]
      rw [Fintype.expect_eq_sum_div_card, AddChar.sum_eq_ite,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hχ), zero_div]
  | n + 1, A, _, _, hcard, l, P, hP => by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
      have hcard' : Fintype.card {a : A // a ≠ i} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i); rw [Fintype.card_option] at h; omega
      have hnotboth : ¬ (boundaryCoord i P ∈ higherDegreeCube {a : A // a ≠ i}
              ((Fintype.card {a : A // a ≠ i} : ℤ) - l - 1) (AddChar G ℂ) ∧
            faceRestrict i false P ∈ higherDegreeCube {a : A // a ≠ i}
              ((Fintype.card {a : A // a ≠ i} : ℤ) - (l - 1) - 1) (AddChar G ℂ)) := by
        rintro ⟨hδ, h₀⟩
        set m : ℤ := (Fintype.card A : ℤ) - l - 1
        have hδ' : boundaryCoord i P ∈ higherDegreeCube {a : A // a ≠ i} (m - 1) (AddChar G ℂ) := by
          convert hδ using 2; omega
        have h₀' : faceRestrict i false P ∈ higherDegreeCube {a : A // a ≠ i} m (AddChar G ℂ) := by
          convert h₀ using 2; omega
        have h₁' : faceRestrict i true P ∈ higherDegreeCube {a : A // a ≠ i} m (AddChar G ℂ) := by
          rw [faceRestrict_true_eq_false_sub_boundaryCoord i P]
          exact sub_mem h₀' (higherDegreeCube_mono (by omega) hδ')
        let q := (higherDegreeCubeDecompEquiv i m).symm
          (⟨faceRestrict i true P, h₁'⟩, ⟨boundaryCoord i P, hδ'⟩)
        have hqP : q.1 = P := by
          ext ω x
          have hval := congrArg (· x) (higherDegreeCubeDecompEquiv_symm_apply i m
            (⟨faceRestrict i true P, h₁'⟩, ⟨boundaryCoord i P, hδ'⟩) ω)
          cases hω : ω i
          · have hrec : ω = faceIncl i false (projCompl i ω) :=
              hω ▸ (faceIncl_projCoord_projCompl i ω).symm
            simp only [hω, Bool.false_eq_true, ↓reduceIte, faceRestrict_apply, boundaryCoord_apply,
              add_sub_cancel] at hval
            exact hval.trans (by rw [← hrec])
          · have hrec : ω = faceIncl i true (projCompl i ω) :=
              hω ▸ (faceIncl_projCoord_projCompl i ω).symm
            simp only [hω, ↓reduceIte, faceRestrict_apply] at hval
            exact hval.trans (by rw [← hrec])
        exact hP (hqP ▸ q.2)
      rw [cubeInnerProd_charFnCube_split i l P]
      rcases not_and_or.mp hnotboth with hδ | h₀
      · rw [cubeInnerProd_charFnCube_of_notMem_aux n {a : A // a ≠ i} hcard' l
          (boundaryCoord i P) hδ, zero_mul]
      · rw [cubeInnerProd_charFnCube_of_notMem_aux n {a : A // a ≠ i} hcard' (l - 1)
          (faceRestrict i false P) h₀, mul_zero]

/-- Vanishing half of character-cube orthogonality: if
$P \notin \mathcal{P}^{A, |A|-l-1}(\widehat{G})$, then $\langle P \rangle_{A, l} = 0$. -/
theorem cubeInnerProd_charFnCube_of_notMem {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) {P : (A → Bool) → AddChar G ℂ}
    (hP : P ∉ higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ)) :
    cubeInnerProd l (charFnCube P) = 0 :=
  cubeInnerProd_charFnCube_of_notMem_aux (Fintype.card A) A rfl l P hP

/-- Exact filtration degree of an $A$-cube $P : \{0,1\}^A \to H$: $P$ lies in
$\mathcal{P}^{A,k}(H)$, and when $k \ge 0$ it does not lie in $\mathcal{P}^{A,k-1}(H)$. -/
def HasExactCubeDegree (A : Type*) [Fintype A] [DecidableEq A] (k : ℤ)
    {H : Type*} [AddCommGroup H] (P : (A → Bool) → H) : Prop :=
  P ∈ higherDegreeCube A k H ∧ (0 ≤ k → P ∉ higherDegreeCube A (k - 1) H)

theorem hasExactCubeDegree_def (A : Type*) [Fintype A] [DecidableEq A] (k : ℤ)
    {H : Type*} [AddCommGroup H] (P : (A → Bool) → H) :
    HasExactCubeDegree A k P =
      (P ∈ higherDegreeCube A k H ∧ (0 ≤ k → P ∉ higherDegreeCube A (k - 1) H)) := by rfl

@[simp, grind =] theorem hasExactCubeDegree_iff {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] {k : ℤ} {P : (A → Bool) → H} :
    HasExactCubeDegree A k P ↔
      P ∈ higherDegreeCube A k H ∧ (0 ≤ k → P ∉ higherDegreeCube A (k - 1) H) := Iff.rfl

/-- Every $A$-cube $P : \{0,1\}^A \to H$ has a unique exact cube degree
$k \in \{-1, 0, \dots, |A|\}$. -/
theorem existsUnique_hasExactCubeDegree {A H : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup H] (P : (A → Bool) → H) :
    ∃! k : ℤ, (-1 ≤ k ∧ k ≤ Fintype.card A) ∧ HasExactCubeDegree A k P := by
  classical
  have hex : ∃ n : ℕ, P ∈ higherDegreeCube A ((n : ℤ) - 1) H :=
    ⟨Fintype.card A + 1, by
      rw [higherDegreeCube_top_of_card_le (by omega)]; exact AddSubgroup.mem_top P⟩
  let n₀ := Nat.find hex
  have hn₀_spec : P ∈ higherDegreeCube A ((n₀ : ℤ) - 1) H := Nat.find_spec hex
  have hn₀_le : n₀ ≤ Fintype.card A + 1 := Nat.find_min' hex (by
    rw [higherDegreeCube_top_of_card_le (by omega)]; exact AddSubgroup.mem_top P)
  refine ⟨(n₀ : ℤ) - 1, ⟨⟨by omega, by omega⟩, hn₀_spec, fun hk₀ ↦ ?_⟩, ?_⟩
  · have heq : (((n₀ - 1 : ℕ) : ℤ) - 1) = ((n₀ : ℤ) - 1) - 1 := by omega
    rw [← heq]; exact Nat.find_min hex (by omega)
  · rintro k ⟨⟨hk_lo, _⟩, hk_mem, hk_min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (((k + 1).toNat : ℤ) - 1) = k := by omega
      exact Nat.find_min hex (by omega : (k + 1).toNat < n₀) (heq.symm ▸ hk_mem)
    · exact hk_min (by omega) (higherDegreeCube_mono (by omega) hn₀_spec)

/-- Orthogonality of character cubes with respect to the $2^{|A|}$-ary inner product:
for $P : \{0,1\}^A \to \widehat{G}$ of exact degree $k \in \{-1, \dots, |A|\}$ and
$l \in \{-1, \dots, |A|\}$, $\langle P \rangle_{A,l} = 1$ if $k + l < |A|$ and $0$ otherwise. -/
theorem orthogonality_lemma {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] {k l : ℤ}
    (hk : -1 ≤ k ∧ k ≤ Fintype.card A) (hl : -1 ≤ l ∧ l ≤ Fintype.card A)
    {P : (A → Bool) → AddChar G ℂ} (hP : HasExactCubeDegree A k P) :
    cubeInnerProd l (charFnCube P) = if k + l < Fintype.card A then 1 else 0 := by
  split_ifs with hlt
  · exact cubeInnerProd_charFnCube_of_mem l
      (higherDegreeCube_mono (by omega : k ≤ (Fintype.card A : ℤ) - l - 1) hP.1)
  · exact cubeInnerProd_charFnCube_of_notMem l
      (fun hmem ↦ hP.2 (by omega) (higherDegreeCube_mono (by omega) hmem))

/-- Witness on $G = \mathbb{Z}/2\mathbb{Z}$ and $A = \mathrm{Fin}\,2$ showing that a character
cube $P$ of exact degree $k = 1$ can have coordinate boundary $\delta_1 P = 0$ of exact degree
$-1 < k - 1$ along a coordinate on which $P$ does not depend. -/
theorem lem_orth_step_degree_drop_example :
    ∃ P : (Fin 2 → Bool) → AddChar (ZMod 2) ℂ,
      HasExactCubeDegree (Fin 2) 1 P ∧
        HasExactCubeDegree {a : Fin 2 // a ≠ 1} (-1) (boundaryCoord 1 P) ∧
        ¬ HasExactCubeDegree {a : Fin 2 // a ≠ 1} (1 - 1) (boundaryCoord 1 P) := by
  obtain ⟨χ, hχ⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [AddChar.card_eq, ZMod.card]; decide) (0 : AddChar (ZMod 2) ℂ)
  let Q : ({a : Fin 2 // a ≠ 1} → Bool) → AddChar (ZMod 2) ℂ :=
    fun ω' ↦ if ω' ⟨0, by decide⟩ then χ else 0
  let P : (Fin 2 → Bool) → AddChar (ZMod 2) ℂ := pullbackCompl 1 Q
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hasExactCubeDegree_iff]
    refine ⟨(pullbackCompl_mem_higherDegreeCube_iff 1 1 Q).mpr ?_, fun _ h0 ↦ ?_⟩
    · rw [higherDegreeCube_top_of_card_le (by decide)]; exact AddSubgroup.mem_top Q
    · rw [show (1 : ℤ) - 1 = 0 from rfl, mem_higherDegreeCube_zero_iff] at h0
      obtain ⟨ψ, hψ⟩ := h0
      exact hχ ((congrFun hψ (fun _ ↦ false)).trans (congrFun hψ (fun _ ↦ true)).symm).symm
  · rw [hasExactCubeDegree_iff, boundaryCoord_pullbackCompl]
    exact ⟨zero_mem _, fun h ↦ absurd h (by omega)⟩
  · rw [hasExactCubeDegree_iff, boundaryCoord_pullbackCompl]
    exact fun h ↦ h.2 (by omega) (zero_mem _)

/-- Signed-dual characterization of higher-degree cube subgroups with respect to Hamming-weight
parity: $\mathcal{P}^{A,l}(G)^{\perp_{\mathrm{sign}}} = \mathcal{P}^{A, |A|-l-1}(\widehat{G})$. -/
theorem signedDualSubgroup_higherDegreeCube {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Finite G] (l : ℤ) :
    signedDualSubgroup (weightOdd (A := A)) (higherDegreeCube A l G) =
      higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ) := by
  ext P
  rw [mem_signedDualSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun hP p hp ↦ ?_⟩
  · by_contra hnot
    have h0 := cubeInnerProd_charFnCube_of_notMem l hnot
    have hcongr : subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (charFnCube P)) =
        subgroupExpect (higherDegreeCube A l G) (fun p ↦ multDeriv p (fun _ _ ↦ (1 : ℂ))) :=
      subgroupExpect_congr (higherDegreeCube A l G) fun p hp ↦ by
        rw [multDeriv_const_one, multDeriv_apply]; exact h p hp
    have h1 : cubeInnerProd l (charFnCube P) = 1 := by
      rw [cubeInnerProd_apply, hcongr, ← cubeInnerProd_apply, cubeInnerProd_const_one]
    exact one_ne_zero (h1.symm.trans h0)
  · have h1 := cubeInnerProd_charFnCube_of_mem l hP
    have hshift : cubeInnerProd l (charFnCube P) =
        cubeInnerProd l (charFnCube P) * multDeriv p (charFnCube P) := by
      classical
      let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
      have htr := subgroupExpect_add_mem (higherDegreeCube A l G) hp
        (fun q ↦ multDeriv q (charFnCube P))
      conv_lhs => rw [cubeInnerProd_apply, ← htr, subgroupExpect_eq_fintype_expect]
      conv_rhs => rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
      simp_rw [multDeriv_add_pt_charFnCube, ← Finset.expect_mul]
    rw [h1, one_mul] at hshift
    rw [← multDeriv_apply]
    exact hshift.symm

end Orthogonality

/-! ### Parseval Identity for Higher-Degree Inner Products and Uniformity Norms -/

section ParsevalAndIsometry

/-- Vertexwise Fourier transform $\widehat{F}(\omega) = \widehat{F_\omega}$ of an $A$-cube of
functions $F : \{0,1\}^A \to G \to \mathbb{C}$. -/
noncomputable def fourierCube {A G : Type*} [AddCommGroup G] [Fintype G]
    (F : (A → Bool) → G → ℂ) : (A → Bool) → AddChar G ℂ → ℂ := fun ω ↦ fourierCoeff (F ω)

theorem fourierCube_def {A G : Type*} [AddCommGroup G] [Fintype G] (F : (A → Bool) → G → ℂ) :
    fourierCube F = fun ω ↦ fourierCoeff (F ω) := by rfl

@[simp, grind =] theorem fourierCube_apply {A G : Type*} [AddCommGroup G] [Fintype G]
    (F : (A → Bool) → G → ℂ) (ω : A → Bool) :
    fourierCube F ω = fourierCoeff (F ω) := by rfl

@[simp] theorem fourierCube_const {A G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    fourierCube (fun _ : A → Bool ↦ f) = fun _ ↦ fourierCoeff f := by rfl

private lemma multDeriv_eq_sum_fourierCube_mul_charFnCube {A G : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Fintype G] (p : (A → Bool) → G)
    (F : (A → Bool) → G → ℂ) :
    multDeriv p F =
      ∑ P : (A → Bool) → AddChar G ℂ,
        multDeriv P (fourierCube F) * multDeriv p (charFnCube P) := by
  classical
  rw [multDeriv_apply]
  have hexp : ∀ ω : A → Bool, signConj (weightOdd ω) (F ω (p ω)) =
      ∑ χ : AddChar G ℂ,
        signConj (weightOdd ω) (fourierCoeff (F ω) χ) * signConj (weightOdd ω) (χ (p ω)) := by
    intro ω
    conv_lhs => rw [← sum_fourierCoeff_mul_char (F ω) (p ω)]
    rw [signConj_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ signConj_mul (weightOdd ω) _ _
  simp_rw [hexp]
  have hprod := Finset.prod_univ_sum (fun _ : A → Bool ↦ (Finset.univ : Finset (AddChar G ℂ)))
    (fun (ω : A → Bool) (χ : AddChar G ℂ) ↦
      signConj (weightOdd ω) (fourierCoeff (F ω) χ) * signConj (weightOdd ω) (χ (p ω)))
  rw [hprod, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_mul_distrib, multDeriv_apply, multDeriv_apply]; rfl

/-- Parseval identity for $2^{|A|}$-ary inner products of degree $l$ proved via Fourier
inversion and character-cube orthogonality:
$\langle F \rangle_{A, l} = \langle \widehat{F} \rangle_{A, |A| - l - 1}$. -/
theorem cubeInnerProd_eq_dualCubeInnerProd_fourierCube {A G : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Fintype G] (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A) l F =
      dualCubeInnerProd (A := A) ((Fintype.card A : ℤ) - l - 1) (fourierCube F) := by
  classical
  let _ : Fintype (higherDegreeCube A l G) := Fintype.ofFinite _
  let Hhat := higherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ)
  have hexp : (𝔼 p : higherDegreeCube A l G, multDeriv p.1 F) =
      𝔼 p : higherDegreeCube A l G, ∑ P : (A → Bool) → AddChar G ℂ,
        multDeriv P (fourierCube F) * multDeriv p.1 (charFnCube P) :=
    Finset.expect_congr rfl fun p _ ↦ multDeriv_eq_sum_fourierCube_mul_charFnCube p.1 F
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect, hexp, Finset.expect_sum_comm]
  have hpull : ∀ P : (A → Bool) → AddChar G ℂ,
      (𝔼 p : higherDegreeCube A l G,
          multDeriv P (fourierCube F) * multDeriv p.1 (charFnCube P)) =
        multDeriv P (fourierCube F) * cubeInnerProd l (charFnCube P) := fun P ↦ by
    rw [← Finset.mul_expect, cubeInnerProd_apply, subgroupExpect_eq_fintype_expect]
  simp_rw [hpull]
  have hset : (Set.toFinite (Hhat : Set ((A → Bool) → AddChar G ℂ))).toFinset =
      Finset.univ.filter (· ∈ Hhat) := by ext P; simp
  rw [dualCubeInnerProd_apply, subgroupSum_apply, hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hP : P ∈ Hhat
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), cubeInnerProd_charFnCube_of_mem l hP, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP), cubeInnerProd_charFnCube_of_notMem l hP,
      mul_zero]

/-- Alternative derivation of $\langle F \rangle_{A, l} =
\langle \widehat{F} \rangle_{A, |A| - l - 1}$ via higher-order Poisson summation and the
signed-dual subgroup identity for higher-degree cubes. -/
theorem cubeInnerProd_eq_dualCubeInnerProd_fourierCube_via_poisson {A G : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup G] [Fintype G] (l : ℤ) (F : (A → Bool) → G → ℂ) :
    cubeInnerProd (A := A) l F =
      dualCubeInnerProd (A := A) ((Fintype.card A : ℤ) - l - 1) (fourierCube F) := by
  rw [cubeInnerProd_apply, dualCubeInnerProd_apply,
    ← signedDualSubgroup_higherDegreeCube (A := A) (G := G) l]
  simp_rw [multDeriv_apply, fourierCube_apply]
  exact higher_order_poisson_summation (weightOdd (A := A)) F (higherDegreeCube A l G)

/-- Parseval identity for $2^d$-ary inner products on `Fin d`:
$\langle F \rangle_{d, l} = \langle \widehat{F} \rangle_{d, d - l - 1}$. -/
theorem parseval_gowers_innerProd {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) (l : ℤ)
    (F : (Fin d → Bool) → G → ℂ) :
    cubeInnerProd (A := Fin d) l F =
      dualCubeInnerProd (A := Fin d) ((d : ℤ) - l - 1) (fourierCube F) := by
  simpa using cubeInnerProd_eq_dualCubeInnerProd_fourierCube (A := Fin d) l F

/-- Norm-preservation identity for primal and dual $U^{A, l}$ uniformity norms under the Fourier
transform: $\|f\|_{U^{A, l}(G)} = \|\widehat{f}\|_{U^{A, |A| - l - 1}(\widehat{G})}$. -/
theorem uNorm_eq_dualUNorm_fourierCoeff {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (l : ℤ) (f : G → ℂ) :
    uNorm (A := A) l f =
      dualUNorm (A := A) (G := G) ((Fintype.card A : ℤ) - l - 1) (fourierCoeff f) := by
  rw [uNorm_apply, dualUNorm_apply, cubeInnerProd_eq_dualCubeInnerProd_fourierCube,
    fourierCube_const]

/-- The expectation-normalized Fourier transform viewed as a $\mathbb{C}$-linear equivalence
between `GowersUniformitySpace A G l` and
`DualGowersUniformitySpace A G ((Fintype.card A : ℤ) - l - 1)`. -/
noncomputable def fourierUniformityLinearEquiv (A G : Type*) [Fintype A]
    [AddCommGroup G] [Fintype G] (l : ℤ) :
    GowersUniformitySpace A G l ≃ₗ[ℂ]
      DualGowersUniformitySpace A G ((Fintype.card A : ℤ) - l - 1) :=
  (GowersUniformitySpace.equiv A G l).trans
    ((fourierTransformLinearEquiv G).trans
      (DualGowersUniformitySpace.equiv A G ((Fintype.card A : ℤ) - l - 1)).symm)

theorem fourierUniformityLinearEquiv_def (A G : Type*) [Fintype A]
    [AddCommGroup G] [Fintype G] (l : ℤ) :
    fourierUniformityLinearEquiv A G l =
      (GowersUniformitySpace.equiv A G l).trans
        ((fourierTransformLinearEquiv G).trans
          (DualGowersUniformitySpace.equiv A G ((Fintype.card A : ℤ) - l - 1)).symm) := by rfl

@[simp, grind =] theorem fourierUniformityLinearEquiv_apply {A G : Type*} [Fintype A]
    [AddCommGroup G] [Fintype G] (l : ℤ) (f : GowersUniformitySpace A G l) :
    DualGowersUniformitySpace.equiv A G ((Fintype.card A : ℤ) - l - 1)
      (fourierUniformityLinearEquiv A G l f) =
      fourierCoeff (GowersUniformitySpace.equiv A G l f) := by
  rw [fourierUniformityLinearEquiv_def]; simp

@[simp, grind =] theorem fourierUniformityLinearEquiv_symm_apply {A G : Type*} [Fintype A]
    [AddCommGroup G] [Fintype G] (l : ℤ)
    (φ : DualGowersUniformitySpace A G ((Fintype.card A : ℤ) - l - 1)) :
    GowersUniformitySpace.equiv A G l ((fourierUniformityLinearEquiv A G l).symm φ) =
      (fourierTransformLinearEquiv G).symm
        (DualGowersUniformitySpace.equiv A G ((Fintype.card A : ℤ) - l - 1) φ) := by
  rw [fourierUniformityLinearEquiv_def]; simp

/-- `fourierUniformityLinearEquiv` preserves uniformity norms for every $l \in \mathbb{Z}$. -/
theorem norm_fourierUniformityLinearEquiv {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (l : ℤ) (f : GowersUniformitySpace A G l) :
    ‖fourierUniformityLinearEquiv A G l f‖ = ‖f‖ := by
  rw [DualGowersUniformitySpace.norm_eq_dualUNorm, GowersUniformitySpace.norm_eq_uNorm,
    fourierUniformityLinearEquiv_apply, uNorm_eq_dualUNorm_fourierCoeff]

/-- The inverse of `fourierUniformityLinearEquiv` preserves uniformity norms for every
$l \in \mathbb{Z}$. -/
theorem norm_fourierUniformityLinearEquiv_symm {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] (l : ℤ)
    (φ : DualGowersUniformitySpace A G ((Fintype.card A : ℤ) - l - 1)) :
    ‖(fourierUniformityLinearEquiv A G l).symm φ‖ = ‖φ‖ := by
  have h := norm_fourierUniformityLinearEquiv l ((fourierUniformityLinearEquiv A G l).symm φ)
  rw [LinearEquiv.apply_symm_apply] at h; exact h.symm

/-- Bundled $\mathbb{C}$-linear isometric isomorphism between
$(\mathbb{C}^G, \|\cdot\|_{U^{A, l}(G)})$ and
$(\mathbb{C}^{\widehat{G}}, \|\cdot\|_{U^{A, |A| - l - 1}(\widehat{G})})$ when $0 \le l < |A|$. -/
noncomputable def fourierUniformityIsometryEquiv (A G : Type*) [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let _ : Fact (0 ≤ l ∧ l < Fintype.card A) := ⟨⟨hl₀, hl⟩⟩
    let _ : Fact (0 ≤ (Fintype.card A : ℤ) - l - 1 ∧
        (Fintype.card A : ℤ) - l - 1 < Fintype.card A) := ⟨by omega⟩
    GowersUniformitySpace A G l ≃ₗᵢ[ℂ]
      DualGowersUniformitySpace A G ((Fintype.card A : ℤ) - l - 1) :=
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let _ : Fact (0 ≤ l ∧ l < Fintype.card A) := ⟨⟨hl₀, hl⟩⟩
  let _ : Fact (0 ≤ (Fintype.card A : ℤ) - l - 1 ∧
      (Fintype.card A : ℤ) - l - 1 < Fintype.card A) := ⟨by omega⟩
  { toLinearEquiv := fourierUniformityLinearEquiv A G l
    norm_map' := norm_fourierUniformityLinearEquiv l }

/-- Metric `Isometry` property of `fourierUniformityLinearEquiv` when $0 \le l < |A|$. -/
theorem isometry_fourierUniformityLinearEquiv {A G : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup G] [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A) :
    let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    let _ : Fact (0 ≤ l ∧ l < Fintype.card A) := ⟨⟨hl₀, hl⟩⟩
    let _ : Fact (0 ≤ (Fintype.card A : ℤ) - l - 1 ∧
        (Fintype.card A : ℤ) - l - 1 < Fintype.card A) := ⟨by omega⟩
    Isometry (fourierUniformityLinearEquiv A G l) := by
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let _ : Fact (0 ≤ l ∧ l < Fintype.card A) := ⟨⟨hl₀, hl⟩⟩
  let _ : Fact (0 ≤ (Fintype.card A : ℤ) - l - 1 ∧
      (Fintype.card A : ℤ) - l - 1 < Fintype.card A) := ⟨by omega⟩
  exact (fourierUniformityIsometryEquiv A G hl₀ hl).isometry

end ParsevalAndIsometry

/-! ### Introduction Specializations, Remark 4.7 Monotonicity, and Non-Vacuity -/

section SpecializationsAndMonotonicity

/-- Specialization of `dualUNorm` at degree $l = 0$: for nonempty $A$,
$\|\widehat{f}\|_{U^{A, 0}(\widehat{G})} =
\left(\sum_{\chi \in \widehat{G}} |\widehat{f}(\chi)|^{2^{|A|}}\right)^{1/2^{|A|}}$. -/
theorem dualUNorm_zero_eq_lp {A G : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [AddCommGroup G] [Finite G] (fhat : AddChar G ℂ → ℂ) :
    dualUNorm (A := A) (G := G) 0 fhat =
      (∑ χ : AddChar G ℂ, ‖fhat χ‖ ^ (2 ^ Fintype.card A)) ^ (1 / (2 : ℝ) ^ Fintype.card A) := by
  rw [dualUNorm_apply, dualCubeInnerProd_diag_zero_eq_sum_norm_pow, Complex.ofReal_re,
    zpow_neg, zpow_natCast, one_div]

/-- Classical Parseval inner-product identity recovered as the $(d, l) = (1, 0)$ specialization
of `parseval_gowers_innerProd`. -/
theorem parseval_innerProd_fin_one_zero {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℂ) :
    𝔼 x : G, f x * starRingEnd ℂ (g x) =
      ∑ χ : AddChar G ℂ, fourierCoeff f χ * starRingEnd ℂ (fourierCoeff g χ) := by
  let F : (Fin 1 → Bool) → G → ℂ := fun ω ↦ if ω 0 then g else f
  have h := parseval_gowers_innerProd (G := G) 1 0 F
  rw [show ((1 : ℕ) : ℤ) - 0 - 1 = 0 from rfl, cubeInnerProd_fin_one_zero,
    dualCubeInnerProd_fin_one_zero] at h
  simpa [F] using h

/-- Classical Parseval norm identity as the $(d, l) = (1, 0)$ specialization of
`uNorm_eq_dualUNorm_fourierCoeff`:
$\|f\|_{U^{1, 0}(G)} = (\mathbb{E}_{x \in G} |f(x)|^2)^{1/2} =
(\sum_{\chi \in \widehat{G}} |\widehat{f}(\chi)|^2)^{1/2}$. -/
theorem parseval_uNorm_fin_one_zero {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    uNorm (A := Fin 1) 0 f = (∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2) ^ (1 / 2 : ℝ) ∧
      uNorm (A := Fin 1) 0 f = (𝔼 x : G, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [uNorm_eq_dualUNorm_fourierCoeff (A := Fin 1) 0 f, Fintype.card_fin,
      show ((1 : ℕ) : ℤ) - 0 - 1 = 0 from rfl, dualUNorm_zero_eq_lp, Fintype.card_fin]
    norm_num
  · rw [uNorm_apply, cubeInnerProd_diag_zero_eq_expect_norm_pow, Complex.ofReal_re,
      Fintype.card_fin]
    norm_num

/-- Specialization $(d, l) = (2, 1)$: the Gowers $U^2(G)$ norm equals the $\ell_4(\widehat{G})$
norm of $\widehat{f}$. -/
theorem gowersNorm_two_eq_fourier_l4 {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    AddCommGroup.gowersNorm 2 f =
      (∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 4) ^ (1 / 4 : ℝ) := by
  rw [← uNorm_fin_one_eq_gowersNorm 2 f, uNorm_eq_dualUNorm_fourierCoeff (A := Fin 2) 1 f,
    Fintype.card_fin, show ((2 : ℕ) : ℤ) - 1 - 1 = 0 from rfl, dualUNorm_zero_eq_lp,
    Fintype.card_fin]
  norm_num

/-- Headline specialization $(d, l) = (3, 1)$ in `uNorm` / `dualUNorm` form:
$\|f\|_{U^{3, 1}(G)} = \|\widehat{f}\|_{U^{3, 1}(\widehat{G})}$. -/
theorem uNorm_fin_three_one_eq_dualUNorm {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    uNorm (A := Fin 3) 1 f = dualUNorm (A := Fin 3) 1 (fourierCoeff f) := by
  simpa using uNorm_eq_dualUNorm_fourierCoeff (A := Fin 3) 1 f

/-- Headline specialization $(d, l) = (3, 1)$ bridging `AddCommGroup.gowersNorm 3` on $G$ to the
counting-normalized dual Gowers $U^3(\widehat{G})$ norm:
$\|f\|_{U^3(G)} = \|\widehat{f}\|_{U^3(\widehat{G})}$. -/
theorem gowersNorm_three_eq_dualUNorm {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    AddCommGroup.gowersNorm 3 f = dualUNorm (A := Fin 3) 1 (fourierCoeff f) := by
  rw [← uNorm_fin_one_eq_gowersNorm 3 f, uNorm_fin_three_one_eq_dualUNorm]

/-- Headline specialization $(d, l) = (3, 1)$ expressed in terms of expectation-normalized
`AddCommGroup.gowersNorm 3` on both $G$ and $\widehat{G}$:
$\|f\|_{U^3(G)} = \sqrt{|G|}\,\|\widehat{f}\|_{U^3_{\mathrm{exp}}(\widehat{G})}$. -/
theorem gowersNorm_three_eq_sqrt_card_mul_gowersNorm_fourierCoeff {G : Type*}
    [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    AddCommGroup.gowersNorm 3 f =
      Real.sqrt (Fintype.card G) * AddCommGroup.gowersNorm 3 (fourierCoeff f) := by
  rw [gowersNorm_three_eq_dualUNorm, dualUNorm_eq_rpow_card_mul_uNorm,
    uNorm_fin_one_eq_gowersNorm 3 (fourierCoeff f)]
  congr 1
  have hcard : Nat.card (higherDegreeCube (Fin 3) 1 (AddChar G ℂ)) = (Fintype.card G) ^ 4 := by
    rw [Nat.card_congr (parallelepipedEquiv (Fin 3) (AddChar G ℂ)).symm.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, AddChar.card_eq,
      Fintype.card_fin]
    ring
  rw [hcard, Fintype.card_fin, zpow_neg, zpow_natCast, Nat.cast_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

/-- Identity between the primal norm $U^{d, d-1}(G)$ and the dual $\ell^{2^d}(\widehat{G})$ norm
for $d \ge 1$: $\|f\|_{U^{d, d-1}(G)} =
\left(\sum_{\chi \in \widehat{G}} |\widehat{f}(\chi)|^{2^d}\right)^{1/2^d}$. -/
theorem uNorm_fin_pred_eq_dual_lp {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ}
    (hd : 1 ≤ d) (f : G → ℂ) :
    uNorm (A := Fin d) ((d : ℤ) - 1) f =
      (∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ (2 ^ d)) ^ (1 / (2 : ℝ) ^ d) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [uNorm_eq_dualUNorm_fourierCoeff (A := Fin d) ((d : ℤ) - 1) f, Fintype.card_fin,
    show (d : ℤ) - ((d : ℤ) - 1) - 1 = 0 by omega, dualUNorm_zero_eq_lp, Fintype.card_fin]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      have hgs : 0 ≤ ∑ i ∈ s, g i :=
        Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc g a ^ 2 + ∑ i ∈ s, g i ^ 2
          ≤ g a ^ 2 + (∑ i ∈ s, g i) ^ 2 :=
            add_le_add_right (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) _
        _ ≤ (g a + ∑ i ∈ s, g i) ^ 2 := by nlinarith

/-- Monotonicity between consecutive top-degree uniformity norms for $d \ge 1$:
$\|f\|_{U^{d+1, d}(G)} \le \|f\|_{U^{d, d-1}(G)}$. -/
theorem uNorm_fin_succ_le_pred {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ}
    (hd : 1 ≤ d) (f : G → ℂ) :
    uNorm (A := Fin (d + 1)) (d : ℤ) f ≤ uNorm (A := Fin d) ((d : ℤ) - 1) f := by
  let _ : Fintype G := Fintype.ofFinite G
  conv_lhs => rw [show (d : ℤ) = ((d + 1 : ℕ) : ℤ) - 1 by omega]
  rw [uNorm_fin_pred_eq_dual_lp (by omega : 1 ≤ d + 1) f, uNorm_fin_pred_eq_dual_lp hd f]
  have hpow : ∀ χ : AddChar G ℂ,
      ‖fourierCoeff f χ‖ ^ (2 ^ (d + 1)) = (‖fourierCoeff f χ‖ ^ (2 ^ d)) ^ 2 := fun χ ↦ by
    rw [← pow_mul, ← pow_succ]
  simp_rw [hpow]
  have hle := sum_sq_le_sq_sum Finset.univ (fun χ ↦ ‖fourierCoeff f χ‖ ^ (2 ^ d))
    (fun χ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hsum_nn : 0 ≤ ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ (2 ^ d) :=
    Finset.sum_nonneg fun χ _ ↦ pow_nonneg (norm_nonneg _) _
  calc (∑ χ : AddChar G ℂ, (‖fourierCoeff f χ‖ ^ (2 ^ d)) ^ 2) ^ (1 / (2 : ℝ) ^ (d + 1))
      ≤ ((∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ (2 ^ d)) ^ 2) ^ (1 / (2 : ℝ) ^ (d + 1)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle (by positivity)
    _ = (∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ (2 ^ d)) ^ (1 / (2 : ℝ) ^ d) := by
        rw [← Real.rpow_natCast_mul hsum_nn]
        congr 1; rw [pow_succ, Nat.cast_ofNat]; ring

/-- Intended-domain non-vacuity verification on $G = \mathbb{Z}/3\mathbb{Z}$ for the indicator
$f = \mathbf{1}_{\{0\}}$: $\|f\|_{U^3(\mathbb{Z}/3\mathbb{Z})} = \sqrt{3}/3 \in (0, 1)$ and
coincides with $\|\widehat{f}\|_{U^{3, 1}(\widehat{\mathbb{Z}/3\mathbb{Z}})}$. -/
theorem gowersNorm_three_zmod3_indicator_nonvacuous :
    let f : ZMod 3 → ℂ := fun x ↦ if x = 0 then 1 else 0
    0 < AddCommGroup.gowersNorm 3 f ∧
      AddCommGroup.gowersNorm 3 f < 1 ∧
      AddCommGroup.gowersNorm 3 f = dualUNorm (A := Fin 3) 1 (fourierCoeff f) := by
  intro f
  have hfc : fourierCoeff f = ((3 : ℂ)⁻¹) • (1 : AddChar (ZMod 3) ℂ → ℂ) := by
    ext χ
    rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card,
      Fintype.sum_eq_single (0 : ZMod 3) (fun x hx ↦ by simp [f, hx]), ZMod.card 3]
    simp [f]
  have hval : AddCommGroup.gowersNorm 3 f = Real.sqrt 3 / 3 := by
    rw [gowersNorm_three_eq_sqrt_card_mul_gowersNorm_fourierCoeff f, ZMod.card 3,
      Nat.cast_ofNat, hfc, ← uNorm_fin_one_eq_gowersNorm 3, uNorm_smul, uNorm_const_one]
    norm_num; ring
  refine ⟨by rw [hval]; positivity, ?_, gowersNorm_three_eq_dualUNorm f⟩
  rw [hval, div_lt_one (by norm_num)]
  calc Real.sqrt 3 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 3 := Real.sqrt_sq (by norm_num)

end SpecializationsAndMonotonicity

end Papers.arxiv_2508_08968

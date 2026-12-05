module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kutzschebauch, Tran Nam Son, Pham Duy
   Vinh (arXiv metadata: Pham Duy Vin), "On the injectivity of evaluation maps induced by
   polynomials on certain algebras", arXiv:2508.17570v1, https://arxiv.org/abs/2508.17570v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2508_17570.Evaluation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Evaluation Maps over Base Fields and Algebras with Idempotents or Nilpotents

This module formalizes Sections 2 and 3 of `arXiv:2508.17570v1`, analyzing the injectivity of
polynomial evaluation maps $\mathrm{eva}_{f,\mathcal{A}}$ first when $\mathcal{A} = F$ is the base
field itself (algebraically closed fields, finite fields, and $\mathbb{R}$), and then for general
associative $F$-algebras $\mathcal{A}$ containing nonzero idempotent elements or nonzero nilpotent
elements of index $2$. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17570.not_mvEval_field_injective_of_isAlgClosed`: multivariate polynomials
  in $m \ge 2$ variables never induce an injective evaluation map over an algebraically closed
  field (in arbitrary characteristic).
- `Papers.arxiv_2508_17570.eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero`,
  `Papers.arxiv_2508_17570.mvEval_field_injective_iff_of_isAlgClosed_charZero`: over an
  algebraically closed field of characteristic zero, $\mathrm{eva}_{f,F}$ is injective if and only
  if $m = 1$ and $\deg f = 1$.
- `Papers.arxiv_2508_17570.eval_injective_iff_of_isAlgClosed_expChar`,
  `Papers.arxiv_2508_17570.mvEval_field_injective_iff_of_isAlgClosed_expChar`: sharp
  arbitrary-characteristic characterization over an algebraically closed field of exponential
  characteristic $q$ ($f(X) = a X^{q^k} + c$ with $a \ne 0$).
- `Papers.arxiv_2508_17570.not_mvEval_field_injective_of_finite`,
  `Papers.arxiv_2508_17570.not_mvEval_real_injective`: impossibility of multivariate evaluation
  injectivity ($m \ge 2$) over finite fields and over $\mathbb{R}$.
- `Papers.arxiv_2508_17570.polyEval_field_injective_iff_isPermutation_of_finite`,
  `Papers.arxiv_2508_17570.polyEval_field_surjective_iff_isPermutation_of_finite`,
  `Papers.arxiv_2508_17570.polyEval_finite_tfae`,
  `Papers.arxiv_2508_17570.polyEval_real_injective_iff_strictMono_or_strictAnti`,
  `Papers.arxiv_2508_17570.odd_natDegree_of_polyEval_real_injective`: univariate
  characterizations over finite fields (in terms of `Polynomial.IsPermutation`) and over
  $\mathbb{R}$.
- `Papers.arxiv_2508_17570.natDegree_eq_one_of_polyEval_injective_of_isAlgClosed_charZero`,
  `Papers.arxiv_2508_17570.isPermutation_of_polyEval_injective_of_finite`,
  `Papers.arxiv_2508_17570.not_mvEval_injective_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.mvEval_injective_of_isAlgClosed_charZero`,
  `Papers.arxiv_2508_17570.mvEval_injective_of_finite`,
  `Papers.arxiv_2508_17570.mvEval_real_algebra_injective` (and exponential-characteristic,
  real, and non-unital idempotent counterparts, together with `not_al1_pos_char`,
  `not_variable1_pos_char`, `counterexample_variable1_char_two`, and
  `counterexample_variable1_nonunital_char_two`): necessary conditions, $m \ge 1$ multivariate
  characterizations, and characteristic-$2$ counterexamples on general associative $F$-algebras.
- `Papers.arxiv_2508_17570.simple_roots_of_polyEval_injective_of_nilpotent_two`,
  `Papers.arxiv_2508_17570.witness_nilpotent_two_polyEval_injective`: on any unital associative
  $F$-algebra containing a nonzero nilpotent element of index $2$, injectivity of
  $\mathrm{eva}_{f,\mathcal{A}}$ forces $f - c$ to have only simple roots in $F$ for every
  $c \in F$, together with the $\mathrm{M}_2(F)$ non-vacuity witness.

## Source correspondence

- Section 2, `\label{al1}` (lines 160–172):
  `not_mvPolynomial_eval_injective_of_isAlgClosed`, `not_mvEval_field_injective_of_isAlgClosed`,
  `eval_injective_iff_of_isAlgClosed_expChar`,
  `polyEval_field_injective_iff_of_isAlgClosed_expChar`,
  `mvEval_field_injective_iff_of_isAlgClosed_expChar`,
  `eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero`,
  `polyEval_field_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero`,
  `mvEval_field_injective_iff_of_isAlgClosed_charZero`, `counterexample_al1_char_two`,
  `not_al1_pos_char`.
- Section 2, `\label{variable}` (lines 174–198):
  `not_mvPolynomial_eval_injective_of_finite`, `not_mvEval_field_injective_of_finite`,
  `not_mvPolynomial_eval_real_injective`, `not_mvEval_real_injective`.
- Section 2, `\label{remark1}` (lines 201–215):
  `Polynomial.IsPermutation`, `polyEval_field_injective_iff_surjective_of_finite`,
  `polyEval_field_injective_iff_isPermutation_of_finite`,
  `polyEval_field_surjective_iff_isPermutation_of_finite`, `polyEval_finite_tfae`,
  `polyEval_real_injective_iff_strictMono_or_strictAnti`,
  `odd_natDegree_of_polyEval_real_injective`.
- Section 3, `\label{variable1}` (lines 224–256):
  `natDegree_eq_one_of_polyEval_injective_of_isAlgClosed_charZero`,
  `natDegree_eq_one_of_nonUnitalPolyEval_injective_of_isAlgClosed_charZero`,
  `exists_frobenius_form_of_polyEval_injective_of_isAlgClosed_expChar`,
  `exists_frobenius_form_of_nonUnitalPolyEval_injective_of_isAlgClosed_expChar`,
  `exists_frobenius_monomial_of_nonUnitalPolyEval_injective_of_isAlgClosed_expChar`,
  `isPermutation_of_polyEval_injective_of_finite`,
  `isPermutation_of_nonUnitalPolyEval_injective_of_finite`,
  `odd_natDegree_of_polyEval_real_algebra_injective`,
  `strictMono_or_strictAnti_of_polyEval_real_algebra_injective`,
  `odd_natDegree_of_nonUnitalPolyEval_real_algebra_injective`,
  `strictMono_or_strictAnti_of_nonUnitalPolyEval_real_algebra_injective`,
  `not_mvEval_injective_of_finite`, `not_mvEval_real_algebra_injective`,
  `not_mvEval_injective_of_isAlgClosed`, `not_variable1_pos_char`,
  `mvEval_injective_of_isAlgClosed_charZero`, `mvEval_injective_of_finite`,
  `mvEval_real_algebra_injective`, `not_nonUnitalMvEval_injective_of_finite`,
  `not_nonUnitalMvEval_real_algebra_injective`, `not_nonUnitalMvEval_injective_of_isAlgClosed`,
  `nonUnitalMvEval_injective_of_isAlgClosed_charZero`, `nonUnitalMvEval_injective_of_finite`,
  `nonUnitalMvEval_real_algebra_injective`, `counterexample_variable1_char_two`,
  `finSuppSeqSubalgebra`, `counterexample_variable1_nonunital_char_two`.
- Section 3, `\label{inj poly}` (lines 263–272):
  `simple_roots_of_polyEval_injective_of_nilpotent_two`,
  `not_sq_dvd_sub_C_of_polyEval_injective_of_nilpotent_two`,
  `witness_nilpotent_two_polyEval_injective`.

## Formalization notes

In `arXiv:2508.17570v1`, the univariate algebraically closed case of `\label{al1}` (lines 160–167)
and the corresponding row of `\label{variable1}`(i) (line 233) state without a characteristic
hypothesis that $\mathrm{eva}_{f,F}$ is injective if and only if $\deg f = 1$, arguing that
$f(x) = a(x - b)^n$ ($n \ge 2$) maps distinct inputs symmetrically placed around $b$ to the same
value. In prime characteristic $p > 0$, the Frobenius power polynomials $f(X) = a X^{p^k} + c$
($a \ne 0$, $k \ge 1$) have degree $p^k \ge p \ge 2$ yet induce bijective (hence injective)
evaluation maps on any algebraically closed field $F$ of characteristic $p$, as well as on reduced
product algebras such as $F \times F$. Note that the multivariate impossibility ($m \ge 2$) in
`\label{al1}` and `\label{variable1}`(ii) holds unconditionally in all characteristics, and when a
unital algebra $\mathcal{A}$ contains a nonzero nilpotent of index $2$ (such as $\mathrm{M}_n(F)$
for $n \ge 2$), `\label{inj poly}` excludes $a X^{p^k} + c$ ($k \ge 1$) in positive characteristic
as well because $(X - r)^{p^k}$ has a repeated root. Both the characteristic-zero statements and
the sharp exponential-characteristic characterizations are formalized below, together with explicit
characteristic-$2$ counterexamples (`counterexample_al1_char_two`,
`counterexample_variable1_char_two`).
-/

public section

namespace Papers.arxiv_2508_17570

/-! ### Algebraically closed base fields -/

section AlgClosedMultivariate

private def twoCoordPoint {F : Type*} [Zero F] (m : ℕ) (b x : F) : Fin m → F :=
  fun i ↦ if i.val = 0 then x else if i.val = 1 then b else 0

private noncomputable def twoCoordSlice {F : Type*} [CommSemiring F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) (b : F) : Polynomial F :=
  MvPolynomial.aeval
    (fun i : Fin m ↦ if i.val = 0 then Polynomial.X else if i.val = 1 then Polynomial.C b else 0) f

private lemma eval_twoCoordSlice {F : Type*} [CommSemiring F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) (b x : F) :
    (twoCoordSlice f b).eval x = MvPolynomial.eval (twoCoordPoint m b x) f := by
  have haeval : (twoCoordSlice f b).eval x = Polynomial.aeval x (twoCoordSlice f b) := by simp
  rw [haeval, twoCoordSlice, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hfun : (fun i : Fin m ↦ Polynomial.aeval x
      (if i.val = 0 then (Polynomial.X : Polynomial F)
       else if i.val = 1 then Polynomial.C b else 0)) = twoCoordPoint m b x := by
    ext i
    rw [twoCoordPoint]
    split_ifs <;> simp
  rw [hfun, MvPolynomial.aeval_eq_eval]

/-- Over any algebraically closed field $F$ (of arbitrary characteristic), no polynomial
$f \in F[x_1, \dots, x_m]$ in $m \ge 2$ variables induces an injective evaluation map
$F^m \to F$. -/
theorem not_mvPolynomial_eval_injective_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (fun x : Fin m → F ↦ MvPolynomial.eval x f) := by
  intro hinj
  have hslice_deg : ∀ b : F, (twoCoordSlice f b).degree ≠ 0 := by
    intro b hdeg
    have hconst := Polynomial.eq_C_of_degree_eq_zero hdeg
    have heval : MvPolynomial.eval (twoCoordPoint m b 0) f =
        MvPolynomial.eval (twoCoordPoint m b 1) f := by
      rw [← eval_twoCoordSlice, ← eval_twoCoordSlice, hconst, Polynomial.eval_C, Polynomial.eval_C]
    have h01 := congrFun (hinj heval) ⟨0, by omega⟩
    simp [twoCoordPoint] at h01
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root (twoCoordSlice f 0) (hslice_deg 0)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root (twoCoordSlice f 1) (hslice_deg 1)
  have heq : MvPolynomial.eval (twoCoordPoint m 0 r₀) f =
      MvPolynomial.eval (twoCoordPoint m 1 r₁) f := by
    rw [← eval_twoCoordSlice, ← eval_twoCoordSlice, hr₀.eq_zero, hr₁.eq_zero]
  have h1 := congrFun (hinj heq) ⟨1, by omega⟩
  simp [twoCoordPoint] at h1

/-- Over any algebraically closed field $F$ (of arbitrary characteristic), `mvEval f` on $F^m$ is
never injective when $m \ge 2$. -/
theorem not_mvEval_field_injective_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (mvEval f : (Fin m → F) → F) := by
  rw [show (mvEval f : (Fin m → F) → F) = fun x ↦ MvPolynomial.eval x f from
    funext (mvEval_field_eq_eval f)]
  exact not_mvPolynomial_eval_injective_of_isAlgClosed hm f

end AlgClosedMultivariate

section AlgClosedUnivariate

private lemma exists_root_of_unity_ne_one {F : Type*} [Field F] [IsAlgClosed F] {d : ℕ}
    (hd : 2 ≤ d) (hdF : (d : F) ≠ 0) : ∃ ζ : F, ζ ^ d = 1 ∧ ζ ≠ 1 := by
  let Q : Polynomial F := ∑ i ∈ Finset.range d, (Polynomial.X : Polynomial F) ^ i
  have hpoly : Q * (Polynomial.X - 1) = Polynomial.X ^ d - 1 := by
    have hgeom : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial F) ^ i) * (Polynomial.X - 1) =
          Polynomial.X ^ n - 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    exact hgeom d
  have hQ_deg_ne : Q.degree ≠ 0 := by
    intro hdeg
    have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg
    have hnd := congrArg Polynomial.natDegree hpoly
    have hrhs : (Polynomial.X ^ d - (1 : Polynomial F)).natDegree = d := by
      have h1 : (Polynomial.X ^ d - Polynomial.C (1 : F)).natDegree = d := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      simpa using h1
    have hlhs : (Q * (Polynomial.X - 1)).natDegree ≤ 1 := by
      calc
        (Q * (Polynomial.X - 1)).natDegree
            ≤ Q.natDegree + (Polynomial.X - (1 : Polynomial F)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by
          rw [hQc, Polynomial.natDegree_C]
          have hX1 : (Polynomial.X - Polynomial.C (1 : F)).natDegree = 1 := by
            rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X]
          simpa using le_of_eq hX1
        _ = 1 := zero_add 1
    rw [hrhs] at hnd
    omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root Q hQ_deg_ne
  have hζ_pow : ζ ^ d = 1 := by
    have heval := congrArg (Polynomial.eval ζ) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hζ.eq_zero, zero_mul] at heval
    exact sub_eq_zero.mp heval.symm
  have hζ_ne : ζ ≠ 1 := by
    rintro rfl
    have heval1 : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial F) ^ i).eval 1 = (n : F) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => simp [Finset.sum_range_succ, ih]
    exact hdF ((heval1 d).symm.trans hζ.eq_zero)
  exact ⟨ζ, hζ_pow, hζ_ne⟩

private lemma eq_monomial_of_eval_injective_of_eval_zero {F : Type*} [Field F] [IsAlgClosed F]
    {g : Polynomial F} (hg_inj : Function.Injective (fun x : F ↦ g.eval x)) (hg0 : g.eval 0 = 0) :
    ∃ (a : F) (m : ℕ), a ≠ 0 ∧ 1 ≤ m ∧ g = Polynomial.C a * Polynomial.X ^ m := by
  have hg_poly : Function.Injective (polyEval g : F → F) := by
    simpa [funext (polyEval_field_eq_eval g)] using hg_inj
  have hg_pos : 0 < g.natDegree := natDegree_pos_of_polyEval_injective hg_poly
  have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hg_pos
  let m := Polynomial.rootMultiplicity 0 g
  have hm_pos : 1 ≤ m :=
    (Polynomial.rootMultiplicity_pos hg_ne).mpr (Polynomial.IsRoot.def.mpr hg0)
  obtain ⟨h, hgh, hndvd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg_ne 0
  simp only [map_zero, sub_zero] at hgh hndvd
  have hh0 : h.eval 0 ≠ 0 := by
    intro hh0
    apply hndvd
    simpa using Polynomial.dvd_iff_isRoot.mpr hh0
  have hh_deg : h.degree = 0 := by
    by_contra hdeg
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root h hdeg
    have hgb : g.eval b = 0 := by
      rw [hgh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hb.eq_zero, mul_zero]
    have hb0 : b = 0 := hg_inj (hgb.trans hg0.symm)
    exact hh0 (hb0 ▸ hb.eq_zero)
  let a : F := h.coeff 0
  have hh_eq : h = Polynomial.C a := Polynomial.eq_C_of_degree_eq_zero hh_deg
  have ha : a ≠ 0 := by simpa [hh_eq] using hh0
  refine ⟨a, m, ha, hm_pos, ?_⟩
  rw [hgh, hh_eq, mul_comm]

private lemma exists_expChar_pow_of_pow_injective {F : Type*} [Field F] [IsAlgClosed F]
    (q : ℕ) [hq : ExpChar F q] {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective (fun x : F ↦ x ^ m)) : ∃ k : ℕ, m = q ^ k := by
  rcases hq with _ | hprime
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨ζ, hζm, hζ1⟩ := exists_root_of_unity_ne_one hm2 hmF
    exact hζ1 (hinj (by rw [hζm, one_pow] : ζ ^ m = (1 : F) ^ m))
  · obtain ⟨k, d, hqd, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp hm) q hprime.ne_one
    refine ⟨k, ?_⟩
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      simp [Nat.eq_zero_of_not_pos hd0] at hm
    by_cases hd1 : d = 1
    · simp [hd1]
    · exfalso
      have hd2 : 2 ≤ d := by omega
      have hdF : (d : F) ≠ 0 := fun h ↦ hqd ((CharP.cast_eq_zero_iff F q d).mp h)
      obtain ⟨ζ, hζd, hζ1⟩ := exists_root_of_unity_ne_one hd2 hdF
      have hζm : ζ ^ (q ^ k * d) = (1 : F) ^ (q ^ k * d) := by
        rw [mul_comm, pow_mul, hζd, one_pow, one_pow]
      exact hζ1 (hinj hζm)

/-- Over an algebraically closed field $F$ of exponential characteristic $q$ ($q = 1$ in
characteristic $0$, $q = p$ in prime characteristic $p$), $x \mapsto f(x)$ is injective on $F$ if
and only if $f(X) = a X^{q^k} + c$ for some $a, c \in F$ with $a \ne 0$ and $k \in \mathbb{N}$. -/
theorem eval_injective_iff_of_isAlgClosed_expChar {F : Type*} [Field F] [IsAlgClosed F]
    (q : ℕ) [ExpChar F q] (f : Polynomial F) :
    Function.Injective (fun x : F ↦ f.eval x) ↔
      ∃ (a c : F) (k : ℕ), a ≠ 0 ∧
        f = Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c := by
  constructor
  · intro hinj
    let c := f.eval 0
    let g := f - Polynomial.C c
    have hg_eval : ∀ x : F, g.eval x = f.eval x - c := fun x ↦ by simp [g]
    have hg_inj : Function.Injective (fun x : F ↦ g.eval x) := fun x y hxy ↦
      hinj (sub_left_inj.mp (by rwa [← hg_eval, ← hg_eval]))
    have hg0 : g.eval 0 = 0 := by simp [g, c]
    obtain ⟨a, m, ha, hm, hgm⟩ := eq_monomial_of_eval_injective_of_eval_zero hg_inj hg0
    have hpow_inj : Function.Injective (fun x : F ↦ x ^ m) := by
      intro x y hxy
      apply hg_inj
      simp [hgm, hxy]
    obtain ⟨k, rfl⟩ := exists_expChar_pow_of_pow_injective q hm hpow_inj
    refine ⟨a, c, k, ha, ?_⟩
    calc
      f = g + Polynomial.C c := (sub_add_cancel f (Polynomial.C c)).symm
      _ = Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c := by rw [hgm]
  · rintro ⟨a, c, k, ha, rfl⟩ x y hxy
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, add_left_inj, mul_eq_mul_left_iff, ha, or_false] at hxy
    exact (iterateFrobenius F q k).injective hxy

/-- `polyEval` form of `eval_injective_iff_of_isAlgClosed_expChar`. -/
theorem polyEval_field_injective_iff_of_isAlgClosed_expChar {F : Type*} [Field F] [IsAlgClosed F]
    (q : ℕ) [ExpChar F q] (f : Polynomial F) :
    Function.Injective (polyEval f : F → F) ↔
      ∃ (a c : F) (k : ℕ), a ≠ 0 ∧
        f = Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c := by
  rw [show (polyEval f : F → F) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_iff_of_isAlgClosed_expChar q f

/-- Multivariate arbitrary-characteristic characterization over an algebraically closed field $F$
of exponential characteristic $q$ for $m \ge 1$: `mvEval f` on $F^m$ is injective if and only if
$m = 1$ and $f$ has the Frobenius form $a X^{q^k} + c$ ($a \ne 0$). -/
theorem mvEval_field_injective_iff_of_isAlgClosed_expChar {F : Type*} [Field F] [IsAlgClosed F]
    (q : ℕ) [ExpChar F q] {m : ℕ} (hm : 1 ≤ m) (f : MvPolynomial (Fin m) F) :
    Function.Injective (mvEval f : (Fin m → F) → F) ↔
      ∃ (h : m = 1) (a c : F) (k : ℕ), a ≠ 0 ∧
        mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f) =
          Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c := by
  rcases le_or_gt 2 m with hm2 | hm1
  · refine ⟨fun hinj ↦ (not_mvEval_field_injective_of_isAlgClosed hm2 f hinj).elim, ?_⟩
    rintro ⟨rfl, -⟩
    omega
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hren : MvPolynomial.rename (Fin.cast rfl) f = f := by
      change MvPolynomial.rename id f = f
      exact DFunLike.congr_fun MvPolynomial.rename_id f
    rw [mvEval_fin_one_injective_iff, polyEval_field_injective_iff_of_isAlgClosed_expChar q]
    exact ⟨fun ⟨a, c, k, ha, hf⟩ ↦ ⟨rfl, a, c, k, ha, by rw [hren, hf]⟩,
      fun ⟨_, a, c, k, ha, hf⟩ ↦ ⟨a, c, k, ha, by rwa [hren] at hf⟩⟩

/-- Over an algebraically closed field $F$ of characteristic zero, $x \mapsto f(x)$ is injective on
$F$ if and only if $\deg f = 1$. -/
theorem eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero {F : Type*} [Field F]
    [IsAlgClosed F] [CharZero F] (f : Polynomial F) :
    Function.Injective (fun x : F ↦ f.eval x) ↔ f.natDegree = 1 := by
  rw [eval_injective_iff_of_isAlgClosed_expChar 1 f]
  constructor
  · rintro ⟨a, c, k, ha, rfl⟩
    rw [one_pow, pow_one, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X a ha]
  · intro hdeg
    have hc1 : f.coeff 1 ≠ 0 := by
      rw [← hdeg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    refine ⟨f.coeff 1, f.coeff 0, 0, hc1, ?_⟩
    rw [pow_zero, pow_one]
    exact Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)

/-- `polyEval` form of `eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero`. -/
theorem polyEval_field_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero {F : Type*} [Field F]
    [IsAlgClosed F] [CharZero F] (f : Polynomial F) :
    Function.Injective (polyEval f : F → F) ↔ f.natDegree = 1 := by
  rw [show (polyEval f : F → F) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero f

/-- Over an algebraically closed field $F$ of characteristic zero with $m \ge 1$, `mvEval f` on
$F^m$ is injective if and only if $m = 1$ and $f$ has degree $1$. -/
theorem mvEval_field_injective_iff_of_isAlgClosed_charZero {F : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] {m : ℕ} (hm : 1 ≤ m) (f : MvPolynomial (Fin m) F) :
    Function.Injective (mvEval f : (Fin m → F) → F) ↔
      ∃ h : m = 1, (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).natDegree = 1 := by
  rcases le_or_gt 2 m with hm2 | hm1
  · refine ⟨fun hinj ↦ (not_mvEval_field_injective_of_isAlgClosed hm2 f hinj).elim, ?_⟩
    rintro ⟨rfl, -⟩
    omega
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    have hren : MvPolynomial.rename (Fin.cast rfl) f = f := by
      change MvPolynomial.rename id f = f
      exact DFunLike.congr_fun MvPolynomial.rename_id f
    rw [mvEval_fin_one_injective_iff,
      polyEval_field_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero]
    exact ⟨fun hf ↦ ⟨rfl, by rw [hren, hf]⟩, fun ⟨_, hf⟩ ↦ by rwa [hren] at hf⟩

/-- Chosen algebraic closure $\overline{\mathbb{F}_2}$ of $\mathbb{F}_2$, serving as a canonical
algebraically closed field of characteristic $2$. -/
abbrev AlgClosedCharTwo : Type := AlgebraicClosure (ZMod 2)

/-- Positive-characteristic counterexample over the algebraically closed field
$F = \overline{\mathbb{F}_2}$: the quadratic polynomial $f(X) = X^2$ (and its $1$-variable
multivariate counterpart $x_1^2$) has degree $2$ and zero constant term, yet induces an injective
evaluation map on $F$. -/
theorem counterexample_al1_char_two :
    let f : Polynomial AlgClosedCharTwo := Polynomial.X ^ 2
    let g : MvPolynomial (Fin 1) AlgClosedCharTwo := MvPolynomial.X 0 ^ 2
    IsAlgClosed AlgClosedCharTwo ∧
      f.natDegree = 2 ∧
      f.coeff 0 = 0 ∧
      Function.Injective (polyEval f : AlgClosedCharTwo → AlgClosedCharTwo) ∧
      (mvToPolyAlgEquiv g).natDegree = 2 ∧
      MvPolynomial.constantCoeff g = 0 ∧
      Function.Injective (mvEval g : (Fin 1 → AlgClosedCharTwo) → AlgClosedCharTwo) := by
  intro f g
  have hchar : CharP AlgClosedCharTwo 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) AlgClosedCharTwo).injective 2
  have hexp : ExpChar AlgClosedCharTwo 2 := ExpChar.prime Nat.prime_two
  have hinj_f : Function.Injective (polyEval f : AlgClosedCharTwo → AlgClosedCharTwo) :=
    (polyEval_field_injective_iff_of_isAlgClosed_expChar 2 f).mpr
      ⟨1, 0, 1, one_ne_zero, by simp [f]⟩
  have hmv : mvToPolyAlgEquiv g = f := by simp [f, g]
  refine ⟨inferInstance, Polynomial.natDegree_X_pow 2, by simp [f], hinj_f, ?_, ?_, ?_⟩
  · rw [hmv, Polynomial.natDegree_X_pow 2]
  · rw [← coeff_zero_mvToPolyAlgEquiv, hmv]
    simp [f]
  · rwa [mvEval_fin_one_injective_iff, hmv]

/-- Refutation of the unrestricted characteristic-free statement over algebraically closed fields:
over an arbitrary algebraically closed field $F$, injectivity of `polyEval f` on $F$ does not
imply $\deg f = 1$. -/
theorem not_al1_pos_char :
    ¬ ∀ (F : Type) [Field F] [IsAlgClosed F] (f : Polynomial F),
      Function.Injective (polyEval f : F → F) ↔ f.natDegree = 1 := by
  intro h
  obtain ⟨-, hdeg, -, hinj, -⟩ := counterexample_al1_char_two
  have h1 := (h AlgClosedCharTwo (Polynomial.X ^ 2)).mp hinj
  omega

end AlgClosedUnivariate

/-! ### Finite fields and the field of real numbers -/

section FiniteAndRealMultivariate

/-- Over any finite field $F$, no polynomial $f \in F[x_1, \dots, x_m]$ in $m \ge 2$ variables
induces an injective evaluation map $F^m \to F$. -/
theorem not_mvPolynomial_eval_injective_of_finite {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (fun x : Fin m → F ↦ MvPolynomial.eval x f) := by
  cases nonempty_fintype F
  intro hinj
  have hcard : Fintype.card (Fin m → F) ≤ Fintype.card F := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  have hgt : Fintype.card F ^ 1 < Fintype.card F ^ m :=
    Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  rw [pow_one] at hgt
  omega

/-- Over any finite field $F$, `mvEval f` on $F^m$ is never injective when $m \ge 2$. -/
theorem not_mvEval_field_injective_of_finite {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (mvEval f : (Fin m → F) → F) := by
  rw [show (mvEval f : (Fin m → F) → F) = fun x ↦ MvPolynomial.eval x f from
    funext (mvEval_field_eq_eval f)]
  exact not_mvPolynomial_eval_injective_of_finite hm f

private noncomputable def circleEmbed (m : ℕ) (θ : ℝ) : Fin m → ℝ :=
  fun i ↦ if i.val = 0 then Real.cos θ else if i.val = 1 then Real.sin θ else 0

private lemma continuous_circleEmbed (m : ℕ) : Continuous (circleEmbed m) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [circleEmbed]
  split_ifs
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

private lemma circleEmbed_ne_add_pi {m : ℕ} (hm : 2 ≤ m) (θ : ℝ) :
    circleEmbed m θ ≠ circleEmbed m (θ + Real.pi) := by
  intro heq
  have h0 : Real.cos θ = -Real.cos θ := by
    have := congrFun heq ⟨0, by omega⟩
    simpa [circleEmbed, Real.cos_add_pi] using this
  have h1 : Real.sin θ = -Real.sin θ := by
    have := congrFun heq ⟨1, by omega⟩
    simpa [circleEmbed, Real.sin_add_pi] using this
  have hcos : Real.cos θ = 0 := by linarith
  have hsin : Real.sin θ = 0 := by linarith
  have hsq := Real.cos_sq_add_sin_sq θ
  rw [hcos, hsin] at hsq
  norm_num at hsq

private lemma circleEmbed_two_pi (m : ℕ) :
    circleEmbed m (Real.pi + Real.pi) = circleEmbed m 0 := by
  have hcos : Real.cos (Real.pi + Real.pi) = Real.cos 0 := by
    rw [Real.cos_add_pi, show Real.pi = 0 + Real.pi by ring, Real.cos_add_pi, neg_neg]
  have hsin : Real.sin (Real.pi + Real.pi) = Real.sin 0 := by
    rw [Real.sin_add_pi, show Real.pi = 0 + Real.pi by ring, Real.sin_add_pi, neg_neg]
  ext i
  dsimp only [circleEmbed]
  split_ifs <;> simp [hcos, hsin]

/-- Over $\mathbb{R}$, no polynomial $f \in \mathbb{R}[x_1, \dots, x_m]$ in $m \ge 2$ variables
induces an injective evaluation map $\mathbb{R}^m \to \mathbb{R}$. -/
theorem not_mvPolynomial_eval_real_injective {m : ℕ} (hm : 2 ≤ m)
    (f : MvPolynomial (Fin m) ℝ) :
    ¬ Function.Injective (fun x : Fin m → ℝ ↦ MvPolynomial.eval x f) := by
  intro hinj
  let φ : ℝ → ℝ := fun θ ↦
    MvPolynomial.eval (circleEmbed m θ) f - MvPolynomial.eval (circleEmbed m (θ + Real.pi)) f
  have hφ_cont : Continuous φ :=
    ((MvPolynomial.continuous_eval f).comp (continuous_circleEmbed m)).sub
      ((MvPolynomial.continuous_eval f).comp
        ((continuous_circleEmbed m).comp (continuous_id.add continuous_const)))
  have hφ_pi : φ Real.pi = -φ 0 := by
    dsimp only [φ]
    rw [circleEmbed_two_pi, zero_add, neg_sub]
  have hroot : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, φ θ = 0 := by
    rcases le_total (φ 0) 0 with hle | hge
    · refine intermediate_value_Icc (le_of_lt Real.pi_pos) hφ_cont.continuousOn ⟨hle, ?_⟩
      linarith
    · refine intermediate_value_Icc' (le_of_lt Real.pi_pos) hφ_cont.continuousOn ⟨?_, hge⟩
      linarith
  obtain ⟨θ, -, hθ⟩ := hroot
  have heval : MvPolynomial.eval (circleEmbed m θ) f =
      MvPolynomial.eval (circleEmbed m (θ + Real.pi)) f := sub_eq_zero.mp hθ
  exact circleEmbed_ne_add_pi hm θ (hinj heval)

/-- Over $\mathbb{R}$, `mvEval f` on $\mathbb{R}^m$ is never injective when $m \ge 2$. -/
theorem not_mvEval_real_injective {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) ℝ) :
    ¬ Function.Injective (mvEval f : (Fin m → ℝ) → ℝ) := by
  rw [show (mvEval f : (Fin m → ℝ) → ℝ) = fun x ↦ MvPolynomial.eval x f from
    funext (mvEval_field_eq_eval f)]
  exact not_mvPolynomial_eval_real_injective hm f

end FiniteAndRealMultivariate

/-! ### Univariate characterizations over finite fields and $\mathbb{R}$ -/

section FiniteAndRealUnivariate

/-- Over a finite field $F$, `polyEval f` on $F$ is injective if and only if it is surjective. -/
theorem polyEval_field_injective_iff_surjective_of_finite {F : Type*} [Field F] [Finite F]
    (f : Polynomial F) :
    Function.Injective (polyEval f : F → F) ↔ Function.Surjective (polyEval f : F → F) :=
  Finite.injective_iff_surjective

/-- Over a finite field $F$, `polyEval f` on $F$ is injective if and only if $f$ is a permutation
polynomial (`Polynomial.IsPermutation`). -/
theorem polyEval_field_injective_iff_isPermutation_of_finite {F : Type*} [Field F] [Finite F]
    (f : Polynomial F) :
    Function.Injective (polyEval f : F → F) ↔ f.IsPermutation := by
  rw [Polynomial.isPermutation_iff_injective,
    (funext (polyEval_field_eq_eval f) : (polyEval f : F → F) = fun x ↦ f.eval x)]

/-- Over a finite field $F$, `polyEval f` on $F$ is surjective if and only if $f$ is a permutation
polynomial (`Polynomial.IsPermutation`). -/
theorem polyEval_field_surjective_iff_isPermutation_of_finite {F : Type*} [Field F] [Finite F]
    (f : Polynomial F) :
    Function.Surjective (polyEval f : F → F) ↔ f.IsPermutation := by
  rw [Polynomial.isPermutation_iff_surjective,
    (funext (polyEval_field_eq_eval f) : (polyEval f : F → F) = fun x ↦ f.eval x)]

/-- Over a finite field $F$, injectivity of `polyEval f` on $F$, surjectivity of `polyEval f` on
$F$, and $f$ being a permutation polynomial (`Polynomial.IsPermutation`) are mutually
equivalent. -/
theorem polyEval_finite_tfae {F : Type*} [Field F] [Finite F] (f : Polynomial F) :
    List.TFAE
      [Function.Injective (polyEval f : F → F),
       Function.Surjective (polyEval f : F → F),
       f.IsPermutation] := by
  tfae_have 1 ↔ 2 := polyEval_field_injective_iff_surjective_of_finite f
  tfae_have 1 ↔ 3 := polyEval_field_injective_iff_isPermutation_of_finite f
  tfae_finish

/-- Over $\mathbb{R}$, `polyEval f` is injective if and only if $x \mapsto f(x)$ is either strictly
increasing on $\mathbb{R}$ or strictly decreasing on $\mathbb{R}$. -/
theorem polyEval_real_injective_iff_strictMono_or_strictAnti (f : Polynomial ℝ) :
    Function.Injective (polyEval f : ℝ → ℝ) ↔
      StrictMono (fun x : ℝ ↦ f.eval x) ∨ StrictAnti (fun x : ℝ ↦ f.eval x) := by
  rw [show (polyEval f : ℝ → ℝ) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact ⟨f.continuous.strictMono_of_inj, fun h ↦ h.elim StrictMono.injective StrictAnti.injective⟩

private lemma odd_natDegree_of_polyEval_real_injective_nonneg {f : Polynomial ℝ}
    (hinj : Function.Injective (polyEval f : ℝ → ℝ)) (hlc : 0 ≤ f.leadingCoeff) :
    Odd f.natDegree := by
  have hpos : 0 < f.natDegree := natDegree_pos_of_polyEval_injective hinj
  have hdeg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hpos
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · exfalso
    let g : Polynomial ℝ := f.comp (-Polynomial.X)
    have hg_deg : 0 < g.degree := by simpa [g] using hdeg
    have hg_lc : 0 ≤ g.leadingCoeff := by
      rw [show g = f.comp (-Polynomial.X) from rfl, Polynomial.comp_neg_X_leadingCoeff_eq,
        heven.neg_one_pow, one_mul]
      exact hlc
    have htop₁ := (f.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).eventually_gt_atTop (f.eval 0)
    have htop₂ := (g.tendsto_atTop_of_leadingCoeff_nonneg hg_deg hg_lc).eventually_gt_atTop
      (f.eval 0)
    obtain ⟨R, ⟨hRpos, hfR⟩, hgR⟩ :=
      (((Filter.eventually_gt_atTop (0 : ℝ)).and htop₁).and htop₂).exists
    have hf_negR : f.eval 0 < f.eval (-R) := by simpa [g] using hgR
    rcases (polyEval_real_injective_iff_strictMono_or_strictAnti f).mp hinj with hmono | hanti
    · exact lt_asymm hf_negR (hmono (neg_lt_zero.mpr hRpos))
    · exact lt_asymm hfR (hanti hRpos)
  · exact hodd

/-- If $f \in \mathbb{R}[X]$ induces an injective evaluation map on $\mathbb{R}$, then $f$ has odd
degree. -/
theorem odd_natDegree_of_polyEval_real_injective {f : Polynomial ℝ}
    (hinj : Function.Injective (polyEval f : ℝ → ℝ)) : Odd f.natDegree := by
  rcases le_total 0 f.leadingCoeff with hlc | hlc
  · exact odd_natDegree_of_polyEval_real_injective_nonneg hinj hlc
  · have hinj_neg : Function.Injective (polyEval (-f) : ℝ → ℝ) := fun x y hxy ↦ by
      rw [polyEval_neg, polyEval_neg, neg_inj] at hxy
      exact hinj hxy
    have hlc_neg : 0 ≤ (-f).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      linarith
    simpa [Polynomial.natDegree_neg] using
      odd_natDegree_of_polyEval_real_injective_nonneg hinj_neg hlc_neg

end FiniteAndRealUnivariate

/-! ### Algebras containing idempotent or nilpotent elements -/

private lemma exists_eq_one_mv_of_not_ge_two {F : Type*} [CommSemiring F] {m : ℕ} (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) F) (P : Polynomial F → Prop) (h2 : 2 ≤ m → False)
    (h1 : ∀ h : m = 1, P (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f))) :
    ∃ h : m = 1, P (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)) := by
  rcases le_or_gt 2 m with hm2 | hm1
  · exact (h2 hm2).elim
  · exact ⟨by omega, h1 (by omega)⟩

section AlgebrasUnital

/-- Over an algebraically closed field $F$ of characteristic zero, if `polyEval f` is injective on
a nontrivial unital associative $F$-algebra $A$, then $\deg f = 1$. -/
theorem natDegree_eq_one_of_polyEval_injective_of_isAlgClosed_charZero {F A : Type*} [Field F]
    [IsAlgClosed F] [CharZero F] [Ring A] [Nontrivial A] [Algebra F A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) : f.natDegree = 1 :=
  (eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero f).mp
    (eval_injective_of_polyEval_injective hinj)

/-- Over an algebraically closed field $F$ of exponential characteristic $q$, if `polyEval f` is
injective on a nontrivial unital associative $F$-algebra $A$, then $f(X) = a X^{q^k} + c$ with
$a \ne 0$. -/
theorem exists_frobenius_form_of_polyEval_injective_of_isAlgClosed_expChar {F A : Type*} [Field F]
    [IsAlgClosed F] (q : ℕ) [ExpChar F q] [Ring A] [Nontrivial A] [Algebra F A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) :
    ∃ (a c : F) (k : ℕ), a ≠ 0 ∧
      f = Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c :=
  (eval_injective_iff_of_isAlgClosed_expChar q f).mp (eval_injective_of_polyEval_injective hinj)

/-- Over a finite field $F$, if `polyEval f` is injective on a nontrivial unital associative
$F$-algebra $A$, then $f$ is a permutation polynomial over $F$. -/
theorem isPermutation_of_polyEval_injective_of_finite {F A : Type*} [Field F] [Finite F]
    [Ring A] [Nontrivial A] [Algebra F A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) : f.IsPermutation :=
  Polynomial.isPermutation_iff_injective.mpr (eval_injective_of_polyEval_injective hinj)

/-- If `polyEval f` is injective on a nontrivial unital associative $\mathbb{R}$-algebra $A$, then
$f \in \mathbb{R}[X]$ has odd degree. -/
theorem odd_natDegree_of_polyEval_real_algebra_injective {A : Type*} [Ring A] [Nontrivial A]
    [Algebra ℝ A] {f : Polynomial ℝ} (hinj : Function.Injective (polyEval f : A → A)) :
    Odd f.natDegree := by
  apply odd_natDegree_of_polyEval_real_injective
  rw [show (polyEval f : ℝ → ℝ) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_of_polyEval_injective hinj

/-- If `polyEval f` is injective on a nontrivial unital associative $\mathbb{R}$-algebra $A$, then
$x \mapsto f(x)$ is either strictly increasing or strictly decreasing on $\mathbb{R}$. -/
theorem strictMono_or_strictAnti_of_polyEval_real_algebra_injective {A : Type*} [Ring A]
    [Nontrivial A] [Algebra ℝ A] {f : Polynomial ℝ}
    (hinj : Function.Injective (polyEval f : A → A)) :
    StrictMono (fun x : ℝ ↦ f.eval x) ∨ StrictAnti (fun x : ℝ ↦ f.eval x) := by
  rw [← polyEval_real_injective_iff_strictMono_or_strictAnti,
    show (polyEval f : ℝ → ℝ) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_of_polyEval_injective hinj

/-- Over a finite field $F$, no polynomial $f \in F[x_1, \dots, x_m]$ in $m \ge 2$ variables
induces an injective evaluation map on a nontrivial unital associative $F$-algebra $A$. -/
theorem not_mvEval_injective_of_finite {F A : Type*} [Field F] [Finite F] [Ring A] [Nontrivial A]
    [Algebra F A] {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (mvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_injective_of_finite hm f (mvEval_field_injective_of_mvEval_injective hinj)

/-- Over $\mathbb{R}$, no polynomial $f \in \mathbb{R}[x_1, \dots, x_m]$ in $m \ge 2$ variables
induces an injective evaluation map on a nontrivial unital associative $\mathbb{R}$-algebra $A$. -/
theorem not_mvEval_real_algebra_injective {A : Type*} [Ring A] [Nontrivial A] [Algebra ℝ A]
    {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) ℝ) :
    ¬ Function.Injective (mvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_real_injective hm f (mvEval_field_injective_of_mvEval_injective hinj)

/-- Over any algebraically closed field $F$ (of arbitrary characteristic), no polynomial
$f \in F[x_1, \dots, x_m]$ in $m \ge 2$ variables induces an injective evaluation map on a
nontrivial unital associative $F$-algebra $A$. -/
theorem not_mvEval_injective_of_isAlgClosed {F A : Type*} [Field F] [IsAlgClosed F] [Ring A]
    [Nontrivial A] [Algebra F A] {m : ℕ} (hm : 2 ≤ m) (f : MvPolynomial (Fin m) F) :
    ¬ Function.Injective (mvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_injective_of_isAlgClosed hm f
    (mvEval_field_injective_of_mvEval_injective hinj)

/-- Positive-characteristic counterexample on the non-scalar product algebra
$A = \overline{\mathbb{F}_2} \times \overline{\mathbb{F}_2}$ containing the nontrivial idempotent
$e = (1, 0)$: the quadratic polynomial $f(X) = X^2$ has degree $2$ and zero constant term, yet both
`polyEval f` and `nonUnitalPolyEval f` are injective on $A$. -/
theorem counterexample_variable1_char_two :
    let A := AlgClosedCharTwo × AlgClosedCharTwo
    let e : A := (1, 0)
    let f : Polynomial AlgClosedCharTwo := Polynomial.X ^ 2
    IsIdempotentElem e ∧
      e ≠ 0 ∧
      e ≠ 1 ∧
      f.natDegree = 2 ∧
      f.coeff 0 = 0 ∧
      Function.Injective (polyEval f : A → A) ∧
      Function.Injective (nonUnitalPolyEval f : A → A) := by
  intro A e f
  have hchar : CharP AlgClosedCharTwo 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) AlgClosedCharTwo).injective 2
  have hexp : ExpChar AlgClosedCharTwo 2 := ExpChar.prime Nat.prime_two
  have hsq_inj : Function.Injective (fun x : AlgClosedCharTwo ↦ x ^ 2) :=
    (frobenius AlgClosedCharTwo 2).injective
  have he_idem : IsIdempotentElem e := Prod.ext (mul_one 1) (mul_zero 0)
  have he0 : e ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have he1 : e ≠ 1 := fun h ↦ zero_ne_one (congrArg Prod.snd h)
  have hf0 : f.coeff 0 = 0 := by simp [f]
  have hinj_poly : Function.Injective (polyEval f : A → A) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
    simp only [f, polyEval_pow, polyEval_X] at hxy
    have h1 : x₁ ^ 2 = x₂ ^ 2 := congrArg Prod.fst hxy
    have h2 : y₁ ^ 2 = y₂ ^ 2 := congrArg Prod.snd hxy
    exact Prod.ext (hsq_inj h1) (hsq_inj h2)
  have hinj_nonUnital : Function.Injective (nonUnitalPolyEval f : A → A) := by
    rwa [show (nonUnitalPolyEval f : A → A) = polyEval f from
      funext (nonUnitalPolyEval_eq_polyEval hf0)]
  exact ⟨he_idem, he0, he1, Polynomial.natDegree_X_pow 2, hf0, hinj_poly, hinj_nonUnital⟩

/-- Refutation of the unrestricted characteristic-free statement over algebraically closed fields:
over an arbitrary algebraically closed field $F$ and nontrivial unital associative $F$-algebra
$A$, injectivity of `polyEval f` on $A$ does not imply $\deg f = 1$. -/
theorem not_variable1_pos_char :
    ¬ ∀ (F A : Type) [Field F] [IsAlgClosed F] [Ring A] [Nontrivial A] [Algebra F A]
      (f : Polynomial F), Function.Injective (polyEval f : A → A) → f.natDegree = 1 := by
  intro h
  obtain ⟨-, -, -, hdeg, -, hinj, -⟩ := counterexample_variable1_char_two
  have h1 := h AlgClosedCharTwo (AlgClosedCharTwo × AlgClosedCharTwo) (Polynomial.X ^ 2) hinj
  omega

/-- Over an algebraically closed field $F$ of characteristic zero with $m \ge 1$, if `mvEval f`
is injective on $A^m$ for a nontrivial unital associative $F$-algebra $A$, then $m = 1$ and $f$
has degree $1$. -/
theorem mvEval_injective_of_isAlgClosed_charZero {F A : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] [Ring A] [Nontrivial A] [Algebra F A] {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) F} (hinj : Function.Injective (mvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).natDegree = 1 := by
  refine exists_eq_one_mv_of_not_ge_two hm f (fun p ↦ p.natDegree = 1)
    (fun hm2 ↦ not_mvEval_injective_of_isAlgClosed hm2 f hinj) fun h ↦ ?_
  subst h
  simpa using natDegree_eq_one_of_polyEval_injective_of_isAlgClosed_charZero
    ((mvEval_fin_one_injective_iff f).mp hinj)

/-- Over a finite field $F$ with $m \ge 1$, if `mvEval f` is injective on $A^m$ for a nontrivial
unital associative $F$-algebra $A$, then $m = 1$ and $f$ is a permutation polynomial over $F$. -/
theorem mvEval_injective_of_finite {F A : Type*} [Field F] [Finite F] [Ring A] [Nontrivial A]
    [Algebra F A] {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin m) F}
    (hinj : Function.Injective (mvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).IsPermutation := by
  refine exists_eq_one_mv_of_not_ge_two hm f Polynomial.IsPermutation
    (fun hm2 ↦ not_mvEval_injective_of_finite hm2 f hinj) fun h ↦ ?_
  subst h
  simpa using isPermutation_of_polyEval_injective_of_finite
    ((mvEval_fin_one_injective_iff f).mp hinj)

/-- Over $\mathbb{R}$ with $m \ge 1$, if `mvEval f` is injective on $A^m$ for a nontrivial unital
associative $\mathbb{R}$-algebra $A$, then $m = 1$ and $f$ has odd degree. -/
theorem mvEval_real_algebra_injective {A : Type*} [Ring A] [Nontrivial A] [Algebra ℝ A] {m : ℕ}
    (hm : 1 ≤ m) {f : MvPolynomial (Fin m) ℝ}
    (hinj : Function.Injective (mvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, Odd (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).natDegree := by
  refine exists_eq_one_mv_of_not_ge_two hm f (fun p ↦ Odd p.natDegree)
    (fun hm2 ↦ not_mvEval_real_algebra_injective hm2 f hinj) fun h ↦ ?_
  subst h
  simpa using odd_natDegree_of_polyEval_real_algebra_injective
    ((mvEval_fin_one_injective_iff f).mp hinj)

end AlgebrasUnital

section AlgebrasNonUnital

/-- Over an algebraically closed field $F$ of characteristic zero, if a non-unital associative
$F$-algebra $A$ contains a nonzero idempotent $e$ and `nonUnitalPolyEval f` is injective on $A$ for
a zero-constant-term polynomial $f \in F[X]$, then $\deg f = 1$. -/
theorem natDegree_eq_one_of_nonUnitalPolyEval_injective_of_isAlgClosed_charZero {F A : Type*}
    [Field F] [IsAlgClosed F] [CharZero F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) {f : Polynomial F}
    (hf : f.coeff 0 = 0) (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    f.natDegree = 1 :=
  (eval_injective_iff_natDegree_eq_one_of_isAlgClosed_charZero f).mp
    (eval_injective_of_nonUnitalPolyEval_injective he he0 hf hinj)

/-- Over an algebraically closed field $F$ of exponential characteristic $q$, if a non-unital
associative $F$-algebra $A$ contains a nonzero idempotent $e$ and `nonUnitalPolyEval f` is injective
on $A$ for a zero-constant-term polynomial $f \in F[X]$, then $f(X) = a X^{q^k} + c$ with
$a \ne 0$ (and in fact $c = 0$). -/
theorem exists_frobenius_form_of_nonUnitalPolyEval_injective_of_isAlgClosed_expChar {F A : Type*}
    [Field F] [IsAlgClosed F] (q : ℕ) [ExpChar F q] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    {f : Polynomial F} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    ∃ (a c : F) (k : ℕ), a ≠ 0 ∧
      f = Polynomial.C a * Polynomial.X ^ (q ^ k) + Polynomial.C c :=
  (eval_injective_iff_of_isAlgClosed_expChar q f).mp
    (eval_injective_of_nonUnitalPolyEval_injective he he0 hf hinj)

/-- Over an algebraically closed field $F$ of exponential characteristic $q$, if a non-unital
associative $F$-algebra $A$ contains a nonzero idempotent $e$ and `nonUnitalPolyEval f` is injective
on $A$ for a zero-constant-term polynomial $f \in F[X]$, then $f(X) = a X^{q^k}$ with $a \ne 0$. -/
theorem exists_frobenius_monomial_of_nonUnitalPolyEval_injective_of_isAlgClosed_expChar
    {F A : Type*} [Field F] [IsAlgClosed F] (q : ℕ) [ExpChar F q] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) {f : Polynomial F} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    ∃ (a : F) (k : ℕ), a ≠ 0 ∧ f = Polynomial.C a * Polynomial.X ^ (q ^ k) := by
  obtain ⟨a, c, k, ha, hfeq⟩ :=
    exists_frobenius_form_of_nonUnitalPolyEval_injective_of_isAlgClosed_expChar q he he0 hf hinj
  have hq_ne : q ≠ 0 := by
    rcases ‹ExpChar F q› with _ | hprime
    · exact one_ne_zero
    · exact hprime.ne_zero
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq_ne
  have hc : c = 0 := by
    have h0 := congrArg (fun p : Polynomial F ↦ p.coeff 0) hfeq
    rw [hf] at h0
    simp [hqk.symm] at h0
    exact h0.symm
  refine ⟨a, k, ha, ?_⟩
  rw [hfeq, hc, map_zero, add_zero]

/-- Over a finite field $F$, if a non-unital associative $F$-algebra $A$ contains a nonzero
idempotent $e$ and `nonUnitalPolyEval f` is injective on $A$ for a zero-constant-term polynomial
$f \in F[X]$, then $f$ is a permutation polynomial over $F$. -/
theorem isPermutation_of_nonUnitalPolyEval_injective_of_finite {F A : Type*} [Field F]
    [Finite F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) {f : Polynomial F} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) : f.IsPermutation :=
  Polynomial.isPermutation_iff_injective.mpr
    (eval_injective_of_nonUnitalPolyEval_injective he he0 hf hinj)

/-- If a non-unital associative $\mathbb{R}$-algebra $A$ contains a nonzero idempotent $e$ and
`nonUnitalPolyEval f` is injective on $A$ for a zero-constant-term polynomial $f \in \mathbb{R}[X]$,
then $f$ has odd degree. -/
theorem odd_natDegree_of_nonUnitalPolyEval_real_algebra_injective {A : Type*} [NonUnitalRing A]
    [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {e : A} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) {f : Polynomial ℝ} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) : Odd f.natDegree := by
  apply odd_natDegree_of_polyEval_real_injective
  rw [show (polyEval f : ℝ → ℝ) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_of_nonUnitalPolyEval_injective he he0 hf hinj

/-- If a non-unital associative $\mathbb{R}$-algebra $A$ contains a nonzero idempotent $e$ and
`nonUnitalPolyEval f` is injective on $A$ for a zero-constant-term polynomial $f \in \mathbb{R}[X]$,
then $x \mapsto f(x)$ is either strictly increasing or strictly decreasing on $\mathbb{R}$. -/
theorem strictMono_or_strictAnti_of_nonUnitalPolyEval_real_algebra_injective {A : Type*}
    [NonUnitalRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {e : A}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) {f : Polynomial ℝ} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    StrictMono (fun x : ℝ ↦ f.eval x) ∨ StrictAnti (fun x : ℝ ↦ f.eval x) := by
  rw [← polyEval_real_injective_iff_strictMono_or_strictAnti,
    show (polyEval f : ℝ → ℝ) = fun x ↦ f.eval x from funext (polyEval_field_eq_eval f)]
  exact eval_injective_of_nonUnitalPolyEval_injective he he0 hf hinj

/-- Over a finite field $F$, no zero-constant-term polynomial $f \in F[x_1, \dots, x_m]$ in
$m \ge 2$ variables induces an injective non-unital evaluation map on an associative $F$-algebra
$A$ containing a nonzero idempotent. -/
theorem not_nonUnitalMvEval_injective_of_finite {F A : Type*} [Field F] [Finite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {e : A}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial (Fin m) F}
    (hf : MvPolynomial.constantCoeff f = 0) :
    ¬ Function.Injective (nonUnitalMvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_injective_of_finite hm f
    (mvEval_field_injective_of_nonUnitalMvEval_injective he he0 hf hinj)

/-- Over $\mathbb{R}$, no zero-constant-term polynomial $f \in \mathbb{R}[x_1, \dots, x_m]$ in
$m \ge 2$ variables induces an injective non-unital evaluation map on an associative
$\mathbb{R}$-algebra $A$ containing a nonzero idempotent. -/
theorem not_nonUnitalMvEval_real_algebra_injective {A : Type*} [NonUnitalRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial (Fin m) ℝ} (hf : MvPolynomial.constantCoeff f = 0) :
    ¬ Function.Injective (nonUnitalMvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_real_injective hm f
    (mvEval_field_injective_of_nonUnitalMvEval_injective he he0 hf hinj)

/-- Over any algebraically closed field $F$ (of arbitrary characteristic), no zero-constant-term
polynomial $f \in F[x_1, \dots, x_m]$ in $m \ge 2$ variables induces an injective non-unital
evaluation map on an associative $F$-algebra $A$ containing a nonzero idempotent. -/
theorem not_nonUnitalMvEval_injective_of_isAlgClosed {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {e : A}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial (Fin m) F}
    (hf : MvPolynomial.constantCoeff f = 0) :
    ¬ Function.Injective (nonUnitalMvEval f : (Fin m → A) → A) := fun hinj ↦
  not_mvPolynomial_eval_injective_of_isAlgClosed hm f
    (mvEval_field_injective_of_nonUnitalMvEval_injective he he0 hf hinj)

/-- Over an algebraically closed field $F$ of characteristic zero with $m \ge 1$, if
`nonUnitalMvEval f` is injective on $A^m$ for an associative $F$-algebra $A$ containing a nonzero
idempotent $e$ and a zero-constant-term polynomial $f$, then $m = 1$ and $f$ has degree $1$. -/
theorem nonUnitalMvEval_injective_of_isAlgClosed_charZero {F A : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) F} (hf : MvPolynomial.constantCoeff f = 0)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).natDegree = 1 := by
  refine exists_eq_one_mv_of_not_ge_two hm f (fun p ↦ p.natDegree = 1)
    (fun hm2 ↦ not_nonUnitalMvEval_injective_of_isAlgClosed he he0 hm2 hf hinj) fun h ↦ ?_
  subst h
  simpa using natDegree_eq_one_of_nonUnitalPolyEval_injective_of_isAlgClosed_charZero he he0
    ((constantCoeff_eq_zero_iff_mvToPolyAlgEquiv f).mp hf)
    ((nonUnitalMvEval_fin_one_injective_iff f).mp hinj)

/-- Over a finite field $F$ with $m \ge 1$, if `nonUnitalMvEval f` is injective on $A^m$ for an
associative $F$-algebra $A$ containing a nonzero idempotent $e$ and a zero-constant-term polynomial
$f$, then $m = 1$ and $f$ is a permutation polynomial over $F$. -/
theorem nonUnitalMvEval_injective_of_finite {F A : Type*} [Field F] [Finite F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin m) F}
    (hf : MvPolynomial.constantCoeff f = 0)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).IsPermutation := by
  refine exists_eq_one_mv_of_not_ge_two hm f Polynomial.IsPermutation
    (fun hm2 ↦ not_nonUnitalMvEval_injective_of_finite he he0 hm2 hf hinj) fun h ↦ ?_
  subst h
  simpa using isPermutation_of_nonUnitalPolyEval_injective_of_finite he he0
    ((constantCoeff_eq_zero_iff_mvToPolyAlgEquiv f).mp hf)
    ((nonUnitalMvEval_fin_one_injective_iff f).mp hinj)

/-- Over $\mathbb{R}$ with $m \ge 1$, if `nonUnitalMvEval f` is injective on $A^m$ for an
associative $\mathbb{R}$-algebra $A$ containing a nonzero idempotent $e$ and a zero-constant-term
polynomial $f$, then $m = 1$ and $f$ has odd degree. -/
theorem nonUnitalMvEval_real_algebra_injective {A : Type*} [NonUnitalRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin m) ℝ} (hf : MvPolynomial.constantCoeff f = 0)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) :
    ∃ h : m = 1, Odd (mvToPolyAlgEquiv (MvPolynomial.rename (Fin.cast h) f)).natDegree := by
  refine exists_eq_one_mv_of_not_ge_two hm f (fun p ↦ Odd p.natDegree)
    (fun hm2 ↦ not_nonUnitalMvEval_real_algebra_injective he he0 hm2 hf hinj) fun h ↦ ?_
  subst h
  simpa using odd_natDegree_of_nonUnitalPolyEval_real_algebra_injective he he0
    ((constantCoeff_eq_zero_iff_mvToPolyAlgEquiv f).mp hf)
    ((nonUnitalMvEval_fin_one_injective_iff f).mp hinj)

/-- Non-unital associative $F$-subalgebra of `ℕ → F` consisting of eventually-zero sequences. -/
@[expose]
def finSuppSeqSubalgebra (F : Type*) [Field F] : NonUnitalSubalgebra F (ℕ → F) where
  carrier := { x : ℕ → F | ∀ᶠ n in Filter.cofinite, x n = 0 }
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  add_mem' hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    filter_upwards [hx, hy] with n hxn hyn
    simp [hxn, hyn]
  mul_mem' hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    filter_upwards [hx, hy] with n hxn hyn
    simp [hxn, hyn]
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx] with n hxn
    simp [hxn]

/-- Membership characterization for `finSuppSeqSubalgebra`. -/
@[simp]
theorem mem_finSuppSeqSubalgebra {F : Type*} [Field F] {x : ℕ → F} :
    x ∈ finSuppSeqSubalgebra F ↔ ∀ᶠ n in Filter.cofinite, x n = 0 :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Indicator sequence at index $k$ inside `finSuppSeqSubalgebra F`. -/
@[expose]
def finSuppBasisElem {F : Type*} [Field F] (k : ℕ) : finSuppSeqSubalgebra F :=
  ⟨fun n ↦ if n = k then 1 else 0, by
    rw [mem_finSuppSeqSubalgebra, Filter.eventually_cofinite]
    refine (Set.finite_singleton k).subset fun n hn ↦ ?_
    by_contra hnk
    simp [hnk] at hn⟩

/-- Coordinate evaluation of `finSuppBasisElem`. -/
@[simp]
theorem finSuppBasisElem_apply {F : Type*} [Field F] (k n : ℕ) :
    (finSuppBasisElem k : finSuppSeqSubalgebra F).1 n = if n = k then 1 else 0 :=
  rfl

/-- Genuinely non-unital positive-characteristic counterexample over
$F = \overline{\mathbb{F}_2}$: on the non-unital subalgebra $A \subset \mathbb{N} \to F$ of
eventually-zero sequences, $A$ admits no multiplicative identity element and contains a nonzero
idempotent $e$, yet $f(X) = X^2$ ($\deg f = 2$, $f(0) = 0$) induces an injective
`nonUnitalPolyEval f` on $A$. -/
theorem counterexample_variable1_nonunital_char_two :
    let A := finSuppSeqSubalgebra AlgClosedCharTwo
    let e : A := finSuppBasisElem 0
    let f : Polynomial AlgClosedCharTwo := Polynomial.X ^ 2
    (¬ ∃ u : A, ∀ x : A, u * x = x ∧ x * u = x) ∧
      IsIdempotentElem e ∧
      e ≠ 0 ∧
      f.natDegree = 2 ∧
      f.coeff 0 = 0 ∧
      Function.Injective (nonUnitalPolyEval f : A → A) := by
  intro A e f
  have hchar : CharP AlgClosedCharTwo 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) AlgClosedCharTwo).injective 2
  have hexp : ExpChar AlgClosedCharTwo 2 := ExpChar.prime Nat.prime_two
  have hsq_inj : Function.Injective (fun x : AlgClosedCharTwo ↦ x ^ 2) :=
    (frobenius AlgClosedCharTwo 2).injective
  have hno_one : ¬ ∃ u : A, ∀ x : A, u * x = x ∧ x * u = x := by
    rintro ⟨u, hu⟩
    have huniv : { n : ℕ | u.1 n ≠ 0 } = Set.univ := by
      ext n
      rw [Set.mem_ofPred_eq]
      simp only [ne_eq, Set.mem_univ, iff_true]
      have hmul := congrArg (fun z : A ↦ z.1 n) (hu (finSuppBasisElem n)).1
      change u.1 n * (finSuppBasisElem n : A).1 n = (finSuppBasisElem n : A).1 n at hmul
      simp only [finSuppBasisElem_apply, ↓reduceIte, mul_one] at hmul
      rw [hmul]
      exact one_ne_zero
    have hfin : ({ n : ℕ | u.1 n ≠ 0 } : Set ℕ).Finite :=
      Filter.eventually_cofinite.mp (mem_finSuppSeqSubalgebra.mp u.2)
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have he_idem : IsIdempotentElem e := by
    ext n
    change (finSuppBasisElem 0 : A).1 n * (finSuppBasisElem 0 : A).1 n =
      (finSuppBasisElem 0 : A).1 n
    simp only [finSuppBasisElem_apply]
    split_ifs <;> simp
  have he0 : e ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : A ↦ z.1 0) h
    change (finSuppBasisElem 0 : A).1 0 = 0 at h0
    simp at h0
  have hf0 : f.coeff 0 = 0 := by simp [f]
  have hinj : Function.Injective (nonUnitalPolyEval f : A → A) := by
    intro x y hxy
    have hmul : x * x = y * y := by
      simpa [f, ← Polynomial.monomial_one_one_eq_X, ← pow_two, nonUnitalPolyEval_monomial,
        nonUnitalPow_succ_succ, nonUnitalPow_one] using hxy
    ext n
    have hn : x.1 n ^ 2 = y.1 n ^ 2 := by
      have h1 := congrArg (fun z : A ↦ z.1 n) hmul
      change x.1 n * x.1 n = y.1 n * y.1 n at h1
      simpa [sq] using h1
    exact hsq_inj hn
  exact ⟨hno_one, he_idem, he0, Polynomial.natDegree_X_pow 2, hf0, hinj⟩

end AlgebrasNonUnital

/-! ### Algebras containing a nonzero nilpotent element of index $2$ -/

section NilpotentIndexTwo

/-- Let $A$ be a unital associative algebra over a field $F$ containing a nonzero element $e \in A$
with $e^2 = 0$. If `polyEval f` is injective on $A$, then for every scalar $c \in F$, the shifted
polynomial $f - c$ is nonzero and every root $b \in F$ of $f - c$ has multiplicity $1$. -/
theorem simple_roots_of_polyEval_injective_of_nilpotent_two {F A : Type*} [Field F] [Ring A]
    [Algebra F A] {e : A} (he0 : e ≠ 0) (he2 : e ^ 2 = 0) {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) (c : F) :
    f - Polynomial.C c ≠ 0 ∧
      ∀ b : F, Polynomial.IsRoot (f - Polynomial.C c) b →
        Polynomial.rootMultiplicity b (f - Polynomial.C c) = 1 := by
  have _ : Nontrivial A := ⟨⟨e, 0, he0⟩⟩
  have hf_pos : 0 < f.natDegree := natDegree_pos_of_polyEval_injective hinj
  let p : Polynomial F := f - Polynomial.C c
  have hp_ne : p ≠ 0 := by
    have hp_pos : 0 < p.natDegree := by
      change 0 < (f - Polynomial.C c).natDegree
      rwa [Polynomial.natDegree_sub_C]
    exact Polynomial.ne_zero_of_natDegree_gt (n := 0) hp_pos
  refine ⟨hp_ne, fun b hb ↦ ?_⟩
  have hk_pos : 0 < Polynomial.rootMultiplicity b p :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr hb
  by_contra hk_ne
  have hk2 : 2 ≤ Polynomial.rootMultiplicity b p :=
    Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hk_pos) (Ne.symm hk_ne)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk2
  obtain ⟨q, hpq⟩ := Polynomial.pow_rootMultiplicity_dvd p b
  let v : A := algebraMap F A b
  let u : A := v + e
  have huv_sub : polyEval (Polynomial.X - Polynomial.C b) u = e := by
    simp [u, v]
  have hpu : polyEval p u = 0 := by
    rw [hpq, hr, pow_add, mul_assoc, polyEval_mul, polyEval_pow, huv_sub, he2, zero_mul]
  have hpv : polyEval p v = 0 := by
    rw [polyEval_algebraMap, hb.eq_zero, map_zero]
  have hfu : polyEval f u = algebraMap F A c :=
    sub_eq_zero.mp (by simpa [p] using hpu)
  have hfv : polyEval f v = algebraMap F A c :=
    sub_eq_zero.mp (by simpa [p] using hpv)
  have huv : u = v := hinj (hfu.trans hfv.symm)
  have he_zero : e = 0 := by
    calc
      e = u - v := (add_sub_cancel_left v e).symm
      _ = 0 := sub_eq_zero.mpr huv
  exact he0 he_zero

/-- Under the hypotheses of `simple_roots_of_polyEval_injective_of_nilpotent_two`, no square of a
linear factor $(X - b)^2$ divides $f - c$ in $F[X]$. -/
theorem not_sq_dvd_sub_C_of_polyEval_injective_of_nilpotent_two {F A : Type*} [Field F] [Ring A]
    [Algebra F A] {e : A} (he0 : e ≠ 0) (he2 : e ^ 2 = 0) {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) (c b : F) :
    ¬ (Polynomial.X - Polynomial.C b) ^ 2 ∣ (f - Polynomial.C c) := by
  obtain ⟨hp_ne, hmult⟩ := simple_roots_of_polyEval_injective_of_nilpotent_two he0 he2 hinj c
  intro hdvd
  have hlin : Polynomial.X - Polynomial.C b ∣ f - Polynomial.C c := by
    rw [sq] at hdvd
    exact dvd_of_mul_right_dvd hdvd
  have hb : Polynomial.IsRoot (f - Polynomial.C c) b := Polynomial.dvd_iff_isRoot.mp hlin
  have hle : 2 ≤ Polynomial.rootMultiplicity b (f - Polynomial.C c) :=
    (Polynomial.le_rootMultiplicity_iff hp_ne).mpr hdvd
  have heq := hmult b hb
  omega

/-- Intended-domain non-vacuity witness for
`simple_roots_of_polyEval_injective_of_nilpotent_two`: over any field $F$, the matrix unit
$E_{0,1} \in \mathrm{M}_2(F)$ is a nonzero nilpotent element of index $2$, and
`polyEval Polynomial.X` is injective on $\mathrm{M}_2(F)$. -/
theorem witness_nilpotent_two_polyEval_injective (F : Type*) [Field F] :
    let A := Matrix (Fin 2) (Fin 2) F
    let e : A := Matrix.single 0 1 1
    let f : Polynomial F := Polynomial.X
    e ≠ 0 ∧ e ^ 2 = 0 ∧ Function.Injective (polyEval f : A → A) := by
  intro A e f
  have he0 : e ≠ 0 := by
    intro h
    have h01 : e 0 1 = (0 : A) 0 1 := congrArg (fun M : A ↦ M 0 1) h
    rw [Matrix.zero_apply] at h01
    simp only [e, Matrix.single_apply_same] at h01
    exact one_ne_zero h01
  have he2 : e ^ 2 = 0 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, e]
  have hinj : Function.Injective (polyEval f : A → A) := by
    intro x y hxy
    simpa [f] using hxy
  exact ⟨he0, he2, hinj⟩

end NilpotentIndexTwo

end Papers.arxiv_2508_17570

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2506_23671.SeparationMatrix

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Very Stable Points, Nilpotent Higgs Fields, Properness, and the Discriminant Locus

This module formalizes Section 5 of Nigel Hitchin, *Remarks on the intersection of two quadrics*
(`arXiv:2506.23671`).

## Main declarations

- `IsVeryStable`, `integrableFnQuot`, `isVeryStable_iff_cotangentSpace`: definition of very stable
  points on `X = Q \cap Q_1` as points with no nonzero cotangent vector annihilating all
  Poisson-commuting functions `f_i`.
- `HasDistinctProjectiveRoots`, `squarefree_iff_forall_rootMultiplicity_le_one`: condition that
  `p(z) = \mathrm{auxPoly}\,\mu\,x` has `n` distinct roots in `\mathbb{P}^1 = K \cup \{\infty\}`
  (squarefree with at most a simple root at `\infty`).
- `higgsPolyMatrix`, `higgsPolyMatrix_sq_eq_zero_iff`, `double_root_of_nilpotent_of_eval_a_ne_zero`:
  cleared-denominator matrix form of `\Phi` on `\mathcal{O} \oplus \mathcal{O}(-1)` and the direct
  double-zero argument (equation `\label{phimatrix}`).
- `isVeryStable_of_hasDistinctProjectiveRoots`, `hasDistinctProjectiveRoots_of_isVeryStable`,
  `isVeryStable_iff_hasDistinctProjectiveRoots`: full characterization of very stable points on
  `Q \cap Q_1` (Section 5, Proposition), including all boundary cases (`x_i = 0`, roots at `\infty`,
  and arbitrary root multiplicities).
- `isProperMap_coordSq`, `hitchinSeparationMap`, `isProperMap_hitchinSeparationMap`: properness of
  the Hitchin map on the cotangent space via the squaring map `(y_1, \dots, y_n) \mapsto (y_1^2,
  \dots, y_n^2)` (Section 5, Remark 1).
- `homogDiscriminant`, `isVeryStable_iff_resultant_ne_zero`,
  `isVeryStable_iff_homogDiscriminant_ne_zero`: identification of the wobbly locus with the
  discriminant hypersurface given by the resultant of `p` and `p'` (Section 5, Remark 2).
- `veryStable_and_wobbly_witness_fin5`: concrete non-vacuity witness in `Q \cap Q_1 \subset
  \mathbb{P}^4` (`n = 2`, `N = 5`) exhibiting both a very stable point and a wobbly point.

## Source correspondence

- `laumon12.tex`, Section 5 (lines 193–219), including equation
  `\label{phimatrix}` (lines 197–200), the Proposition (lines 204–211), and Remarks 1–2
  (lines 212–219).
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section DefinitionsAndMatrixForm

variable {K : Type*} [Field K]

/-- A point `x` on `Q \cap Q_1` is *very stable* with respect to the integrable system if no
nonzero cotangent vector in `T^*_{[x]} X` annihilates all Poisson-commuting functions `f_i`
(Section 5, line 194). -/
def IsVeryStable {N : ℕ} (μ x : Fin N → K) : Prop :=
  ∀ y ∈ cotangentAmbient x, (∀ i : Fin N, integrableFn μ x y i = 0) → y ∈ conormalSubspace μ x

lemma isVeryStable_def {N : ℕ} (μ x : Fin N → K) :
    IsVeryStable μ x ↔
      ∀ y ∈ cotangentAmbient x,
        (∀ i : Fin N, integrableFn μ x y i = 0) → y ∈ conormalSubspace μ x := Iff.rfl

/-- Projective invariance of `IsVeryStable` under nonzero scaling `c \cdot x`. -/
theorem isVeryStable_smul {N : ℕ} {μ x : Fin N → K} {c : K} (hc : c ≠ 0) :
    IsVeryStable μ (c • x) ↔ IsVeryStable μ x := by
  have hmem_amb : ∀ y : Fin N → K, y ∈ cotangentAmbient (c • x) ↔ y ∈ cotangentAmbient x := by
    intro y
    rw [mem_cotangentAmbient_iff, mem_cotangentAmbient_iff]
    have hsum : ∑ i : Fin N, (c • x) i * y i = c * ∑ i : Fin N, x i * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, mul_eq_zero]
    simp [hc]
  have hmem_con : ∀ y : Fin N → K, y ∈ conormalSubspace μ (c • x) ↔ y ∈ conormalSubspace μ x := by
    intro y
    rw [mem_conormalSubspace_iff, mem_conormalSubspace_iff]
    constructor
    · rintro ⟨t, s, rfl⟩
      refine ⟨t * c, s * c, funext fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply]
      ring
    · rintro ⟨t, s, rfl⟩
      refine ⟨t / c, s / c, funext fun i ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply]
      field_simp [hc]
  have hfn : ∀ y : Fin N → K, ∀ i : Fin N,
      integrableFn μ (c • x) y i = c ^ 2 * integrableFn μ x y i := by
    intro y i
    rw [integrableFn_def, integrableFn_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro h y hy hf
    rw [← hmem_con]
    refine h y ((hmem_amb y).mpr hy) fun i ↦ ?_
    rw [hfn, hf i, mul_zero]
  · intro h y hy hf
    rw [hmem_con]
    refine h y ((hmem_amb y).mp hy) fun i ↦ ?_
    have hi := hf i
    rw [hfn, mul_eq_zero] at hi
    exact hi.resolve_left hc2

/-- The Poisson-commuting function `f_i` descended to the cotangent space
`T^*_{[x]} X = cotangentSpace μ x`. -/
def integrableFnQuot {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (i : Fin N) (v : cotangentSpace μ x) : K :=
  Quotient.liftOn' v (fun y : cotangentAmbient x ↦ integrableFn μ x y.1 i) fun y₁ y₂ hrel ↦ by
    have hmem : y₁ - y₂ ∈ (conormalSubspace μ x).comap (cotangentAmbient x).subtype :=
      (Submodule.quotientRel_def _).mp hrel
    have hdiff : y₁.1 - y₂.1 ∈ conormalSubspace μ x := by
      simpa [Submodule.mem_comap] using hmem
    have h1 : y₂.1 + (y₁.1 - y₂.1) = y₁.1 := by abel
    have hinv := integrableFn_conormal_invariant hμ hx y₂.2 hdiff i
    rw [h1] at hinv
    exact hinv

@[simp]
lemma integrableFnQuot_mk {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (i : Fin N) (y : cotangentAmbient x) :
    integrableFnQuot hμ hx i (Submodule.Quotient.mk y) = integrableFn μ x y.1 i := by rfl

/-- Characterization of very stable points directly on the quotient cotangent space
`T^*_{[x]} X = cotangentSpace μ x`. -/
theorem isVeryStable_iff_cotangentSpace {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    IsVeryStable μ x ↔
      ∀ v : cotangentSpace μ x, (∀ i : Fin N, integrableFnQuot hμ hx i v = 0) → v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hcon := h y hy fun i ↦ by simpa using hv i
    exact (Submodule.Quotient.mk_eq_zero _).mpr hcon
  · intro h y hy hf
    have h0 : (Submodule.Quotient.mk ⟨y, hy⟩ : cotangentSpace μ x) = 0 :=
      h _ fun i ↦ by simpa using hf i
    have hmem : (⟨y, hy⟩ : cotangentAmbient x) ∈
        (conormalSubspace μ x).comap (cotangentAmbient x).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    simpa [Submodule.mem_comap] using hmem

/-- A polynomial `p` of degree at most `n` (viewed as a section of `\mathcal{O}(n)` on
`\mathbb{P}^1`) has `n` distinct roots in `\mathbb{P}^1 = K \cup \{\infty\}` if `p \ne 0`,
`p` is squarefree (no multiple finite roots), and `\deg p \ge n - 1` (at most a simple root
at `\infty`). -/
def HasDistinctProjectiveRoots (n : ℕ) (p : Polynomial K) : Prop :=
  p ≠ 0 ∧ Squarefree p ∧ n - 1 ≤ p.natDegree

lemma hasDistinctProjectiveRoots_def (n : ℕ) (p : Polynomial K) :
    HasDistinctProjectiveRoots n p ↔ p ≠ 0 ∧ Squarefree p ∧ n - 1 ≤ p.natDegree := Iff.rfl

/-- Over an algebraically closed field, a nonzero polynomial is squarefree if and only if every
root has multiplicity at most `1`. -/
theorem squarefree_iff_forall_rootMultiplicity_le_one [IsAlgClosed K] {p : Polynomial K}
    (hp : p ≠ 0) :
    Squarefree p ↔ ∀ r : K, p.rootMultiplicity r ≤ 1 := by
  constructor
  · intro hsq r
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ p.rootMultiplicity r := hgt
    have hdvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣ p :=
      dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd p r)
    rw [sq] at hdvd
    have hunit : IsUnit (Polynomial.X - Polynomial.C r) := hsq _ hdvd
    have hdeg0 : (Polynomial.X - Polynomial.C r).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg1 : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C r
    omega
  · intro hmult q hq
    by_contra hnotu
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_dvd_iff] at hq
      exact hp hq
    have hqdeg : q.degree ≠ 0 := by
      intro hd0
      exact hnotu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hqdeg
    have hlin : (Polynomial.X - Polynomial.C r) ∣ q := Polynomial.dvd_iff_isRoot.mpr hr
    have hsq : (Polynomial.X - Polynomial.C r) ^ 2 ∣ p := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hlin hlin) hq
    have h2 : 2 ≤ p.rootMultiplicity r :=
      (Polynomial.le_rootMultiplicity_iff hp).mpr hsq
    have h1 := hmult r
    omega

/-- Over an algebraically closed field, `HasDistinctProjectiveRoots n p` is equivalent to every
finite root having multiplicity at most `1` and the root at `\infty` having multiplicity at most
`1` (`n - 1 \le \deg p`). -/
theorem hasDistinctProjectiveRoots_iff_rootMultiplicity [IsAlgClosed K] {n : ℕ}
    {p : Polynomial K} (hp : p ≠ 0) :
    HasDistinctProjectiveRoots n p ↔
      (∀ r : K, p.rootMultiplicity r ≤ 1) ∧ n - 1 ≤ p.natDegree := by
  rw [hasDistinctProjectiveRoots_def, squarefree_iff_forall_rootMultiplicity_le_one hp]
  simp [hp]

/-- The cleared-denominator matrix form of the parabolic Higgs field `\Phi` on
`\mathcal{O} \oplus \mathcal{O}(-1)` (Section 5, equation `\label{phimatrix}`):
`[[b, a], [c, -b]]` where `c = p = \mathrm{auxPoly}\,\mu\,x`, `b = \mathrm{higgsBPoly}\,\mu\,x\,y`,
and `a = \mathrm{higgsAPoly}\,\mu\,y`. -/
noncomputable def higgsPolyMatrix {N : ℕ} (μ x y : Fin N → K) :
    Matrix (Fin 2) (Fin 2) (Polynomial K) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => higgsBPoly μ x y
    | 0, 1 => higgsAPoly μ y
    | 1, 0 => auxPoly μ x
    | 1, 1 => -higgsBPoly μ x y

lemma higgsPolyMatrix_def {N : ℕ} (μ x y : Fin N → K) :
    higgsPolyMatrix μ x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => higgsBPoly μ x y
        | 0, 1 => higgsAPoly μ y
        | 1, 0 => auxPoly μ x
        | 1, 1 => -higgsBPoly μ x y := by rfl

/-- The polynomial Higgs matrix `higgsPolyMatrix μ x y` is traceless. -/
theorem higgsPolyMatrix_trace {N : ℕ} (μ x y : Fin N → K) :
    (higgsPolyMatrix μ x y).trace = 0 := by
  simp [higgsPolyMatrix_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Determinant of the polynomial Higgs matrix `higgsPolyMatrix μ x y`. -/
theorem higgsPolyMatrix_det {N : ℕ} (μ x y : Fin N → K) :
    (higgsPolyMatrix μ x y).det =
      -(higgsBPoly μ x y ^ 2 + higgsAPoly μ y * auxPoly μ x) := by
  simp only [higgsPolyMatrix_def, Matrix.det_fin_two, Matrix.of_apply]
  ring

/-- The polynomial Higgs matrix `higgsPolyMatrix μ x y` is nilpotent (`\Phi^2 = 0`) if and only
if all Poisson-commuting functions `integrableFn μ x y i` vanish (Section 5, lines 196–201). -/
theorem higgsPolyMatrix_sq_eq_zero_iff {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (x y : Fin N → K) :
    higgsPolyMatrix μ x y * higgsPolyMatrix μ x y = 0 ↔
      ∀ i : Fin N, integrableFn μ x y i = 0 := by
  rw [← higgsBPoly_sq_add_mul_eq_zero_iff hμ x y]
  have hsq : higgsPolyMatrix μ x y * higgsPolyMatrix μ x y =
      (higgsBPoly μ x y ^ 2 + higgsAPoly μ y * auxPoly μ x) • (1 : Matrix (Fin 2) (Fin 2) _) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [higgsPolyMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring
  rw [hsq]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simpa using h00
  · intro h
    rw [h, zero_smul]

/-- Direct double-zero criterion (Section 5, line 201): if `b^2 + a c = 0` with `c \ne 0`, then at
any root `r` of `c` where `a(r) \ne 0`, `r` is at least a double root of `c`. -/
theorem double_root_of_nilpotent_of_eval_a_ne_zero {a b c : Polynomial K}
    (hnilp : b ^ 2 + a * c = 0) {r : K} (hc : c.eval r = 0) (ha : a.eval r ≠ 0) :
    (Polynomial.X - Polynomial.C r) ^ 2 ∣ c := by
  have hb0 : b.eval r = 0 := by
    have hev := congrArg (Polynomial.eval r) hnilp
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, hc, mul_zero,
      add_zero, Polynomial.eval_zero] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hlin : (Polynomial.X - Polynomial.C r) ∣ b := Polynomial.dvd_iff_isRoot.mpr hb0
  have hsq_ac : (Polynomial.X - Polynomial.C r) ^ 2 ∣ a * c := by
    have hac : a * c = -(b ^ 2) := eq_neg_of_add_eq_zero_right hnilp
    rw [hac]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd hlin 2)
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C r) ^ 2) a := by
    refine IsCoprime.pow_left ?_
    have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
    refine (hirr.coprime_iff_not_dvd).mpr fun hdvd ↦ ha ?_
    exact Polynomial.dvd_iff_isRoot.mp hdvd
  exact hcop.dvd_of_dvd_mul_left hsq_ac

end DefinitionsAndMatrixForm

section MainProposition

variable {K : Type*} [Field K]

/-- Two polynomials of degree strictly less than `N` that agree at `N` distinct points `\mu_i`
are equal (Lagrange uniqueness). -/
private lemma eq_of_natDegree_lt_of_eval_eq {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    {p q : Polynomial K} (hp : p.natDegree < N) (hq : q.natDegree < N)
    (heval : ∀ i : Fin N, p.eval (μ i) = q.eval (μ i)) : p = q := by
  classical
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le p q) (max_lt hp hq)
  have hroots : Finset.univ.image μ ⊆ (p - q).roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heval i, sub_self]
  have hcard1 : (Finset.univ.image μ).card = N := by
    rw [Finset.card_image_of_injective _ hμ, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image μ).card ≤ (p - q).roots.card :=
    le_trans (Finset.card_le_card hroots) (Multiset.toFinset_card_le _)
  have hcard3 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- Forward direction of Section 5, Proposition (valid over an arbitrary field `K`): if
`p(z) = \mathrm{auxPoly}\,\mu\,x` has `n` distinct roots in `\mathbb{P}^1` (squarefree and
`\deg p \ge n - 1`), then `x` is a very stable point on `Q \cap Q_1`. -/
theorem isVeryStable_of_hasDistinctProjectiveRoots {n : ℕ} {μ x : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (hdist : HasDistinctProjectiveRoots n (auxPoly μ x)) :
    IsVeryStable μ x := by
  obtain ⟨hp0, hsq, hdeg_lo⟩ := (hasDistinctProjectiveRoots_def n (auxPoly μ x)).mp hdist
  intro y hy hf
  have hnilp : higgsBPoly μ x y ^ 2 + higgsAPoly μ y * auxPoly μ x = 0 :=
    (higgsBPoly_sq_add_mul_eq_zero_iff hμ x y).mpr hf
  have hdvd_sq : auxPoly μ x ∣ higgsBPoly μ x y ^ 2 := by
    refine ⟨-higgsAPoly μ y, ?_⟩
    linear_combination hnilp
  have hdvd : auxPoly μ x ∣ higgsBPoly μ x y :=
    (hsq.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)).mp hdvd_sq
  rcases hdvd with ⟨q, hq⟩
  have ha_eq : higgsAPoly μ y = -(q ^ 2 * auxPoly μ x) := by
    have hmul : auxPoly μ x * (q ^ 2 * auxPoly μ x + higgsAPoly μ y) = 0 := by
      calc
        auxPoly μ x * (q ^ 2 * auxPoly μ x + higgsAPoly μ y)
          = (auxPoly μ x * q) ^ 2 + higgsAPoly μ y * auxPoly μ x := by ring
        _ = higgsBPoly μ x y ^ 2 + higgsAPoly μ y * auxPoly μ x := by rw [← hq]
        _ = 0 := hnilp
    have hzero : q ^ 2 * auxPoly μ x + higgsAPoly μ y = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hp0
    exact eq_neg_of_add_eq_zero_right hzero
  have hq_deg : q.natDegree ≤ 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
      have ha_deg : (higgsAPoly μ y).natDegree ≤ n + 2 := by
        simpa using higgsAPoly_natDegree_le μ y
      have hdeg_eq : (higgsAPoly μ y).natDegree = 2 * q.natDegree + (auxPoly μ x).natDegree := by
        rw [ha_eq, Polynomial.natDegree_neg, Polynomial.natDegree_mul hq2_ne hp0,
          Polynomial.natDegree_pow]
      omega
  set t : K := q.coeff 0
  set s : K := q.coeff 1
  have hq_lin : q = Polynomial.C t + Polynomial.C s * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp [t]
    · simp [s]
    · have hk : q.natDegree < k + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      simp
  refine mem_conormalSubspace_iff.mpr ⟨t, s, funext fun i ↦ ?_⟩
  have hprod_ne : ∏ j ∈ Finset.univ.erase i, (μ i - μ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ Finset.ne_of_mem_erase hj (hμ heq).symm
  have hq_eval : q.eval (μ i) = t + s * μ i := by
    rw [hq_lin]
    simp
  have hb_i : x i * y i = (t + s * μ i) * x i ^ 2 := by
    have hev := congrArg (Polynomial.eval (μ i)) hq
    rw [higgsBPoly_eval_mu, Polynomial.eval_mul, auxPoly_eval_mu, hq_eval] at hev
    apply mul_right_cancel₀ hprod_ne
    linear_combination hev
  have ha_i : y i ^ 2 = (t + s * μ i) ^ 2 * x i ^ 2 := by
    have hev := congrArg (Polynomial.eval (μ i)) ha_eq
    rw [higgsAPoly_eval_mu, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
      auxPoly_eval_mu, hq_eval] at hev
    apply mul_right_cancel₀ hprod_ne
    linear_combination -hev
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply]
  by_cases hxi : x i = 0
  · rw [hxi, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at ha_i
    rw [eq_zero_of_pow_eq_zero ha_i, hxi]
    ring
  · apply mul_left_cancel₀ hxi
    linear_combination hb_i

/-- Converse direction of Section 5, Proposition (over an algebraically closed field `K`): if `x`
is very stable on `Q \cap Q_1`, then `p(z) = \mathrm{auxPoly}\,\mu\,x` has `n` distinct roots in
`\mathbb{P}^1` (including `z = \infty`). -/
theorem hasDistinctProjectiveRoots_of_isVeryStable [IsAlgClosed K] {n : ℕ}
    {μ x : Fin (n + 3) → K} (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hvs : IsVeryStable μ x) :
    HasDistinctProjectiveRoots n (auxPoly μ x) := by
  have hx0 : x ≠ 0 := ((onQuadricIntersection_iff μ x).mp hx).1
  have hp0 : auxPoly μ x ≠ 0 := auxPoly_ne_zero hμ hx0
  have hp_deg_le : (auxPoly μ x).natDegree ≤ n := by
    simpa using auxPoly_natDegree_le hx
  rw [hasDistinctProjectiveRoots_iff_rootMultiplicity hp0]
  constructor
  · -- Case 1: no multiple finite root `r` of `auxPoly μ x`.
    intro r
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ (auxPoly μ x).rootMultiplicity r := hgt
    have hdvd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ auxPoly μ x :=
      dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd _ r)
    rcases hdvd2 with ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; exact hp0 hu
    have hru_deg : ((Polynomial.X - Polynomial.C r) * u).natDegree + 1 =
        (auxPoly μ x).natDegree := by
      have h1 : (Polynomial.X - Polynomial.C r) ^ 2 * u =
          (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * u) := by ring
      have hne1 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hne2 : (Polynomial.X - Polynomial.C r) * u ≠ 0 := mul_ne_zero hne1 hu0
      rw [hu, h1, Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_X_sub_C, add_comm]
    have hu_deg : u.natDegree + 2 = (auxPoly μ x).natDegree := by
      have hne1 : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
      rw [hu, Polynomial.natDegree_mul hne1 hu0, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, add_comm]
    -- Construct `y : Fin (n + 3) → K` realizing `b(z) = (z - r) u(z)` and `a(z) = -u(z)`.
    have hy_exists : ∃ y : Fin (n + 3) → K,
        (∀ i : Fin (n + 3), x i * y i * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) =
          ((Polynomial.X - Polynomial.C r) * u).eval (μ i)) ∧
        (∀ i : Fin (n + 3), y i ^ 2 * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) = u.eval (μ i)) := by
      by_cases hrμ : ∃ i₀ : Fin (n + 3), μ i₀ = r
      · obtain ⟨i₀, hi₀⟩ := hrμ
        have hprod_i₀ : ∏ j ∈ Finset.univ.erase i₀, (μ i₀ - μ j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦
            sub_ne_zero.mpr fun heq ↦ Finset.ne_of_mem_erase hj (hμ heq).symm
        have hxi₀ : x i₀ = 0 := by
          have hp_i₀ : (auxPoly μ x).eval (μ i₀) = 0 := by
            rw [hu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, hi₀, sub_self, zero_pow (by norm_num),
              zero_mul]
          rw [auxPoly_eval_mu] at hp_i₀
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp_i₀).resolve_right hprod_i₀)
        -- Over `IsAlgClosed K`, pick `y₀` with `y₀^2 = u(μ i₀) / ∏_{j ≠ i₀} (μ i₀ - μ j)`.
        set c : K := u.eval (μ i₀) / ∏ j ∈ Finset.univ.erase i₀, (μ i₀ - μ j)
        have hdeg_sq : (Polynomial.X ^ 2 - Polynomial.C c).degree ≠ 0 := by
          have hmon : (Polynomial.X ^ 2 - Polynomial.C c).Monic :=
            Polynomial.monic_X_pow_sub_C c (by norm_num : 2 ≠ 0)
          have hnat : (Polynomial.X ^ 2 - Polynomial.C c).natDegree = 2 :=
            Polynomial.natDegree_X_pow_sub_C (n := 2) c
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnat]
          decide
        obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hdeg_sq
        have hy₀_sq : y₀ ^ 2 = c := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hy₀
          exact hy₀
        classical
        refine ⟨fun i ↦ if i = i₀ then y₀ else x i / (μ i - r), ?_, ?_⟩
        · intro i
          by_cases hi : i = i₀
          · subst hi
            simp [hxi₀, hi₀]
          · have hne : μ i - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hi (hμ (h.trans hi₀.symm))
            simp only [ite_eq_right hi]
            have hp_i := congrArg (Polynomial.eval (μ i)) hu
            rw [auxPoly_eval_mu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hp_i
            rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            field_simp [hne]
            linear_combination hp_i
        · intro i
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte, hy₀_sq, c]
            exact div_mul_cancel₀ _ hprod_i₀
          · have hne : μ i - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hi (hμ (h.trans hi₀.symm))
            simp only [ite_eq_right hi]
            have hp_i := congrArg (Polynomial.eval (μ i)) hu
            rw [auxPoly_eval_mu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hp_i
            field_simp [hne]
            linear_combination hp_i
      · push Not at hrμ
        refine ⟨fun i ↦ x i / (μ i - r), ?_, ?_⟩
        · intro i
          have hne : μ i - r ≠ 0 := sub_ne_zero.mpr (hrμ i)
          have hp_i := congrArg (Polynomial.eval (μ i)) hu
          rw [auxPoly_eval_mu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at hp_i
          rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          field_simp [hne]
          linear_combination hp_i
        · intro i
          have hne : μ i - r ≠ 0 := sub_ne_zero.mpr (hrμ i)
          have hp_i := congrArg (Polynomial.eval (μ i)) hu
          rw [auxPoly_eval_mu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at hp_i
          field_simp [hne]
          linear_combination hp_i
    obtain ⟨y, hby, hay⟩ := hy_exists
    have hb_eq : higgsBPoly μ x y = (Polynomial.X - Polynomial.C r) * u := by
      refine eq_of_natDegree_lt_of_eval_eq hμ ?_ (by omega) fun i ↦ ?_
      · rw [higgsBPoly_def]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ ↦ ?_⟩
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [eraseProd_natDegree]
        omega
      · rw [higgsBPoly_eval_mu, hby i]
    have ha_eq : higgsAPoly μ y = -u := by
      refine eq_of_natDegree_lt_of_eval_eq hμ ?_ ?_ fun i ↦ ?_
      · have hle := higgsAPoly_natDegree_le μ y
        omega
      · rw [Polynomial.natDegree_neg]; omega
      · rw [higgsAPoly_eval_mu, Polynomial.eval_neg, hay i]
    have hy_amb : y ∈ cotangentAmbient x := by
      rw [mem_cotangentAmbient_iff]
      have hcoeff : (higgsBPoly μ x y).coeff (n + 2) = ∑ i : Fin (n + 3), x i * y i := by
        rw [higgsBPoly_def, ← Polynomial.lcoeff_apply (R := K), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        have h := eraseProd_coeff_sub μ i 0 (by omega)
        simp only [Nat.sub_zero, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
        have hn2 : n + 3 - 1 = n + 2 := by omega
        rw [hn2] at h
        rw [h, mul_one]
      rw [← hcoeff, hb_eq]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hf0 : ∀ i : Fin (n + 3), integrableFn μ x y i = 0 := by
      rw [← higgsBPoly_sq_add_mul_eq_zero_iff hμ x y, hb_eq, ha_eq, hu]
      ring
    have hcon : y ∈ conormalSubspace μ x := hvs y hy_amb hf0
    rcases mem_conormalSubspace_iff.mp hcon with ⟨t, s, rfl⟩
    have hb_con : higgsBPoly μ x (t • x + s • muScale μ x) =
        (Polynomial.C t + Polynomial.C s * Polynomial.X) * auxPoly μ x := by
      have hdeg_rhs :
          ((Polynomial.C t + Polynomial.C s * Polynomial.X) * auxPoly μ x).natDegree < n + 3 := by
        have h1 : (Polynomial.C t + Polynomial.C s * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        exact lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)
      refine eq_of_natDegree_lt_of_eval_eq hμ (by rw [hb_eq]; omega) hdeg_rhs fun i ↦ ?_
      rw [higgsBPoly_eval_mu, Polynomial.eval_mul, auxPoly_eval_mu]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hb_eq] at hb_con
    have hdeg_lhs : ((Polynomial.X - Polynomial.C r) * u).natDegree < (auxPoly μ x).natDegree := by
      omega
    have hq_ne : Polynomial.C t + Polynomial.C s * Polynomial.X ≠ 0 := by
      intro hq0
      rw [hq0, zero_mul] at hb_con
      have hru_ne : (Polynomial.X - Polynomial.C r) * u ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hu0
      exact hru_ne hb_con
    have hdeg_ge : (auxPoly μ x).natDegree ≤
        ((Polynomial.C t + Polynomial.C s * Polynomial.X) * auxPoly μ x).natDegree := by
      rw [Polynomial.natDegree_mul hq_ne hp0]
      omega
    rw [← hb_con] at hdeg_ge
    omega
  · -- Case 2: at most a simple root at `\infty`, i.e., `n - 1 \le (auxPoly μ x).natDegree`.
    by_contra hlt
    push Not at hlt
    have hdeg_small : (auxPoly μ x).natDegree + 2 ≤ n := by omega
    let y : Fin (n + 3) → K := fun i ↦ μ i ^ 2 * x i
    have hb_eq : higgsBPoly μ x y = Polynomial.X ^ 2 * auxPoly μ x := by
      refine eq_of_natDegree_lt_of_eval_eq hμ ?_ ?_ fun i ↦ ?_
      · rw [higgsBPoly_def]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ ↦ ?_⟩
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [eraseProd_natDegree]
        omega
      · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp; omega)
      · rw [higgsBPoly_eval_mu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          auxPoly_eval_mu]
        dsimp [y]
        ring
    have ha_eq : higgsAPoly μ y = -(Polynomial.X ^ 4 * auxPoly μ x) := by
      refine eq_of_natDegree_lt_of_eval_eq hμ ?_ ?_ fun i ↦ ?_
      · have hle := higgsAPoly_natDegree_le μ y
        omega
      · rw [Polynomial.natDegree_neg]
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp; omega)
      · rw [higgsAPoly_eval_mu, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, auxPoly_eval_mu]
        dsimp [y]
        ring
    have hy_amb : y ∈ cotangentAmbient x := by
      rw [mem_cotangentAmbient_iff]
      have hcoeff : (higgsBPoly μ x y).coeff (n + 2) = ∑ i : Fin (n + 3), x i * y i := by
        rw [higgsBPoly_def, ← Polynomial.lcoeff_apply (R := K), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        have h := eraseProd_coeff_sub μ i 0 (by omega)
        simp only [Nat.sub_zero, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
        have hn2 : n + 3 - 1 = n + 2 := by omega
        rw [hn2] at h
        rw [h, mul_one]
      rw [← hcoeff, hb_eq]
      have hdeg_b : (Polynomial.X ^ 2 * auxPoly μ x).natDegree < n + 2 :=
        lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp; omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_b
    have hf0 : ∀ i : Fin (n + 3), integrableFn μ x y i = 0 := by
      rw [← higgsBPoly_sq_add_mul_eq_zero_iff hμ x y, hb_eq, ha_eq]
      ring
    have hcon : y ∈ conormalSubspace μ x := hvs y hy_amb hf0
    rcases mem_conormalSubspace_iff.mp hcon with ⟨t, s, hts⟩
    have hb_con : higgsBPoly μ x y =
        (Polynomial.C t + Polynomial.C s * Polynomial.X) * auxPoly μ x := by
      have hdeg_rhs :
          ((Polynomial.C t + Polynomial.C s * Polynomial.X) * auxPoly μ x).natDegree < n + 3 := by
        have h1 : (Polynomial.C t + Polynomial.C s * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      refine eq_of_natDegree_lt_of_eval_eq hμ ?_ hdeg_rhs fun i ↦ ?_
      · rw [hb_eq]
        exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp; omega)
      · rw [higgsBPoly_eval_mu, Polynomial.eval_mul, auxPoly_eval_mu, hts]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
    rw [hb_eq] at hb_con
    have hx2_eq : (Polynomial.X ^ 2 : Polynomial K) =
        Polynomial.C t + Polynomial.C s * Polynomial.X :=
      mul_right_cancel₀ hp0 hb_con
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hx2_eq
    simp at hc2

/-- **Section 5, Proposition** (lines 204–211): over an algebraically closed field `K`, a point
`x \in Q \cap Q_1 \subset \mathbb{P}^{n+2}` is very stable with respect to the integrable system
if and only if `p(z) = \mathrm{auxPoly}\,\mu\,x` has `n` distinct roots in `\mathbb{P}^1`
(including `z = \infty`). -/
theorem isVeryStable_iff_hasDistinctProjectiveRoots [IsAlgClosed K] {n : ℕ}
    {μ x : Fin (n + 3) → K} (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) :
    IsVeryStable μ x ↔ HasDistinctProjectiveRoots n (auxPoly μ x) :=
  ⟨hasDistinctProjectiveRoots_of_isVeryStable hμ hx,
    isVeryStable_of_hasDistinctProjectiveRoots hμ⟩

end MainProposition

section PropernessRemark

/-- The coordinatewise squaring map `(y_1, \dots, y_n) \mapsto (y_1^2, \dots, y_n^2)` on
`\mathbb{C}^n` is proper (Section 5, Remark 1, line 214). -/
theorem isProperMap_coordSq (n : ℕ) :
    IsProperMap (fun v : Fin n → ℂ ↦ fun k ↦ v k ^ 2) := by
  rw [isProperMap_iff_isCompact_preimage]
  have hcont : Continuous (fun v : Fin n → ℂ ↦ fun k ↦ v k ^ 2) :=
    continuous_pi fun k ↦ (continuous_apply k).pow 2
  refine ⟨hcont, fun S hS ↦ ?_⟩
  have hclosed : IsClosed ((fun v : Fin n → ℂ ↦ fun k ↦ v k ^ 2) ⁻¹' S) :=
    hS.isClosed.preimage hcont
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : Fin n → ℂ)
  have hbdd : Bornology.IsBounded ((fun v : Fin n → ℂ ↦ fun k ↦ v k ^ 2) ⁻¹' S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)]
    refine ⟨max R 1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖(fun k ↦ v k ^ 2 : Fin n → ℂ)‖ ≤ R := by
      have hmem := hR hv
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right R 1))]
    intro k
    have hk_sq : ‖v k‖ ^ 2 ≤ R := by
      calc
        ‖v k‖ ^ 2 = ‖v k ^ 2‖ := (norm_pow (v k) 2).symm
        _ ≤ ‖(fun j ↦ v j ^ 2 : Fin n → ℂ)‖ := norm_le_pi_norm (fun j ↦ v j ^ 2) k
        _ ≤ R := hnorm_sq
    by_cases h1 : ‖v k‖ ≤ 1
    · exact le_trans h1 (le_max_right R 1)
    · push Not at h1
      have hle_sq : ‖v k‖ ≤ ‖v k‖ ^ 2 := by nlinarith
      exact le_trans (le_trans hle_sq hk_sq) (le_max_left R 1)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The separation-of-variables Hitchin map `T^*_{[x]} X \to \mathbb{C}^n`,
`[y] \mapsto (\ell_1(y)^2, \dots, \ell_n(y)^2)` (Section 5, Remark 1). -/
noncomputable def hitchinSeparationMap {n : ℕ} {μ x : Fin (n + 3) → ℂ} {a : Fin n → ℂ}
    (hx : OnQuadricIntersection μ x) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    cotangentSpace μ x → (Fin n → ℂ) :=
  fun v k ↦ (eigenCotangentMap hx haμ hroot v k) ^ 2

/-- When `x \in Q \cap Q_1` has all `x_i \ne 0` and `n` distinct finite roots `a_k` of `p(z)`
disjoint from `\mu`, the Hitchin map `T^*_{[x]} X \to \mathbb{C}^n` is the composition of a
linear isomorphism with the coordinatewise squaring map and is therefore proper
(Section 5, Remark 1, line 214). -/
theorem isProperMap_hitchinSeparationMap {n : ℕ} {μ x : Fin (n + 3) → ℂ} {a : Fin n → ℂ}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hxne : ∀ i : Fin (n + 3), x i ≠ 0) (ha : Function.Injective a) (haμ : ∀ k j, a k ≠ μ j)
    (hroot : ∀ k : Fin n, (auxPoly μ x).eval (a k) = 0) :
    IsProperMap (hitchinSeparationMap hx haμ hroot) := by
  let e : cotangentSpace μ x ≃ₗ[ℂ] (Fin n → ℂ) :=
    LinearEquiv.ofBijective (eigenCotangentMap hx haμ hroot)
      (eigenCotangentMap_bijective hμ hx hxne ha haμ hroot)
  have hcont_e : Continuous e := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    let f := e.toLinearMap.comp ((conormalSubspace μ x).comap (cotangentAmbient x).subtype).mkQ
    exact f.continuous_of_finiteDimensional
  have hcont_symm : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  let hhomeo : cotangentSpace μ x ≃ₜ (Fin n → ℂ) :=
    { toEquiv := e.toEquiv
      continuous_toFun := hcont_e
      continuous_invFun := hcont_symm }
  have hcomp : hitchinSeparationMap hx haμ hroot =
      (fun v : Fin n → ℂ ↦ fun k ↦ v k ^ 2) ∘ hhomeo := by
    ext v k
    rfl
  rw [hcomp]
  exact (isProperMap_coordSq n).comp hhomeo.isProperMap

end PropernessRemark

section DiscriminantRemark

variable {K : Type*} [Field K]

/-- The homogenized degree-`n` discriminant of a polynomial `p` of degree `\le n`, defined as the
`(n - 1, n - 1)`-resultant of the two Euler partial derivatives `n p - X p'` and `p'`. Unlike
`Polynomial.resultant p p' n (n - 1)`, this captures multiplicity at `z = \infty` as well as
finite multiple roots. -/
noncomputable def homogDiscriminant (n : ℕ) (p : Polynomial K) : K :=
  Polynomial.resultant ((n : K) • p - Polynomial.X * Polynomial.derivative p)
    (Polynomial.derivative p) (n - 1) (n - 1)

lemma homogDiscriminant_def (n : ℕ) (p : Polynomial K) :
    homogDiscriminant n p =
      Polynomial.resultant ((n : K) • p - Polynomial.X * Polynomial.derivative p)
        (Polynomial.derivative p) (n - 1) (n - 1) := by rfl

/-- Over an algebraically closed field of characteristic zero, on the affine chart where
`\deg p = n` (`\infty` is not a root), a point `x \in Q \cap Q_1` is very stable if and only if
the resultant of `p` and `p'` is nonzero (Section 5, Remark 2, line 216). -/
theorem isVeryStable_iff_resultant_ne_zero [IsAlgClosed K] [CharZero K] {n : ℕ}
    {μ x : Fin (n + 3) → K} (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x)
    (hdeg : (auxPoly μ x).natDegree = n) :
    IsVeryStable μ x ↔
      Polynomial.resultant (auxPoly μ x) (Polynomial.derivative (auxPoly μ x)) ≠ 0 := by
  have hp0 : auxPoly μ x ≠ 0 := auxPoly_ne_zero hμ ((onQuadricIntersection_iff μ x).mp hx).1
  rw [isVeryStable_iff_hasDistinctProjectiveRoots hμ hx, hasDistinctProjectiveRoots_def]
  have hres_iff :
      Polynomial.resultant (auxPoly μ x) (Polynomial.derivative (auxPoly μ x)) ≠ 0 ↔
        IsCoprime (auxPoly μ x) (Polynomial.derivative (auxPoly μ x)) := by
    rw [ne_eq, Polynomial.resultant_eq_zero_iff]
    simp [hp0]
  have hsep : Squarefree (auxPoly μ x) ↔
      IsCoprime (auxPoly μ x) (Polynomial.derivative (auxPoly μ x)) := by
    rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable]
  rw [hres_iff, hsep, hdeg]
  simp [hp0]

private lemma isCoprime_euler_deriv_iff [CharZero K] {n : ℕ} (hn : n ≠ 0) (p : Polynomial K) :
    IsCoprime ((n : K) • p - Polynomial.X * Polynomial.derivative p) (Polynomial.derivative p) ↔
      IsCoprime p (Polynomial.derivative p) := by
  have h1 : IsCoprime ((n : K) • p - Polynomial.X * Polynomial.derivative p)
      (Polynomial.derivative p) ↔ IsCoprime ((n : K) • p) (Polynomial.derivative p) := by
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b - a * Polynomial.X, ?_⟩
      linear_combination hab
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b + a * Polynomial.X, ?_⟩
      linear_combination hab
  rw [h1]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsmul : (n : K) • p = Polynomial.C (n : K) * p := by
    rw [Polynomial.C_mul']
  rw [hsmul]
  have hcopC : IsCoprime (Polynomial.C (n : K)) (Polynomial.derivative p) :=
    ⟨Polynomial.C (n : K)⁻¹, 0, by
      rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hn0, map_one]⟩
  exact ⟨fun h ↦ h.of_mul_left_right, fun h ↦ hcopC.mul_left h⟩

private lemma euler_natDegree_le {n : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ n) :
    ((n : K) • p - Polynomial.X * Polynomial.derivative p).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0
    omega
  · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hcoeff_X : (Polynomial.X * Polynomial.derivative p).coeff d =
        (d : K) * p.coeff d := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      rw [hd1, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      simp [Nat.cast_add, Nat.cast_one]
      ring
    rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcoeff_X]
    by_cases hdn : d = n
    · subst hdn; ring
    · have hgt : p.natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      ring

/-- Global discriminant characterization on all of `X = Q \cap Q_1` (including points where
`z = \infty` is a root of `p(z)`), for `n \ge 2` over an algebraically closed field of
characteristic zero (Section 5, Remark 2, line 216): a point is very stable if and only if
`homogDiscriminant n (auxPoly μ x) \ne 0`. -/
theorem isVeryStable_iff_homogDiscriminant_ne_zero [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {μ x : Fin (n + 3) → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    IsVeryStable μ x ↔ homogDiscriminant n (auxPoly μ x) ≠ 0 := by
  set p := auxPoly μ x
  have hp0 : p ≠ 0 := auxPoly_ne_zero hμ ((onQuadricIntersection_iff μ x).mp hx).1
  have hp_le : p.natDegree ≤ n := by simpa using auxPoly_natDegree_le hx
  set f := (n : K) • p - Polynomial.X * Polynomial.derivative p
  set g := Polynomial.derivative p
  have hf_le : f.natDegree ≤ n - 1 := euler_natDegree_le hp_le
  have hg_le : g.natDegree ≤ n - 1 := le_trans (Polynomial.natDegree_derivative_le p) (by omega)
  rw [isVeryStable_iff_hasDistinctProjectiveRoots hμ hx, hasDistinctProjectiveRoots_def,
    homogDiscriminant_def]
  have hsep : Squarefree p ↔ IsCoprime p g := by
    rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable]
  rw [hsep]
  have hcop_iff : IsCoprime f g ↔ IsCoprime p g := isCoprime_euler_deriv_iff (by omega) p
  by_cases hdeg_n : p.natDegree = n
  · -- Case `deg p = n`: `g.natDegree = n - 1` and `g.coeff (n - 1) = n * leadingCoeff p ≠ 0`.
    have hg_coeff : g.coeff (n - 1) = (n : K) * p.leadingCoeff := by
      have hn1 : n - 1 + 1 = n := by omega
      rw [Polynomial.coeff_derivative, hn1]
      have : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
        rw [← Nat.cast_add_one, hn1]
      rw [this, mul_comm, Polynomial.leadingCoeff, hdeg_n]
    have hg_coeff_ne : g.coeff (n - 1) ≠ 0 := by
      rw [hg_coeff]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    have hg_deg : g.natDegree = n - 1 :=
      le_antisymm hg_le (Polynomial.le_natDegree_of_ne_zero hg_coeff_ne)
    have hk : f.natDegree + (n - 1 - f.natDegree) = n - 1 := by omega
    have hres : Polynomial.resultant f g (n - 1) (n - 1) =
        (-1 : K) ^ ((n - 1) * (n - 1 - f.natDegree)) *
          g.coeff (n - 1) ^ (n - 1 - f.natDegree) *
          Polynomial.resultant f g f.natDegree g.natDegree := by
      have h := Polynomial.resultant_add_left_deg (f := f) (g := g) (m := f.natDegree)
        (n := n - 1) (k := n - 1 - f.natDegree) (le_refl _)
      rw [hk] at h
      rw [hg_deg]
      exact h
    have hfac_ne : (-1 : K) ^ ((n - 1) * (n - 1 - f.natDegree)) *
        g.coeff (n - 1) ^ (n - 1 - f.natDegree) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hg_coeff_ne)
    change p ≠ 0 ∧ IsCoprime p g ∧ n - 1 ≤ p.natDegree ↔
      Polynomial.resultant f g (n - 1) (n - 1) ≠ 0
    rw [hres, mul_ne_zero_iff, and_iff_right hfac_ne]
    have hg0 : g ≠ 0 := fun h ↦ hg_coeff_ne (by simp [h])
    have hres_iff : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 ↔ IsCoprime f g := by
      rw [ne_eq, Polynomial.resultant_eq_zero_iff]
      simp [hg0]
    rw [hres_iff, hcop_iff, hdeg_n]
    simp [hp0]
  · by_cases hdeg_n1 : p.natDegree = n - 1
    · -- Case `deg p = n - 1` (simple root at `\infty`): `f.coeff (n - 1) = leadingCoeff p ≠ 0`.
      have hf_coeff : f.coeff (n - 1) = p.leadingCoeff := by
        have hX_coeff : (Polynomial.X * g).coeff (n - 1) = ((n - 1 : ℕ) : K) * p.coeff (n - 1) := by
          have hd1 : n - 1 = (n - 2) + 1 := by omega
          rw [hd1, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          have h1 : n - 2 + 1 = n - 1 := by omega
          rw [h1, ← Nat.cast_add_one, h1, mul_comm]
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hX_coeff,
          Polynomial.leadingCoeff, hdeg_n1]
        have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
        linear_combination -p.coeff (n - 1) * hcast
      have hf_coeff_ne : f.coeff (n - 1) ≠ 0 := by
        rw [hf_coeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hf_deg : f.natDegree = n - 1 :=
        le_antisymm hf_le (Polynomial.le_natDegree_of_ne_zero hf_coeff_ne)
      have hg_deg_le2 : g.natDegree ≤ n - 2 :=
        le_trans (Polynomial.natDegree_derivative_le p) (by omega)
      have hk : g.natDegree + (n - 1 - g.natDegree) = n - 1 := by omega
      have hres : Polynomial.resultant f g (n - 1) (n - 1) =
          f.coeff (n - 1) ^ (n - 1 - g.natDegree) *
            Polynomial.resultant f g f.natDegree g.natDegree := by
        have h := Polynomial.resultant_add_right_deg (f := f) (g := g) (m := n - 1)
          (n := g.natDegree) (n - 1 - g.natDegree) (le_refl _)
        rw [hk] at h
        rw [hf_deg]
        exact h
      have hfac_ne : f.coeff (n - 1) ^ (n - 1 - g.natDegree) ≠ 0 := pow_ne_zero _ hf_coeff_ne
      change p ≠ 0 ∧ IsCoprime p g ∧ n - 1 ≤ p.natDegree ↔
        Polynomial.resultant f g (n - 1) (n - 1) ≠ 0
      rw [hres, mul_ne_zero_iff, and_iff_right hfac_ne]
      have hf0 : f ≠ 0 := fun h ↦ hf_coeff_ne (by simp [h])
      have hres_iff : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 ↔ IsCoprime f g := by
        rw [ne_eq, Polynomial.resultant_eq_zero_iff]
        simp [hf0]
      rw [hres_iff, hcop_iff, hdeg_n1]
      simp [hp0]
    · -- Case `deg p ≤ n - 2` (multiple root at `\infty`): both `deg f < n - 1` and `deg g < n - 1`.
      have hp_le2 : p.natDegree ≤ n - 2 := by omega
      have hf_lt : f.natDegree < n - 1 := by
        have h1 : ((n : K) • p).natDegree ≤ n - 2 :=
          le_trans (Polynomial.natDegree_smul_le (n : K) p) hp_le2
        have h2 : (Polynomial.X * g).natDegree ≤ n - 2 := by
          have hglt : g.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
          rcases eq_or_ne g 0 with hg0 | hg0
          · simp [hg0]
          · rw [Polynomial.natDegree_X_mul hg0]
            have hp_pos : 1 ≤ p.natDegree := by
              by_contra h0
              have hpdeg0 : p.natDegree = 0 := by omega
              have hpC := Polynomial.eq_C_of_natDegree_eq_zero hpdeg0
              have hg_eq : g = Polynomial.derivative p := rfl
              rw [hpC, Polynomial.derivative_C] at hg_eq
              exact hg0 hg_eq
            omega
        have hle : f.natDegree ≤ n - 2 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
        omega
      have hg_lt : g.natDegree < n - 1 := by
        have hle : g.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
        omega
      change p ≠ 0 ∧ IsCoprime p g ∧ n - 1 ≤ p.natDegree ↔
        Polynomial.resultant f g (n - 1) (n - 1) ≠ 0
      rw [Polynomial.resultant_eq_zero_of_lt_lt (f := f) (g := g) (m := n - 1) (n := n - 1)
        hf_lt hg_lt]
      constructor
      · intro ⟨_, _, hge⟩; omega
      · intro h; exact absurd rfl h

end DiscriminantRemark

section NonVacuityWitness

/-- Concrete non-vacuity witness on `X = Q \cap Q_1 \subset \mathbb{P}^4` (`n = 2`, `N = 5`,
`\mu = (-2, -1, 0, 1, 2)`): exhibits both a genuine very stable point (whose auxiliary polynomial
is `8 (z^2 - 1)` with two distinct finite roots `\pm 1`) and a genuine wobbly point (whose
auxiliary polynomial is the constant `24`, having a double root at `\infty`). -/
theorem veryStable_and_wobbly_witness_fin5 :
    let μ : Fin 5 → ℂ := ![-2, -1, 0, 1, 2]
    ∃ x_vs x_wob : Fin 5 → ℂ,
      Function.Injective μ ∧
        OnQuadricIntersection μ x_vs ∧ IsVeryStable μ x_vs ∧
        OnQuadricIntersection μ x_wob ∧ ¬ IsVeryStable μ x_wob := by
  intro μ
  have hμ : Function.Injective μ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [μ] at h ⊢ <;> norm_num at h
  obtain ⟨r6, hr6⟩ : ∃ r : ℂ, r ^ 2 = 6 := by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (6 : ℂ)).degree ≠ 0 := by
      have hm := Polynomial.monic_X_pow_sub_C (6 : ℂ) (by norm_num : 2 ≠ 0)
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_X_pow_sub_C]
      decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨r, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  obtain ⟨r2, hr2⟩ : ∃ r : ℂ, r ^ 2 = -2 := by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (-2 : ℂ)).degree ≠ 0 := by
      have hm := Polynomial.monic_X_pow_sub_C (-2 : ℂ) (by norm_num : 2 ≠ 0)
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_X_pow_sub_C]
      decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨r, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  let x_vs' : Fin 5 → ℂ := ![1, 0, r2, 0, 1]
  let x_wob' : Fin 5 → ℂ := ![1, 2 * Complex.I, r6, 2 * Complex.I, 1]
  have hx_vs : OnQuadricIntersection μ x_vs' := by
    rw [onQuadricIntersection_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; have := congr_fun h0 0; simp [x_vs'] at this
    · simp only [Fin.sum_univ_five, x_vs', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination hr2
    · simp only [Fin.sum_univ_five, μ, x_vs', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      ring
  have hx_wob : OnQuadricIntersection μ x_wob' := by
    rw [onQuadricIntersection_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; have := congr_fun h0 0; simp [x_wob'] at this
    · simp only [Fin.sum_univ_five, x_wob', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination 8 * Complex.I_sq + hr6
    · simp only [Fin.sum_univ_five, μ, x_wob', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      ring
  have hp_vs : auxPoly μ x_vs' = Polynomial.C (8 : ℂ) * (Polynomial.X ^ 2 - 1) := by
    refine eq_of_natDegree_lt_of_eval_eq hμ ?_ ?_ fun i ↦ ?_
    · have h := auxPoly_natDegree_le hx_vs; omega
    · have hle : (Polynomial.C (8 : ℂ) * (Polynomial.X ^ 2 - 1)).natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        exact le_of_eq (by simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (1 : ℂ))
      omega
    · rw [auxPoly_eval_mu]
      fin_cases i
      · change x_vs' 0 ^ 2 * ∏ j ∈ Finset.univ.erase (0 : Fin 5), (μ 0 - μ j) = _
        have he : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
        rw [he]; simp [μ, x_vs']; norm_num
      · change x_vs' 1 ^ 2 * ∏ j ∈ Finset.univ.erase (1 : Fin 5), (μ 1 - μ j) = _
        have he : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
        rw [he]; simp [μ, x_vs']
      · change x_vs' 2 ^ 2 * ∏ j ∈ Finset.univ.erase (2 : Fin 5), (μ 2 - μ j) = _
        have he : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
        rw [he]; simp [μ, x_vs']; linear_combination 4 * hr2
      · change x_vs' 3 ^ 2 * ∏ j ∈ Finset.univ.erase (3 : Fin 5), (μ 3 - μ j) = _
        have he : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
        rw [he]; simp [μ, x_vs']
      · change x_vs' 4 ^ 2 * ∏ j ∈ Finset.univ.erase (4 : Fin 5), (μ 4 - μ j) = _
        have he : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
        rw [he]; simp [μ, x_vs']; norm_num
  have hp_wob : auxPoly μ x_wob' = Polynomial.C (24 : ℂ) := by
    refine eq_of_natDegree_lt_of_eval_eq hμ ?_ (by simp) fun i ↦ ?_
    · have h := auxPoly_natDegree_le hx_wob; omega
    · rw [auxPoly_eval_mu]
      fin_cases i
      · change x_wob' 0 ^ 2 * ∏ j ∈ Finset.univ.erase (0 : Fin 5), (μ 0 - μ j) = _
        have he : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
        rw [he]; simp [μ, x_wob']; norm_num
      · change x_wob' 1 ^ 2 * ∏ j ∈ Finset.univ.erase (1 : Fin 5), (μ 1 - μ j) = _
        have he : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
        rw [he]; simp [μ, x_wob']; linear_combination -24 * Complex.I_sq
      · change x_wob' 2 ^ 2 * ∏ j ∈ Finset.univ.erase (2 : Fin 5), (μ 2 - μ j) = _
        have he : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
        rw [he]; simp [μ, x_wob']; linear_combination 4 * hr6
      · change x_wob' 3 ^ 2 * ∏ j ∈ Finset.univ.erase (3 : Fin 5), (μ 3 - μ j) = _
        have he : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
        rw [he]; simp [μ, x_wob']; linear_combination -24 * Complex.I_sq
      · change x_wob' 4 ^ 2 * ∏ j ∈ Finset.univ.erase (4 : Fin 5), (μ 4 - μ j) = _
        have he : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
        rw [he]; simp [μ, x_wob']; norm_num
  refine ⟨x_vs', x_wob', hμ, hx_vs, ?_, hx_wob, ?_⟩
  · rw [isVeryStable_iff_hasDistinctProjectiveRoots hμ hx_vs, hp_vs,
      hasDistinctProjectiveRoots_def]
    have hfac : Polynomial.C (8 : ℂ) * (Polynomial.X ^ 2 - 1) =
        Polynomial.C (8 : ℂ) * ((Polynomial.X - Polynomial.C 1) *
          (Polynomial.X - Polynomial.C (-1))) := by
      simp only [map_neg, map_one]
      ring
    have hdeg2 : (Polynomial.C (8 : ℂ) * (Polynomial.X ^ 2 - 1)).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (8 : ℂ) ≠ 0)]
      simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (1 : ℂ)
    refine ⟨?_, ?_, by omega⟩
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hdeg2, Polynomial.natDegree_zero] at this
      omega
    · rw [hfac]
      have hsq1 : Squarefree (Polynomial.X - Polynomial.C (1 : ℂ)) :=
        (Polynomial.irreducible_X_sub_C 1).squarefree
      have hsq2 : Squarefree (Polynomial.X - Polynomial.C (-1 : ℂ)) :=
        (Polynomial.irreducible_X_sub_C (-1)).squarefree
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (1 : ℂ))
          (Polynomial.X - Polynomial.C (-1 : ℂ)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (by norm_num : (1 : ℂ) - (-1) ≠ 0))
      have hprod : Squarefree ((Polynomial.X - Polynomial.C (1 : ℂ)) *
          (Polynomial.X - Polynomial.C (-1 : ℂ))) :=
        (squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hsq1, hsq2⟩)
      have hu : IsUnit (Polynomial.C (8 : ℂ)) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
      exact (Associated.squarefree_iff (associated_unit_mul_left _ _ hu)).mpr hprod
  · rw [isVeryStable_iff_hasDistinctProjectiveRoots hμ hx_wob, hp_wob,
      hasDistinctProjectiveRoots_def]
    intro ⟨_, _, hdeg⟩
    simp at hdeg

end NonVacuityWitness

end Papers.arxiv_2506_23671

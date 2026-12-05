module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import Papers.arxiv_2510_03645.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Folded Reed–Solomon List Recovery and Weight Distribution

This module proves the Guruswami–Rudra multivariate list-recovery theorem and the block Hamming
weight distribution bound for folded Reed–Solomon codes (`PaperLib.InformationTheory.Coding`),
providing the general coding-theoretic foundations for Fact `fact:code-exists`
(`Preliminaries.tex:41-51`; Lemma 4.2 of Yamakawa–Zhandry 2022) unconditionally under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2510_03645.frsCodeFinset`: the folded Reed–Solomon code `frsCode γ m n K`
  packaged as a `Finset (Fin n → Fin m → F)` over a finite field `F`.
* `Papers.arxiv_2510_03645.blockHammingWeight`: block Hamming weight `hw(c)` of a codeword
  `c : Fin n → Fin m → F`.

## Main results

* `Papers.arxiv_2510_03645.irreducible_X_pow_sub_C_of_primitive`: over any finite field `F` of
  size `q`, if `γ ∈ F` has multiplicative order `q - 1`, then `X ^ (q - 1) - C γ` is irreducible.
* `Papers.arxiv_2510_03645.isListRecoverable_frsCode`: Guruswami–Rudra multivariate
  interpolation and Frobenius root-finding list-recovery theorem for folded Reed–Solomon codes.
* `Papers.arxiv_2510_03645.card_blockHammingWeight_frsCode_le`: exact block Hamming weight
  bound `Pr[hw(c) = n - l] ≤ (n / q^m)^l` for all `l < n`.
-/

public section

namespace Papers.arxiv_2510_03645

open InformationTheory Polynomial

/-! ### 1. Irreducibility of `X ^ (q - 1) - C γ` over a finite field -/

section Irreducibility

/-- Over any finite field `F` of cardinality `q`, if `γ ≠ 0` has multiplicative order `q - 1`,
then `X ^ (q - 1) - C γ` is irreducible over `F`. -/
theorem irreducible_X_pow_sub_C_of_primitive
    {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ0 : γ ≠ 0) (hord : orderOf γ = Fintype.card F - 1) :
    Irreducible (Polynomial.X ^ (Fintype.card F - 1) - Polynomial.C γ : F[X]) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q - 1 := by omega
  let f : F[X] := Polynomial.X ^ (q - 1) - Polynomial.C γ
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C γ (by omega)
  have hf_deg : f.natDegree = q - 1 := Polynomial.natDegree_X_pow_sub_C γ
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hf_not_unit : ¬IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨P, hP_irr, hPf⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne0
  have hP_ne0 : P ≠ 0 := hP_irr.ne_zero
  have hP_deg_pos : 1 ≤ P.natDegree := by
    by_contra h
    have h0 : P.natDegree = 0 := by omega
    have hunit : IsUnit P := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hcoeff
        apply hP_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hcoeff, map_zero]))
    exact hP_irr.not_isUnit hunit
  have hP_deg_le : P.natDegree ≤ q - 1 := by
    rw [← hf_deg]
    exact Polynomial.natDegree_le_of_dvd hPf hf_ne0
  -- Work in the extension field `L = AdjoinRoot P`.
  let _ : Fact (Irreducible P) := ⟨hP_irr⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hP_ne0
  have _ : Fintype L := Fintype.ofEquiv (Fin P.natDegree → F) pb.basis.equivFun.symm.toEquiv
  have hcardL : Fintype.card L = q ^ P.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    have hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis_dim hP_ne0
    rw [hdim]
  let α : L := AdjoinRoot.root P
  have hα_pow : α ^ (q - 1) = algebraMap F L γ := by
    have haeval : Polynomial.aeval α f = 0 := by
      rcases hPf with ⟨g, hg⟩
      rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haeval
    exact haeval
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hα_pow
    exact hγ0 ((algebraMap F L).injective (by simpa using hα_pow.symm))
  have hα_ord_dvd : orderOf α ∣ (q - 1) ^ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [sq, pow_mul, hα_pow, ← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  have hα_ord : orderOf α = (q - 1) ^ 2 := by
    rcases hα_ord_dvd with ⟨k, hk⟩
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk
      exact hk.symm
    · have hk_gt : 1 < k := by
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hk
          have : 0 < (q - 1) ^ 2 := by positivity
          omega
        omega
      obtain ⟨p, hp_prime, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      have hp_dvd_sq : p ∣ (q - 1) ^ 2 := dvd_trans hpk ⟨orderOf α, by linarith⟩
      have hp_dvd : p ∣ q - 1 := hp_prime.dvd_of_dvd_pow hp_dvd_sq
      rcases hp_dvd with ⟨m, hm⟩
      rcases hpk with ⟨k', hk'⟩
      have hord_dvd_mul : orderOf α ∣ (q - 1) * m := by
        refine ⟨k', ?_⟩
        have hmul : (q - 1) * (p * m) = orderOf α * (p * k') := by
          rw [← hm, ← sq, ← hk', hk]
        have hp_pos : 0 < p := hp_prime.pos
        have h1 : p * ((q - 1) * m) = p * (orderOf α * k') := by linarith
        exact Nat.eq_of_mul_eq_mul_left hp_pos h1
      have hpow1 : α ^ ((q - 1) * m) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hord_dvd_mul
      rw [pow_mul, hα_pow, ← map_pow] at hpow1
      have hγm : γ ^ m = 1 := (algebraMap F L).injective (by simpa using hpow1)
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < q - 1 := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hord_le : orderOf γ ≤ m := orderOf_le_of_pow_eq_one hm_pos hγm
      omega
  -- Now `(q - 1)^2 = orderOf α ∣ card Lˣ = q ^ P.natDegree - 1`.
  let u : Lˣ := Units.mk0 α hα_ne0
  have hu_ord : orderOf u = (q - 1) ^ 2 := by
    rw [← orderOf_units]
    simpa [u] using hα_ord
  have hdvd_cardU : (q - 1) ^ 2 ∣ Fintype.card Lˣ := by
    rw [← hu_ord]
    exact orderOf_dvd_card
  have hcardU : Fintype.card Lˣ = q ^ P.natDegree - 1 := by
    rw [Fintype.card_units, hcardL]
  rw [hcardU] at hdvd_cardU
  -- Factor `q ^ d - 1 = (q - 1) * ∑ j < d, q ^ j`.
  have hgeom : (q - 1) * ∑ j ∈ Finset.range P.natDegree, q ^ j = q ^ P.natDegree - 1 := by
    have h1 : (∑ j ∈ Finset.range P.natDegree, q ^ j) * (q - 1) + 1 = q ^ P.natDegree := by
      induction P.natDegree with
      | zero => simp
      | succ d ih =>
        have hprev : (∑ j ∈ Finset.range d, q ^ j) * (q - 1) = q ^ d - 1 := by omega
        rw [Finset.sum_range_succ, add_mul, hprev]
        have hqd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
        rw [pow_succ]
        have hmul : q ^ d * (q - 1) = q ^ d * q - q ^ d := by
          simpa [mul_one] using Nat.mul_sub_left_distrib (q ^ d) q 1
        rw [hmul]
        have hle : q ^ d ≤ q ^ d * q := Nat.le_mul_of_pos_right _ (by omega)
        omega
    rw [mul_comm]
    omega
  rw [← hgeom, sq] at hdvd_cardU
  have hdvd_sum : (q - 1) ∣ ∑ j ∈ Finset.range P.natDegree, q ^ j :=
    (Nat.mul_dvd_mul_iff_left (by omega : 0 < q - 1)).mp hdvd_cardU
  have hmod_sum : ∑ j ∈ Finset.range P.natDegree, q ^ j ≡ P.natDegree [MOD q - 1] := by
    have hq_mod : q ≡ 1 [MOD q - 1] := by
      rw [Nat.ModEq]
      have : q = (q - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.add_mod_left]
    induction P.natDegree with
    | zero => simp [Nat.ModEq]
    | succ d ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa using hq_mod.pow d)
  have hdvd_deg : (q - 1) ∣ P.natDegree := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [← hmod_sum, ← Nat.dvd_iff_mod_eq_zero]
    exact hdvd_sum
  have hdeg_eq : P.natDegree = q - 1 :=
    le_antisymm hP_deg_le (Nat.le_of_dvd hP_deg_pos hdvd_deg)
  rcases hPf with ⟨g, hg⟩
  have hg_ne0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg
    exact hf_ne0 hg
  have hg_deg : g.natDegree = 0 := by
    have := Polynomial.natDegree_mul hP_ne0 hg_ne0
    rw [← hg, hf_deg, hdeg_eq] at this
    omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => by
      apply hg_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h0, map_zero])
  change Irreducible f
  rw [hg]
  exact (associated_mul_unit_right P g hg_unit).irreducible_iff.mp hP_irr

end Irreducibility

/-! ### 2. Multivariate multiplicity vanishing and simplex monomial counts -/

section MultiplicityAndCounting

/-- A multivariate polynomial `Q ∈ F[X_0, ..., X_s]` vanishes with multiplicity at least `r` at
point `a : Fin (s + 1) → F` if the shifted polynomial `Q(X + a)` has zero coefficients on all
monomials of total degree `< r`. -/
def HasMultAt {F : Type*} [CommRing F] {s : ℕ}
    (Q : MvPolynomial (Fin (s + 1)) F) (a : Fin (s + 1) → F) (r : ℕ) : Prop :=
  ∀ e : Fin (s + 1) →₀ ℕ, e.sum (fun _ k => k) < r →
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) Q).coeff e = 0

/-- **Univariate composition multiplicity lemma**: if `Q(X_0, X_1, ..., X_s)` vanishes with
multiplicity `≥ r` at `(a₀, f₁(a₀), ..., fₛ(a₀))`, then `(X - C a₀) ^ r` divides
`Q(X, f₁(X), ..., fₛ(X))`. Works in arbitrary characteristic. -/
theorem pow_sub_dvd_aeval_of_hasMultAt {F : Type*} [Field F] {s r : ℕ}
    (Q : MvPolynomial (Fin (s + 1)) F) (a₀ : F) (f : Fin s → F[X])
    (hQ : HasMultAt Q (Fin.cons a₀ fun j => (f j).eval a₀) r) :
    (Polynomial.X - Polynomial.C a₀) ^ r ∣
      MvPolynomial.aeval (Fin.cons Polynomial.X f) Q := by
  classical
  -- Shift by `X ↦ X + C a₀`, prove `X ^ r ∣ R.comp (X + C a₀)`, then shift back.
  let R : F[X] := MvPolynomial.aeval (Fin.cons Polynomial.X f) Q
  let shiftPoly : F[X] →ₐ[F] F[X] := Polynomial.aeval (Polynomial.X + Polynomial.C a₀)
  have hshift_eval : ∀ p : F[X], shiftPoly p = p.comp (Polynomial.X + Polynomial.C a₀) := by
    intro p
    refine Polynomial.induction_on' p ?_ ?_
    · intro p₁ p₂ ih₁ ih₂
      rw [map_add, Polynomial.add_comp, ih₁, ih₂]
    · intro n a
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      simp [shiftPoly]
  -- Write `(f j).comp (X + C a₀) = C ((f j).eval a₀) + X * g j`.
  have hg_ex : ∀ j : Fin s, ∃ g : F[X],
      (f j).comp (Polynomial.X + Polynomial.C a₀) =
        Polynomial.C ((f j).eval a₀) + Polynomial.X * g := by
    intro j
    have hroot : ((f j).comp (Polynomial.X + Polynomial.C a₀) -
        Polynomial.C ((f j).eval a₀)).IsRoot 0 := by
      simp [Polynomial.IsRoot, Polynomial.eval_comp]
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨g, ?_⟩
    rw [map_zero, sub_zero] at hg
    calc (f j).comp (Polynomial.X + Polynomial.C a₀)
        = Polynomial.C ((f j).eval a₀) +
            ((f j).comp (Polynomial.X + Polynomial.C a₀) - Polynomial.C ((f j).eval a₀)) := by
          ring
      _ = Polynomial.C ((f j).eval a₀) + Polynomial.X * g := by rw [hg]
  choose g hg using hg_ex
  let Q' : MvPolynomial (Fin (s + 1)) F :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C
      (Fin.cons a₀ (fun j => (f j).eval a₀) i)) Q
  let hvec : Fin (s + 1) → F[X] := Fin.cons 1 g
  have hcomp_eq : shiftPoly R = MvPolynomial.aeval (fun i => Polynomial.X * hvec i) Q' := by
    have hlhs : shiftPoly R =
        (shiftPoly.comp (MvPolynomial.aeval (Fin.cons Polynomial.X f))) Q := rfl
    have hrhs : MvPolynomial.aeval (fun i => Polynomial.X * hvec i) Q' =
        ((MvPolynomial.aeval (fun i => Polynomial.X * hvec i)).comp
          (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C
            (Fin.cons a₀ (fun j => (f j).eval a₀) i)))) Q := rfl
    rw [hlhs, hrhs]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [shiftPoly, hvec]
    · simp [hshift_eval, hg j, hvec, add_comm]
  have hdvd_shift : Polynomial.X ^ r ∣ shiftPoly R := by
    rw [hcomp_eq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.dvd_sum fun e he => ?_
    have hr_le : r ≤ e.sum (fun _ k => k) := by
      by_contra hlt
      exact (MvPolynomial.mem_support_iff.mp he) (hQ e (Nat.lt_of_not_ge hlt))
    have hprod : ∏ i : Fin (s + 1), (Polynomial.X * hvec i) ^ e i =
        Polynomial.X ^ (e.sum fun _ k => k) * ∏ i : Fin (s + 1), (hvec i) ^ e i := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]
    rw [hprod]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X hr_le) _) _
  rcases hdvd_shift with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C a₀), ?_⟩
  have hback : (shiftPoly R).comp (Polynomial.X - Polynomial.C a₀) = R := by
    rw [hshift_eval, Polynomial.comp_assoc]
    simp
  change R = (Polynomial.X - Polynomial.C a₀) ^ r * q.comp (Polynomial.X - Polynomial.C a₀)
  rw [← hback, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

private theorem equivFun_symm_apply {α β : Type*} [Finite α] [Zero β] (f : α → β) (i : α) :
    Finsupp.equivFunOnFinite.symm f i = f i := rfl

/-- The finset of exponent tuples `e : Fin (s + 1) →₀ ℕ` of total degree `< r`. -/
private noncomputable def simplexFinset (s r : ℕ) : Finset (Fin (s + 1) →₀ ℕ) :=
  (Finset.univ : Finset (Fin (s + 1) → Fin r)).image
      (fun f => Finsupp.equivFunOnFinite.symm fun i => (f i).val)
    |>.filter fun e => e.sum (fun _ k => k) < r

private theorem mem_simplexFinset {s r : ℕ} {e : Fin (s + 1) →₀ ℕ} :
    e ∈ simplexFinset s r ↔ e.sum (fun _ k => k) < r := by
  unfold simplexFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨Finset.mem_image.mpr ?_, hlt⟩
    have hi : ∀ i : Fin (s + 1), e i < r := fun i => by
      have hle : e i ≤ e.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (f := fun j => e j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine ⟨fun i => ⟨e i, hi i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

/-- Exact stars-and-bars cardinality of `simplexFinset s r`: `Nat.choose (r + s) (s + 1)`. -/
private theorem card_simplexFinset (s r : ℕ) :
    (simplexFinset s r).card = Nat.choose (r + s) (s + 1) := by
  induction s generalizing r with
  | zero =>
    have hbij : (simplexFinset 0 r).card = r := by
      have himg : simplexFinset 0 r =
          (Finset.range r).image fun k => Finsupp.single (0 : Fin 1) k := by
        ext e
        rw [mem_simplexFinset, Finset.mem_image, Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fin.sum_univ_one]
        constructor
        · intro hlt
          refine ⟨e 0, Finset.mem_range.mpr hlt, ?_⟩
          refine Finsupp.ext fun i => ?_
          rw [Subsingleton.elim i (0 : Fin 1)]
          simp
        · rintro ⟨k, hk, rfl⟩
          simpa using Finset.mem_range.mp hk
      rw [himg, Finset.card_image_of_injective _ (Finsupp.single_injective 0), Finset.card_range]
    rw [hbij, Nat.add_zero, Nat.choose_one_right]
  | succ s ih =>
    induction r with
    | zero =>
      have hempty : simplexFinset (s + 1) 0 = ∅ := by
        ext e
        simp [mem_simplexFinset]
      rw [hempty, Finset.card_empty, Nat.zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ r ihr =>
      -- Partition `simplexFinset (s + 1) (r + 1)` by whether `e 0 = 0` or `e 0 ≥ 1`.
      let S₀ := (simplexFinset (s + 1) (r + 1)).filter fun e => e 0 = 0
      let S₁ := (simplexFinset (s + 1) (r + 1)).filter fun e => e 0 ≠ 0
      have hpart : (simplexFinset (s + 1) (r + 1)).card = S₀.card + S₁.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext e
          simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro e h0 h1
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
      have hS₀ : S₀.card = (simplexFinset s (r + 1)).card := by
        refine Finset.card_bij
          (fun e _ => Finsupp.equivFunOnFinite.symm fun j : Fin (s + 1) => e j.succ)
          (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_) (fun e' he' => ?_)
        · rw [mem_simplexFinset]
          have hmem := (Finset.mem_filter.mp he).1
          have h0 := (Finset.mem_filter.mp he).2
          rw [mem_simplexFinset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hmem
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simpa [h0, equivFun_symm_apply] using hmem
        · ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
          · simpa [equivFun_symm_apply] using congrArg (fun f : Fin (s + 1) →₀ ℕ => f j) heq
        · refine ⟨Finsupp.equivFunOnFinite.symm (Fin.cons 0 fun j => e' j), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_simplexFinset]
            rw [mem_simplexFinset, Finsupp.sum_fintype _ _ (fun _ => rfl)] at he'
            refine ⟨?_, by simp⟩
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
            simpa [equivFun_symm_apply] using he'
          · ext j
            simp
      have hS₁ : S₁.card = (simplexFinset (s + 1) r).card := by
        refine Finset.card_bij
          (fun e _ => Finsupp.equivFunOnFinite.symm (Fin.cons (e 0 - 1) fun j => e j.succ))
          (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_) (fun e' he' => ?_)
        · rw [mem_simplexFinset]
          have hmem := (Finset.mem_filter.mp he).1
          have h0 := (Finset.mem_filter.mp he).2
          rw [mem_simplexFinset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hmem
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
          simp only [equivFun_symm_apply, Fin.cons_zero, Fin.cons_succ]
          omega
        · have h1 := (Finset.mem_filter.mp he₁).2
          have h2 := (Finset.mem_filter.mp he₂).2
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrArg (fun f : Fin (s + 2) →₀ ℕ => f 0) heq
            simp only [equivFun_symm_apply, Fin.cons_zero] at h0
            omega
          · simpa [equivFun_symm_apply] using congrArg (fun f : Fin (s + 2) →₀ ℕ => f j.succ) heq
        · refine ⟨Finsupp.equivFunOnFinite.symm (Fin.cons (e' 0 + 1) fun j => e' j.succ), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_simplexFinset]
            rw [mem_simplexFinset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at he'
            refine ⟨?_, by simp⟩
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
            simp only [equivFun_symm_apply, Fin.cons_zero, Fin.cons_succ]
            omega
          · ext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hpart, hS₀, hS₁, ih (r + 1), ihr]
      rw [show r + 1 + (s + 1) = (r + (s + 1)) + 1 by omega, Nat.choose_succ_succ,
        show r + (s + 1) = r + 1 + s by omega]

/-- The finset of exponent tuples `e : Fin (s + 1) →₀ ℕ` of `(1, K - 1, ..., K - 1)`-weighted
degree strictly less than `D`. -/
private noncomputable def weightedFinset (s K D : ℕ) : Finset (Fin (s + 1) →₀ ℕ) :=
  (Finset.univ : Finset (Fin (s + 1) → Fin D)).image
      (fun f => Finsupp.equivFunOnFinite.symm fun i => (f i).val)
    |>.filter fun e => e 0 + (K - 1) * ∑ j : Fin s, e j.succ < D

private theorem mem_weightedFinset {s K D : ℕ} (hK : 2 ≤ K) {e : Fin (s + 1) →₀ ℕ} :
    e ∈ weightedFinset s K D ↔ e 0 + (K - 1) * ∑ j : Fin s, e j.succ < D := by
  unfold weightedFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨Finset.mem_image.mpr ?_, hlt⟩
    have hi : ∀ i : Fin (s + 1), e i < D := fun i => by
      refine Fin.cases (by omega) (fun j => ?_) i
      have hle : e j.succ ≤ ∑ k : Fin s, e k.succ :=
        Finset.single_le_sum (f := fun k : Fin s => e k.succ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h1 : 1 ≤ K - 1 := by omega
      have h2 : e j.succ ≤ (K - 1) * ∑ k : Fin s, e k.succ := by
        calc e j.succ ≤ 1 * ∑ k : Fin s, e k.succ := by simpa using hle
          _ ≤ (K - 1) * ∑ k : Fin s, e k.succ := Nat.mul_le_mul_right _ h1
      omega
    refine ⟨fun i => ⟨e i, hi i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

/-- Lower bound on the number of `(1, K - 1, ..., K - 1)`-weighted monomials of degree `< D`
via the injection `(simplexFinset s u) × Fin (K - 1) ↪ weightedFinset s K D`. -/
private theorem card_weightedFinset_ge (s K D : ℕ) (hK : 2 ≤ K) (hD : 1 ≤ D) :
    (K - 1) * Nat.choose ((D - 1) / (K - 1) + s) (s + 1) ≤ (weightedFinset s K D).card := by
  set u : ℕ := (D - 1) / (K - 1)
  have hu_mul : (K - 1) * u ≤ D - 1 := Nat.mul_div_le (D - 1) (K - 1)
  let φ : (Fin (s + 1) →₀ ℕ) × Fin (K - 1) → (Fin (s + 1) →₀ ℕ) := fun p =>
    Finsupp.equivFunOnFinite.symm
      (Fin.cons ((K - 1) * p.1 0 + p.2.val) fun j => p.1 j.succ)
  have hcard_prod : (simplexFinset s u ×ˢ (Finset.univ : Finset (Fin (K - 1)))).card =
      (K - 1) * Nat.choose (u + s) (s + 1) := by
    rw [Finset.card_product, card_simplexFinset, Finset.card_fin, mul_comm]
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
    rw [mem_simplexFinset, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hp1
    rw [Finset.mem_coe, mem_weightedFinset hK]
    simp only [φ, equivFun_symm_apply, Fin.cons_zero, Fin.cons_succ]
    have hrem : p.2.val < K - 1 := p.2.isLt
    have hsum_le : p.1 0 + ∑ j : Fin s, p.1 j.succ + 1 ≤ u := hp1
    have hmul :
        (K - 1) * p.1 0 + (K - 1) * ∑ j : Fin s, p.1 j.succ + (K - 1) ≤ (K - 1) * u := by
      calc (K - 1) * p.1 0 + (K - 1) * ∑ j : Fin s, p.1 j.succ + (K - 1)
          = (K - 1) * (p.1 0 + ∑ j : Fin s, p.1 j.succ + 1) := by ring
        _ ≤ (K - 1) * u := Nat.mul_le_mul_left _ hsum_le
    omega
  · intro p₁ _ p₂ _ heq
    have h0 := congrArg (fun f : Fin (s + 1) →₀ ℕ => f 0) heq
    simp only [φ, equivFun_symm_apply, Fin.cons_zero] at h0
    have hKpos : 0 < K - 1 := by omega
    have hq : p₁.1 0 = p₂.1 0 := by
      have hdiv := congrArg (· / (K - 1)) h0
      rw [Nat.mul_add_div hKpos, Nat.mul_add_div hKpos, Nat.div_eq_of_lt p₁.2.isLt,
        Nat.div_eq_of_lt p₂.2.isLt, add_zero, add_zero] at hdiv
      exact hdiv
    have hr : p₁.2 = p₂.2 := by
      have hmod := congrArg (· % (K - 1)) h0
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt,
        Nat.mod_eq_of_lt p₂.2.isLt] at hmod
      exact Fin.ext hmod
    refine Prod.ext ?_ hr
    ext i
    refine Fin.cases hq (fun j => ?_) i
    simpa [φ, equivFun_symm_apply] using congrArg (fun f : Fin (s + 1) →₀ ℕ => f j.succ) heq

end MultiplicityAndCounting

/-! ### 3. Guruswami–Rudra list recovery for folded Reed–Solomon codes -/

section FRSListRecovery

/-- The folded Reed–Solomon code `frsCode γ m n K` as a `Finset (Fin n → Fin m → F)`. -/
noncomputable def frsCodeFinset {F : Type*} [Field F] [Fintype F]
    (γ : F) (m n K : ℕ) : Finset (Fin n → Fin m → F) := by
  classical
  exact Finset.univ.filter fun c => c ∈ frsCode γ m n K

theorem mem_frsCodeFinset {F : Type*} [Field F] [Fintype F]
    {γ : F} {m n K : ℕ} {c : Fin n → Fin m → F} :
    c ∈ frsCodeFinset γ m n K ↔ c ∈ frsCode γ m n K := by
  classical
  simp [frsCodeFinset]

theorem card_frsCodeFinset {F : Type*} [Field F] [Fintype F]
    {γ : F} {m n K : ℕ}
    (hinj : Function.Injective fun t : Fin (m * n) => γ ^ (t : ℕ)) (hK : K ≤ m * n) :
    (frsCodeFinset γ m n K).card = Fintype.card F ^ K := by
  classical
  have h1 : (frsCodeFinset γ m n K).card = Nat.card ↥(frsCode γ m n K) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [h1, natCard_frsCode hinj hK, Nat.card_eq_fintype_card]

/-- Frobenius identity in `AdjoinRoot (X ^ (q - 1) - C γ)` over a finite field `F` of size `q`:
for every `f ∈ F[X]`, `mk E (f.comp (C γ * X)) = (mk E f) ^ q`. -/
private theorem adjoinRoot_mk_comp_C_mul_X
    {F : Type*} [Field F] [Fintype F] (γ : F) (f : F[X]) :
    let E : F[X] := Polynomial.X ^ (Fintype.card F - 1) - Polynomial.C γ
    AdjoinRoot.mk E (f.comp (Polynomial.C γ * Polynomial.X)) =
      (AdjoinRoot.mk E f) ^ Fintype.card F := by
  intro E
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨p, hchar, k, hp, hcard⟩ := FiniteField.card' (K := F)
  have _ : CharP F p := hchar
  have _ : Fact p.Prime := ⟨hp⟩
  have hX_pow : (AdjoinRoot.mk E Polynomial.X) ^ q =
      AdjoinRoot.mk E (Polynomial.C γ * Polynomial.X) := by
    have hE0 : AdjoinRoot.mk E E = 0 := AdjoinRoot.mk_self
    have hrel : (AdjoinRoot.mk E Polynomial.X) ^ (q - 1) = AdjoinRoot.mk E (Polynomial.C γ) := by
      have hsub :
          (AdjoinRoot.mk E Polynomial.X) ^ (q - 1) - AdjoinRoot.mk E (Polynomial.C γ) = 0 := by
        simpa [E, map_sub, map_pow] using hE0
      exact sub_eq_zero.mp hsub
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hq_eq, pow_succ, hrel, ← map_mul]
  refine Polynomial.induction_on' f ?_ ?_
  · intro f₁ f₂ ih₁ ih₂
    rw [Polynomial.add_comp, map_add, ih₁, ih₂, ← map_pow, ← map_pow, ← map_add]
    have hq_card : q = p ^ (k : ℕ) := hcard
    rw [hq_card, ← add_pow_char_pow, map_pow]
  · intro n a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
    calc AdjoinRoot.mk E (Polynomial.C a) *
            (AdjoinRoot.mk E (Polynomial.C γ * Polynomial.X)) ^ n
        = AdjoinRoot.mk E (Polynomial.C (a ^ q)) * ((AdjoinRoot.mk E Polynomial.X) ^ q) ^ n := by
          rw [FiniteField.pow_card a, hX_pow]
      _ = (AdjoinRoot.mk E (Polynomial.C a)) ^ q * ((AdjoinRoot.mk E Polynomial.X) ^ n) ^ q := by
          rw [Polynomial.C_pow, map_pow, ← pow_mul, mul_comm q n, pow_mul]
      _ = (AdjoinRoot.mk E (Polynomial.C a * Polynomial.X ^ n)) ^ q := by
          rw [← mul_pow, ← map_pow, ← map_mul]

/-- Iterated Frobenius identity in `AdjoinRoot (X ^ (q - 1) - C γ)`:
`mk E (f.comp (C (γ ^ j) * X)) = (mk E f) ^ (q ^ j)`. -/
private theorem adjoinRoot_mk_comp_C_pow_mul_X
    {F : Type*} [Field F] [Fintype F] (γ : F) (f : F[X]) (j : ℕ) :
    let E : F[X] := Polynomial.X ^ (Fintype.card F - 1) - Polynomial.C γ
    AdjoinRoot.mk E (f.comp (Polynomial.C (γ ^ j) * Polynomial.X)) =
      (AdjoinRoot.mk E f) ^ (Fintype.card F ^ j) := by
  intro E
  induction j with
  | zero => simp
  | succ j ih =>
    have hcomp : f.comp (Polynomial.C (γ ^ (j + 1)) * Polynomial.X) =
        (f.comp (Polynomial.C (γ ^ j) * Polynomial.X)).comp (Polynomial.C γ * Polynomial.X) := by
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← Polynomial.C_mul, pow_succ]
    rw [hcomp, adjoinRoot_mk_comp_C_mul_X, ih, ← pow_mul, pow_succ]

/-- Base-`q` expansion of digits `< q` is strictly bounded by `q ^ s`. -/
private theorem baseQ_lt {q s : ℕ} (d : Fin s →₀ ℕ) (hd : ∀ j : Fin s, d j < q) :
    ∑ j : Fin s, d j * q ^ j.val < q ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    let d' : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin s => d j.succ
    have htail : ∑ j : Fin s, d j.succ * q ^ j.succ.val =
        q * ∑ j : Fin s, d' j * q ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d', equivFun_symm_apply, Fin.val_succ, pow_succ]
      ring
    have hlt' : ∑ j : Fin s, d' j * q ^ j.val < q ^ s :=
      ih d' fun j => by simpa [d', equivFun_symm_apply] using hd j.succ
    have h0 : d 0 < q := hd 0
    rw [Fin.val_zero, pow_zero, mul_one, htail, pow_succ']
    have hle : ∑ j : Fin s, d' j * q ^ j.val + 1 ≤ q ^ s := hlt'
    nlinarith

/-- Base-`q` expansion is injective on digit vectors in `[0, q)^s`. -/
private theorem baseQ_inj {q s : ℕ} (hq : 2 ≤ q) {d₁ d₂ : Fin s →₀ ℕ}
    (h₁ : ∀ j : Fin s, d₁ j < q) (h₂ : ∀ j : Fin s, d₂ j < q)
    (heq : ∑ j : Fin s, d₁ j * q ^ j.val = ∑ j : Fin s, d₂ j * q ^ j.val) :
    d₁ = d₂ := by
  induction s with
  | zero =>
    ext j
    exact j.elim0
  | succ s ih =>
    have hq0 : 0 < q := by omega
    let t₁ : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin s => d₁ j.succ
    let t₂ : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin s => d₂ j.succ
    have hsplit : ∀ (d : Fin (s + 1) →₀ ℕ) (t : Fin s →₀ ℕ),
        (∀ j, t j = d j.succ) →
        ∑ j : Fin (s + 1), d j * q ^ j.val = d 0 + q * ∑ j : Fin s, t j * q ^ j.val := by
      intro d t ht
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht j, Fin.val_succ, pow_succ]
      ring
    rw [hsplit d₁ t₁ (fun _ => by simp [t₁]),
      hsplit d₂ t₂ (fun _ => by simp [t₂])] at heq
    have h0 : d₁ 0 = d₂ 0 := by
      have hmod := congrArg (· % q) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hmod
      exact hmod
    have htail_sum : ∑ j : Fin s, t₁ j * q ^ j.val = ∑ j : Fin s, t₂ j * q ^ j.val := by
      have hdiv := congrArg (· / q) heq
      rw [Nat.add_mul_div_left _ _ hq0, Nat.add_mul_div_left _ _ hq0,
        Nat.div_eq_of_lt (h₁ 0), Nat.div_eq_of_lt (h₂ 0), zero_add, zero_add] at hdiv
      exact hdiv
    have ht_eq : t₁ = t₂ :=
      ih (fun j => by simpa [t₁, equivFun_symm_apply] using h₁ j.succ)
        (fun j => by simpa [t₂, equivFun_symm_apply] using h₂ j.succ) htail_sum
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    simpa [t₁, t₂, equivFun_symm_apply] using congrArg (fun f : Fin s →₀ ℕ => f j) ht_eq

/-- Tail projection `(e₀, e₁, ..., eₛ) ↦ (e₁, ..., eₛ)` on exponent tuples. -/
private noncomputable def tailExp {s : ℕ} (e : Fin (s + 1) →₀ ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin s => e j.succ

/-- Univariate polynomial coefficient of `Y_1^{d_1} ⋯ Y_s^{d_s}` in `Q(X, Y_1, ..., Y_s)`. -/
private noncomputable def coeffPoly {F : Type*} [CommRing F] {s : ℕ}
    (Q : MvPolynomial (Fin (s + 1)) F) (d : Fin s →₀ ℕ) : F[X] :=
  ∑ k ∈ Q.support.image (fun e => e 0),
    Polynomial.C (Q.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k fun j => d j))) *
      Polynomial.X ^ k

/-- Expanding `Q(X, f₁(X), ..., fₛ(X))` by grouping terms with the same `Y`-exponent vector `d`. -/
private theorem aeval_eq_sum_coeffPoly {F : Type*} [CommRing F] {s : ℕ}
    (Q : MvPolynomial (Fin (s + 1)) F) (f : Fin s → F[X]) :
    MvPolynomial.aeval (Fin.cons Polynomial.X f) Q =
      ∑ d ∈ Q.support.image tailExp, coeffPoly Q d * ∏ j : Fin s, (f j) ^ d j := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hterm : ∀ e : Fin (s + 1) →₀ ℕ,
      Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), (Fin.cons Polynomial.X f i) ^ e i =
        (Polynomial.C (Q.coeff e) * Polynomial.X ^ e 0) *
          ∏ j : Fin s, (f j) ^ (tailExp e j) := by
    intro e
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, tailExp, equivFun_symm_apply]
    ring
  simp_rw [Polynomial.algebraMap_eq, hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tailExp) (t := Q.support.image tailExp)
    (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfiber : ∑ e ∈ Q.support.filter (fun e => tailExp e = d),
      (Polynomial.C (Q.coeff e) * Polynomial.X ^ e 0) * ∏ j : Fin s, (f j) ^ (tailExp e j) =
      (∑ e ∈ Q.support.filter (fun e => tailExp e = d),
        Polynomial.C (Q.coeff e) * Polynomial.X ^ e 0) * ∏ j : Fin s, (f j) ^ d j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hfiber]
  congr 1
  unfold coeffPoly
  symm
  rw [← Finset.sum_subset (s₁ := (Q.support.filter fun e => tailExp e = d).image (fun e => e 0))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he => ?_
      have hed : tailExp e = d := (Finset.mem_filter.mp he).2
      have hcons : Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun j => d j) = e := by
        ext i
        refine Fin.cases (by simp) (fun j => ?_) i
        simp [← hed, tailExp]
      rw [hcons]
    · intro e₁ he₁ e₂ he₂ h0
      have hd₁ : tailExp e₁ = d := (Finset.mem_filter.mp he₁).2
      have hd₂ : tailExp e₂ = d := (Finset.mem_filter.mp he₂).2
      ext i
      refine Fin.cases h0 (fun j => ?_) i
      have := congrArg (fun u : Fin s →₀ ℕ => u j) (hd₁.trans hd₂.symm)
      simpa [tailExp, equivFun_symm_apply] using this
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    exact Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
  · intro k _ hk_not
    have hcoeff0 : Q.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k fun j => d j)) = 0 := by
      by_contra hne
      apply hk_not
      refine Finset.mem_image.mpr
        ⟨Finsupp.equivFunOnFinite.symm (Fin.cons k fun j => d j), ?_, by simp⟩
      rw [Finset.mem_filter, MvPolynomial.mem_support_iff]
      refine ⟨hne, ?_⟩
      ext j
      simp [tailExp]
    simp [hcoeff0]

/-- If `Q ≠ 0`, then at least one `coeffPoly Q d` (`d ∈ Q.support.image tailExp`) is nonzero. -/
private theorem exists_coeffPoly_ne_zero {F : Type*} [CommRing F] {s : ℕ}
    {Q : MvPolynomial (Fin (s + 1)) F} (hQ : Q ≠ 0) :
    ∃ d ∈ Q.support.image tailExp, coeffPoly Q d ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hQ
  refine ⟨tailExp e, Finset.mem_image.mpr ⟨e, he, rfl⟩, fun h0 => ?_⟩
  have hc := congrArg (fun p : F[X] => Polynomial.lcoeff F (e 0) p) h0
  simp only [coeffPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, map_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  have he0 : e 0 ∈ Q.support.image (fun u => u 0) := Finset.mem_image.mpr ⟨e, he, rfl⟩
  simp only [he0, ↓reduceIte] at hc
  have hcons : Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun j => tailExp e j) = e := by
    ext i
    refine Fin.cases (by simp) (fun j => by simp [tailExp]) i
  rw [hcons] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc

/-- Degree bound for `Q(X, f(X), f(γ X), ..., f(γ^{s-1} X))` when `Q` is supported on
`weightedFinset s K D` and `f ∈ degreeLT F K`. -/
private theorem degree_aeval_lt_of_weighted {F : Type*} [Field F] {s K D : ℕ}
    (hK : 2 ≤ K)
    (Q : MvPolynomial (Fin (s + 1)) F) (hsupp : Q.support ⊆ weightedFinset s K D)
    (γ : F) (f : F[X]) (hf : f ∈ Polynomial.degreeLT F K) :
    (MvPolynomial.aeval (Fin.cons Polynomial.X fun j : Fin s =>
      f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)) Q).degree < (D : WithBot ℕ) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr ?_
  intro e he
  have hwe : e 0 + (K - 1) * ∑ j : Fin s, e j.succ < D :=
    (mem_weightedFinset hK).mp (hsupp he)
  have hf_nat : f.natDegree ≤ K - 1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hlt : f.natDegree < K :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
      omega
  have hcomp_deg : ∀ j : Fin s,
      (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)).degree ≤ ((K - 1 : ℕ) : WithBot ℕ) := by
    intro j
    by_cases h0 : f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X) = 0
    · rw [h0, Polynomial.degree_zero]
      exact bot_le
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_le_coe.mpr (by
        have h1 : (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)).natDegree ≤
            f.natDegree * (Polynomial.C (γ ^ j.val) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
        have h2 : (Polynomial.C (γ ^ j.val) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        calc (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)).natDegree
            ≤ f.natDegree * 1 := h1.trans (Nat.mul_le_mul_left _ h2)
          _ = f.natDegree := mul_one _
          _ ≤ K - 1 := hf_nat)
  let v : Fin (s + 1) → F[X] :=
    Fin.cons Polynomial.X fun j : Fin s => f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)
  have hC : (Polynomial.C (Q.coeff e)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
  have hprod : (∏ i : Fin (s + 1), (v i) ^ e i).degree ≤
      ((e 0 + (K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) := by
    rw [Fin.prod_univ_succ]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hX : (v 0 ^ e 0).degree ≤ (e 0 : WithBot ℕ) := by
      simp only [v, Fin.cons_zero, Polynomial.degree_X_pow, le_refl]
    have htail : (∏ j : Fin s, (v j.succ) ^ e j.succ).degree ≤
        (((K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin s)),
          ((v j.succ) ^ e j.succ).degree ≤ ((e j.succ * (K - 1) : ℕ) : WithBot ℕ) := by
        intro j _
        refine (Polynomial.degree_pow_le _ _).trans ?_
        have := nsmul_le_nsmul_right (hcomp_deg j) (e j.succ)
        simpa [v, Fin.cons_succ, nsmul_eq_mul] using this
      calc ∑ j : Fin s, ((v j.succ) ^ e j.succ).degree
          ≤ ∑ j : Fin s, ((e j.succ * (K - 1) : ℕ) : WithBot ℕ) := Finset.sum_le_sum hterm
        _ = ((∑ j : Fin s, e j.succ * (K - 1) : ℕ) : WithBot ℕ) := by
            push_cast; rfl
        _ = (((K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) := by
            rw [← Finset.sum_mul, mul_comm]
    calc (v 0 ^ e 0).degree + (∏ j : Fin s, (v j.succ) ^ e j.succ).degree
        ≤ (e 0 : WithBot ℕ) + (((K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) :=
          add_le_add hX htail
      _ = ((e 0 + (K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) := by push_cast; rfl
  rw [Polynomial.algebraMap_eq]
  change (Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), (v i) ^ e i).degree < (D : WithBot ℕ)
  calc (Polynomial.C (Q.coeff e) * ∏ i : Fin (s + 1), (v i) ^ e i).degree
      ≤ (Polynomial.C (Q.coeff e)).degree + (∏ i : Fin (s + 1), (v i) ^ e i).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + ((e 0 + (K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) :=
        add_le_add hC hprod
    _ = ((e 0 + (K - 1) * ∑ j : Fin s, e j.succ : ℕ) : WithBot ℕ) := zero_add _
    _ < (D : WithBot ℕ) := WithBot.coe_lt_coe.mpr hwe

/-- Existence of a nonzero interpolating polynomial `Q ∈ F[X_0, ..., X_s]` supported on
`weightedFinset s K D` vanishing with multiplicity `≥ r` at every shifted window of every
symbol in `S`. -/
private theorem exists_interpolation_poly {F : Type*} [Field F]
    {m n K s r D : ℕ} (hK : 2 ≤ K) (hD : 1 ≤ D) (hsm : s ≤ m)
    (γ : F) (S : Finset (Sigma fun _ : Fin n => Fin m → F))
    (hcount : S.card * (m - s + 1) * Nat.choose (r + s) (s + 1) <
      (K - 1) * Nat.choose ((D - 1) / (K - 1) + s) (s + 1)) :
    ∃ Q : MvPolynomial (Fin (s + 1)) F,
      Q ≠ 0 ∧
      Q.support ⊆ weightedFinset s K D ∧
      ∀ p ∈ S, ∀ j : Fin (m - s + 1),
        HasMultAt Q (Fin.cons (γ ^ ((p.1 : ℕ) * m + j.val))
          fun a : Fin s => p.2 ⟨j.val + a.val, by omega⟩) r := by
  classical
  let W := weightedFinset s K D
  let T := simplexFinset s r
  let buildPoly : (W → F) →ₗ[F] MvPolynomial (Fin (s + 1)) F :=
    { toFun := fun c => ∑ e : W, MvPolynomial.monomial e.1 (c e)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          MvPolynomial.smul_monomial, smul_eq_mul] }
  let pt : S → Fin (m - s + 1) → Fin (s + 1) → F := fun p j =>
    Fin.cons (γ ^ ((p.1.1 : ℕ) * m + j.val)) fun a : Fin s => p.1.2 ⟨j.val + a.val, by omega⟩
  let evalConstraints : (W → F) →ₗ[F] (S × Fin (m - s + 1) × T → F) :=
    { toFun := fun c idx =>
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (pt idx.1 idx.2.1 i))
          (buildPoly c)).coeff idx.2.2.1
      map_add' := fun c₁ c₂ => by
        ext idx
        simp [map_add]
      map_smul' := fun a c => by
        ext idx
        simp [map_smul] }
  have hfin_lt : Module.finrank F (S × Fin (m - s + 1) × T → F) < Module.finrank F (W → F) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, T, card_simplexFinset, W]
    have hW := card_weightedFinset_ge s K D hK hD
    calc S.card * ((m - s + 1) * Nat.choose (r + s) (s + 1))
        = S.card * (m - s + 1) * Nat.choose (r + s) (s + 1) := by ring
      _ < (K - 1) * Nat.choose ((D - 1) / (K - 1) + s) (s + 1) := hcount
      _ ≤ (weightedFinset s K D).card := hW
  have hker_ne : LinearMap.ker evalConstraints ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨c, hc_ker, hc_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨buildPoly c, ?_, ?_, ?_⟩
  · -- `buildPoly c ≠ 0` because `c ≠ 0`.
    intro h0
    apply hc_ne0
    ext e
    have hc_e := congrArg (fun Q : MvPolynomial (Fin (s + 1)) F => Q.coeff e.1) h0
    simp only [buildPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hc_e
    rw [show (0 : MvPolynomial (Fin (s + 1)) F).coeff e.1 = 0 from rfl] at hc_e
    rw [Finset.sum_eq_single e] at hc_e
    · simpa using hc_e
    · intro e' _ hne
      simp [Subtype.coe_ne_coe.mpr hne]
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  · -- `support ⊆ W`.
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    by_contra hnot
    apply he
    simp only [buildPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun e' _ => ?_
    have hne : e'.1 ≠ e := fun h => hnot (h ▸ e'.2)
    simp [hne]
  · -- `HasMultAt` at every shifted window.
    intro p hp j e he
    have hval := congrFun (LinearMap.mem_ker.mp hc_ker)
      (⟨p, hp⟩, j, ⟨e, (mem_simplexFinset).mpr he⟩)
    simpa [evalConstraints, pt] using hval

/-- **Guruswami–Rudra list-recovery theorem for folded Reed–Solomon codes**
(`Preliminaries.tex:41-51`, [GR08]): over any finite field `F` of size `q` with primitive element
`γ`, if the multivariate interpolation count inequality holds and `D ≤ q * (K - 1)`, then
`frsCodeFinset γ m n K` is `(ℓ, q ^ s, t)`-list recoverable. -/
theorem isListRecoverable_frsCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : F} (hγ0 : γ ≠ 0) (hord : orderOf γ = Fintype.card F - 1)
    {m n K s r ℓ t : ℕ}
    (hK : 2 ≤ K) (hK_le : K ≤ m * n) (hmn : m * n ≤ Fintype.card F - 1)
    (hs : 1 ≤ s) (hsm : s ≤ m) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hD_le : r * t * (m - s + 1) ≤ Fintype.card F * (K - 1))
    (hcount : ℓ * (m - s + 1) * Nat.choose (r + s) (s + 1) <
      (K - 1) * Nat.choose ((r * t * (m - s + 1) - 1) / (K - 1) + s) (s + 1)) :
    IsListRecoverable (frsCodeFinset γ m n K) ℓ (Fintype.card F ^ s) t := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set D : ℕ := r * t * (m - s + 1)
  have hD_pos : 1 ≤ D := by
    have : 1 ≤ m - s + 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos hr ht) this
  have hinj_pow : Function.Injective fun idx : Fin (m * n) => γ ^ (idx : ℕ) :=
    injective_pow_fin_of_le_orderOf hγ0 (hord ▸ hmn)
  let E : F[X] := Polynomial.X ^ (q - 1) - Polynomial.C γ
  have hE_irr : Irreducible E := irreducible_X_pow_sub_C_of_primitive hγ0 hord
  have hE_ne0 : E ≠ 0 := hE_irr.ne_zero
  have hE_deg : E.natDegree = q - 1 := Polynomial.natDegree_X_pow_sub_C γ
  have _ : Fact (Irreducible E) := ⟨hE_irr⟩
  rw [isListRecoverable_iff]
  intro S hS
  have hcount_S : S.card * (m - s + 1) * Nat.choose (r + s) (s + 1) <
      (K - 1) * Nat.choose ((D - 1) / (K - 1) + s) (s + 1) := by
    calc S.card * (m - s + 1) * Nat.choose (r + s) (s + 1)
        ≤ ℓ * (m - s + 1) * Nat.choose (r + s) (s + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
      _ < (K - 1) * Nat.choose ((D - 1) / (K - 1) + s) (s + 1) := hcount
  obtain ⟨Q, hQ_ne0, hQ_supp, hQ_mult⟩ :=
    exists_interpolation_poly hK hD_pos hsm γ S hcount_S
  -- Step 1: Every `c ∈ tQueried C S t` comes from some `f ∈ degreeLT F K` with `R_f = 0`.
  have hvanish : ∀ f ∈ Polynomial.degreeLT F K,
      t ≤ queriedCoordCount (frsEncode γ m n f) S →
      MvPolynomial.aeval (Fin.cons Polynomial.X fun a : Fin s =>
        f.comp (Polynomial.C (γ ^ a.val) * Polynomial.X)) Q = 0 := by
    intro f hf hq_ge
    set R : F[X] := MvPolynomial.aeval (Fin.cons Polynomial.X fun a : Fin s =>
      f.comp (Polynomial.C (γ ^ a.val) * Polynomial.X)) Q
    have hR_deg : R.degree < (D : WithBot ℕ) :=
      degree_aeval_lt_of_weighted hK Q hQ_supp γ f hf
    let I_hit : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => (⟨i, frsEncode γ m n f i⟩ : Sigma _) ∈ S
    have hI_card : t ≤ I_hit.card := by
      rwa [queriedCoordCount_eq_card_filter] at hq_ge
    let P_pts : Finset (Fin n × Fin (m - s + 1)) := I_hit ×ˢ Finset.univ
    let α_pt : Fin n × Fin (m - s + 1) → F := fun p => γ ^ ((p.1 : ℕ) * m + p.2.val)
    have hα_inj : Function.Injective α_pt := by
      intro p₁ p₂ heq
      have hlt₁ : (p₁.1 : ℕ) * m + p₁.2.val < m * n := by
        have hp1 : (p₁.1 : ℕ) + 1 ≤ n := p₁.1.isLt
        have hp2 : p₁.2.val < m := by omega
        calc (p₁.1 : ℕ) * m + p₁.2.val < (p₁.1 : ℕ) * m + m := Nat.add_lt_add_left hp2 _
          _ = ((p₁.1 : ℕ) + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hp1
          _ = m * n := mul_comm n m
      have hlt₂ : (p₂.1 : ℕ) * m + p₂.2.val < m * n := by
        have hp1 : (p₂.1 : ℕ) + 1 ≤ n := p₂.1.isLt
        have hp2 : p₂.2.val < m := by omega
        calc (p₂.1 : ℕ) * m + p₂.2.val < (p₂.1 : ℕ) * m + m := Nat.add_lt_add_left hp2 _
          _ = ((p₂.1 : ℕ) + 1) * m := by ring
          _ ≤ n * m := Nat.mul_le_mul_right m hp1
          _ = m * n := mul_comm n m
      have hfin := hinj_pow (a₁ := ⟨_, hlt₁⟩) (a₂ := ⟨_, hlt₂⟩) heq
      have hnat : m * (p₁.1 : ℕ) + p₁.2.val = m * (p₂.1 : ℕ) + p₂.2.val := by
        have h := congrArg Fin.val hfin
        linarith
      have hm_pos : 0 < m := by omega
      have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
        have hdiv := congrArg (· / m) hnat
        rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
          Nat.div_eq_of_lt (by omega : p₁.2.val < m),
          Nat.div_eq_of_lt (by omega : p₂.2.val < m), add_zero, add_zero] at hdiv
        exact hdiv
      have h2 : p₁.2.val = p₂.2.val := by
        have hmod := congrArg (· % m) hnat
        rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : p₁.2.val < m),
          Nat.mod_eq_of_lt (by omega : p₂.2.val < m)] at hmod
        exact hmod
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hdvd_each : ∀ p ∈ P_pts, (Polynomial.X - Polynomial.C (α_pt p)) ^ r ∣ R := by
      intro p hp
      have hi : (⟨p.1, frsEncode γ m n f p.1⟩ : Sigma _) ∈ S :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hmult := hQ_mult _ hi p.2
      have hvec_eq : (Fin.cons (α := fun _ => F) (γ ^ ((p.1 : ℕ) * m + p.2.val))
          fun a : Fin s => frsEncode γ m n f p.1 ⟨p.2.val + a.val, by omega⟩) =
          (Fin.cons (α := fun _ => F) (α_pt p) fun a : Fin s =>
            (f.comp (Polynomial.C (γ ^ a.val) * Polynomial.X)).eval (α_pt p)) := by
        ext i
        refine Fin.cases rfl (fun a => ?_) i
        simp only [Fin.cons_succ, frsEncode_apply, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, α_pt, ← pow_add]
        congr 2
        omega
      rw [hvec_eq] at hmult
      exact pow_sub_dvd_aeval_of_hasMultAt Q (α_pt p) _ hmult
    have hprod_dvd : (∏ p ∈ P_pts, (Polynomial.X - Polynomial.C (α_pt p)) ^ r) ∣ R := by
      refine Finset.prod_dvd_of_coprime ?_ hdvd_each
      intro p₁ _ p₂ _ hne
      apply IsCoprime.pow
      have hne_α : α_pt p₁ ≠ α_pt p₂ := fun h => hne (hα_inj h)
      refine ⟨Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹), -Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹), ?_⟩
      have hsub_ne : α_pt p₂ - α_pt p₁ ≠ 0 := sub_ne_zero.mpr hne_α.symm
      calc Polynomial.C (α_pt p₂ - α_pt p₁)⁻¹ * (Polynomial.X - Polynomial.C (α_pt p₁)) +
            -Polynomial.C (α_pt p₂ - α_pt p₁)⁻¹ * (Polynomial.X - Polynomial.C (α_pt p₂))
          = Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹ * (α_pt p₂ - α_pt p₁)) := by
            simp only [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
    by_contra hR_ne0
    have hprod_deg : (∏ p ∈ P_pts, (Polynomial.X - Polynomial.C (α_pt p)) ^ r).natDegree =
        P_pts.card * r := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun p _ => (Polynomial.monic_X_sub_C _).pow r]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Finset.sum_const, smul_eq_mul]
    have hdeg_le : P_pts.card * r ≤ R.natDegree := by
      rw [← hprod_deg]
      exact Polynomial.natDegree_le_of_dvd hprod_dvd hR_ne0
    have hR_lt : R.natDegree < D := (Polynomial.natDegree_lt_iff_degree_lt hR_ne0).mpr hR_deg
    have hP_card : t * (m - s + 1) ≤ P_pts.card := by
      rw [Finset.card_product, Finset.card_fin]
      exact Nat.mul_le_mul_right _ hI_card
    have hD_le_card : D ≤ P_pts.card * r := by
      calc D = r * t * (m - s + 1) := rfl
        _ = (t * (m - s + 1)) * r := by ring
        _ ≤ P_pts.card * r := Nat.mul_le_mul_right r hP_card
    omega
  -- Step 2: Factor out the highest power of `E` dividing all `coeffPoly Q d`, then reduce mod `E`.
  let D_supp : Finset (Fin s →₀ ℕ) := Q.support.image tailExp
  have hD_bound : ∀ d ∈ D_supp, ∀ j : Fin s, d j < q := by
    intro d hd j
    rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
    have hwe := (mem_weightedFinset hK).mp (hQ_supp he)
    have hle_sum : e j.succ ≤ ∑ a : Fin s, e a.succ :=
      Finset.single_le_sum (f := fun a : Fin s => e a.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hmul : (K - 1) * e j.succ < D := by
      have : (K - 1) * e j.succ ≤ (K - 1) * ∑ a : Fin s, e a.succ :=
        Nat.mul_le_mul_left _ hle_sum
      omega
    have hlt_mul : (K - 1) * e j.succ < (K - 1) * q := by
      calc (K - 1) * e j.succ < D := hmul
        _ ≤ q * (K - 1) := hD_le
        _ = (K - 1) * q := mul_comm _ _
    simpa [tailExp, equivFun_symm_apply] using Nat.lt_of_mul_lt_mul_left hlt_mul
  let D_nz : Finset (Fin s →₀ ℕ) := D_supp.filter fun d => coeffPoly Q d ≠ 0
  have hD_nz : D_nz.Nonempty := by
    obtain ⟨d, hd, hne⟩ := exists_coeffPoly_ne_zero hQ_ne0
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hne⟩⟩
  have hmaxE_ex : ∀ p : F[X], p ≠ 0 → ∃ v : ℕ, E ^ v ∣ p ∧ ¬(E ^ (v + 1) ∣ p) := by
    intro p hp
    have hex_not : ∃ v : ℕ, ¬(E ^ (v + 1) ∣ p) := by
      refine ⟨p.natDegree, fun hdvd => ?_⟩
      have hle := Polynomial.natDegree_le_of_dvd hdvd hp
      have hpow_deg : (E ^ (p.natDegree + 1)).natDegree = (p.natDegree + 1) * (q - 1) := by
        rw [Polynomial.natDegree_pow, hE_deg]
      rw [hpow_deg] at hle
      have : 1 ≤ q - 1 := by omega
      nlinarith
    let v := Nat.find hex_not
    refine ⟨v, ?_, Nat.find_spec hex_not⟩
    cases hv : v with
    | zero => simp
    | succ v' =>
      have hlt : v' < v := by omega
      have hnot := Nat.find_min hex_not hlt
      push Not at hnot
      exact hnot
  choose valE hvalE_dvd hvalE_ndvd using hmaxE_ex
  let valFn : (Fin s →₀ ℕ) → ℕ := fun d =>
    if h : coeffPoly Q d ≠ 0 then valE (coeffPoly Q d) h else 0
  let v_min : ℕ := D_nz.inf' hD_nz valFn
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Finset.exists_mem_eq_inf' hD_nz valFn
  have hd₀_supp : d₀ ∈ D_supp := (Finset.mem_filter.mp hd₀_mem).1
  have hd₀_ne0 : coeffPoly Q d₀ ≠ 0 := (Finset.mem_filter.mp hd₀_mem).2
  have hv_dvd : ∀ d ∈ D_supp, E ^ v_min ∣ coeffPoly Q d := by
    intro d hd
    by_cases h0 : coeffPoly Q d = 0
    · rw [h0]; exact dvd_zero _
    · have hmem : d ∈ D_nz := Finset.mem_filter.mpr ⟨hd, h0⟩
      have hle : v_min ≤ valE (coeffPoly Q d) h0 := by
        have h1 : v_min ≤ valFn d := Finset.inf'_le valFn hmem
        simpa [valFn, h0] using h1
      exact (pow_dvd_pow E hle).trans (hvalE_dvd _ h0)
  have hquot_ex : ∀ d : Fin s →₀ ℕ, ∃ g : F[X],
      d ∈ D_supp → coeffPoly Q d = E ^ v_min * g := by
    intro d
    by_cases hd : d ∈ D_supp
    · obtain ⟨g, hg⟩ := hv_dvd d hd
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose qPoly hqPoly using hquot_ex
  have hqPoly_d₀_ndvd : ¬(E ∣ qPoly d₀) := by
    intro ⟨g, hg⟩
    have h1 : coeffPoly Q d₀ = E ^ (v_min + 1) * g := by
      rw [hqPoly d₀ hd₀_supp, hg, pow_succ]
      ring
    have hv_eq : v_min = valE (coeffPoly Q d₀) hd₀_ne0 := by
      have h2 : v_min = valFn d₀ := hd₀_eq
      simpa [valFn, hd₀_ne0] using h2
    rw [hv_eq] at h1
    exact hvalE_ndvd (coeffPoly Q d₀) hd₀_ne0 ⟨g, h1⟩
  -- Build the nonzero univariate polynomial `U ∈ (AdjoinRoot E)[Y]` of degree `< q ^ s`.
  let U : Polynomial (AdjoinRoot E) :=
    ∑ d ∈ D_supp, Polynomial.C (AdjoinRoot.mk E (qPoly d)) *
      Polynomial.X ^ (∑ j : Fin s, d j * q ^ j.val)
  have hU_ne0 : U ≠ 0 := by
    intro hU0
    have hc := congrArg (fun p : Polynomial (AdjoinRoot E) =>
      Polynomial.lcoeff (AdjoinRoot E) (∑ j : Fin s, d₀ j * q ^ j.val) p) hU0
    simp only [U, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, map_zero] at hc
    rw [Finset.sum_eq_single d₀] at hc
    · simp only [↓reduceIte] at hc
      exact hqPoly_d₀_ndvd (AdjoinRoot.mk_eq_zero.mp hc)
    · intro d hd hne
      have hne_exp : ∑ j : Fin s, d j * q ^ j.val ≠ ∑ j : Fin s, d₀ j * q ^ j.val :=
        fun heq => hne (baseQ_inj hq2 (hD_bound d hd) (hD_bound d₀ hd₀_supp) heq)
      simp [hne_exp.symm]
    · intro hnot
      exact absurd hd₀_supp hnot
  have hU_deg : U.natDegree < q ^ s := by
    have hdeg_lt : U.degree < ((q ^ s : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (q ^ s))).mpr ?_
      intro d hd
      calc (Polynomial.C (AdjoinRoot.mk E (qPoly d)) *
            Polynomial.X ^ (∑ j : Fin s, d j * q ^ j.val)).degree
          ≤ (Polynomial.C (AdjoinRoot.mk E (qPoly d))).degree +
              (Polynomial.X ^ (∑ j : Fin s, d j * q ^ j.val)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + ((∑ j : Fin s, d j * q ^ j.val : ℕ) : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
        _ = ((∑ j : Fin s, d j * q ^ j.val : ℕ) : WithBot ℕ) := zero_add _
        _ < ((q ^ s : ℕ) : WithBot ℕ) :=
            WithBot.coe_lt_coe.mpr (baseQ_lt d (hD_bound d hd))
    exact (Polynomial.natDegree_lt_iff_degree_lt hU_ne0).mpr hdeg_lt
  -- Step 3: Map each `c ∈ tQueried C S t` injectively to a root of `U` in `AdjoinRoot E`.
  have hroot_of_vanish : ∀ f ∈ Polynomial.degreeLT F K,
      t ≤ queriedCoordCount (frsEncode γ m n f) S →
      U.eval (AdjoinRoot.mk E f) = 0 := by
    intro f hf hq_ge
    have hR0 := hvanish f hf hq_ge
    rw [aeval_eq_sum_coeffPoly] at hR0
    have hfact : ∑ d ∈ D_supp, coeffPoly Q d *
        ∏ j : Fin s, (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)) ^ d j =
        E ^ v_min * ∑ d ∈ D_supp, qPoly d *
          ∏ j : Fin s, (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)) ^ d j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hqPoly d hd, mul_assoc]
    rw [hfact] at hR0
    have hsum0 : ∑ d ∈ D_supp, qPoly d *
        ∏ j : Fin s, (f.comp (Polynomial.C (γ ^ j.val) * Polynomial.X)) ^ d j = 0 :=
      (mul_eq_zero.mp hR0).resolve_left (pow_ne_zero v_min hE_ne0)
    have hmk0 := congrArg (AdjoinRoot.mk E) hsum0
    rw [map_zero, map_sum] at hmk0
    rw [← hmk0]
    have heval_sum : U.eval (AdjoinRoot.mk E f) =
        ∑ d ∈ D_supp, (Polynomial.C (AdjoinRoot.mk E (qPoly d)) *
          Polynomial.X ^ (∑ j : Fin s, d j * q ^ j.val)).eval (AdjoinRoot.mk E f) :=
      map_sum (Polynomial.evalRingHom (AdjoinRoot.mk E f)) _ _
    rw [heval_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul, map_prod]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, adjoinRoot_mk_comp_C_pow_mul_X, ← pow_mul, mul_comm]
  -- Map `c ∈ tQueried C S t` to `AdjoinRoot.mk E (f_c)` inside `U.roots.toFinset`.
  have hex_poly : ∀ c : Fin n → Fin m → F,
      c ∈ tQueried (frsCodeFinset γ m n K) S t →
      ∃ f : F[X], f ∈ Polynomial.degreeLT F K ∧ frsEncode γ m n f = c := by
    intro c hc
    have hc_mem : c ∈ frsCode γ m n K := mem_frsCodeFinset.mp (mem_tQueried.mp hc).1
    obtain ⟨f, hf, hfeq⟩ := mem_frsCode.mp hc_mem
    exact ⟨f, hf, by ext i j; rw [frsEncode_apply]; exact hfeq i j⟩
  let pickF : (Fin n → Fin m → F) → F[X] := fun c =>
    if h : c ∈ tQueried (frsCodeFinset γ m n K) S t then (hex_poly c h).choose else 0
  have hmaps : Set.MapsTo (fun c => AdjoinRoot.mk E (pickF c))
      (tQueried (frsCodeFinset γ m n K) S t : Set _) (U.roots.toFinset : Set _) := by
    intro c hc
    have hc' : c ∈ tQueried (frsCodeFinset γ m n K) S t := hc
    have hf_mem : pickF c ∈ Polynomial.degreeLT F K := by
      simp only [pickF, hc', ↓reduceDIte]
      exact (hex_poly c hc').choose_spec.1
    have hf_enc : frsEncode γ m n (pickF c) = c := by
      simp only [pickF, hc', ↓reduceDIte]
      exact (hex_poly c hc').choose_spec.2
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hU_ne0, Polynomial.IsRoot]
    exact hroot_of_vanish (pickF c) hf_mem (hf_enc.symm ▸ (mem_tQueried.mp hc').2)
  have hinj_map : Set.InjOn (fun c => AdjoinRoot.mk E (pickF c))
      (tQueried (frsCodeFinset γ m n K) S t : Set _) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ tQueried (frsCodeFinset γ m n K) S t := hc₁
    have hc₂' : c₂ ∈ tQueried (frsCodeFinset γ m n K) S t := hc₂
    have hf₁ : pickF c₁ ∈ Polynomial.degreeLT F K := by
      simp only [pickF, hc₁', ↓reduceDIte]; exact (hex_poly c₁ hc₁').choose_spec.1
    have hf₂ : pickF c₂ ∈ Polynomial.degreeLT F K := by
      simp only [pickF, hc₂', ↓reduceDIte]; exact (hex_poly c₂ hc₂').choose_spec.1
    have henc₁ : frsEncode γ m n (pickF c₁) = c₁ := by
      simp only [pickF, hc₁', ↓reduceDIte]; exact (hex_poly c₁ hc₁').choose_spec.2
    have henc₂ : frsEncode γ m n (pickF c₂) = c₂ := by
      simp only [pickF, hc₂', ↓reduceDIte]; exact (hex_poly c₂ hc₂').choose_spec.2
    have heq' : AdjoinRoot.mk E (pickF c₁) = AdjoinRoot.mk E (pickF c₂) := heq
    have hdvd : E ∣ pickF c₁ - pickF c₂ :=
      AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, heq', sub_self])
    have hdiff_mem : pickF c₁ - pickF c₂ ∈ Polynomial.degreeLT F K :=
      Submodule.sub_mem _ hf₁ hf₂
    have hdiff0 : pickF c₁ - pickF c₂ = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : (pickF c₁ - pickF c₂).natDegree < K :=
        (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp hdiff_mem)
      rw [hE_deg] at hle
      omega
    have hfeq : pickF c₁ = pickF c₂ := sub_eq_zero.mp hdiff0
    rw [← henc₁, ← henc₂, hfeq]
  calc (tQueried (frsCodeFinset γ m n K) S t).card
      ≤ U.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj_map
    _ ≤ U.roots.card := Multiset.toFinset_card_le U.roots
    _ ≤ U.natDegree := Polynomial.card_roots' U
    _ ≤ q ^ s := hU_deg.le

end FRSListRecovery

/-! ### 4. Block Hamming weight distribution (Fact `fact:code-exists--item:hw`) -/

section BlockHammingWeight

/-- Block Hamming weight `hw(c)` of a codeword `c : Fin n → Fin m → F`: the number of nonzero
blocks `i : Fin n`. -/
def blockHammingWeight {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (c : Fin n → Fin m → F) : ℕ :=
  (Finset.univ.filter fun i : Fin n => c i ≠ 0).card

theorem blockHammingWeight_eq {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (c : Fin n → Fin m → F) :
    blockHammingWeight c = (Finset.univ.filter fun i : Fin n => c i ≠ 0).card := by rfl

/-- Exact upper bound on the block Hamming weight distribution of a folded Reed–Solomon code
(`Preliminaries.tex:45-50`, Fact `fact:code-exists--item:hw`; Yamakawa–Zhandry Lemma 4.2):
for all `l < n`, `Pr_{c ~ Unif(C)}[hw(c) = n - l] ≤ (n / q^m) ^ l`. -/
theorem card_blockHammingWeight_frsCode_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {γ : F} {m n K l : ℕ}
    (hinj : Function.Injective fun t : Fin (m * n) => γ ^ (t : ℕ))
    (hK : K ≤ m * n) (hl_lt : l < n) :
    (((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card : ℝ) /
        ((frsCodeFinset γ m n K).card : ℝ) ≤
      ((n : ℝ) / ((Fintype.card F : ℝ) ^ m)) ^ l := by
  classical
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [card_frsCodeFinset hinj hK, Nat.cast_pow]
  by_cases hlm : l * m ≤ K
  · -- For each subset `Z` of `l` zero blocks, at most `q ^ (K - l * m)` codewords vanish on `Z`.
    have hzero_count : ∀ Z : Finset (Fin n), Z.card = l →
        ((frsCodeFinset γ m n K).filter fun c => ∀ i ∈ Z, c i = 0).card ≤ q ^ (K - l * m) := by
      intro Z hZ
      let pts : Finset (Fin n × Fin m) := Z ×ˢ Finset.univ
      let α_pt : Fin n × Fin m → F := fun p => γ ^ ((p.1 : ℕ) * m + p.2.val)
      have hα_inj : Function.Injective α_pt := by
        intro p₁ p₂ heq
        have hlt₁ : (p₁.1 : ℕ) * m + p₁.2.val < m * n := by
          have hp1 : (p₁.1 : ℕ) + 1 ≤ n := p₁.1.isLt
          calc (p₁.1 : ℕ) * m + p₁.2.val < (p₁.1 : ℕ) * m + m := Nat.add_lt_add_left p₁.2.isLt _
            _ = ((p₁.1 : ℕ) + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m hp1
            _ = m * n := mul_comm n m
        have hlt₂ : (p₂.1 : ℕ) * m + p₂.2.val < m * n := by
          have hp1 : (p₂.1 : ℕ) + 1 ≤ n := p₂.1.isLt
          calc (p₂.1 : ℕ) * m + p₂.2.val < (p₂.1 : ℕ) * m + m := Nat.add_lt_add_left p₂.2.isLt _
            _ = ((p₂.1 : ℕ) + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right m hp1
            _ = m * n := mul_comm n m
        have hnat : m * (p₁.1 : ℕ) + p₁.2.val = m * (p₂.1 : ℕ) + p₂.2.val := by
          have h := congrArg Fin.val (hinj (a₁ := ⟨_, hlt₁⟩) (a₂ := ⟨_, hlt₂⟩) heq)
          linarith
        have hm_pos : 0 < m := p₁.2.pos
        have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by
          have hdiv := congrArg (· / m) hnat
          rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
            Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt, add_zero, add_zero] at hdiv
          exact hdiv
        have h2 : p₁.2.val = p₂.2.val := by
          have hmod := congrArg (· % m) hnat
          rw [Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] at hmod
          exact hmod
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      let P_Z : F[X] := ∏ p ∈ pts, (Polynomial.X - Polynomial.C (α_pt p))
      have hP_monic : P_Z.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hP_ne0 : P_Z ≠ 0 := hP_monic.ne_zero
      have hP_deg : P_Z.natDegree = l * m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp [pts, Finset.card_product, hZ]
      -- Map each polynomial `g ∈ degreeLT F (K - l * m)` to `frsEncode γ m n (P_Z * g)`.
      let encG : (Fin (K - l * m) → F) → (Fin n → Fin m → F) := fun v =>
        frsEncode γ m n (P_Z * (Polynomial.degreeLTEquiv F (K - l * m)).symm v)
      have hsub : ((frsCodeFinset γ m n K).filter fun c => ∀ i ∈ Z, c i = 0) ⊆
          Finset.univ.image encG := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_code, hc_zero⟩
        obtain ⟨f, hf_lt, hf_eq⟩ := mem_frsCode.mp (mem_frsCodeFinset.mp hc_code)
        have hfc : frsEncode γ m n f = c := by ext i j; rw [frsEncode_apply]; exact hf_eq i j
        subst hfc
        have hP_dvd : P_Z ∣ f := by
          refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
          · intro p₁ _ p₂ _ hne
            have hne_α : α_pt p₁ ≠ α_pt p₂ := fun h => hne (hα_inj h)
            have hsub_ne : α_pt p₂ - α_pt p₁ ≠ 0 := sub_ne_zero.mpr hne_α.symm
            refine ⟨Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹), -Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹), ?_⟩
            calc Polynomial.C (α_pt p₂ - α_pt p₁)⁻¹ * (Polynomial.X - Polynomial.C (α_pt p₁)) +
                  -Polynomial.C (α_pt p₂ - α_pt p₁)⁻¹ * (Polynomial.X - Polynomial.C (α_pt p₂))
                = Polynomial.C ((α_pt p₂ - α_pt p₁)⁻¹ * (α_pt p₂ - α_pt p₁)) := by
                  simp only [map_mul, map_sub]; ring
              _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
            have hi : p.1 ∈ Z := (Finset.mem_product.mp hp).1
            have h0 := congrFun (hc_zero p.1 hi) p.2
            simpa [frsEncode_apply, α_pt] using h0
        rcases hP_dvd with ⟨g, rfl⟩
        have hg_lt : g ∈ Polynomial.degreeLT F (K - l * m) := by
          rw [Polynomial.mem_degreeLT]
          by_cases hg0 : g = 0
          · rw [hg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hf_ne0 : P_Z * g ≠ 0 := mul_ne_zero hP_ne0 hg0
            have hlt : (P_Z * g).natDegree < K :=
              (Polynomial.natDegree_lt_iff_degree_lt hf_ne0).mpr (Polynomial.mem_degreeLT.mp hf_lt)
            rw [Polynomial.natDegree_mul hP_ne0 hg0, hP_deg] at hlt
            rw [Polynomial.degree_eq_natDegree hg0]
            have hg_deg : g.natDegree < K - l * m := by omega
            exact WithBot.coe_lt_coe.mpr hg_deg
        refine Finset.mem_image.mpr
          ⟨Polynomial.degreeLTEquiv F (K - l * m) ⟨g, hg_lt⟩, Finset.mem_univ _, ?_⟩
        simp [encG]
      calc ((frsCodeFinset γ m n K).filter fun c => ∀ i ∈ Z, c i = 0).card
          ≤ (Finset.univ.image encG).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (K - l * m) → F)).card := Finset.card_image_le
        _ = q ^ (K - l * m) := by simp [q]
    -- Every `c` with `blockHammingWeight c = n - l` vanishes on some `Z` of size `l`.
    let Zs : Finset (Finset (Fin n)) := Finset.powersetCard l Finset.univ
    have hcov : ((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l) ⊆
        Zs.biUnion fun Z => (frsCodeFinset γ m n K).filter fun c => ∀ i ∈ Z, c i = 0 := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_code, hhw⟩
      let Z := Finset.univ.filter fun i : Fin n => c i = 0
      have hZ_card : Z.card = l := by
        have hcomp : Z.card + blockHammingWeight c = n := by
          unfold blockHammingWeight
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun i : Fin n => c i = 0)
          simpa [Z] using this
        omega
      refine Finset.mem_biUnion.mpr ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hZ_card⟩,
        Finset.mem_filter.mpr ⟨hc_code, fun i hi => (Finset.mem_filter.mp hi).2⟩⟩
    have hcard_le : ((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card ≤
        Nat.choose n l * q ^ (K - l * m) := by
      calc ((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card
          ≤ ∑ Z ∈ Zs, ((frsCodeFinset γ m n K).filter fun c => ∀ i ∈ Z, c i = 0).card :=
            (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _Z ∈ Zs, q ^ (K - l * m) :=
            Finset.sum_le_sum fun Z hZ => hzero_count Z (Finset.mem_powersetCard.mp hZ).2
        _ = Zs.card * q ^ (K - l * m) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Nat.choose n l * q ^ (K - l * m) := by simp [Zs]
    have hchoose_le : Nat.choose n l ≤ n ^ l := by
      have h1 := Nat.descFactorial_le_pow n l
      have hfac_pos : 0 < l.factorial := Nat.factorial_pos l
      have hdesc : l.factorial * Nat.choose n l = n.descFactorial l :=
        (Nat.descFactorial_eq_factorial_mul_choose n l).symm
      calc Nat.choose n l ≤ l.factorial * Nat.choose n l := Nat.le_mul_of_pos_left _ hfac_pos
        _ = n.descFactorial l := hdesc
        _ ≤ n ^ l := h1
    have hnum_le :
        (((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card : ℝ) ≤
        ((n : ℝ) ^ l) * ((q : ℝ) ^ (K - l * m)) := by
      have hnat : ((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card ≤
          n ^ l * q ^ (K - l * m) :=
        hcard_le.trans (Nat.mul_le_mul_right _ hchoose_le)
      exact_mod_cast hnat
    have hpow_split : (q : ℝ) ^ K = (q : ℝ) ^ (K - l * m) * ((q : ℝ) ^ m) ^ l := by
      rw [← pow_mul, mul_comm m l, ← pow_add, Nat.sub_add_cancel hlm]
    rw [div_pow, hpow_split]
    have hqK_ne : (q : ℝ) ^ (K - l * m) ≠ 0 := by positivity
    have hqm_ne : ((q : ℝ) ^ m) ^ l ≠ 0 := by positivity
    calc (((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l).card : ℝ) /
            ((q : ℝ) ^ (K - l * m) * ((q : ℝ) ^ m) ^ l)
        ≤ ((n : ℝ) ^ l * (q : ℝ) ^ (K - l * m)) /
            ((q : ℝ) ^ (K - l * m) * ((q : ℝ) ^ m) ^ l) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (n : ℝ) ^ l / ((q : ℝ) ^ m) ^ l := by field_simp [hqK_ne, hqm_ne]
  · -- Case `l * m > K`: any codeword with `l` zero blocks has `l * m > K - 1` roots, hence is `0`,
    -- contradicting `blockHammingWeight c = n - l > 0`!
    have hempty : ((frsCodeFinset γ m n K).filter fun c => blockHammingWeight c = n - l) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hc_code hhw
      obtain ⟨f, hf_lt, hf_eq⟩ := mem_frsCode.mp (mem_frsCodeFinset.mp hc_code)
      have hfc : frsEncode γ m n f = c := by ext i j; rw [frsEncode_apply]; exact hf_eq i j
      subst hfc
      have hzero_card : (Finset.univ.filter fun i : Fin n => frsEncode γ m n f i = 0).card = l := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => frsEncode γ m n f i = 0)
        have hhw' : (Finset.univ.filter fun i : Fin n => ¬frsEncode γ m n f i = 0).card = n - l :=
          hhw
        rw [hhw', Finset.card_univ, Fintype.card_fin] at hcomp
        omega
      have hf0 : f = 0 := by
        by_contra hne
        have hf_sub_ne : (⟨f, hf_lt⟩ : Polynomial.degreeLT F K) ≠ 0 :=
          fun h => hne (congrArg Subtype.val h)
        have hlt := card_block_eq_zero_lt_of_frsEncode hinj hf_sub_ne
        have : l * m < K := by
          have h1 : m * l < K := by simpa [hzero_card] using hlt
          rw [mul_comm] at h1
          exact h1
        exact hlm this.le
      have hhw0 : blockHammingWeight (frsEncode γ m n f) = 0 := by
        simp [hf0, blockHammingWeight]
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end BlockHammingWeight

end Papers.arxiv_2510_03645

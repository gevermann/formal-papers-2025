module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.DeBruijnStrip
import Mathlib.FieldTheory.Finite.Trace

/-!
# Concrete De Bruijn Strip Over $\mathbb{F}_{16} / \mathbb{F}_4$ (Example 2.1)

This module formalizes Example 2.1 from Section 2.2 of Ming Hsuan Kang and Yu Hsuan Hsieh,
*De Bruijn Tori Without Zeros: A Field-Theoretic Perspective* (`arXiv:2506.19605v1`),
constructing $\mathbb{F}_4 = \mathbb{F}_2(\beta)$ and $\mathbb{F}_{16} = \mathbb{F}_4(\alpha)$,
evaluating the trace De Bruijn sequence and $2 \times 16$ binary De Bruijn strip, and proving
that every $2 \times 2$ binary matrix appears uniquely.

## Main declarations

* `Example21F4`, `example21Beta`, `example21Beta_sq`, `example21BasisF4`, `card_example21F4`.
* `Example21F16`, `example21Alpha`, `example21Alpha_sq_add_self_add_beta`,
  `example21Alpha_pow_four`, `isPrimitiveElement_example21Alpha`, `example21BasisF16`,
  `card_example21F16`, `finrank_example21F16`.
* `deBruijnFeedbackVec_example21Alpha_zero`, `deBruijnFeedbackVec_example21Alpha_one`,
  `example21NonzeroSeq`, `traceDeBruijnSeq_example21Alpha_eq`, `example21FullSeq`,
  `example21FullStrip`, `bijective_example21FullStrip_submatrix`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`),
  Section 2.2, Example 2.1 (lines 106--127).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField

section Example21

private lemma irreducible_of_natDegree_eq_two_of_eval_ne_zero {F : Type*} [Field F] {p : F[X]}
    (hd : p.natDegree = 2) (hroot : ∀ x : F, p.eval x ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  refine ⟨fun hu ↦ (by rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hd; cases hd),
    fun q r hqr ↦ ?_⟩
  by_contra! hnu; obtain ⟨hq_nu, hr_nu⟩ := hnu
  have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hqr, h])
  have hr0 : r ≠ 0 := fun h ↦ hp0 (by simp [hqr, h])
  have hdeg := Polynomial.natDegree_mul hq0 hr0; rw [← hqr, hd] at hdeg
  have hq_pos : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hq_nu)
  have hr_pos : 0 < r.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hr0 hr_nu)
  have hq1 : q.natDegree = 1 := by omega
  obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
    ((Polynomial.degree_eq_natDegree hq0).trans (by rw [hq1]; rfl))
  exact hroot x (by rw [hqr, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hx, zero_mul])

private lemma natDegree_X_sq_add_X_add_C {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (X ^ 2 + X + C c : R[X]).natDegree = 2 := by compute_degree!

/-- The polynomial `X ^ 2 + X + 1` over `ZMod 2` is irreducible. -/
theorem irreducible_X_sq_add_X_add_one_zmod_two :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + X + C 1 by simp]
  refine irreducible_of_natDegree_eq_two_of_eval_ne_zero (natDegree_X_sq_add_X_add_C 1) fun x ↦ ?_
  simp only [eval_add, eval_pow, eval_X, eval_C]; fin_cases x <;> decide

/-- Scoped `Fact` instance recording irreducibility of `X ^ 2 + X + 1` over `ZMod 2`. -/
scoped instance fact_irreducible_X_sq_add_X_add_one_zmod_two :
    Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) := ⟨irreducible_X_sq_add_X_add_one_zmod_two⟩

/-- The four-element field $\mathbb{F}_4 = \mathbb{F}_2[x] / (x^2 + x + 1)$. -/
abbrev Example21F4 : Type := AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])

/-- The distinguished generator $\beta \in \mathbb{F}_4$ satisfying $\beta^2 + \beta + 1 = 0$. -/
noncomputable def example21Beta : Example21F4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
theorem example21Beta_def : example21Beta = AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  rfl

private lemma example21F4_add_self (x : Example21F4) : x + x = 0 := by
  have h2 : (2 : Example21F4) = 0 := by
    change algebraMap (ZMod 2) Example21F4 2 = 0; rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination x * h2
private lemma example21F4_neg_eq_self (x : Example21F4) : -x = x := by
  linear_combination -example21F4_add_self x
private lemma example21F4_add_sq (x y : Example21F4) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination example21F4_add_self (x * y)

/-- Defining relation $\beta^2 + \beta + 1 = 0$ in `Example21F4`. -/
theorem example21Beta_sq_add_self_add_one : example21Beta ^ 2 + example21Beta + 1 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := (X ^ 2 + X + 1 : (ZMod 2)[X])) (X ^ 2 + X + 1)
  rw [AdjoinRoot.mk_self, map_add, map_add, map_pow, aeval_X, map_one] at h
  simpa only [example21Beta_def] using h
/-- Rewriting rule $\beta^2 = \beta + 1$ in `Example21F4`. -/
theorem example21Beta_sq : example21Beta ^ 2 = example21Beta + 1 := by
  linear_combination example21Beta_sq_add_self_add_one - example21F4_add_self (example21Beta + 1)

/-- Canonical `{1, β}` basis of `Example21F4` over `ZMod 2`. -/
noncomputable def example21BasisF4 : Module.Basis (Fin 2) (ZMod 2) Example21F4 :=
  (AdjoinRoot.powerBasis' (g := (X ^ 2 + X + 1 : (ZMod 2)[X])) (by monicity!)).basis.reindex
    (finCongr (by
      rw [AdjoinRoot.powerBasis'_dim, show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + X + C 1 by simp,
        natDegree_X_sq_add_X_add_C]))
@[simp] theorem example21BasisF4_zero : example21BasisF4 0 = 1 := by simp [example21BasisF4]
@[simp] theorem example21BasisF4_one : example21BasisF4 1 = example21Beta := by
  simp [example21BasisF4, example21Beta_def]
/-- Scoped `Fintype` instance on `Example21F4` induced by `example21BasisF4`. -/
noncomputable scoped instance instFintypeExample21F4 : Fintype Example21F4 :=
  Fintype.ofEquiv (Fin 2 → ZMod 2) example21BasisF4.equivFun.symm.toEquiv
/-- `Example21F4` has cardinality `4`. -/
@[simp] theorem card_example21F4 : Fintype.card Example21F4 = 4 := by
  rw [Fintype.ofEquiv_card example21BasisF4.equivFun.symm.toEquiv]; decide

/-- `example21Beta` is nonzero in `Example21F4`. -/
theorem example21Beta_ne_zero : example21Beta ≠ 0 := fun h ↦ by
  have hrel := example21Beta_sq_add_self_add_one; rw [h] at hrel; simp at hrel
/-- `example21Beta + 1` is nonzero in `Example21F4`. -/
theorem example21Beta_add_one_ne_zero : example21Beta + 1 ≠ 0 := fun h ↦ by
  have hβ1 : example21Beta = 1 := by linear_combination h - example21F4_add_self 1
  have hrel := example21Beta_sq_add_self_add_one
  rw [hβ1, one_pow, example21F4_add_self 1, zero_add] at hrel; exact one_ne_zero hrel

/-- The polynomial `X ^ 2 + X + C example21Beta` over `Example21F4` is irreducible. -/
theorem irreducible_X_sq_add_X_add_example21Beta :
    Irreducible (X ^ 2 + X + C example21Beta : Example21F4[X]) := by
  refine irreducible_of_natDegree_eq_two_of_eval_ne_zero
    (natDegree_X_sq_add_X_add_C example21Beta) fun x ↦ ?_
  have hx := example21BasisF4.sum_repr x
  rw [Fin.sum_univ_two, example21BasisF4_zero, example21BasisF4_one] at hx
  have hc : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  simp only [eval_add, eval_pow, eval_X, eval_C]
  rcases hc (example21BasisF4.repr x 0) with h0 | h0 <;>
    rcases hc (example21BasisF4.repr x 1) with h1 | h1
  · rw [← hx, h0, h1]; simpa using example21Beta_ne_zero
  · rw [← hx, h0, h1, zero_smul, zero_add, one_smul, example21Beta_sq, add_assoc,
      example21F4_add_self, add_zero]; exact example21Beta_add_one_ne_zero
  · rw [← hx, h0, h1, one_smul, zero_smul, add_zero, one_pow, example21F4_add_self, zero_add]
    exact example21Beta_ne_zero
  · rw [← hx, h0, h1, one_smul, one_smul, example21F4_add_sq, one_pow, example21Beta_sq,
      show 1 + (example21Beta + 1) + (1 + example21Beta) + example21Beta = example21Beta + 1 by
        linear_combination example21F4_add_self example21Beta + example21F4_add_self 1]
    exact example21Beta_add_one_ne_zero
/-- Scoped `Fact` instance recording irreducibility of `X ^ 2 + X + C example21Beta`. -/
scoped instance fact_irreducible_X_sq_add_X_add_example21Beta :
    Fact (Irreducible (X ^ 2 + X + C example21Beta : Example21F4[X])) :=
  ⟨irreducible_X_sq_add_X_add_example21Beta⟩

/-- The sixteen-element field $\mathbb{F}_{16} = \mathbb{F}_4[x] / (x^2 + x + \beta)$. -/
abbrev Example21F16 : Type := AdjoinRoot (X ^ 2 + X + C example21Beta : Example21F4[X])
/-- Generator $\alpha \in \mathbb{F}_{16}$ satisfying $\alpha^2 + \alpha + \beta = 0$. -/
noncomputable def example21Alpha : Example21F16 :=
  AdjoinRoot.root (X ^ 2 + X + C example21Beta : Example21F4[X])
theorem example21Alpha_def :
    example21Alpha = AdjoinRoot.root (X ^ 2 + X + C example21Beta : Example21F4[X]) := by rfl

/-- Canonical `{1, α}` basis of `Example21F16` over `Example21F4`. -/
noncomputable def example21BasisF16 : Module.Basis (Fin 2) Example21F4 Example21F16 :=
  (AdjoinRoot.powerBasis' (g := (X ^ 2 + X + C example21Beta : Example21F4[X]))
    (by monicity!)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_sq_add_X_add_C]))
@[simp] theorem example21BasisF16_zero : example21BasisF16 0 = 1 := by simp [example21BasisF16]
@[simp] theorem example21BasisF16_one : example21BasisF16 1 = example21Alpha := by
  simp [example21BasisF16, example21Alpha_def]
/-- Scoped `Fintype` instance on `Example21F16` induced by `example21BasisF16`. -/
noncomputable scoped instance instFintypeExample21F16 : Fintype Example21F16 :=
  Fintype.ofEquiv (Fin 2 → Example21F4) example21BasisF16.equivFun.symm.toEquiv
/-- `Example21F16` has cardinality `16`. -/
@[simp] theorem card_example21F16 : Fintype.card Example21F16 = 16 := by
  rw [Fintype.ofEquiv_card example21BasisF16.equivFun.symm.toEquiv, Fintype.card_fun,
    card_example21F4, Fintype.card_fin]; decide
/-- `Example21F16` has degree `2` over `Example21F4`. -/
@[simp] theorem finrank_example21F16 : Module.finrank Example21F4 Example21F16 = 2 := by
  rw [Module.finrank_eq_card_basis example21BasisF16, Fintype.card_fin]

private lemma example21F16_add_self (x : Example21F16) : x + x = 0 := by
  have h2 : (2 : Example21F16) = 0 := by
    change algebraMap Example21F4 Example21F16 2 = 0
    rw [show (2 : Example21F4) = 1 + 1 from one_add_one_eq_two.symm, example21F4_add_self, map_zero]
  linear_combination x * h2

/-- Defining relation $\alpha^2 + \alpha + \beta = 0$ in `Example21F16`. -/
theorem example21Alpha_sq_add_self_add_beta :
    example21Alpha ^ 2 + example21Alpha +
      algebraMap Example21F4 Example21F16 example21Beta = 0 := by
  have h := AdjoinRoot.aeval_eq
    (f := (X ^ 2 + X + C example21Beta : Example21F4[X])) (X ^ 2 + X + C example21Beta)
  rw [AdjoinRoot.mk_self, map_add, map_add, map_pow, aeval_X, aeval_C] at h
  simpa only [example21Alpha_def] using h

/-- Relation $\alpha^2 = \alpha + \beta$ in `Example21F16`. -/
theorem example21Alpha_sq :
    example21Alpha ^ 2 = example21Alpha + algebraMap Example21F4 Example21F16 example21Beta := by
  linear_combination example21Alpha_sq_add_self_add_beta -
    example21F16_add_self (example21Alpha + algebraMap Example21F4 Example21F16 example21Beta)
/-- Relation $\alpha^4 = \alpha + 1$ in `Example21F16`. -/
theorem example21Alpha_pow_four : example21Alpha ^ 4 = example21Alpha + 1 := by
  have hsq : ∀ x y : Example21F16, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    linear_combination example21F16_add_self (x * y)
  rw [show example21Alpha ^ 4 = (example21Alpha ^ 2) ^ 2 by ring, example21Alpha_sq, hsq,
    example21Alpha_sq, ← map_pow, example21Beta_sq, map_add, map_one]
  linear_combination example21F16_add_self (algebraMap Example21F4 Example21F16 example21Beta)
/-- Relation $\alpha^5 = \beta$ in `Example21F16`. -/
theorem example21Alpha_pow_five :
    example21Alpha ^ 5 = algebraMap Example21F4 Example21F16 example21Beta := by
  rw [show example21Alpha ^ 5 = example21Alpha * example21Alpha ^ 4 by ring,
    example21Alpha_pow_four, mul_add, mul_one, ← sq, example21Alpha_sq]
  linear_combination example21F16_add_self example21Alpha

/-- The root $\alpha$ of $x^2 + x + \beta$ generates $\mathbb{F}_{16}^\times$. -/
theorem isPrimitiveElement_example21Alpha : IsPrimitiveElement Example21F16 example21Alpha := by
  rw [isPrimitiveElement_iff_orderOf_eq, Nat.card_eq_fintype_card, card_example21F16]
  have hβ0 : algebraMap Example21F4 Example21F16 example21Beta ≠ 0 :=
    (map_ne_zero (algebraMap Example21F4 Example21F16)).mpr example21Beta_ne_zero
  have hα0 : example21Alpha ≠ 0 := fun h0 ↦
    hβ0 (by simpa [h0] using example21Alpha_sq_add_self_add_beta)
  have hdvd : orderOf example21Alpha ∣ 15 := orderOf_dvd_iff_pow_eq_one.mpr <| by
    simpa [card_example21F16] using FiniteField.pow_card_sub_one_eq_one example21Alpha hα0
  have hne3 : ¬ orderOf example21Alpha ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]; intro h3
    have hmul : (algebraMap Example21F4 Example21F16 example21Beta + 1) *
        (example21Alpha + 1) = 0 := by
      linear_combination (example21Alpha + 1) * example21Alpha_sq_add_self_add_beta - h3 -
        example21F16_add_self (example21Alpha ^ 2)
    rcases mul_eq_zero.mp hmul with hβ1 | hα1
    · rw [← map_one (algebraMap Example21F4 Example21F16), ← map_add] at hβ1
      exact example21Beta_add_one_ne_zero
        ((map_eq_zero (algebraMap Example21F4 Example21F16)).mp hβ1)
    · have hα_eq : example21Alpha = 1 := by linear_combination hα1 - example21F16_add_self 1
      have hrel := example21Alpha_sq_add_self_add_beta
      rw [hα_eq, one_pow, example21F16_add_self, zero_add] at hrel; exact hβ0 hrel
  have hne5 : ¬ orderOf example21Alpha ∣ 5 := by
    rw [orderOf_dvd_iff_pow_eq_one]; intro h5
    rw [example21Alpha_pow_five, ← map_one (algebraMap Example21F4 Example21F16)] at h5
    have hrel := example21Beta_sq_add_self_add_one
    rw [(algebraMap Example21F4 Example21F16).injective h5, one_pow, example21F4_add_self 1,
      zero_add] at hrel; exact one_ne_zero hrel
  have hpos : 0 < orderOf example21Alpha := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf example21Alpha ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf example21Alpha <;> simp_all

private lemma minpoly_example21Alpha :
    minpoly Example21F4 example21Alpha = X ^ 2 + X + C example21Beta := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_X_add_example21Beta ?_
    (by monicity!)).symm
  rw [map_add, map_add, map_pow, aeval_X, aeval_C]; exact example21Alpha_sq_add_self_add_beta

/-- The `0`-th feedback coefficient of `example21Alpha` over `Example21F4` is `example21Beta`. -/
theorem deBruijnFeedbackVec_example21Alpha_zero :
    deBruijnFeedbackVec Example21F4 example21Alpha
      ⟨0, by rw [finrank_example21F16]; decide⟩ = example21Beta := by
  simp [deBruijnFeedbackVec_apply, minpoly_example21Alpha, example21F4_neg_eq_self]
/-- The `1`-st feedback coefficient of `example21Alpha` over `Example21F4` equals `1`. -/
theorem deBruijnFeedbackVec_example21Alpha_one :
    deBruijnFeedbackVec Example21F4 example21Alpha
      ⟨1, by rw [finrank_example21F16]; decide⟩ = 1 := by
  simp [deBruijnFeedbackVec_apply, minpoly_example21Alpha, example21F4_neg_eq_self]

/-- The 15-element nonzero trace De Bruijn sequence over `Example21F4` from Example 2.1. -/
noncomputable def example21NonzeroSeq : Fin 15 → Example21F4 :=
  ![0, 1, 1, example21Beta + 1, 1, 0, example21Beta, example21Beta, 1, example21Beta,
    0, example21Beta + 1, example21Beta + 1, example21Beta, example21Beta + 1]
theorem example21NonzeroSeq_def :
    example21NonzeroSeq =
      ![0, 1, 1, example21Beta + 1, 1, 0, example21Beta, example21Beta, 1, example21Beta,
        0, example21Beta + 1, example21Beta + 1, example21Beta, example21Beta + 1] := by rfl

private def example21CoordStep (s : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) := (s.2, (s.2.1 + s.1.2, s.2.2 + s.1.1 + s.1.2))
private def example21CoordState : ℕ → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)
  | 0 => ((0, 0), (1, 0))
  | n + 1 => example21CoordStep (example21CoordState n)
private noncomputable def example21FromCoord (p : ZMod 2 × ZMod 2) : Example21F4 :=
  algebraMap (ZMod 2) Example21F4 p.1 + algebraMap (ZMod 2) Example21F4 p.2 * example21Beta

private lemma traceDeBruijnSeq_example21Alpha_eq_coord :
    traceDeBruijnSeq Example21F4 example21Alpha =
      fun i ↦ example21FromCoord (example21CoordState i).1 := by
  rw [traceDeBruijnSeq_def]
  symm; refine eq_deBruijnSeq_of_recurrence (F := Example21F4) isPrimitiveElement_example21Alpha
    (Algebra.trace Example21F4 Example21F16) (fun k ↦ ?_) (fun i ↦ ?_)
  · have hk2 : k.1 < 2 := k.2.trans_eq finrank_example21F16
    interval_cases hk : k.1
    · rw [example21CoordState, example21FromCoord, map_zero, zero_mul, add_zero, deBruijnSeq_apply,
        pow_zero, ← map_one (algebraMap Example21F4 Example21F16), Algebra.trace_algebraMap,
        finrank_example21F16, two_smul, example21F4_add_self]
    · rw [example21CoordState, example21CoordState, example21CoordStep, example21FromCoord, map_one,
        map_zero, zero_mul, add_zero, deBruijnSeq_apply, pow_one]
      apply (algebraMap Example21F4 Example21F16).injective
      rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_example21F16, Nat.card_eq_fintype_card,
        card_example21F4, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one,
        example21Alpha_pow_four, map_one, ← add_assoc, example21F16_add_self, zero_add]
  · let e : Fin 2 ≃ Fin (Module.finrank Example21F4 Example21F16) :=
      finCongr finrank_example21F16.symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    have h0 : deBruijnFeedbackVec Example21F4 example21Alpha (e 0) = example21Beta :=
      deBruijnFeedbackVec_example21Alpha_zero
    have h1 : deBruijnFeedbackVec Example21F4 example21Alpha (e 1) = 1 :=
      deBruijnFeedbackVec_example21Alpha_one
    have he0 : (e 0).1 = 0 := rfl; have he1 : (e 1).1 = 1 := rfl
    rw [h0, h1, he0, he1, finrank_example21F16, add_zero, one_mul]
    have hs1 : (example21CoordState (i + 1)).1 = (example21CoordState i).2 := rfl
    have hs2 : (example21CoordState (i + 2)).1 = ((example21CoordState i).2.1 +
      (example21CoordState i).1.2, (example21CoordState i).2.2 + (example21CoordState i).1.1 +
        (example21CoordState i).1.2) := by rfl
    rw [hs2, hs1, example21FromCoord, example21FromCoord, example21FromCoord,
      map_add, map_add, map_add]
    linear_combination
      algebraMap (ZMod 2) Example21F4 (example21CoordState i).1.2 * example21Beta_sq.symm

/-- Evaluation of `traceDeBruijnSeq Example21F4 example21Alpha` on `0..14` matches Example 2.1. -/
theorem traceDeBruijnSeq_example21Alpha_eq (k : Fin 15) :
    traceDeBruijnSeq Example21F4 example21Alpha k.1 = example21NonzeroSeq k := by
  rw [congrFun traceDeBruijnSeq_example21Alpha_eq_coord k.1]
  have hstate : ∀ m : Fin 15, (example21CoordState m.1).1 =
      ![(0, 0), (1, 0), (1, 0), (1, 1), (1, 0), (0, 0), (0, 1), (0, 1), (1, 0), (0, 1),
        (0, 0), (1, 1), (1, 1), (0, 1), (1, 1)] m := by decide
  rw [hstate k]; fin_cases k <;> simp [example21FromCoord, example21NonzeroSeq, add_comm]

/-- Classical zero-extended length-`16` De Bruijn sequence over `Example21F4` from Example 2.1. -/
noncomputable def example21FullSeq : Fin 16 → Example21F4 :=
  ![0, 0, 1, 1, example21Beta + 1, 1, 0, example21Beta, example21Beta, 1, example21Beta,
    0, example21Beta + 1, example21Beta + 1, example21Beta, example21Beta + 1]
theorem example21FullSeq_def :
    example21FullSeq =
      ![0, 0, 1, 1, example21Beta + 1, 1, 0, example21Beta, example21Beta, 1, example21Beta,
        0, example21Beta + 1, example21Beta + 1, example21Beta, example21Beta + 1] := by rfl
/-- `example21FullSeq` agrees with `traceDeBruijnSeq Example21F4 example21Alpha` on `k + 1`. -/
theorem example21FullSeq_succ_eq_traceDeBruijnSeq (k : Fin 15) :
    example21FullSeq ⟨k.1 + 1, by omega⟩ = traceDeBruijnSeq Example21F4 example21Alpha k.1 := by
  rw [traceDeBruijnSeq_example21Alpha_eq]; fin_cases k <;> rfl

/-- The `2 × 16` binary De Bruijn strip obtained by expanding `example21FullSeq` in `{1, β}`. -/
noncomputable def example21FullStrip (r : Fin 2) (j : Fin 16) : ZMod 2 :=
  example21BasisF4.repr (example21FullSeq j) r
theorem example21FullStrip_def (r : Fin 2) (j : Fin 16) :
    example21FullStrip r j = example21BasisF4.repr (example21FullSeq j) r := by rfl
@[simp, grind =] theorem example21FullStrip_apply (r : Fin 2) (j : Fin 16) :
    example21FullStrip r j = example21BasisF4.repr (example21FullSeq j) r := by rfl

private lemma example21BasisF4_repr_vals :
    example21BasisF4.repr 0 = 0 ∧ (example21BasisF4.repr 1 : Fin 2 → ZMod 2) = ![1, 0] ∧
      (example21BasisF4.repr example21Beta : Fin 2 → ZMod 2) = ![0, 1] ∧
      (example21BasisF4.repr (example21Beta + 1) : Fin 2 → ZMod 2) = ![1, 1] := by
  have h1 : (example21BasisF4.repr 1 : Fin 2 → ZMod 2) = ![1, 0] := by
    rw [← example21BasisF4_zero, Module.Basis.repr_self]; ext i; fin_cases i <;> simp
  have hβ : (example21BasisF4.repr example21Beta : Fin 2 → ZMod 2) = ![0, 1] := by
    rw [← example21BasisF4_one, Module.Basis.repr_self]; ext i; fin_cases i <;> simp
  refine ⟨map_zero _, h1, hβ, ?_⟩
  ext i; rw [map_add, Finsupp.coe_add, Pi.add_apply, hβ, h1]; fin_cases i <;> decide

/-- Top row of `example21FullStrip` (`1`-coordinates). -/
theorem example21FullStrip_zero_eq :
    example21FullStrip 0 = ![0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] := by
  obtain ⟨_, h1, hβ, hβ1⟩ := example21BasisF4_repr_vals
  have r0 : example21BasisF4.repr 0 0 = 0 := by simp
  have r1 := congrFun h1 0; have rβ := congrFun hβ 0; have rβ1 := congrFun hβ1 0
  ext j; fin_cases j; exacts [r0, r0, r1, r1, rβ1, r1, r0, rβ, rβ, r1, rβ, r0, rβ1, rβ1, rβ, rβ1]
/-- Bottom row of `example21FullStrip` (`β`-coordinates). -/
theorem example21FullStrip_one_eq :
    example21FullStrip 1 = ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1] := by
  obtain ⟨_, h1, hβ, hβ1⟩ := example21BasisF4_repr_vals
  have r0 : example21BasisF4.repr 0 1 = 0 := by simp
  have r1 := congrFun h1 1; have rβ := congrFun hβ 1; have rβ1 := congrFun hβ1 1
  ext j; fin_cases j; exacts [r0, r0, r1, r1, rβ1, r1, r0, rβ, rβ, r1, rβ, r0, rβ1, rβ1, rβ, rβ1]

/-- Every `2 × 2` binary submatrix over `ZMod 2` appears **exactly once** among the `16` cyclic
`2 × 2` windows of `example21FullStrip`. -/
theorem bijective_example21FullStrip_submatrix :
    Function.Bijective (fun j : Fin 16 ↦ Matrix.of fun r c : Fin 2 ↦
      example21FullStrip r ⟨(j.1 + c.1) % 16, Nat.mod_lt _ (by decide)⟩) := by
  let stripComputable : Fin 2 → Fin 16 → ZMod 2 := fun r ↦
    if r = 0 then ![0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1]
    else ![0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1]
  have hstrip : example21FullStrip = stripComputable := by
    ext r j; fin_cases r
    · exact congrFun example21FullStrip_zero_eq j
    · exact congrFun example21FullStrip_one_eq j
  rw [hstrip]; decide

end Example21
end Papers.arxiv_2506_19605

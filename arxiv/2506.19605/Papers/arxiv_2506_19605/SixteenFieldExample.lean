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

public import Papers.arxiv_2506_19605.LocalUpdate
public import Papers.arxiv_2506_19605.PlanarExtension
public import Papers.arxiv_2506_19605.TraceColumn
public import Papers.arxiv_2506_19605.Example21
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Concrete $3 \times 5$ Algebraic De Bruijn Torus Over $\mathbb{F}_{16}$

Formalizes Section 5 and the concrete Section 6.1 planar extensions from Ming Hsuan Kang and
Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros: A Field-Theoretic Perspective*
(`arXiv:2506.19605v1`): $\mathbb{F}_{16} = \mathbb{F}_2[x]/(x^4 + x + 1)$ and
$\mathbb{F}_4 = \mathbb{F}_2(\beta)$, the $3 \times 5$ field and binary De Bruijn tori, column
shifts and irreducible quadratics, all seven TikZ sampling patterns, the right-shift update rule
$m_{\mathrm{right}}$ and its match with `patternUpdateMatrix`, and the concrete $4 \times 6$ and
$4 \times 7$ planar arrays.

## Main declarations

* `irreducible_X_pow_four_add_X_add_one_zmod_two`, `Section5F16`, `section5Alpha`, `section5Beta`,
  `section5Gamma`, `section5BasisF16`, `card_section5F16`, `finrank_section5F16`,
  `isPrimitiveElement_section5Alpha`, `orderOf_section5Beta`, `orderOf_section5Gamma`,
  `section5F4`, `section5F16EquivExample21F16`.
* `section5A`, `section5A_eq`, `section5B`, `section5B_eq`, `traceDeBruijnSeq_section5Beta_eq`,
  `section5B_columns_eq`, `section5B_occurs_shiftedDBSeq_iff`,
  `irreducible_X_sq_add_section5Beta_pow_mul_X_add_one`, all 7 `tikzPattern*` sampling patterns,
  `section5MRight`, `section5_right_update`, `section5B_right_update`,
  `section5MRight_eq_submatrix_patternUpdateMatrix`, `section61KroneckerArray`,
  `section61LShapeArray`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`),
  Section 5 (lines 456--698) and Section 6.1 (lines 715--745).

## Formalization Notes

* **Section 6.1 (line 712)**: The worked `4 × 6` and `4 × 7` planar arrays in lines 717--742 have
  dimensions `(s + I) × (t + J)` rather than `(s + I - 1) × (t + J - 1)`; see `PlanarExtension`.
* **Section 5 (line 632)**: "next row via a right shift" computes the next column
  `B_{i, j+2}, B_{i+1, j+2}`.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField Matrix
open scoped Papers.arxiv_2506_19605

section SixteenFieldExample
private lemma deg_two_no_root_zmod_two_eq {q : (ZMod 2)[X]} (hqdeg : q.natDegree = 2)
    (hqroot : ∀ x : ZMod 2, q.eval x ≠ 0) : q = X ^ 2 + X + 1 := by
  have hc : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  have hev (x : ZMod 2) : q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 := by
    rw [eval_eq_sum_range, hqdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [add_assoc]
  have hc0 : q.coeff 0 = 1 := hc _ (by simpa [hev 0] using hqroot 0)
  have hc2 : q.coeff 2 = 1 := hc _ (by
    simpa [← hqdeg] using Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hqdeg))
  have hc1 : q.coeff 1 = 1 := (show ∀ c : ZMod 2, 1 + c * 1 + 1 * 1 ^ 2 ≠ 0 → c = 1 by decide) _
    (by have h1 := hqroot 1; rw [hev 1, hc0, hc2] at h1; exact h1)
  have hsum := Polynomial.as_sum_range_C_mul_X_pow q
  rw [hqdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hc0, hc1, hc2, map_one] at hsum
  exact hsum.trans (by ring)
/-- The polynomial `X ^ 4 + X + 1` over `ZMod 2` is irreducible. -/
theorem irreducible_X_pow_four_add_X_add_one_zmod_two :
    Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  let f : (ZMod 2)[X] := X ^ 4 + X + 1
  have hfdeg : f.natDegree = 4 := by dsimp only [f]; compute_degree!
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hfdeg
  have hroot : ∀ x : ZMod 2, f.eval x ≠ 0 := fun x ↦ by
    simp only [f, eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  have hne1 {p : (ZMod 2)[X]} (hp0 : p ≠ 0) (hpr : ∀ x : ZMod 2, p.eval x ≠ 0) :
      p.natDegree ≠ 1 := fun h1 ↦ by
    obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_natDegree hp0).trans (by rw [h1]; rfl))
    exact hpr x (Polynomial.IsRoot.def.mp hx)
  rw [irreducible_iff]
  refine ⟨fun hu ↦ (by rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hfdeg; cases hfdeg),
    fun q r (hqr : f = q * r) ↦ ?_⟩
  by_contra! hnu; obtain ⟨hq_nu, hr_nu⟩ := hnu
  have hq0 : q ≠ 0 := fun h ↦ hf0 (by rw [hqr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h ↦ hf0 (by rw [hqr, h, mul_zero])
  have hdeg : q.natDegree + r.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul hq0 hr0, ← hqr, hfdeg]
  have := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hq_nu)
  have := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hr0 hr_nu)
  have hq_no : ∀ x : ZMod 2, q.eval x ≠ 0 := fun x hx ↦
    hroot x (by rw [hqr, Polynomial.eval_mul, hx, zero_mul])
  have hr_no : ∀ x : ZMod 2, r.eval x ≠ 0 := fun x hx ↦
    hroot x (by rw [hqr, Polynomial.eval_mul, hx, mul_zero])
  have := hne1 hq0 hq_no; have := hne1 hr0 hr_no
  rw [deg_two_no_root_zmod_two_eq (by omega) hq_no,
    deg_two_no_root_zmod_two_eq (by omega) hr_no] at hqr
  have hprod : ((X ^ 2 + X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) =
      X ^ 4 + C (2 : ZMod 2) * X ^ 3 + C (3 : ZMod 2) * X ^ 2 + C (2 : ZMod 2) * X + 1 := by
    simp only [map_ofNat]; ring
  have hcoeff := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) (hqr.trans hprod)
  have hL : f.coeff 2 = 0 := by simp [f, coeff_X, coeff_one]
  have hR : (X ^ 4 + C (2 : ZMod 2) * X ^ 3 + C (3 : ZMod 2) * X ^ 2 +
      C (2 : ZMod 2) * X + 1 : (ZMod 2)[X]).coeff 2 = 1 := by
    simp only [coeff_add, coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, coeff_C_mul, mul_zero,
      add_zero, mul_one, zero_add, coeff_mul_X, coeff_C_succ, coeff_one, OfNat.ofNat_ne_zero]
    decide
  rw [hL, hR] at hcoeff; exact absurd hcoeff (by decide)
/-- Scoped `Fact` instance recording irreducibility of `X ^ 4 + X + 1` over `ZMod 2`. -/
scoped instance fact_irreducible_X_pow_four_add_X_add_one_zmod_two :
    Fact (Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_X_pow_four_add_X_add_one_zmod_two⟩
/-- The sixteen-element field $\mathbb{F}_{16} = \mathbb{F}_2[x]/(x^4 + x + 1)$. -/
abbrev Section5F16 : Type := AdjoinRoot (X ^ 4 + X + 1 : (ZMod 2)[X])
/-- The distinguished generator $\alpha \in \mathbb{F}_{16}$ with $\alpha^4 + \alpha + 1 = 0$. -/
noncomputable def section5Alpha : Section5F16 := AdjoinRoot.root (X ^ 4 + X + 1 : (ZMod 2)[X])
theorem section5Alpha_def :
    section5Alpha = AdjoinRoot.root (X ^ 4 + X + 1 : (ZMod 2)[X]) := by rfl
/-- The element $\beta = \alpha^5 \in \mathbb{F}_{16}$ generating $\mathbb{F}_4^\times$. -/
noncomputable def section5Beta : Section5F16 := section5Alpha ^ 5
theorem section5Beta_def : section5Beta = section5Alpha ^ 5 := by rfl
/-- The element $\gamma = \alpha^3 \in \mathbb{F}_{16}$ of order $5$. -/
noncomputable def section5Gamma : Section5F16 := section5Alpha ^ 3
theorem section5Gamma_def : section5Gamma = section5Alpha ^ 3 := by rfl
private lemma section5F16_add_self (x : Section5F16) : x + x = 0 := by
  have h2 : (2 : Section5F16) = 0 := by
    change algebraMap (ZMod 2) Section5F16 2 = 0
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination x * h2
/-- Canonical `{1, α, α^2, α^3}` basis of `Section5F16` over `ZMod 2`. -/
noncomputable def section5BasisF16 : Module.Basis (Fin 4) (ZMod 2) Section5F16 :=
  (AdjoinRoot.powerBasis' (g := (X ^ 4 + X + 1 : (ZMod 2)[X])) (by monicity!)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim]; compute_degree!))
theorem section5BasisF16_def : section5BasisF16 =
    (AdjoinRoot.powerBasis' (g := (X ^ 4 + X + 1 : (ZMod 2)[X])) (by monicity!)).basis.reindex
      (finCongr (by rw [AdjoinRoot.powerBasis'_dim]; compute_degree!)) := by rfl
@[simp, grind =] theorem section5BasisF16_apply (i : Fin 4) :
    section5BasisF16 i = section5Alpha ^ i.1 := by
  rw [section5BasisF16_def, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp [section5Alpha_def]
/-- Scoped `Fintype` instance on `Section5F16` induced by `section5BasisF16`. -/
noncomputable scoped instance instFintypeSection5F16 : Fintype Section5F16 :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) section5BasisF16.equivFun.symm.toEquiv
/-- `Section5F16` has cardinality `16`. -/
@[simp] theorem card_section5F16 : Fintype.card Section5F16 = 16 := by
  rw [Fintype.ofEquiv_card section5BasisF16.equivFun.symm.toEquiv]; decide
/-- `Section5F16` has degree `4` over `ZMod 2`. -/
@[simp] theorem finrank_section5F16 : Module.finrank (ZMod 2) Section5F16 = 4 := by
  rw [Module.finrank_eq_card_basis section5BasisF16, Fintype.card_fin]
/-- Relation $\alpha^4 = \alpha + 1$ in `Section5F16`. -/
theorem section5Alpha_pow_four : section5Alpha ^ 4 = section5Alpha + 1 := by
  have h := AdjoinRoot.aeval_eq (f := (X ^ 4 + X + 1 : (ZMod 2)[X])) (X ^ 4 + X + 1)
  rw [AdjoinRoot.mk_self, map_add, map_add, map_pow, aeval_X, map_one] at h
  have h0 : section5Alpha ^ 4 + section5Alpha + 1 = 0 := by simpa only [section5Alpha_def] using h
  linear_combination h0 - section5F16_add_self (section5Alpha + 1)
private def alphaPowVec : ℕ → (Fin 4 → ZMod 2)
  | 0 => ![1, 0, 0, 0]
  | n + 1 => ![alphaPowVec n 3, alphaPowVec n 0 + alphaPowVec n 3, alphaPowVec n 1, alphaPowVec n 2]
private noncomputable def evalAlphaVec (v : Fin 4 → ZMod 2) : Section5F16 :=
  ∑ i : Fin 4, v i • section5BasisF16 i
private lemma evalAlphaVec_add (v w : Fin 4 → ZMod 2) :
    evalAlphaVec (v + w) = evalAlphaVec v + evalAlphaVec w := by
  simp only [evalAlphaVec, Pi.add_apply, add_smul, Finset.sum_add_distrib]
private lemma section5Alpha_pow_eq_evalAlphaVec (n : ℕ) :
    section5Alpha ^ n = evalAlphaVec (alphaPowVec n) := by
  induction n with
  | zero => simp [evalAlphaVec, alphaPowVec, Fin.sum_univ_four]
  | succ n ih =>
    rw [pow_succ', ih, alphaPowVec]
    simp only [evalAlphaVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, section5BasisF16_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 by rfl, Algebra.smul_def]
    have hmul : section5Alpha * (algebraMap (ZMod 2) Section5F16 (alphaPowVec n 0) *
        section5Alpha ^ 0 + algebraMap (ZMod 2) Section5F16 (alphaPowVec n 1) *
        section5Alpha ^ 1 + algebraMap (ZMod 2) Section5F16 (alphaPowVec n 2) *
        section5Alpha ^ 2 + algebraMap (ZMod 2) Section5F16 (alphaPowVec n 3) *
        section5Alpha ^ 3) =
        algebraMap (ZMod 2) Section5F16 (alphaPowVec n 3) * section5Alpha ^ 4 +
        algebraMap (ZMod 2) Section5F16 (alphaPowVec n 0) * section5Alpha ^ 1 +
        algebraMap (ZMod 2) Section5F16 (alphaPowVec n 1) * section5Alpha ^ 2 +
        algebraMap (ZMod 2) Section5F16 (alphaPowVec n 2) * section5Alpha ^ 3 := by ring
    rw [hmul, section5Alpha_pow_four, map_add]; ring
private lemma basisF16_repr_pow (n : ℕ) :
    (section5BasisF16.repr (section5Alpha ^ n) : Fin 4 → ZMod 2) = alphaPowVec n := by
  rw [section5Alpha_pow_eq_evalAlphaVec n, evalAlphaVec, section5BasisF16.repr_sum_self]
/-- Defining relation $\beta^2 + \beta + 1 = 0$ in `Section5F16`. -/
theorem section5Beta_sq_add_self_add_one : section5Beta ^ 2 + section5Beta + 1 = 0 := by
  rw [section5Beta_def, ← pow_mul, ← pow_zero section5Alpha,
    section5Alpha_pow_eq_evalAlphaVec 10, section5Alpha_pow_eq_evalAlphaVec 5,
    section5Alpha_pow_eq_evalAlphaVec 0, ← evalAlphaVec_add, ← evalAlphaVec_add,
    show alphaPowVec 10 + alphaPowVec 5 + alphaPowVec 0 = 0 by decide]
  simp [evalAlphaVec]
/-- Relation $\alpha^2 + \alpha + \beta = 0$ in `Section5F16`. -/
theorem section5Alpha_sq_add_self_add_beta :
    section5Alpha ^ 2 + section5Alpha + section5Beta = 0 := by
  rw [section5Beta_def, section5Alpha_pow_eq_evalAlphaVec 5,
    section5Alpha_pow_eq_evalAlphaVec 2, ← pow_one section5Alpha,
    section5Alpha_pow_eq_evalAlphaVec 1, ← evalAlphaVec_add, ← evalAlphaVec_add,
    show alphaPowVec 2 + alphaPowVec 1 + alphaPowVec 5 = 0 by decide]
  simp [evalAlphaVec]
/-- The root $\alpha$ of $x^4 + x + 1$ generates $\mathbb{F}_{16}^\times$. -/
theorem isPrimitiveElement_section5Alpha : IsPrimitiveElement Section5F16 section5Alpha := by
  rw [isPrimitiveElement_iff_orderOf_eq, Nat.card_eq_fintype_card, card_section5F16]
  have hdvd : orderOf section5Alpha ∣ 15 := orderOf_dvd_iff_pow_eq_one.mpr <| by
    rw [section5Alpha_pow_eq_evalAlphaVec 15, ← pow_zero section5Alpha,
      section5Alpha_pow_eq_evalAlphaVec 0, show alphaPowVec 15 = alphaPowVec 0 by decide]
  have hne (k : ℕ) (hneq : alphaPowVec k ≠ alphaPowVec 0) : ¬ orderOf section5Alpha ∣ k :=
    fun hk ↦ hneq <| by
      have hr := congrArg (fun x ↦ (section5BasisF16.repr x : Fin 4 → ZMod 2))
        (orderOf_dvd_iff_pow_eq_one.mp hk)
      rwa [basisF16_repr_pow k, ← pow_zero section5Alpha, basisF16_repr_pow 0] at hr
  have := hne 3 (by decide); have := hne 5 (by decide)
  have := Nat.pos_of_dvd_of_pos hdvd (by decide); have := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf section5Alpha <;> simp_all
/-- The element $\beta = \alpha^5$ has multiplicative order `3`. -/
theorem orderOf_section5Beta : orderOf section5Beta = 3 := by
  rw [section5Beta_def]; exact isPrimitiveElement_section5Alpha.orderOf_pow_right
    (by rw [Nat.card_eq_fintype_card, card_section5F16])
/-- The element $\gamma = \alpha^3$ has multiplicative order `5`. -/
theorem orderOf_section5Gamma : orderOf section5Gamma = 5 := by
  rw [section5Gamma_def]; exact isPrimitiveElement_section5Alpha.orderOf_pow_left
    (by rw [Nat.card_eq_fintype_card, card_section5F16])
/-- The four-element subfield $\mathbb{F}_4 = \mathbb{F}_2(\beta) \subset \mathbb{F}_{16}$. -/
noncomputable abbrev section5F4 : IntermediateField (ZMod 2) Section5F16 :=
  IntermediateField.adjoin (ZMod 2) {section5Beta}
/-- Scoped `Fintype` instance on `section5F4`. -/
noncomputable scoped instance instFintypeSection5F4 : Fintype section5F4 :=
  Fintype.ofFinite section5F4
private lemma section5F4_facts :
    Module.finrank (ZMod 2) section5F4 = 2 ∧ Nat.card section5F4 = 4 ∧
      IsPrimitiveElement section5F4
        ⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩ := by
  have h := intermediateField_pow_right_primitive (F := ZMod 2) (E := Section5F16)
    (m := 2) (s := 3) (t := 5) (by decide) (by rw [finrank_section5F16]; decide)
    (by rw [Nat.card_zmod]; decide) (by rw [Nat.card_eq_fintype_card, card_section5F16])
    isPrimitiveElement_section5Alpha
  exact ⟨h.1, h.2.1.trans (by rw [Nat.card_zmod]; decide), h.2.2⟩
/-- `section5F4` has degree `2` over `ZMod 2`. -/
@[simp] theorem finrank_section5F4 : Module.finrank (ZMod 2) section5F4 = 2 := section5F4_facts.1
/-- `section5F4` has cardinality `4`. -/
@[simp] theorem card_section5F4 : Fintype.card section5F4 = 4 := by
  rw [← Nat.card_eq_fintype_card]; exact section5F4_facts.2.1
/-- `Section5F16` has degree `2` over `section5F4`. -/
@[simp] theorem finrank_section5F4_section5F16 : Module.finrank section5F4 Section5F16 = 2 := by
  have hmul := Module.finrank_mul_finrank (ZMod 2) section5F4 Section5F16
  rw [finrank_section5F4, finrank_section5F16] at hmul; omega
/-- The generator $\beta \in \mathbb{F}_4$ is a primitive element of `section5F4`. -/
theorem isPrimitiveElement_section5F4Beta : IsPrimitiveElement section5F4
    ⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩ :=
  section5F4_facts.2.2
/-- The generator `example21Alpha` is a root of `X ^ 4 + X + 1` over `ZMod 2`. -/
theorem eval₂_example21Alpha_section5Poly :
    (X ^ 4 + X + 1 : (ZMod 2)[X]).eval₂ (Algebra.ofId (ZMod 2) Example21F16)
      example21Alpha = 0 := by
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, example21Alpha_pow_four]
  have h2 : (2 : Example21F16) = 0 := by
    change algebraMap (ZMod 2) Example21F16 2 = 0
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination (example21Alpha + 1) * h2
/-- Canonical `ZMod 2`-algebra isomorphism `Section5F16 ≃ₐ[ZMod 2] Example21F16` mapping
`section5Alpha` to `example21Alpha`. -/
noncomputable def section5F16EquivExample21F16 : Section5F16 ≃ₐ[ZMod 2] Example21F16 :=
  let f := AdjoinRoot.liftAlgHom (X ^ 4 + X + 1 : (ZMod 2)[X]) (Algebra.ofId (ZMod 2) Example21F16)
    example21Alpha eval₂_example21Alpha_section5Poly
  AlgEquiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.toRingHom.injective, by rw [card_section5F16, card_example21F16]⟩
theorem section5F16EquivExample21F16_def : section5F16EquivExample21F16.toAlgHom =
    AdjoinRoot.liftAlgHom (X ^ 4 + X + 1 : (ZMod 2)[X]) (Algebra.ofId (ZMod 2) Example21F16)
      example21Alpha eval₂_example21Alpha_section5Poly := by rfl
@[simp, grind =] theorem section5F16EquivExample21F16_alpha :
    section5F16EquivExample21F16 section5Alpha = example21Alpha := by
  change section5F16EquivExample21F16.toAlgHom section5Alpha = example21Alpha
  rw [section5F16EquivExample21F16_def, section5Alpha_def, AdjoinRoot.liftAlgHom_root]
@[simp, grind =] theorem section5F16EquivExample21F16_beta :
    section5F16EquivExample21F16 section5Beta =
      algebraMap Example21F4 Example21F16 example21Beta := by
  rw [section5Beta_def, map_pow, section5F16EquivExample21F16_alpha, example21Alpha_pow_five]
/-- The $3 \times 5$ field-element torus `A_{i,j} = \beta^i \gamma^j` over `Section5F16`. -/
noncomputable def section5A (ij : ZMod 3 × ZMod 5) : Section5F16 :=
  deBruijnTorusElem section5Beta section5Gamma ij
theorem section5A_def : section5A = deBruijnTorusElem section5Beta section5Gamma := by rfl
@[simp, grind =] theorem section5A_apply (ij : ZMod 3 × ZMod 5) :
    section5A ij = deBruijnTorusElem section5Beta section5Gamma ij := by rfl
private lemma section5A_eq_pow_alpha (ij : ZMod 3 × ZMod 5) :
    section5A ij = section5Alpha ^ ((5 * ij.1.val + 3 * ij.2.val) % 15) := by
  rw [section5A_apply, section5Beta_def, section5Gamma_def, deBruijnTorusElem_pow_eq]
  exact (isPrimitiveElement_section5Alpha.pow_mod_card_sub_one _).symm.trans (by
    rw [Nat.card_eq_fintype_card, card_section5F16])
/-- Explicit entry-for-entry table for the $3 \times 5$ field torus `section5A`. -/
theorem section5A_eq :
    (fun (i : Fin 3) (j : Fin 5) ↦ section5A ((i.1 : ZMod 3), (j.1 : ZMod 5))) =
      fun i ↦ match i with
      | 0 => ![1, section5Alpha ^ 3, section5Alpha ^ 6, section5Alpha ^ 9, section5Alpha ^ 12]
      | 1 => ![section5Alpha ^ 5, section5Alpha ^ 8, section5Alpha ^ 11, section5Alpha ^ 14,
          section5Alpha ^ 2]
      | 2 => ![section5Alpha ^ 10, section5Alpha ^ 13, section5Alpha, section5Alpha ^ 4,
          section5Alpha ^ 7] := by
  ext i j; rw [section5A_eq_pow_alpha, ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2]
  fin_cases i <;> fin_cases j <;> norm_num
/-- The $3 \times 5$ binary trace De Bruijn torus `B_{i,j} = Tr_{F_16/F_2}(\beta^i \gamma^j)`. -/
noncomputable def section5B (ij : ZMod 3 × ZMod 5) : ZMod 2 :=
  traceDeBruijnTorus (ZMod 2) section5Beta section5Gamma ij
theorem section5B_def : section5B = traceDeBruijnTorus (ZMod 2) section5Beta section5Gamma := by rfl
@[simp, grind =] theorem section5B_apply (ij : ZMod 3 × ZMod 5) :
    section5B ij = traceDeBruijnTorus (ZMod 2) section5Beta section5Gamma ij := by rfl
/-- Explicit Frobenius formula $\mathrm{tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(x) = x + x^2 + x^4 + x^8$
for elements of `Section5F16`. -/
theorem algebraMap_trace_section5F16 (x : Section5F16) :
    algebraMap (ZMod 2) Section5F16 (Algebra.trace (ZMod 2) Section5F16 x) =
      x + x ^ 2 + x ^ 4 + x ^ 8 := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_section5F16, Nat.card_zmod,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [add_assoc]
private lemma trace_section5Alpha_pow (n : ℕ) :
    Algebra.trace (ZMod 2) Section5F16 (section5Alpha ^ n) = alphaPowVec n 3 := by
  have hbas (i : Fin 4) : Algebra.trace (ZMod 2) Section5F16 (section5BasisF16 i) =
      ![0, 0, 0, 1] i := by
    apply (algebraMap (ZMod 2) Section5F16).injective
    rw [algebraMap_trace_section5F16, section5BasisF16_apply, ← pow_mul, ← pow_mul, ← pow_mul,
      section5Alpha_pow_eq_evalAlphaVec i.1, section5Alpha_pow_eq_evalAlphaVec (i.1 * 2),
      section5Alpha_pow_eq_evalAlphaVec (i.1 * 4), section5Alpha_pow_eq_evalAlphaVec (i.1 * 8),
      ← evalAlphaVec_add, ← evalAlphaVec_add, ← evalAlphaVec_add]
    fin_cases i <;> dsimp
    · rw [show alphaPowVec 0 + alphaPowVec 0 + alphaPowVec 0 + alphaPowVec 0 = 0 by decide]
      simp [evalAlphaVec]
    · rw [show alphaPowVec 1 + alphaPowVec 2 + alphaPowVec 4 + alphaPowVec 8 = 0 by decide]
      simp [evalAlphaVec]
    · rw [show alphaPowVec 2 + alphaPowVec 4 + alphaPowVec 8 + alphaPowVec 16 = 0 by decide]
      simp [evalAlphaVec]
    · rw [show alphaPowVec 3 + alphaPowVec 6 + alphaPowVec 12 + alphaPowVec 24 =
        alphaPowVec 0 by decide, ← section5Alpha_pow_eq_evalAlphaVec 0, pow_zero]; simp
  rw [section5Alpha_pow_eq_evalAlphaVec n, evalAlphaVec, map_sum, Fin.sum_univ_four]
  simp only [map_smul, smul_eq_mul, hbas, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_add, mul_one]
private def section5BTable (ij : ZMod 3 × ZMod 5) : ZMod 2 :=
  alphaPowVec ((5 * ij.1.val + 3 * ij.2.val) % 15) 3
private lemma section5B_eq_table (ij : ZMod 3 × ZMod 5) : section5B ij = section5BTable ij := by
  rw [section5B_apply, traceDeBruijnTorus_apply, ← section5A_apply, section5A_eq_pow_alpha,
    trace_section5Alpha_pow, section5BTable]
/-- Explicit binary rows of the $3 \times 5$ torus `section5B`. -/
theorem section5B_eq :
    (fun j : Fin 5 ↦ section5B (0, (j.1 : ZMod 5))) = ![0, 1, 1, 1, 1] ∧
    (fun j : Fin 5 ↦ section5B (1, (j.1 : ZMod 5))) = ![0, 0, 1, 1, 0] ∧
    (fun j : Fin 5 ↦ section5B (2, (j.1 : ZMod 5))) = ![0, 1, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> rw [section5B_eq_table] <;> fin_cases j <;> decide
/-- Evaluation of the standard sequence `DB_β` over `section5F4` matches `![0, 1, 1]`. -/
theorem traceDeBruijnSeq_section5Beta_eq (i : Fin 3) :
    traceDeBruijnSeq (ZMod 2)
      (⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩ :
        section5F4) i.1 = ![0, 1, 1] i := by
  rw [traceDeBruijnSeq_apply]; apply (algebraMap (ZMod 2) section5F4).injective
  rw [algebraMap_trace_quadratic finrank_section5F4, Nat.card_zmod]; apply Subtype.ext
  have hβ3 : section5Beta ^ 3 = 1 := by rw [← orderOf_section5Beta, pow_orderOf_eq_one]
  fin_cases i <;> dsimp
  · simp [section5F16_add_self]
  · rw [pow_one, map_one]
    linear_combination section5Beta_sq_add_self_add_one - section5F16_add_self 1
  · have h4 : (section5Beta ^ 2) ^ 2 = section5Beta := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hβ3, one_mul]
    rw [map_one, h4]; linear_combination section5Beta_sq_add_self_add_one - section5F16_add_self 1
private lemma shiftedDBSeq_section5Beta_table (r : ℕ) (i : Fin 3) :
    shiftedDBSeq (ZMod 2) 3
      (⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩ : section5F4)
      r i = ![0, 1, 1] ⟨(i.1 + r) % 3, Nat.mod_lt _ (by decide)⟩ := by
  rw [shiftedDBSeq_apply, shiftSeq_apply, traceDeBruijnSeq_def]
  have hper := deBruijnSeq_mod_card_sub_one isPrimitiveElement_section5F4Beta
    (Algebra.trace (ZMod 2) section5F4) (i.1 + r)
  rw [Nat.card_eq_fintype_card, card_section5F4] at hper
  rw [← hper, ← traceDeBruijnSeq_def]
  exact traceDeBruijnSeq_section5Beta_eq ⟨(i.1 + r) % 3, Nat.mod_lt _ (by decide)⟩
/-- The five columns of `section5B` equal `0`, `DB_β^[2]`, `DB_β^[1]`, `DB_β^[1]`, `DB_β^[2]`. -/
theorem section5B_columns_eq :
    let β₀ : section5F4 :=
      ⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩
    traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma (0 : ZMod 5) = 0 ∧
    traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma (1 : ZMod 5) =
      shiftedDBSeq (ZMod 2) 3 β₀ 2 ∧
    traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma (2 : ZMod 5) =
      shiftedDBSeq (ZMod 2) 3 β₀ 1 ∧
    traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma (3 : ZMod 5) =
      shiftedDBSeq (ZMod 2) 3 β₀ 1 ∧
    traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma (4 : ZMod 5) =
      shiftedDBSeq (ZMod 2) 3 β₀ 2 := by
  intro β₀; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    rw [traceTorusColumn_apply, ← section5B_apply, section5B_eq_table]
  · fin_cases i <;> decide
  · rw [shiftedDBSeq_section5Beta_table 2 i]; fin_cases i <;> decide
  · rw [shiftedDBSeq_section5Beta_table 1 i]; fin_cases i <;> decide
  · rw [shiftedDBSeq_section5Beta_table 1 i]; fin_cases i <;> decide
  · rw [shiftedDBSeq_section5Beta_table 2 i]; fin_cases i <;> decide
/-- Occurrence of `DB_β^[i]` as a column of `section5B` holds iff `i % 3 = 1 ∨ i % 3 = 2`. -/
theorem section5B_occurs_shiftedDBSeq_iff (i : ℕ) :
    let β₀ : section5F4 :=
      ⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩
    (∃ j : ZMod 5, traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma j =
      shiftedDBSeq (ZMod 2) 3 β₀ i) ↔ i % 3 = 1 ∨ i % 3 = 2 := by
  intro β₀
  have hmod (k : ℕ) : shiftedDBSeq (ZMod 2) 3 β₀ k = shiftedDBSeq (ZMod 2) 3 β₀ (k % 3) := by
    ext m; rw [shiftedDBSeq_section5Beta_table k m, shiftedDBSeq_section5Beta_table (k % 3) m]
    congr 1; ext; dsimp; omega
  have hiff (r : Fin 3) : (∃ j : ZMod 5, (∀ m : Fin 3, section5BTable ((m.1 : ZMod 3), j) =
      ![0, 1, 1] ⟨(m.1 + r.1) % 3, Nat.mod_lt _ (by decide)⟩)) ↔ r.1 = 1 ∨ r.1 = 2 := by
    fin_cases r <;> decide
  have heq : (∃ j : ZMod 5, traceTorusColumn (ZMod 2) 3 section5Beta section5Gamma j =
      shiftedDBSeq (ZMod 2) 3 β₀ i) ↔ ∃ j : ZMod 5, ∀ m : Fin 3,
        section5BTable ((m.1 : ZMod 3), j) =
          ![0, 1, 1] ⟨(m.1 + i % 3) % 3, Nat.mod_lt _ (by decide)⟩ := by
    refine exists_congr fun j ↦ ?_; rw [hmod i, funext_iff]
    exact forall_congr' fun m ↦ by
      rw [traceTorusColumn_apply, ← section5B_apply, section5B_eq_table,
        shiftedDBSeq_section5Beta_table (i % 3) m]
  exact heq.trans (hiff ⟨i % 3, Nat.mod_lt _ (by decide)⟩)
/-- Over `section5F4`, `X^2 + β^i X + 1` is irreducible iff `i % 3 = 1 ∨ i % 3 = 2`. -/
theorem irreducible_X_sq_add_section5Beta_pow_mul_X_add_one (i : ℕ) :
    let β₀ : section5F4 :=
      ⟨section5Beta, IntermediateField.mem_adjoin_simple_self (ZMod 2) section5Beta⟩
    Irreducible (X ^ 2 + C (β₀ ^ i) * X + 1 : section5F4[X]) ↔ i % 3 = 1 ∨ i % 3 = 2 := by
  intro β₀
  have : CharP section5F4 2 :=
    charP_of_injective_ringHom (algebraMap (ZMod 2) section5F4).injective 2
  have hcard4 : Nat.card section5F4 = 4 := by rw [Nat.card_eq_fintype_card, card_section5F4]
  have hocc := occurs_shiftedDBSeq_iff_irreducible_quadratic (F := ZMod 2)
    (K := section5F4) (E := Section5F16) finrank_section5F4_section5F16
    (by rw [hcard4]) isPrimitiveElement_section5F4Beta (by rw [orderOf_section5Gamma, hcard4]) i
  rw [hcard4] at hocc; exact hocc.symm.trans (section5B_occurs_shiftedDBSeq_iff i)
/-- The $2 \times 2$ Kronecker rectangle pattern `{(0,0), (0,1), (1,0), (1,1)}`. -/
def tikzPatternRect : Finset (ZMod 3 × ZMod 5) := kroneckerPattern 3 5 2 2
theorem tikzPatternRect_def : tikzPatternRect = kroneckerPattern 3 5 2 2 := by rfl
theorem tikzPatternRect_eq : tikzPatternRect = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩; rw [tikzPatternRect_def, mem_kroneckerPattern_iff (by omega) (by omega)]
  fin_cases i <;> fin_cases j <;> decide
/-- The L-shape pattern `{(0,0), (0,1), (0,2), (1,0)}`. -/
def tikzPatternL : Finset (ZMod 3 × ZMod 5) := {(0, 0), (0, 1), (0, 2), (1, 0)}
theorem tikzPatternL_def : tikzPatternL = {(0, 0), (0, 1), (0, 2), (1, 0)} := by rfl
/-- The staggered pattern `{(0,0), (0,1), (1,0), (2,1)}`. -/
def tikzPatternStaggered : Finset (ZMod 3 × ZMod 5) := {(0, 0), (0, 1), (1, 0), (2, 1)}
theorem tikzPatternStaggered_def :
    tikzPatternStaggered = {(0, 0), (0, 1), (1, 0), (2, 1)} := by rfl
/-- The minimal two-cell seed pattern `{(0,0), (1,1)}`. -/
def tikzPatternSeed : Finset (ZMod 3 × ZMod 5) := {(0, 0), (1, 1)}
theorem tikzPatternSeed_def : tikzPatternSeed = {(0, 0), (1, 1)} := by rfl
private lemma seed_union_eq (d : ZMod 3 × ZMod 5) (S : Finset (ZMod 3 × ZMod 5))
    (hd : ∀ i : ZMod 3, ∀ j : ZMod 5,
      ((i, j) ∈ ({(0, 0), (1, 1)} : Finset (ZMod 3 × ZMod 5)) ∨
        (i - d.1, j - d.2) ∈ ({(0, 0), (1, 1)} : Finset (ZMod 3 × ZMod 5))) ↔ (i, j) ∈ S) :
    tikzPatternSeed ∪ torusShiftFinset d tikzPatternSeed = S := by
  ext ⟨i, j⟩; simp only [Finset.mem_union, mem_torusShiftFinset, tikzPatternSeed_def]
  exact hd i j
/-- Rightward disjoint extension of `tikzPatternSeed` by `(0, 1)`. -/
def tikzPatternExtRight : Finset (ZMod 3 × ZMod 5) :=
  tikzPatternSeed ∪ torusShiftFinset (0, 1) tikzPatternSeed
theorem tikzPatternExtRight_def :
    tikzPatternExtRight = tikzPatternSeed ∪ torusShiftFinset (0, 1) tikzPatternSeed := by rfl
theorem tikzPatternExtRight_eq : tikzPatternExtRight = {(0, 0), (0, 1), (1, 1), (1, 2)} :=
  seed_union_eq (0, 1) _ (by decide)
/-- Downward disjoint extension of `tikzPatternSeed` by `(1, 0)`. -/
def tikzPatternExtDown : Finset (ZMod 3 × ZMod 5) :=
  tikzPatternSeed ∪ torusShiftFinset (1, 0) tikzPatternSeed
theorem tikzPatternExtDown_def :
    tikzPatternExtDown = tikzPatternSeed ∪ torusShiftFinset (1, 0) tikzPatternSeed := by rfl
theorem tikzPatternExtDown_eq : tikzPatternExtDown = {(0, 0), (1, 0), (1, 1), (2, 1)} :=
  seed_union_eq (1, 0) _ (by decide)
/-- Diagonal disjoint extension of `tikzPatternSeed` by `(1, 2)`. -/
def tikzPatternExtDiag : Finset (ZMod 3 × ZMod 5) :=
  tikzPatternSeed ∪ torusShiftFinset (1, 2) tikzPatternSeed
theorem tikzPatternExtDiag_def :
    tikzPatternExtDiag = tikzPatternSeed ∪ torusShiftFinset (1, 2) tikzPatternSeed := by rfl
theorem tikzPatternExtDiag_eq : tikzPatternExtDiag = {(0, 0), (1, 1), (1, 2), (2, 3)} :=
  seed_union_eq (1, 2) _ (by decide)
private def section5ACoord (ij : ZMod 3 × ZMod 5) : Fin 4 → ZMod 2 :=
  alphaPowVec ((5 * ij.1.val + 3 * ij.2.val) % 15)
private lemma isLinearlyIndependentPattern_of_coord {S : Finset (ZMod 3 × ZMod 5)}
    (hdec : ∀ a : ↑S → ZMod 2, (∑ p : ↑S, a p • section5ACoord p.1 = 0) → a = 0) :
    IsLinearlyIndependentPattern (ZMod 2) section5Beta section5Gamma S := by
  rw [isLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]; intro a ha p
  refine congrFun (hdec a ?_) p
  let φ : Section5F16 →ₗ[ZMod 2] (Fin 4 → ZMod 2) := section5BasisF16.equivFun.toLinearMap
  have hφ : φ (∑ p : ↑S, a p • torusPatternElem section5Beta section5Gamma S p) = 0 := by
    rw [ha, map_zero]
  rw [map_sum] at hφ
  have hsum : ∑ p : ↑S, φ (a p • torusPatternElem section5Beta section5Gamma S p) =
      ∑ p : ↑S, a p • section5ACoord p.1 := Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul]; congr 1
    change ⇑(section5BasisF16.repr (torusPatternElem section5Beta section5Gamma S q)) = _
    rw [torusPatternElem_apply, ← section5A_apply, section5A_eq_pow_alpha, basisF16_repr_pow,
      section5ACoord]
  rwa [← hsum]
private lemma basis_and_sampling_of_card_four {S : Finset (ZMod 3 × ZMod 5)} (hcard : S.card = 4)
    (hdec : ∀ a : ↑S → ZMod 2, (∑ p : ↑S, a p • section5ACoord p.1 = 0) → a = 0) :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma S ∧ IsSamplingPattern section5B S := by
  have hb : IsBasisPattern (ZMod 2) section5Beta section5Gamma S :=
    (isBasisPattern_iff_card_eq_finrank (isLinearlyIndependentPattern_of_coord hdec)).mpr
      (hcard.trans finrank_section5F16.symm)
  refine ⟨hb, ?_⟩
  have hB : section5B = deBruijnTorus (Algebra.trace (ZMod 2) Section5F16)
      (section5Alpha ^ 5) (section5Alpha ^ 3) := by
    ext ij; rw [section5B_apply, traceDeBruijnTorus_apply, deBruijnTorus_apply, section5Beta_def,
      section5Gamma_def]
  rw [hB]; exact (isSamplingPattern_iff_isBasisPattern isPrimitiveElement_section5Alpha
    (by rw [Nat.card_eq_fintype_card, card_section5F16]) (by decide)
    (trace_ne_zero (ZMod 2) Section5F16) (hcard.trans finrank_section5F16.symm)).mpr
    (by simpa only [← section5Beta_def, ← section5Gamma_def] using hb)
private lemma disjoint_tikzPatternSeed_of (d : ZMod 3 × ZMod 5)
    (hd : ∀ i : ZMod 3, ∀ j : ZMod 5,
      (i, j) ∈ ({(0, 0), (1, 1)} : Finset (ZMod 3 × ZMod 5)) →
      ¬ ((i - d.1, j - d.2) ∈ ({(0, 0), (1, 1)} : Finset (ZMod 3 × ZMod 5)))) :
    Disjoint tikzPatternSeed (torusShiftFinset d tikzPatternSeed) := by
  rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
  simp only [tikzPatternSeed_def, mem_torusShiftFinset] at h1 h2; exact hd i j h1 h2
/-- The minimal seed `tikzPatternSeed = {(0,0), (1,1)}` is `ZMod 2`-linearly independent. -/
theorem isLinearlyIndependentPattern_tikzPatternSeed :
    IsLinearlyIndependentPattern (ZMod 2) section5Beta section5Gamma tikzPatternSeed :=
  isLinearlyIndependentPattern_of_coord (by decide)
/-- `tikzPatternSeed` is disjoint from its `(0, 1)` translate. -/
theorem disjoint_tikzPatternSeed_right :
    Disjoint tikzPatternSeed (torusShiftFinset (0, 1) tikzPatternSeed) :=
  disjoint_tikzPatternSeed_of (0, 1) (by decide)
/-- `tikzPatternSeed` is disjoint from its `(1, 0)` translate. -/
theorem disjoint_tikzPatternSeed_down :
    Disjoint tikzPatternSeed (torusShiftFinset (1, 0) tikzPatternSeed) :=
  disjoint_tikzPatternSeed_of (1, 0) (by decide)
/-- `tikzPatternSeed` is disjoint from its `(1, 2)` translate. -/
theorem disjoint_tikzPatternSeed_diag :
    Disjoint tikzPatternSeed (torusShiftFinset (1, 2) tikzPatternSeed) :=
  disjoint_tikzPatternSeed_of (1, 2) (by decide)
/-- `tikzPatternRect` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternRect :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternRect := by
  rw [tikzPatternRect_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternRect` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternRect : IsSamplingPattern section5B tikzPatternRect := by
  rw [tikzPatternRect_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- `tikzPatternL` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternL :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternL :=
  (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternL` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternL : IsSamplingPattern section5B tikzPatternL :=
  (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- `tikzPatternStaggered` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternStaggered :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternStaggered :=
  (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternStaggered` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternStaggered : IsSamplingPattern section5B tikzPatternStaggered :=
  (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- `tikzPatternExtRight` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternExtRight :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternExtRight := by
  rw [tikzPatternExtRight_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternExtRight` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternExtRight :
    IsSamplingPattern section5B tikzPatternExtRight := by
  rw [tikzPatternExtRight_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- `tikzPatternExtDown` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternExtDown :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternExtDown := by
  rw [tikzPatternExtDown_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternExtDown` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternExtDown : IsSamplingPattern section5B tikzPatternExtDown := by
  rw [tikzPatternExtDown_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- `tikzPatternExtDiag` is a `ZMod 2`-basis pattern. -/
theorem isBasisPattern_tikzPatternExtDiag :
    IsBasisPattern (ZMod 2) section5Beta section5Gamma tikzPatternExtDiag := by
  rw [tikzPatternExtDiag_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).1
/-- `tikzPatternExtDiag` is a sampling pattern for `section5B`. -/
theorem isSamplingPattern_tikzPatternExtDiag : IsSamplingPattern section5B tikzPatternExtDiag := by
  rw [tikzPatternExtDiag_eq]; exact (basis_and_sampling_of_card_four (by decide) (by decide)).2
/-- Relation $\alpha^6 = 1 + \alpha^3 + \alpha^8$ in `Section5F16`. -/
theorem section5Alpha_pow_six_eq :
    section5Alpha ^ 6 = 1 + section5Alpha ^ 3 + section5Alpha ^ 8 := by
  rw [← pow_zero section5Alpha, section5Alpha_pow_eq_evalAlphaVec 6,
    section5Alpha_pow_eq_evalAlphaVec 0, section5Alpha_pow_eq_evalAlphaVec 3,
    section5Alpha_pow_eq_evalAlphaVec 8, ← evalAlphaVec_add, ← evalAlphaVec_add,
    show alphaPowVec 6 = alphaPowVec 0 + alphaPowVec 3 + alphaPowVec 8 by decide]
/-- Relation $\alpha^{11} = \alpha^3 + \alpha^5$ in `Section5F16`. -/
theorem section5Alpha_pow_eleven_eq :
    section5Alpha ^ 11 = section5Alpha ^ 3 + section5Alpha ^ 5 := by
  rw [section5Alpha_pow_eq_evalAlphaVec 11, section5Alpha_pow_eq_evalAlphaVec 3,
    section5Alpha_pow_eq_evalAlphaVec 5, ← evalAlphaVec_add,
    show alphaPowVec 11 = alphaPowVec 3 + alphaPowVec 5 by decide]
/-- Local right-shift update matrix $m_{\mathrm{right}}$ over `ZMod 2`. -/
def section5MRight : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun r c ↦ match r with | 0 => ![1, 1, 0, 1] c | 1 => ![0, 1, 1, 0] c
theorem section5MRight_def : section5MRight = Matrix.of (fun r c ↦ match r with
    | 0 => ![1, 1, 0, 1] c | 1 => ![0, 1, 1, 0] c) := by rfl
@[simp, grind =] theorem section5MRight_apply (r : Fin 2) (c : Fin 4) :
    section5MRight r c = match r with | 0 => ![1, 1, 0, 1] c | 1 => ![0, 1, 1, 0] c := by rfl
private lemma section5MRight_entries :
    section5MRight 0 0 = 1 ∧ section5MRight 0 1 = 1 ∧ section5MRight 0 2 = 0 ∧
      section5MRight 0 3 = 1 ∧ section5MRight 1 0 = 0 ∧ section5MRight 1 1 = 1 ∧
      section5MRight 1 2 = 1 ∧ section5MRight 1 3 = 0 := by decide
/-- Linear right-shift rule for any `x : Section5F16` and `ψ : Section5F16 →ₗ[ZMod 2] ZMod 2`. -/
theorem section5_right_update (ψ : Section5F16 →ₗ[ZMod 2] ZMod 2) (x : Section5F16) :
    ![ψ (x * section5Alpha ^ 6), ψ (x * section5Alpha ^ 11)] =
      section5MRight *ᵥ ![ψ x, ψ (x * section5Alpha ^ 3), ψ (x * section5Alpha ^ 5),
        ψ (x * section5Alpha ^ 8)] := by
  obtain ⟨m00, m01, m02, m03, m10, m11, m12, m13⟩ := section5MRight_entries
  ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; fin_cases r <;> dsimp
  · rw [m00, m01, m02, m03, section5Alpha_pow_six_eq, mul_add, mul_add, mul_one, map_add, map_add]
    ring
  · rw [m10, m11, m12, m13, section5Alpha_pow_eleven_eq, mul_add, map_add]; ring
/-- Toroidal right-shift rule on the concrete binary torus `section5B`. -/
theorem section5B_right_update (i : ZMod 3) (j : ZMod 5) :
    ![section5B (i, j + 2), section5B (i + 1, j + 2)] =
      section5MRight *ᵥ ![section5B (i, j), section5B (i, j + 1), section5B (i + 1, j),
        section5B (i + 1, j + 1)] := by
  have hβ : section5Beta ^ 3 = 1 := by rw [← orderOf_section5Beta, pow_orderOf_eq_one]
  have hγ : section5Gamma ^ 5 = 1 := by rw [← orderOf_section5Gamma, pow_orderOf_eq_one]
  have hshift (a : ZMod 3) (b : ZMod 5) (k : ℕ) (hk : section5A (a, b) = section5Alpha ^ k) :
      section5B (i + a, j + b) =
        Algebra.trace (ZMod 2) Section5F16 (section5A (i, j) * section5Alpha ^ k) := by
    rw [section5B_apply, traceDeBruijnTorus_apply, show (i + a, j + b) = torusShift (a, b) (i, j)
        from (torusShift_apply (a, b) (i, j)).symm, deBruijnTorusElem_torusShift hβ hγ,
      ← section5A_apply, ← section5A_apply, hk]
  have h13 : (1 : ZMod 3).val = 1 := by decide
  have h15 : (1 : ZMod 5).val = 1 := by decide
  have h25 : (2 : ZMod 5).val = 2 := by decide
  rw [show section5B (i, j) = Algebra.trace (ZMod 2) Section5F16 (section5A (i, j)) by
        rw [section5B_apply, traceDeBruijnTorus_apply, section5A_apply],
      show section5B (i, j + 1) = _ from
        (add_zero i) ▸ hshift 0 1 3 (by rw [section5A_eq_pow_alpha, ZMod.val_zero, h15]),
      show section5B (i + 1, j) = _ from
        (add_zero j) ▸ hshift 1 0 5 (by rw [section5A_eq_pow_alpha, h13, ZMod.val_zero]),
      hshift 1 1 8 (by rw [section5A_eq_pow_alpha, h13, h15]),
      show section5B (i, j + 2) = _ from
        (add_zero i) ▸ hshift 0 2 6 (by rw [section5A_eq_pow_alpha, ZMod.val_zero, h25]),
      hshift 1 2 11 (by rw [section5A_eq_pow_alpha, h13, h25])]
  exact section5_right_update (Algebra.trace (ZMod 2) Section5F16) (section5A (i, j))
/-- The two boundary rows `(0, 1)` and `(1, 1)` of `(patternUpdateMatrix hRect section5Gamma)ᵀ`
(indexed in row-major order `(0,0), (0,1), (1,0), (1,1)`) equal `section5MRight`. -/
theorem section5MRight_eq_submatrix_patternUpdateMatrix :
    let rowMap : Fin 2 → ↑tikzPatternRect :=
      ![⟨(0, 1), by rw [tikzPatternRect_eq]; decide⟩,
        ⟨(1, 1), by rw [tikzPatternRect_eq]; decide⟩]
    let colMap : Fin 4 → ↑tikzPatternRect :=
      ![⟨(0, 0), by rw [tikzPatternRect_eq]; decide⟩,
        ⟨(0, 1), by rw [tikzPatternRect_eq]; decide⟩,
        ⟨(1, 0), by rw [tikzPatternRect_eq]; decide⟩,
        ⟨(1, 1), by rw [tikzPatternRect_eq]; decide⟩]
    (patternUpdateMatrix isBasisPattern_tikzPatternRect section5Gamma)ᵀ.submatrix rowMap colMap =
      section5MRight := by
  intro rowMap colMap
  obtain ⟨m00, m01, m02, m03, m10, m11, m12, m13⟩ := section5MRight_entries
  let b := isBasisPattern_tikzPatternRect.basis
  have h13 : (1 : ZMod 3).val = 1 := by decide
  have h15 : (1 : ZMod 5).val = 1 := by decide
  have hb (c : Fin 4) : b (colMap c) = section5Alpha ^ (![0, 3, 5, 8] c) := by
    fin_cases c <;> simp [b, colMap, torusPatternElem_apply, deBruijnTorusElem_apply,
      section5Beta_def, section5Gamma_def, h13, h15, ← pow_add]
  have h6 : section5Gamma * deBruijnTorusElem section5Beta section5Gamma
      ((0 : ZMod 3), (1 : ZMod 5)) = ∑ c : Fin 4, section5MRight 0 c • b (colMap c) := by
    rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3, m00, m01, m02, m03, deBruijnTorusElem_apply,
      section5Gamma_def, ZMod.val_zero, h15, pow_zero, one_mul, pow_one, ← pow_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, one_smul,
      zero_smul, add_zero]; exact section5Alpha_pow_six_eq
  have h11 : section5Gamma * deBruijnTorusElem section5Beta section5Gamma
      ((1 : ZMod 3), (1 : ZMod 5)) = ∑ c : Fin 4, section5MRight 1 c • b (colMap c) := by
    rw [Fin.sum_univ_four, hb 0, hb 1, hb 2, hb 3, m10, m11, m12, m13, deBruijnTorusElem_apply,
      section5Beta_def, section5Gamma_def, h13, h15, pow_one, pow_one, ← pow_add, ← pow_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul,
      zero_add, add_zero]; exact section5Alpha_pow_eleven_eq
  let e : Fin 4 ≃ ↑tikzPatternRect := Equiv.ofBijective colMap
    ((Fintype.bijective_iff_injective_and_card colMap).mpr
      ⟨fun c₁ c₂ hc ↦ by
        have hc' := congrArg Subtype.val hc
        fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | exact absurd hc' (by decide),
        by rw [Fintype.card_fin, Fintype.card_coe, tikzPatternRect_eq]; decide⟩)
  have he_sum (f : Fin 4 → ZMod 2) :
      ∑ c : Fin 4, f c • b (colMap c) = ∑ q : ↑tikzPatternRect, f (e.symm q) • b q :=
    Fintype.sum_equiv e _ _ fun c ↦ by simp [e]
  refine Matrix.ext fun r c ↦ ?_
  rw [Matrix.submatrix_apply, Matrix.transpose_apply, patternUpdateMatrix_apply_eq]
  change b.repr (section5Gamma * deBruijnTorusElem section5Beta section5Gamma (rowMap r).1)
    (colMap c) = section5MRight r c
  fin_cases r
  · change b.repr (section5Gamma * deBruijnTorusElem section5Beta section5Gamma
      ((0 : ZMod 3), (1 : ZMod 5))) (colMap c) = section5MRight 0 c
    rw [h6, he_sum, b.repr_sum_self]; simp [e]
  · change b.repr (section5Gamma * deBruijnTorusElem section5Beta section5Gamma
      ((1 : ZMod 3), (1 : ZMod 5))) (colMap c) = section5MRight 1 c
    rw [h11, he_sum, b.repr_sum_self]; simp [e]
private lemma card_nonzero_of_card_four {S : Finset (ZMod 3 × ZMod 5)} (hS : S.card = 4) :
    Fintype.card {v : ↑S → ZMod 2 // v ≠ 0} = 15 := by
  classical
  rw [Fintype.card_subtype_compl (fun v : ↑S → ZMod 2 ↦ v = 0), Fintype.card_fun,
    Fintype.card_coe, hS, ZMod.card,
    show Fintype.card {v : ↑S → ZMod 2 // v = 0} = 1 from Fintype.card_unique]
  decide
/-- The $4 \times 6$ periodic planar extension of `section5B` for `tikzPatternRect`. -/
noncomputable def section61KroneckerArray : Fin 4 × Fin 6 → ZMod 2 :=
  planarExtendTorus section5B 1 1
theorem section61KroneckerArray_def :
    section61KroneckerArray = planarExtendTorus section5B 1 1 := by rfl
@[simp, grind =] theorem section61KroneckerArray_apply (uv : Fin 4 × Fin 6) :
    section61KroneckerArray uv = planarExtendTorus section5B 1 1 uv := by rfl
/-- Explicit entry-for-entry table for the $4 \times 6$ planar array `section61KroneckerArray`. -/
theorem section61KroneckerArray_eq :
    (fun (i : Fin 4) (j : Fin 6) ↦ section61KroneckerArray (i, j)) = fun i ↦ match i with
      | 0 => ![0, 1, 1, 1, 1, 0] | 1 => ![0, 0, 1, 1, 0, 0]
      | 2 => ![0, 1, 0, 0, 1, 0] | 3 => ![0, 1, 1, 1, 1, 0] := by
  ext i j; rw [section61KroneckerArray_apply, planarExtendTorus_apply, section5B_eq_table]
  fin_cases i <;> fin_cases j <;> decide
/-- Coordinate bound for `tikzPatternRect` (`I = 1`, `J = 1`). -/
theorem tikzPatternRect_bound : ∀ p ∈ tikzPatternRect, p.1.val ≤ 1 ∧ p.2.val ≤ 1 := by
  rw [tikzPatternRect_eq]; decide
/-- Every nonzero $2 \times 2$ binary pattern (all $15$ of them) occurs at a unique non-wrapping
anchor in `section61KroneckerArray`. -/
theorem section61KroneckerArray_planarWindow_unique :
    Fintype.card {v : ↑tikzPatternRect → ZMod 2 // v ≠ 0} = 15 ∧
    (∀ ab : Fin 3 × Fin 5,
      planarWindow section61KroneckerArray tikzPatternRect tikzPatternRect_bound ab ≠ 0) ∧
    Function.Injective
      (planarWindow section61KroneckerArray tikzPatternRect tikzPatternRect_bound) ∧
    ∀ v : ↑tikzPatternRect → ZMod 2, v ≠ 0 → ∃! ab : Fin 3 × Fin 5,
      planarWindow section61KroneckerArray tikzPatternRect tikzPatternRect_bound ab = v :=
  ⟨card_nonzero_of_card_four (by rw [tikzPatternRect_eq]; decide),
    isSamplingPattern_planarWindow isSamplingPattern_tikzPatternRect tikzPatternRect_bound⟩
/-- The $4 \times 7$ periodic planar extension of `section5B` for `tikzPatternL`. -/
noncomputable def section61LShapeArray : Fin 4 × Fin 7 → ZMod 2 :=
  planarExtendTorus section5B 1 2
theorem section61LShapeArray_def :
    section61LShapeArray = planarExtendTorus section5B 1 2 := by rfl
@[simp, grind =] theorem section61LShapeArray_apply (uv : Fin 4 × Fin 7) :
    section61LShapeArray uv = planarExtendTorus section5B 1 2 uv := by rfl
/-- Explicit entry-for-entry table for the $4 \times 7$ planar array `section61LShapeArray`. -/
theorem section61LShapeArray_eq :
    (fun (i : Fin 4) (j : Fin 7) ↦ section61LShapeArray (i, j)) = fun i ↦ match i with
      | 0 => ![0, 1, 1, 1, 1, 0, 1] | 1 => ![0, 0, 1, 1, 0, 0, 0]
      | 2 => ![0, 1, 0, 0, 1, 0, 1] | 3 => ![0, 1, 1, 1, 1, 0, 1] := by
  ext i j; rw [section61LShapeArray_apply, planarExtendTorus_apply, section5B_eq_table]
  fin_cases i <;> fin_cases j <;> decide
/-- Coordinate bound for `tikzPatternL` (`I = 1`, `J = 2`). -/
theorem tikzPatternL_bound : ∀ p ∈ tikzPatternL, p.1.val ≤ 1 ∧ p.2.val ≤ 2 := by decide
/-- Every nonzero L-shape binary pattern (all $15$ of them) occurs at a unique non-wrapping
anchor in `section61LShapeArray`. -/
theorem section61LShapeArray_planarWindow_unique :
    Fintype.card {v : ↑tikzPatternL → ZMod 2 // v ≠ 0} = 15 ∧
    (∀ ab : Fin 3 × Fin 5,
      planarWindow section61LShapeArray tikzPatternL tikzPatternL_bound ab ≠ 0) ∧
    Function.Injective
      (planarWindow section61LShapeArray tikzPatternL tikzPatternL_bound) ∧
    ∀ v : ↑tikzPatternL → ZMod 2, v ≠ 0 → ∃! ab : Fin 3 × Fin 5,
      planarWindow section61LShapeArray tikzPatternL tikzPatternL_bound ab = v :=
  ⟨card_nonzero_of_card_four (by decide),
    isSamplingPattern_planarWindow isSamplingPattern_tikzPatternL tikzPatternL_bound⟩
end SixteenFieldExample
end Papers.arxiv_2506_19605

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06478.CodingBounds

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Folded Reed–Solomon Codes and Overlapping Linear-Algebraic List Decoding

This module formalizes Sections 6.1 and 6.2 of Madhu Sudan, *Algebra in Algorithmic Coding Theory*
(`arXiv:2512.06478v1`), developing overlapping and non-overlapping Folded Reed–Solomon (FRS) codes
and the Guruswami–Rudra linear-algebraic list-decoding algorithm for overlapping FRS codes. The
rate-improving dilution map and capacity-achieving theorem are formalized in
`Papers.«arxiv-2512.06478».FoldedReedSolomonCapacity`.

## Main declarations

* `Papers.«arxiv-2512.06478».frsShiftPoly`, `Papers.«arxiv-2512.06478».frsBundleEval`,
  `Papers.«arxiv-2512.06478».frsEncode`, `Papers.«arxiv-2512.06478».frsCode`,
  `Papers.«arxiv-2512.06478».frsBundleSet`, `Papers.«arxiv-2512.06478».IsNonOverlappingFRS`:
  shifted polynomials `p(\omega^i X)`, folded bundle evaluation, Folded Reed–Solomon encoding and
  codes, bundle sets `T_\alpha = \{\alpha \omega^i \mid 0 \le i < s\}`, and the non-overlapping
  pairwise-disjoint bundle predicate.
* `Papers.«arxiv-2512.06478».frsEncode_injective_of_le_card`,
  `Papers.«arxiv-2512.06478».frsEncode_injective_of_isNonOverlappingFRS`,
  `Papers.«arxiv-2512.06478».codeRate_frsCode_of_le_card`,
  `Papers.«arxiv-2512.06478».codeRate_frsCode_of_isNonOverlappingFRS`: injectivity, cardinality,
  and rate `R = k / (s n)` of overlapping and non-overlapping FRS codes.
* `Papers.«arxiv-2512.06478».frsInterpEval`,
  `Papers.«arxiv-2512.06478».frsInterpSubst`, `Papers.«arxiv-2512.06478».frsHomogSubst`,
  `Papers.«arxiv-2512.06478».HasFRSInterpDegBound`: evaluation, shifted polynomial substitution,
  and Step 1 degree bounds for linear interpolation polynomials `FRSInterpPoly` (defined in
  `Papers.«arxiv-2512.06478».Defs`).
* `Papers.«arxiv-2512.06478».exists_overlap_frs_interp`,
  `Papers.«arxiv-2512.06478».overlap_frs_bezout`,
  `Papers.«arxiv-2512.06478».overlap_frs_solutions_card_le`,
  `Papers.«arxiv-2512.06478».overlap_frs_list_decoder`: Step 1 interpolation existence, Step 2
  Bézout root-count inclusion, triangular linear-system list-size bound `q^{s-1} \le q^s`, and
  efficacy of the overlapping FRS list-decoding algorithm.

## Source correspondence

* `arxiv-v2.tex`:
  Section 6 (lines 625–676),
  Definition 6.2 (lines 627–631),
  Lemma 6.3 (`\label{lem:overlap-FRS-decoder}`, lines 645–676).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 6.1: Overlapping and Non-Overlapping Folded Reed–Solomon Codes -/

section FRSDefinitions

/-- The **shifted polynomial** `g_i(X) = p(\omega^i X)` associated to a polynomial `p \in F[X]`,
field or semiring element `\omega \in F`, and shift index `i \in \mathbb{N}`. -/
def frsShiftPoly {F : Type*} [CommSemiring F] (ω : F) (p : Polynomial F) (i : ℕ) : Polynomial F :=
  p.comp (Polynomial.C (ω ^ i) * Polynomial.X)

/-- Defining formula for `frsShiftPoly`. -/
theorem frsShiftPoly_def {F : Type*} [CommSemiring F] (ω : F) (p : Polynomial F) (i : ℕ) :
  frsShiftPoly ω p i = p.comp (Polynomial.C (ω ^ i) * Polynomial.X) := (rfl)

/-- Evaluating `frsShiftPoly ω p i` at `a` computes `p.eval (ω ^ i * a)`. -/
@[simp, grind =]
theorem eval_frsShiftPoly {F : Type*} [CommSemiring F] (ω : F) (p : Polynomial F) (i : ℕ) (a : F) :
    (frsShiftPoly ω p i).eval a = p.eval (ω ^ i * a) := by
  simp [frsShiftPoly, Polynomial.eval_comp]

/-- At shift index `i = 0`, `frsShiftPoly ω p 0 = p`. -/
@[simp]
theorem frsShiftPoly_zero_right {F : Type*} [CommSemiring F] (ω : F) (p : Polynomial F) :
    frsShiftPoly ω p 0 = p := by simp [frsShiftPoly]

/-- Shifting the zero polynomial yields `0`. -/
@[simp]
theorem frsShiftPoly_zero {F : Type*} [CommSemiring F] (ω : F) (i : ℕ) :
    frsShiftPoly ω (0 : Polynomial F) i = 0 := by simp [frsShiftPoly]

/-- `frsShiftPoly` distributes over polynomial addition. -/
theorem frsShiftPoly_add {F : Type*} [CommSemiring F] (ω : F) (p q : Polynomial F) (i : ℕ) :
    frsShiftPoly ω (p + q) i = frsShiftPoly ω p i + frsShiftPoly ω q i := by
  simp [frsShiftPoly, Polynomial.add_comp]

/-- `frsShiftPoly` commutes with scalar multiplication. -/
theorem frsShiftPoly_smul {F : Type*} [CommSemiring F] (ω : F) (c : F) (p : Polynomial F) (i : ℕ) :
    frsShiftPoly ω (c • p) i = c • frsShiftPoly ω p i := by
  simp [frsShiftPoly, Polynomial.smul_comp]

/-- `frsShiftPoly` distributes over polynomial subtraction. -/
theorem frsShiftPoly_sub {F : Type*} [CommRing F] (ω : F) (p q : Polynomial F) (i : ℕ) :
    frsShiftPoly ω (p - q) i = frsShiftPoly ω p i - frsShiftPoly ω q i := by
  simp [frsShiftPoly, Polynomial.sub_comp]

/-- The `j`-th coefficient of `frsShiftPoly ω p i` is `p.coeff j * (ω ^ i) ^ j`. -/
@[simp, grind =]
theorem coeff_frsShiftPoly {F : Type*} [CommSemiring F] (ω : F) (p : Polynomial F) (i j : ℕ) :
    (frsShiftPoly ω p i).coeff j = p.coeff j * (ω ^ i) ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [frsShiftPoly_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n a =>
    rw [frsShiftPoly, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc,
      ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h <;> simp [h]

/-- Shifting a polynomial by `\omega^i` does not increase its `natDegree`. -/
theorem natDegree_frsShiftPoly_le {F : Type*} [CommSemiring F]
    (ω : F) (p : Polynomial F) (i : ℕ) :
    (frsShiftPoly ω p i).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_frsShiftPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]

/-- `frsShiftPoly` preserves membership in `Polynomial.degreeLT F k`. -/
theorem frsShiftPoly_mem_degreeLT {F : Type*} [CommSemiring F]
    {ω : F} {p : Polynomial F} {k : ℕ} (hp : p ∈ Polynomial.degreeLT F k) (i : ℕ) :
    frsShiftPoly ω p i ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm; rw [coeff_frsShiftPoly, hp m hm, zero_mul]

/-- The **Folded Reed–Solomon bundle evaluation** `(p(a), p(\omega a), \ldots, p(\omega^{s-1} a))`
of a polynomial `p \in F[X]` at `a \in F` with folding parameter `s`. -/
def frsBundleEval {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (p : Polynomial F) (a : F) : Fin s → F :=
  fun i ↦ (frsShiftPoly ω p (i : ℕ)).eval a

/-- Defining formula for `frsBundleEval`. -/
theorem frsBundleEval_def {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (p : Polynomial F) (a : F) :
    frsBundleEval ω s p a = fun i : Fin s ↦ (frsShiftPoly ω p (i : ℕ)).eval a := (rfl)

/-- Pointwise component formula for `frsBundleEval`. -/
@[simp, grind =]
theorem frsBundleEval_apply {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (p : Polynomial F) (a : F) (i : Fin s) :
    frsBundleEval ω s p a i = p.eval (ω ^ (i : ℕ) * a) := by simp [frsBundleEval]

/-- The **Folded Reed–Solomon (FRS) encoding map**
`E^{\mathrm{FRS}}_{s, k, F, \omega, S} : F^k \to (S \to F^s)` sending `m` to the bundle evaluations
of `rsMsgPoly m` on `S`. -/
def frsEncode {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) (m : Fin k → F) : S → (Fin s → F) :=
  fun a ↦ frsBundleEval ω s (rsMsgPoly m) a.1

/-- Defining formula for `frsEncode`. -/
theorem frsEncode_def {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) (m : Fin k → F) :
    frsEncode ω s S k m = fun a : S ↦ frsBundleEval ω s (rsMsgPoly m) a.1 := (rfl)

/-- Pointwise evaluation of `frsEncode` at coordinate `a : S`. -/
@[simp, grind =]
theorem frsEncode_apply {F : Type*} [CommSemiring F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) (m : Fin k → F) (a : S) :
    frsEncode ω s S k m a = frsBundleEval ω s (rsMsgPoly m) a.1 := (rfl)

/-- The **Folded Reed–Solomon code** `C^{\mathrm{FRS}}_{s, k, F, \omega, S} \subseteq (S \to F^s)`.
-/
def frsCode {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) : Finset (S → (Fin s → F)) :=
  Finset.univ.image (frsEncode ω s S k)

/-- Defining formula for `frsCode`. -/
theorem frsCode_def {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (ω : F) (s : ℕ) (S : Finset F) (k : ℕ) :
    frsCode ω s S k = Finset.univ.image (frsEncode ω s S k) := (rfl)

/-- Membership characterization for `frsCode`. -/
@[simp, grind =]
theorem mem_frsCode {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ} {c : S → (Fin s → F)} :
    c ∈ frsCode ω s S k ↔ ∃ m : Fin k → F, frsEncode ω s S k m = c := by simp [frsCode]

/-- The **bundle set** `T_a = \{a \cdot \omega^i \mid 0 \le i < s\}` at evaluation point `a \in F`.
-/
def frsBundleSet {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s : ℕ) (a : F) : Finset F :=
  (Finset.range s).image fun i ↦ a * ω ^ i

/-- Defining formula for `frsBundleSet`. -/
theorem frsBundleSet_def {F : Type*} [CommSemiring F] [DecidableEq F] (ω : F) (s : ℕ) (a : F) :
    frsBundleSet ω s a = (Finset.range s).image fun i ↦ a * ω ^ i := (rfl)

/-- Membership in `frsBundleSet ω s a`. -/
@[simp, grind =]
theorem mem_frsBundleSet {F : Type*} [CommSemiring F] [DecidableEq F] {ω : F} {s : ℕ} {a x : F} :
    x ∈ frsBundleSet ω s a ↔ ∃ i < s, a * ω ^ i = x := by simp [frsBundleSet]

/-- An FRS evaluation locus `S` is **non-overlapping** with respect to `(\omega, s)` if the bundle
sets `T_a = \{a \omega^i \mid 0 \le i < s\}` are pairwise disjoint for distinct `a \in S`. -/
def IsNonOverlappingFRS {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s : ℕ) (S : Finset F) : Prop :=
  (S : Set F).PairwiseDisjoint (frsBundleSet ω s)

/-- Defining equation for `IsNonOverlappingFRS`. -/
theorem isNonOverlappingFRS_def {F : Type*} [CommSemiring F] [DecidableEq F]
    (ω : F) (s : ℕ) (S : Finset F) :
    IsNonOverlappingFRS ω s S = (S : Set F).PairwiseDisjoint (frsBundleSet ω s) := (rfl)

/-- Pointwise characterization of `IsNonOverlappingFRS`. -/
theorem isNonOverlappingFRS_iff {F : Type*} [CommSemiring F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} :
    IsNonOverlappingFRS ω s S ↔
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (frsBundleSet ω s a) (frsBundleSet ω s b) := Iff.rfl

/-- General rate formula for `frsCode ω s S k` whenever `frsEncode ω s S k` is injective. -/
theorem codeRate_frsCode_of_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ}
    (hinj : Function.Injective (frsEncode ω s S k)) :
    codeRate (frsCode ω s S k) = (k : ℝ) / ((s : ℝ) * (S.card : ℝ)) := by
  have hcard : (frsCode ω s S k).card = (Fintype.card F) ^ k := by
    rw [frsCode, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA : Fintype.card (Fin s → F) = (Fintype.card F) ^ s := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlog : Real.log (Fintype.card F : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fintype.one_lt_card (α := F)))).ne'
  rw [codeRate_def, hcard, hA, Fintype.card_coe, Real.logb, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlog, div_div]

/-- When `1 ≤ s` and `k ≤ S.card`, the FRS encoder `frsEncode ω s S k` is injective. -/
theorem frsEncode_injective_of_le_card {F : Type*} [Field F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ} (hs : 1 ≤ s) (hk : k ≤ S.card) :
    Function.Injective (frsEncode ω s S k) := by
  intro m₁ m₂ h
  refine rsEncode_injective hk (funext fun a ↦ ?_)
  simpa [frsEncode] using congrFun (congrFun h a) ⟨0, hs⟩

/-- Cardinality of `frsCode ω s S k` when `1 ≤ s` and `k ≤ S.card`. -/
@[simp]
theorem card_frsCode_of_le_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ} (hs : 1 ≤ s) (hk : k ≤ S.card) :
    (frsCode ω s S k).card = (Fintype.card F) ^ k := by
  rw [frsCode, Finset.card_image_of_injective _ (frsEncode_injective_of_le_card hs hk),
    Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Rate of `frsCode ω s S k` when `1 ≤ s` and `k ≤ S.card`. -/
theorem codeRate_frsCode_of_le_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ}
    (hs : 1 ≤ s) (hk : k ≤ S.card) :
    codeRate (frsCode ω s S k) = (k : ℝ) / ((s : ℝ) * (S.card : ℝ)) :=
  codeRate_frsCode_of_injective (frsEncode_injective_of_le_card hs hk)

/-- If `\omega \ne 0` and `\omega^i \ne 1` for all `0 < i < s`, then `i \mapsto \omega^i` is
injective on `Fin s`. -/
theorem pow_injective_on_fin {F : Type*} [Field F] {ω : F} {s : ℕ}
    (hω0 : ω ≠ 0) (hω : ∀ i < s, ω ^ i = 1 → i = 0) :
    Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)) := by
  intro i j hij; ext
  suffices h : ∀ a b : Fin s, (a : ℕ) ≤ (b : ℕ) → ω ^ (a : ℕ) = ω ^ (b : ℕ) → (a : ℕ) = (b : ℕ) by
    rcases le_total (i : ℕ) (j : ℕ) with hle | hle
    · exact h i j hle hij
    · exact (h j i hle hij.symm).symm
  intro a b hab heq
  have hpow : ω ^ ((b : ℕ) - (a : ℕ)) * ω ^ (a : ℕ) = 1 * ω ^ (a : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hab, one_mul, heq]
  have h0 := hω ((b : ℕ) - (a : ℕ)) (Nat.sub_lt_of_lt b.2)
    (mul_right_cancel₀ (pow_ne_zero _ hω0) hpow)
  omega

/-- For a non-overlapping FRS locus `S` not containing `0` with `i \mapsto \omega^i` injective on
`Fin s`, the evaluation map `(a, i) \in S \times \mathrm{Fin}\,s \mapsto \omega^i a` is injective.
-/
theorem frsTotalEval_injective {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F}
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ))) :
    Function.Injective (fun ai : S × Fin s ↦ ω ^ (ai.2 : ℕ) * ai.1.1) := by
  rintro ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ heq; dsimp only at heq
  have hmem₁ : a₁.1 * ω ^ (i₁ : ℕ) ∈ frsBundleSet ω s a₁.1 :=
    mem_frsBundleSet.mpr ⟨i₁, i₁.2, rfl⟩
  have hmem₂ : a₁.1 * ω ^ (i₁ : ℕ) ∈ frsBundleSet ω s a₂.1 :=
    mem_frsBundleSet.mpr ⟨i₂, i₂.2, by linear_combination -heq⟩
  have ha_eq : a₁.1 = a₂.1 :=
    by_contra fun hne ↦ Finset.disjoint_left.mp (hNO a₁.2 a₂.2 hne) hmem₁ hmem₂
  have hpow : ω ^ (i₁ : ℕ) = ω ^ (i₂ : ℕ) :=
    mul_right_cancel₀ (fun h ↦ h0 (h ▸ a₁.2)) (by rwa [← ha_eq] at heq)
  exact Prod.ext (Subtype.ext ha_eq) (hω hpow)

/-- For a non-overlapping FRS code with `(0 : F) ∉ S`, `i \mapsto \omega^i` injective on `Fin s`,
and `k ≤ s * S.card`, the FRS encoder `frsEncode ω s S k` is injective. -/
theorem frsEncode_injective_of_isNonOverlappingFRS {F : Type*} [Field F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ}
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)))
    (hk : k ≤ s * S.card) :
    Function.Injective (frsEncode ω s S k) := by
  intro m₁ m₂ h
  let α : S × Fin s → F := fun ai ↦ ω ^ (ai.2 : ℕ) * ai.1.1
  have hcard : k ≤ Fintype.card (S × Fin s) := by
    simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm] using hk
  have hinj := TauCeti.injective_grsEvalLinearMap (α := α)
    (frsTotalEval_injective hNO h0 hω) 1 hcard
  have hgrs :
      TauCeti.grsEvalLinearMap α 1 k ⟨rsMsgPoly m₁, rsMsgPoly_mem_degreeLT m₁⟩ =
        TauCeti.grsEvalLinearMap α 1 k ⟨rsMsgPoly m₂, rsMsgPoly_mem_degreeLT m₂⟩ := by
    ext ⟨a, i⟩; simpa [α, frsEncode] using congrFun (congrFun h a) i
  exact rsMsgPoly_injective k (congrArg Subtype.val (hinj hgrs))

/-- Rate of a non-overlapping FRS code when `(0 : F) ∉ S`, `i \mapsto \omega^i` is injective on
`Fin s`, and `k ≤ s * S.card`. -/
theorem codeRate_frsCode_of_isNonOverlappingFRS
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ω : F} {s : ℕ} {S : Finset F} {k : ℕ}
    (hNO : IsNonOverlappingFRS ω s S) (h0 : (0 : F) ∉ S)
    (hω : Function.Injective (fun i : Fin s ↦ ω ^ (i : ℕ)))
    (hk : k ≤ s * S.card) :
    codeRate (frsCode ω s S k) = (k : ℝ) / ((s : ℝ) * (S.card : ℝ)) :=
  codeRate_frsCode_of_injective (frsEncode_injective_of_isNonOverlappingFRS hNO h0 hω hk)

end FRSDefinitions

/-! ### Section 6.2: Overlapping FRS List-Decoding Algorithm (Lemma 6.3) -/

section OverlappingFRSDecoder

/-- Evaluation `Q(a, y) = A_0(a) + \sum_{i=0}^{s-1} A_{i+1}(a) y_i` of an interpolation polynomial
`Q : FRSInterpPoly F s` at `a \in F` and `y \in F^s`. -/
def frsInterpEval {F : Type*} [CommSemiring F] {s : ℕ}
    (Q : FRSInterpPoly F s) (a : F) (y : Fin s → F) : F :=
  Q.a0.eval a + ∑ i : Fin s, (Q.ai i).eval a * y i

/-- Defining formula for `frsInterpEval`. -/
theorem frsInterpEval_def {F : Type*} [CommSemiring F] {s : ℕ}
    (Q : FRSInterpPoly F s) (a : F) (y : Fin s → F) :
    frsInterpEval Q a y = Q.a0.eval a + ∑ i : Fin s, (Q.ai i).eval a * y i := (rfl)

/-- Univariate polynomial substitution
`R(X) = Q(X, p(X), p(\omega X), \ldots, p(\omega^{s-1} X)) = A_0(X) + \sum_i A_i(X) p(\omega^i X)`.
-/
def frsInterpSubst {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) : Polynomial F :=
  Q.a0 + ∑ i : Fin s, Q.ai i * frsShiftPoly ω p (i : ℕ)

/-- Defining formula for `frsInterpSubst`. -/
theorem frsInterpSubst_def {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) :
    frsInterpSubst ω Q p = Q.a0 + ∑ i : Fin s, Q.ai i * frsShiftPoly ω p (i : ℕ) := (rfl)

/-- Evaluating `frsInterpSubst ω Q p` at `a` equals `frsInterpEval Q a (frsBundleEval ω s p a)`. -/
@[simp, grind =]
theorem eval_frsInterpSubst {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) (a : F) :
    (frsInterpSubst ω Q p).eval a = frsInterpEval Q a (frsBundleEval ω s p a) := by
  change (Polynomial.eval₂AddMonoidHom (RingHom.id F) a) (frsInterpSubst ω Q p) = _
  rw [frsInterpSubst, map_add, map_sum, frsInterpEval]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Q.ai i * frsShiftPoly ω p (i : ℕ)).eval a = (Q.ai i).eval a * frsBundleEval ω s p a i
  rw [Polynomial.eval_mul, frsBundleEval_apply, eval_frsShiftPoly]

/-- The **homogeneous substitution operator** `\sum_{i=0}^{s-1} A_{i+1}(X) p(\omega^i X)` associated
to `Q : FRSInterpPoly F s`. -/
def frsHomogSubst {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) : Polynomial F :=
  ∑ i : Fin s, Q.ai i * frsShiftPoly ω p (i : ℕ)

/-- Defining formula for `frsHomogSubst`. -/
theorem frsHomogSubst_def {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) :
    frsHomogSubst ω Q p = ∑ i : Fin s, Q.ai i * frsShiftPoly ω p (i : ℕ) := (rfl)

/-- Decomposition `frsInterpSubst ω Q p = Q.a0 + frsHomogSubst ω Q p`. -/
theorem frsInterpSubst_eq_add_frsHomogSubst {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) (p : Polynomial F) :
    frsInterpSubst ω Q p = Q.a0 + frsHomogSubst ω Q p := (rfl)

/-- The difference of two solutions to `frsInterpSubst ω Q p = 0` is annihilated by
`frsHomogSubst ω Q`. -/
theorem frsHomogSubst_sub_eq_zero {F : Type*} [CommRing F] {s : ℕ}
    {ω : F} {Q : FRSInterpPoly F s} {p₁ p₂ : Polynomial F}
    (h₁ : frsInterpSubst ω Q p₁ = 0) (h₂ : frsInterpSubst ω Q p₂ = 0) :
    frsHomogSubst ω Q (p₁ - p₂) = 0 := by
  have hsub : frsHomogSubst ω Q (p₁ - p₂) = frsInterpSubst ω Q p₁ - frsInterpSubst ω Q p₂ := by
    simp only [frsInterpSubst, frsHomogSubst, frsShiftPoly_sub, mul_sub, Finset.sum_sub_distrib,
      add_sub_add_left_eq_sub]
  rw [hsub, h₁, h₂, sub_self]

/-- **Step 1 degree bounds** for the overlapping FRS interpolation polynomial `Q`:
`\deg(A_0) < \frac{n - k}{s + 1} + k` and `\deg(A_i) \le \frac{n - k}{s + 1}` for `1 \le i \le s`.
-/
def HasFRSInterpDegBound {F : Type*} [Semiring F] {s : ℕ}
    (Q : FRSInterpPoly F s) (n k : ℕ) : Prop :=
  Q.a0 ∈ Polynomial.degreeLT F ((n - k + s) / (s + 1) + k) ∧
    ∀ i : Fin s, Q.ai i ∈ Polynomial.degreeLT F ((n - k) / (s + 1) + 1)

/-- Defining equation for `HasFRSInterpDegBound`. -/
theorem hasFRSInterpDegBound_def {F : Type*} [Semiring F] {s : ℕ}
    (Q : FRSInterpPoly F s) (n k : ℕ) :
    HasFRSInterpDegBound Q n k =
      (Q.a0 ∈ Polynomial.degreeLT F ((n - k + s) / (s + 1) + k) ∧
        ∀ i : Fin s, Q.ai i ∈ Polynomial.degreeLT F ((n - k) / (s + 1) + 1)) := (rfl)

/-- Exact integer characterization of `j < (m + s) / (s + 1)`: it holds if and only if
`j * (s + 1) < m`. -/
theorem lt_add_div_succ_iff {j m s : ℕ} :
    j < (m + s) / (s + 1) ↔ j * (s + 1) < m := by
  have hpos : 0 < s + 1 := Nat.succ_pos s
  calc j < (m + s) / (s + 1)
      ↔ j + 1 ≤ (m + s) / (s + 1) := Iff.rfl
    _ ↔ (j + 1) * (s + 1) ≤ m + s := Nat.le_div_iff_mul_le hpos
    _ ↔ j * (s + 1) < m := by
        have : (j + 1) * (s + 1) = j * (s + 1) + s + 1 := by ring
        omega

/-- If `j < (n - k + s) / (s + 1) + k` and `k ≤ n`, then `(j : ℝ) < (n - k) / (s + 1) + k`. -/
theorem cast_lt_div_add_of_lt_frsDegBoundA0 {j n k s : ℕ} (hk : k ≤ n)
    (hj : j < (n - k + s) / (s + 1) + k) :
    (j : ℝ) < ((n : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  by_cases hjk : j < k
  · have h1 : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    have h2 : 0 ≤ ((n : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) hs_pos.le
    linarith
  · push Not at hjk
    have hsub : j - k < (n - k + s) / (s + 1) := by omega
    have hmul : (j - k) * (s + 1) < n - k := lt_add_div_succ_iff.mp hsub
    have hmul_real : (((j - k : ℕ) : ℝ) * ((s : ℝ) + 1)) < (n : ℝ) - (k : ℝ) := by
      have hcast : (((j - k) * (s + 1) : ℕ) : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hmul
      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at hcast
    rw [Nat.cast_sub hjk] at hmul_real
    have hdiv := (lt_div_iff₀ hs_pos).mpr hmul_real
    linarith

/-- The total number of coefficients `D_0 + s (D + 1)` in Step 1 strictly exceeds `n` whenever
`k ≤ n` and `1 ≤ s`. -/
theorem frs_interp_num_vars_gt {n k s : ℕ} (hk : k ≤ n) (hs : 1 ≤ s) :
    n < ((n - k + s) / (s + 1) + k) + s * ((n - k) / (s + 1) + 1) := by
  let m := n - k
  have hm_le : m ≤ ((m + s) / (s + 1)) * (s + 1) := by
    by_contra hlt; push Not at hlt
    exact (lt_irrefl ((m + s) / (s + 1))) (lt_add_div_succ_iff.mpr hlt)
  have hm_lt : m < (m / (s + 1) + 1) * (s + 1) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ m (Nat.succ_pos s)
  have hmul : (s + 1) * m <
      (((m + s) / (s + 1)) + s * (m / (s + 1) + 1)) * (s + 1) := by
    calc (s + 1) * m = m + s * m := by ring
      _ < ((m + s) / (s + 1)) * (s + 1) + s * ((m / (s + 1) + 1) * (s + 1)) := by nlinarith
      _ = (((m + s) / (s + 1)) + s * (m / (s + 1) + 1)) * (s + 1) := by ring
  have hgt : m < ((m + s) / (s + 1)) + s * (m / (s + 1) + 1) := by nlinarith
  dsimp only [m] at hgt
  omega

/-- Under `HasFRSInterpDegBound Q n k` (`k ≤ n`), a nonzero `Q.a0` satisfies
`\deg(A_0) < \frac{n - k}{s + 1} + k` and each `Q.ai i` has `\deg(A_i) \le \frac{n - k}{s + 1}`. -/
theorem HasFRSInterpDegBound.natDegree_bounds {F : Type*} [Semiring F] {s : ℕ}
    {Q : FRSInterpPoly F s} {n k : ℕ} (hQ : HasFRSInterpDegBound Q n k) (hk : k ≤ n) :
    (Q.a0 ≠ 0 → (Q.a0.natDegree : ℝ) < ((n : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ)) ∧
      ∀ i : Fin s, ((Q.ai i).natDegree : ℝ) ≤ ((n : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) := by
  refine ⟨fun ha0 ↦ ?_, fun i ↦ ?_⟩
  · have hlt : Q.a0.natDegree < (n - k + s) / (s + 1) + k :=
      (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp hQ.1)
    exact cast_lt_div_add_of_lt_frsDegBoundA0 hk hlt
  · by_cases hai : Q.ai i = 0
    · simp only [hai, Polynomial.natDegree_zero, Nat.cast_zero]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by positivity)
    · have hlt : (Q.ai i).natDegree < (n - k) / (s + 1) + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hai).mpr (Polynomial.mem_degreeLT.mp (hQ.2 i))
      have hle_div : (Q.ai i).natDegree ≤ (n - k) / (s + 1) := Nat.le_of_lt_succ hlt
      have hle : (Q.ai i).natDegree * (s + 1) ≤ n - k :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mp hle_div
      have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hs_pos]
      have hcast : (((Q.ai i).natDegree * (s + 1) : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        exact_mod_cast hle
      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at hcast

/-- Under `HasFRSInterpDegBound Q n k` and `p ∈ Polynomial.degreeLT F k`, the substituted
polynomial `frsInterpSubst ω Q p` belongs to `Polynomial.degreeLT F ((n - k + s) / (s + 1) + k)`. -/
theorem HasFRSInterpDegBound.frsInterpSubst_mem_degreeLT {F : Type*} [CommSemiring F] {s : ℕ}
    {Q : FRSInterpPoly F s} {n k : ℕ} (ω : F) (hQ : HasFRSInterpDegBound Q n k)
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLT F k) :
    frsInterpSubst ω Q p ∈ Polynomial.degreeLT F ((n - k + s) / (s + 1) + k) := by
  refine Submodule.add_mem _ hQ.1 (Submodule.sum_mem _ fun i _ ↦ ?_)
  have hshift : frsShiftPoly ω p (i : ℕ) ∈ Polynomial.degreeLT F k :=
    frsShiftPoly_mem_degreeLT hp (i : ℕ)
  have hai := Polynomial.mem_degreeLT.mp (hQ.2 i)
  have hsh := Polynomial.mem_degreeLT.mp hshift
  rw [Polynomial.mem_degreeLT]
  by_cases h1 : Q.ai i = 0
  · simp [h1]
  by_cases h2 : frsShiftPoly ω p (i : ℕ) = 0
  · simp [h2]
  have hd1 : (Q.ai i).natDegree ≤ (n - k) / (s + 1) :=
    Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h1).mpr hai)
  have hd2 : (frsShiftPoly ω p (i : ℕ)).natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt h2).mpr hsh
  have hdiv_le : (n - k) / (s + 1) ≤ (n - k + s) / (s + 1) :=
    Nat.div_le_div_right (by omega)
  have hsum_lt :
      (Q.ai i).natDegree + (frsShiftPoly ω p (i : ℕ)).natDegree <
        (n - k + s) / (s + 1) + k :=
    Nat.add_lt_add_of_le_of_lt (hd1.trans hdiv_le) hd2
  calc (Q.ai i * frsShiftPoly ω p (i : ℕ)).degree
      ≤ ((Q.ai i * frsShiftPoly ω p (i : ℕ)).natDegree : WithBot ℕ) :=
        Polynomial.degree_le_natDegree
    _ ≤ (((Q.ai i).natDegree + (frsShiftPoly ω p (i : ℕ)).natDegree : ℕ) : WithBot ℕ) :=
        Nat.cast_le.mpr Polynomial.natDegree_mul_le
    _ < (((n - k + s) / (s + 1) + k : ℕ) : WithBot ℕ) :=
        Nat.cast_lt.mpr hsum_lt

/-- Under `HasFRSInterpDegBound Q n k` (`k ≤ n`) and `p ∈ Polynomial.degreeLT F k`, if
`frsInterpSubst ω Q p ≠ 0`, its `natDegree` is strictly less than `(n - k) / (s + 1) + k`. -/
theorem HasFRSInterpDegBound.natDegree_frsInterpSubst_lt {F : Type*} [CommSemiring F] {s : ℕ}
    {Q : FRSInterpPoly F s} {n k : ℕ} (ω : F) (hQ : HasFRSInterpDegBound Q n k) (hk : k ≤ n)
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLT F k)
    (hne : frsInterpSubst ω Q p ≠ 0) :
    ((frsInterpSubst ω Q p).natDegree : ℝ) < ((n : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ) := by
  have hmem := hQ.frsInterpSubst_mem_degreeLT ω hp
  have hlt : (frsInterpSubst ω Q p).natDegree < (n - k + s) / (s + 1) + k :=
    (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.mem_degreeLT.mp hmem)
  exact cast_lt_div_add_of_lt_frsDegBoundA0 hk hlt

private lemma rsMsgPoly_zero {F : Type*} [Semiring F] (D : ℕ) :
    rsMsgPoly (0 : Fin D → F) = 0 := by
  ext j; simp

/-- **Step 1 of the Overlapping FRS List-Decoding Algorithm**: for every finite set `S ⊆ F`,
received word `r : S → (Fin s → F)`, `k ≤ S.card`, and `1 ≤ s`, there exists a nonzero
interpolation polynomial `Q : FRSInterpPoly F s` satisfying `HasFRSInterpDegBound Q S.card k` and
`Q(a, r(a)) = 0` for all `a ∈ S`. -/
theorem exists_overlap_frs_interp {F : Type*} [Field F] {s : ℕ}
    (S : Finset F) (r : S → (Fin s → F)) {k : ℕ} (hk : k ≤ S.card) (hs : 1 ≤ s) :
    ∃ Q : FRSInterpPoly F s,
      Q ≠ 0 ∧ HasFRSInterpDegBound Q S.card k ∧ ∀ a : S, frsInterpEval Q a.1 (r a) = 0 := by
  let n := S.card
  let D0 := (n - k + s) / (s + 1) + k
  let D1 := (n - k) / (s + 1) + 1
  let V := (Fin D0 → F) × (Fin s → Fin D1 → F)
  let Φ : V →ₗ[F] (S → F) :=
    { toFun := fun v a ↦
        (∑ j : Fin D0, v.1 j * a.1 ^ (j : ℕ)) +
          ∑ i : Fin s, (∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ)) * r a i
      map_add' := fun u v ↦ by
        ext a
        have h1 : (∑ j : Fin D0, (u.1 j + v.1 j) * a.1 ^ (j : ℕ)) =
            (∑ j : Fin D0, u.1 j * a.1 ^ (j : ℕ)) + ∑ j : Fin D0, v.1 j * a.1 ^ (j : ℕ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
        have h2 : (∑ i : Fin s, (∑ j : Fin D1, (u.2 i j + v.2 i j) * a.1 ^ (j : ℕ)) * r a i) =
            (∑ i : Fin s, (∑ j : Fin D1, u.2 i j * a.1 ^ (j : ℕ)) * r a i) +
              ∑ i : Fin s, (∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ)) * r a i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← add_mul, ← Finset.sum_add_distrib]
          exact congrArg (· * r a i) (Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _)
        change (∑ j : Fin D0, (u.1 j + v.1 j) * a.1 ^ (j : ℕ)) +
          ∑ i : Fin s, (∑ j : Fin D1, (u.2 i j + v.2 i j) * a.1 ^ (j : ℕ)) * r a i =
            ((∑ j : Fin D0, u.1 j * a.1 ^ (j : ℕ)) +
              ∑ i : Fin s, (∑ j : Fin D1, u.2 i j * a.1 ^ (j : ℕ)) * r a i) +
            ((∑ j : Fin D0, v.1 j * a.1 ^ (j : ℕ)) +
              ∑ i : Fin s, (∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ)) * r a i)
        rw [h1, h2]; ring
      map_smul' := fun c v ↦ by
        ext a
        have h1 : (∑ j : Fin D0, (c * v.1 j) * a.1 ^ (j : ℕ)) =
            c * ∑ j : Fin D0, v.1 j * a.1 ^ (j : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
        have h2 : (∑ i : Fin s, (∑ j : Fin D1, (c * v.2 i j) * a.1 ^ (j : ℕ)) * r a i) =
            c * ∑ i : Fin s, (∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ)) * r a i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h2i : (∑ j : Fin D1, (c * v.2 i j) * a.1 ^ (j : ℕ)) =
              c * ∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
          rw [h2i, mul_assoc]
        change (∑ j : Fin D0, (c * v.1 j) * a.1 ^ (j : ℕ)) +
          ∑ i : Fin s, (∑ j : Fin D1, (c * v.2 i j) * a.1 ^ (j : ℕ)) * r a i =
            c * ((∑ j : Fin D0, v.1 j * a.1 ^ (j : ℕ)) +
              ∑ i : Fin s, (∑ j : Fin D1, v.2 i j * a.1 ^ (j : ℕ)) * r a i)
        rw [h1, h2, mul_add] }
  have hfinrank : Module.finrank F (S → F) < Module.finrank F V := by
    have hV : Module.finrank F V = D0 + s * D1 := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Module.finrank_pi, Fintype.card_fin]
    have hS : Module.finrank F (S → F) = n := by rw [Module.finrank_pi, Fintype.card_coe]
    rw [hS, hV]; exact frs_interp_num_vars_gt hk hs
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦
    (not_le_of_gt hfinrank) (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hnot_inj ((LinearMap.ker_eq_bot).mp hbot))
  let Q : FRSInterpPoly F s := ⟨rsMsgPoly v.1, fun i ↦ rsMsgPoly (v.2 i)⟩
  refine ⟨Q, ?_, ⟨rsMsgPoly_mem_degreeLT v.1, fun i ↦ rsMsgPoly_mem_degreeLT (v.2 i)⟩, fun a ↦ ?_⟩
  · intro hQ0; apply hv_ne
    have ha0 : v.1 = 0 := rsMsgPoly_injective D0 (by
      have h := congrArg (·.a0) hQ0; dsimp only [Q] at h
      rwa [FRSInterpPoly.zero_a0, ← rsMsgPoly_zero D0] at h)
    have hai : v.2 = 0 := funext fun i ↦ rsMsgPoly_injective D1 (by
      have h := congrFun (congrArg (·.ai) hQ0) i; dsimp only [Q] at h
      rwa [FRSInterpPoly.zero_ai, Pi.zero_apply, ← rsMsgPoly_zero D1] at h)
    exact Prod.ext ha0 hai
  · simpa [Q, frsInterpEval, eval_rsMsgPoly, Φ] using congrFun (LinearMap.mem_ker.mp hv_ker) a

/-- **Step 2 Inclusion (Bézout root count)**: if `Q` satisfies the Step 1 degree bounds and
interpolation constraints `Q(a, r(a)) = 0` on `S`, then every `p ∈ Polynomial.degreeLT F k` agreeing
with `r` on at least `(S.card - k) / (s + 1) + k` points of `S` satisfies
`frsInterpSubst ω Q p = 0`. -/
theorem overlap_frs_bezout {F : Type*} [Field F] [DecidableEq F] {s : ℕ}
    (ω : F) (S : Finset F) (r : S → (Fin s → F)) {k : ℕ} (hk : k ≤ S.card)
    {Q : FRSInterpPoly F s} (hQ_deg : HasFRSInterpDegBound Q S.card k)
    (hQ_eval : ∀ a : S, frsInterpEval Q a.1 (r a) = 0)
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLT F k)
    (hagree : ((S.card : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ) ≤
      ((S.attach.filter fun a ↦ r a = frsBundleEval ω s p a.1).card : ℝ)) :
    frsInterpSubst ω Q p = 0 := by
  by_contra hne
  have hdeg_lt := hQ_deg.natDegree_frsInterpSubst_lt ω hk hp hne
  let A : Finset F := (S.attach.filter fun a ↦ r a = frsBundleEval ω s p a.1).image Subtype.val
  have hA_card : A.card = (S.attach.filter fun a ↦ r a = frsBundleEval ω s p a.1).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hA_sub : A ⊆ (frsInterpSubst ω Q p).roots.toFinset := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      eval_frsInterpSubst, ← (Finset.mem_filter.mp ha).2, hQ_eval a]
  have hcard_le : A.card ≤ (frsInterpSubst ω Q p).natDegree :=
    (Finset.card_le_card hA_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have hcard_real : (A.card : ℝ) ≤ ((frsInterpSubst ω Q p).natDegree : ℝ) := by
    exact_mod_cast hcard_le
  rw [hA_card] at hcard_real; linarith

/-- **Triangular linear-system coefficient recurrence**: if `u` is the minimum degree at which some
`Q.ai i` has a nonzero coefficient (`∀ r < u, ∀ i, (Q.ai i).coeff r = 0`) and `p` satisfies
`∀ m < j, p.coeff m = 0`, then the `(u + j)`-th coefficient of `frsHomogSubst ω Q p` equals
`T(\omega^j) \cdot p_j` where `T(X) = \sum_{i=0}^{s-1} [X^u](A_{i+1}) X^i`. -/
theorem coeff_frsHomogSubst_add_of_coeff_zero_lt {F : Type*} [CommSemiring F] {s : ℕ}
    (ω : F) (Q : FRSInterpPoly F s) {u : ℕ}
    (hu_min : ∀ r < u, ∀ i : Fin s, (Q.ai i).coeff r = 0)
    (p : Polynomial F) (j : ℕ) (hp : ∀ m < j, p.coeff m = 0) :
    (frsHomogSubst ω Q p).coeff (u + j) =
      (rsMsgPoly (fun i : Fin s ↦ (Q.ai i).coeff u)).eval (ω ^ j) * p.coeff j := by
  change (Polynomial.lcoeff F (u + j)) (frsHomogSubst ω Q p) = _
  rw [frsHomogSubst, map_sum, eval_rsMsgPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Q.ai i * frsShiftPoly ω p (i : ℕ)).coeff (u + j) = _
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (u, j)]
  · rw [coeff_frsShiftPoly, ← pow_mul, mul_comm (i : ℕ) j, pow_mul]; ring
  · intro x hx hne
    have hsum : x.1 + x.2 = u + j := Finset.mem_antidiagonal.mp hx
    rcases lt_or_ge x.1 u with hx1 | hx1
    · rw [hu_min x.1 hx1 i, zero_mul]
    · have hx2 : x.2 < j := by_contra fun hge ↦ hne (Prod.ext (by omega) (by omega))
      rw [coeff_frsShiftPoly, hp x.2 hx2, zero_mul, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

/-- If `hu_min : ∀ r < u, ∀ i, (Q.ai i).coeff r = 0`, any polynomial `p ∈ Polynomial.degreeLT F k`
satisfying `frsHomogSubst ω Q p = 0` whose coefficients vanish at every `j < k` where
`T(\omega^j) = 0` must be identically zero. -/
theorem eq_zero_of_frsHomogSubst_eq_zero {F : Type*} [Field F] {s k : ℕ}
    {ω : F} {Q : FRSInterpPoly F s} {u : ℕ}
    (hu_min : ∀ r < u, ∀ i : Fin s, (Q.ai i).coeff r = 0)
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLT F k)
    (h_homog : frsHomogSubst ω Q p = 0)
    (h_roots : ∀ j : Fin k,
      (rsMsgPoly (fun i : Fin s ↦ (Q.ai i).coeff u)).eval (ω ^ (j : ℕ)) = 0 →
        p.coeff (j : ℕ) = 0) :
    p = 0 := by
  ext j; rw [Polynomial.coeff_zero]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hjk : j < k
    · have hcoeff := coeff_frsHomogSubst_add_of_coeff_zero_lt ω Q hu_min p j ih
      rw [h_homog, Polynomial.coeff_zero] at hcoeff
      rcases mul_eq_zero.mp hcoeff.symm with hT | hpj
      · exact h_roots ⟨j, hjk⟩ hT
      · exact hpj
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr (not_lt.mp hjk)))

/-- **Step 2 Triangular Linear-System List-Size Bound**: for any nonzero interpolation polynomial
`Q : FRSInterpPoly F s` (`1 ≤ s`) and `\omega \in F` with `j \in \mathrm{Fin}\,k \mapsto \omega^j`
injective, the set of message polynomials `p ∈ Polynomial.degreeLT F k` satisfying
`frsInterpSubst ω Q p = 0` has cardinality at most `(Fintype.card F) ^ (s - 1)`. -/
theorem overlap_frs_solutions_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k : ℕ} {ω : F} (hs : 1 ≤ s)
    (hω : Function.Injective (fun j : Fin k ↦ ω ^ (j : ℕ)))
    {Q : FRSInterpPoly F s} (hQ : Q ≠ 0) :
    ((Finset.univ.filter fun m : Fin k → F ↦
      frsInterpSubst ω Q (rsMsgPoly m) = 0).image rsMsgPoly).card ≤
        (Fintype.card F) ^ (s - 1) := by
  classical
  let M : Finset (Fin k → F) :=
    Finset.univ.filter fun m : Fin k → F ↦ frsInterpSubst ω Q (rsMsgPoly m) = 0
  rw [Finset.card_image_of_injective M (rsMsgPoly_injective k)]
  by_cases hM : M.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hM
    have hm₀_eq : frsInterpSubst ω Q (rsMsgPoly m₀) = 0 := (Finset.mem_filter.mp hm₀).2
    have hai_ne : ∃ u : ℕ, ∃ i : Fin s, (Q.ai i).coeff u ≠ 0 := by
      by_contra hnot; push Not at hnot
      have hai0 : ∀ i : Fin s, Q.ai i = 0 := fun i ↦ by ext u; simp [hnot u i]
      have ha0 : Q.a0 = 0 := by simpa [frsInterpSubst, hai0] using hm₀_eq
      exact hQ (FRSInterpPoly.ext ha0 (funext hai0))
    let u : ℕ := Nat.find hai_ne
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, (Q.ai i).coeff u ≠ 0 := Nat.find_spec hai_ne
    have hu_min : ∀ r < u, ∀ i : Fin s, (Q.ai i).coeff r = 0 := fun r hr i ↦ by
      have hnot := Nat.find_min hai_ne hr; push Not at hnot; exact hnot i
    let T : Polynomial F := rsMsgPoly (fun i : Fin s ↦ (Q.ai i).coeff u)
    have hT_ne : T ≠ 0 := fun h0 ↦
      hi₀ (by simpa [T, coeff_rsMsgPoly_fin] using congrArg (fun p : Polynomial F ↦ p.coeff i₀) h0)
    have hT_deg : T.natDegree ≤ s - 1 := by
      have hlt : T.natDegree < s :=
        (Polynomial.natDegree_lt_iff_degree_lt hT_ne).mpr
          (Polynomial.mem_degreeLT.mp (rsMsgPoly_mem_degreeLT _))
      omega
    let Z : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ T.eval (ω ^ (j : ℕ)) = 0
    have hZ_card : Z.card ≤ s - 1 := by
      have hsub : Z.image (fun j : Fin k ↦ ω ^ (j : ℕ)) ⊆ T.roots.toFinset := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hT_ne, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hj).2
      calc Z.card = (Z.image (fun j : Fin k ↦ ω ^ (j : ℕ))).card :=
            (Finset.card_image_of_injective Z hω).symm
        _ ≤ T.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card T.roots := Multiset.toFinset_card_le _
        _ ≤ T.natDegree := Polynomial.card_roots' T
        _ ≤ s - 1 := hT_deg
    let res : (Fin k → F) → (Z → F) := fun m j ↦ m j.1
    have hres_inj : Set.InjOn res (M : Set (Fin k → F)) := fun m₁ hm₁ m₂ hm₂ h12 ↦ by
      have hsub0 : frsHomogSubst ω Q (rsMsgPoly m₁ - rsMsgPoly m₂) = 0 :=
        frsHomogSubst_sub_eq_zero (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2
      have hdeg : rsMsgPoly m₁ - rsMsgPoly m₂ ∈ Polynomial.degreeLT F k :=
        Submodule.sub_mem _ (rsMsgPoly_mem_degreeLT m₁) (rsMsgPoly_mem_degreeLT m₂)
      have hp0 : rsMsgPoly m₁ - rsMsgPoly m₂ = 0 :=
        eq_zero_of_frsHomogSubst_eq_zero hu_min hdeg hsub0 fun j hj ↦ by
          have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hmj : m₁ j = m₂ j := congrFun h12 ⟨j, hjZ⟩
          simp [hmj]
      exact rsMsgPoly_injective k (sub_eq_zero.mp hp0)
    calc M.card = (M.image res).card := (Finset.card_image_of_injOn hres_inj).symm
      _ ≤ (Finset.univ : Finset (Z → F)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card F) ^ Z.card := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_coe]
      _ ≤ (Fintype.card F) ^ (s - 1) := Nat.pow_le_pow_right Fintype.card_pos hZ_card
  · rw [Finset.not_nonempty_iff_eq_empty.mp hM, Finset.card_empty]; exact Nat.zero_le _

/-- **Efficacy of the Overlapping FRS List-Decoding Algorithm**: for any `1 ≤ s`, `k : ℕ`,
and `\omega \in F` with `j \in \mathrm{Fin}\,k \mapsto \omega^j` injective, for every received word
`r : S → (Fin s → F)` there exists a finite list `L : Finset (Polynomial F)` of size at most
`(Fintype.card F) ^ s` containing every `p ∈ Polynomial.degreeLT F k` that agrees with `r` on at
least `(S.card - k) / (s + 1) + k` coordinates of `S`. -/
theorem overlap_frs_list_decoder {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s k : ℕ} (ω : F) (S : Finset F) (r : S → (Fin s → F))
    (hs : 1 ≤ s) (hω : Function.Injective (fun j : Fin k ↦ ω ^ (j : ℕ))) :
    ∃ L : Finset (Polynomial F),
      L.card ≤ (Fintype.card F) ^ s ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          ((S.card : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ) ≤
            ((S.attach.filter fun a ↦ r a = frsBundleEval ω s p a.1).card : ℝ) →
              p ∈ L := by
  by_cases hk : k ≤ S.card
  · obtain ⟨Q, hQ_ne, hQ_deg, hQ_eval⟩ := exists_overlap_frs_interp S r hk hs
    let L : Finset (Polynomial F) :=
      (Finset.univ.filter fun m : Fin k → F ↦
        frsInterpSubst ω Q (rsMsgPoly m) = 0).image rsMsgPoly
    refine ⟨L, ?_, fun p hp hagree ↦ ?_⟩
    · exact (overlap_frs_solutions_card_le hs hω hQ_ne).trans
        (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le s 1))
    · have h0 : frsInterpSubst ω Q p = 0 :=
        overlap_frs_bezout ω S r hk hQ_deg hQ_eval hp hagree
      let m : Fin k → F := fun i ↦ p.coeff (i : ℕ)
      have hmp : rsMsgPoly m = p := rsMsgPoly_surjective_degreeLT hp
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, by rwa [hmp]⟩, hmp⟩
  · refine ⟨∅, by simp, fun p _ hagree ↦ ?_⟩
    exfalso
    have hlt : (S.card : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hk
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hcard_le : ((S.attach.filter fun a ↦ r a = frsBundleEval ω s p a.1).card : ℝ) ≤
        (S.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_attach
    have hdiff : ((S.card : ℝ) - (k : ℝ)) / ((s : ℝ) + 1) + (k : ℝ) - (S.card : ℝ) =
        ((k : ℝ) - (S.card : ℝ)) * ((s : ℝ) / ((s : ℝ) + 1)) := by
      field_simp; ring
    have hpos : 0 < ((k : ℝ) - (S.card : ℝ)) * ((s : ℝ) / ((s : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr hlt) (div_pos hs_pos hs1_pos)
    linarith

end OverlappingFRSDecoder

end Papers.arxiv_2512_06478

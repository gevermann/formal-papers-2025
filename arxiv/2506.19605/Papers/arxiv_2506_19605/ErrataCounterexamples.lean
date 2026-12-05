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

public import Papers.arxiv_2506_19605.Example21
public import Papers.arxiv_2506_19605.TraceColumn
public import Papers.arxiv_2506_19605.LocalUpdate
public import Papers.arxiv_2506_19605.PlanarExtension
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Counterexamples and Witnesses for Compiled-Source Discrepancies

Formalizes compiling genuine-carrier counterexamples and structural witnesses for every erratum
in Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros: A Field-Theoretic
Perspective* (`arXiv:2506.19605v1`):

1. **Theorem 3.4 (`example21_erratum_thm34_counterexample`)**: On `Example21F4 ⊆ Example21F16`
   (`s = 3, t = 5, β = example21Beta, γ = example21Alpha ^ 3`), `X - 1` is an irreducible factor
   of `X ^ 5 - 1` with second-leading coefficient `-(β ^ 0)`, yet `DB_β^[0]` never appears as a
   column (and the repaired `occurs_shiftedDBSeq_iff` yields `0 ≠ β ^ 0` on `X - 1` and `False`
   at `r = 0`).
2. **Section 3.5**: No element of a field of size `2 ^ (2 * m)` (`1 ≤ m`) has order
   `2 ^ (2 * m) + 1` (in particular `Example21F16` has no element of order `17`, whereas
   `orderOf (α ^ 3) = 5`).
3. **Section 4.3 (`erratum_sec43_axis_asymmetry`, `erratum_sec43_concrete_three_eightyfive`)**:
   For a rectangular `m × k` Kronecker pattern with `m ≠ k`, right column shifts multiply by
   `γ` (boundary cardinality `m`), whereas down row shifts multiply by `β` (boundary
   cardinality `k`), demonstrated concretely on `GaloisField 2 8` (`s = 3, t = 85, m = 2, k = 4`).
4. **Section 6.1 (`erratum_sec61_example21_three_five`)**: On `traceDeBruijnTorus` over
   `Example21F16` with `kroneckerPattern 3 5 2 2` (`I = 1, J = 1`), any
   `(s + I - 1) × (t + J - 1)` (`3 × 5`) grid has at most `8` non-wrapping anchors and cannot
   cover all `15` nonzero `2 × 2` blocks, whereas `planarExtendTorus B 1 1` (`4 × 6`) does.

## Main declarations

* `isPrimitiveElement_example21Beta`, `example21_erratum_thm34_counterexample`,
  `card_traceTorusColumn_example21_zero_eq_zero`.
* `not_exists_orderOf_two_pow_add_one`, `example21_erratum_sec35_counterexample`.
* `erratum_sec43_axis_asymmetry`, `erratum_sec43_concrete_three_eightyfive`.
* `erratum_sec61_example21_three_five`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`):
  * Section 3.4 (lines 344--363): unadjusted occurrence and multiplicity criterion.
  * Section 3.5 (lines 367, 379): `2 ^ n + 1` vs `2 ^ m + 1` element order typo.
  * Section 4.3 (lines 443--444): swapped `β^{±1}` / `γ^{±1}` cardinal shift assignments.
  * Section 6.1 (line 712): `(s + I - 1) × (t + J - 1)` vs `(s + I) × (t + J)` extension size.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField Matrix

/-! ### Helper Facts on `Example21F4` and `Example21F16` -/

section Example21Helpers

private lemma charP_example21F4 : CharP Example21F4 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) Example21F4).injective 2

private lemma card_example21F4_nat : Nat.card Example21F4 = 4 := by
  rw [Nat.card_eq_fintype_card, card_example21F4]

private lemma card_example21F16_nat : Nat.card Example21F16 = 16 := by
  rw [Nat.card_eq_fintype_card, card_example21F16]

private lemma finrank_example21F16_over_zmod2 :
    Module.finrank (ZMod 2) Example21F16 = 4 := by
  have h4 : Module.finrank (ZMod 2) Example21F4 = 2 := by
    rw [Module.finrank_eq_card_basis example21BasisF4, Fintype.card_fin]
  rw [← Module.finrank_mul_finrank (ZMod 2) Example21F4 Example21F16, h4, finrank_example21F16]

private lemma orderOf_example21Alpha_five :
    orderOf (example21Alpha ^ 5) = 3 :=
  isPrimitiveElement_example21Alpha.orderOf_pow_right (s := 3) (t := 5)
    (by rw [card_example21F16_nat])

/-- The element `example21Beta` generates `Example21F4ˣ`. -/
theorem isPrimitiveElement_example21Beta :
    IsPrimitiveElement Example21F4 example21Beta := by
  rw [isPrimitiveElement_iff_orderOf_eq, card_example21F4_nat]
  have hord : orderOf (algebraMap Example21F4 Example21F16 example21Beta) = 3 := by
    rw [← example21Alpha_pow_five]; exact orderOf_example21Alpha_five
  have hinj := orderOf_injective
    (algebraMap Example21F4 Example21F16 : Example21F4 →* Example21F16)
    (algebraMap Example21F4 Example21F16).injective example21Beta
  exact hinj.symm.trans (hord.trans (by decide))

private lemma orderOf_example21Alpha_cube :
    orderOf (example21Alpha ^ 3) = 5 :=
  isPrimitiveElement_example21Alpha.orderOf_pow_left (s := 3) (t := 5)
    (by rw [card_example21F16_nat])

end Example21Helpers

/-! ### 1. Erratum 1: Unadjusted Occurrence Criterion (Theorem 3.4, L344--363) -/

section Erratum1

/-- **Erratum 1 Witness (Section 3.4, lines 344--363)**: On `Example21F4 ⊆ Example21F16`
(`s = 3, t = 5, β = example21Beta, γ = example21Alpha ^ 3`), all standing assumptions of
Theorem 3.4 hold, `f := X - 1` lies in `normalizedFactors (X ^ 5 - 1)` over `Example21F4` with
second-leading coefficient `-(example21Beta ^ 0)`, YET `DB_β^[0]` does not appear as a column of
the `3 × 5` trace De Bruijn torus. Moreover, the repaired criterion `occurs_shiftedDBSeq_iff`
evaluates to `0 ≠ example21Beta ^ 0` on `X - 1` and to `False` across all irreducible factors
at `r = 0`. -/
theorem example21_erratum_thm34_counterexample [DecidableEq Example21F4] :
    let f : Example21F4[X] := X - 1
    let factors :=
      (UniqueFactorizationMonoid.normalizedFactors (X ^ 5 - 1 : Example21F4[X])).toFinset
    (IsPrimitiveElement Example21F16 example21Alpha ∧
      3 * 5 = Nat.card Example21F16 - 1 ∧
      Nat.Coprime 3 5 ∧
      IsPrimitiveElement Example21F4 example21Beta ∧
      orderOf (example21Alpha ^ 3) = 5 ∧
      example21Alpha ^ 5 = algebraMap Example21F4 Example21F16 example21Beta) ∧
    (f ∈ factors ∧ f.Monic ∧ Irreducible f ∧ f ∣ (X ^ 5 - 1 : Example21F4[X])) ∧
    f.coeff (f.natDegree - 1) = -(example21Beta ^ 0) ∧
    (¬ ∃ j : ZMod 5,
      traceTorusColumn (ZMod 2) 3 (algebraMap Example21F4 Example21F16 example21Beta)
        (example21Alpha ^ 3) j = shiftedDBSeq (ZMod 2) 3 example21Beta 0) ∧
    (-(((Module.finrank Example21F4 Example21F16 / f.natDegree : ℕ) : Example21F4) *
        f.coeff (f.natDegree - 1)) = 0 ∧
      (0 : Example21F4) ≠ example21Beta ^ 0 ∧
      ¬ ∃ g ∈ factors,
        -(((Module.finrank Example21F4 Example21F16 / g.natDegree : ℕ) : Example21F4) *
          g.coeff (g.natDegree - 1)) = example21Beta ^ 0) := by
  intro f factors
  have hchar4 : CharP Example21F4 2 := charP_example21F4
  have hf_monic : f.Monic := monic_X_sub_C 1
  have hf_irr : Irreducible f := Polynomial.irreducible_X_sub_C 1
  have hf_dvd : f ∣ (X ^ 5 - 1 : Example21F4[X]) := by
    change (X - C (1 : Example21F4)) ∣ (X ^ 5 - 1 : Example21F4[X])
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
      one_pow, sub_self]
  have hP0 : (X ^ 5 - 1 : Example21F4[X]) ≠ 0 := (monic_X_pow_sub_C 1 (by decide)).ne_zero
  have hf_mem : f ∈ factors := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_normalizedFactors_iff hP0).mpr ⟨hf_irr, hf_monic, hf_dvd⟩)
  have hf_deg : f.natDegree = 1 := natDegree_X_sub_C 1
  have hf_coeff : f.coeff (f.natDegree - 1) = -(example21Beta ^ 0) := by
    rw [hf_deg, Nat.sub_self, pow_zero]
    simp [f]
  have hnot_irr : ¬ Irreducible (X ^ 2 + C (example21Beta ^ 0) * X + 1 : Example21F4[X]) := by
    intro hirr
    have hroot : (X ^ 2 + C (example21Beta ^ 0) * X + 1 : Example21F4[X]).IsRoot
        example21Beta := by
      simp [IsRoot.def, example21Beta_sq_add_self_add_one]
    have hfac :
        (X - C example21Beta) ∣ (X ^ 2 + C (example21Beta ^ 0) * X + 1 : Example21F4[X]) :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hirr.dvd_iff.mp hfac with hu | ⟨u, hu⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_sub_C] at this; cases this
    · have hdeg2 : (X ^ 2 + C (example21Beta ^ 0) * X + 1 : Example21F4[X]).natDegree = 2 := by
        compute_degree!
      have hdeg_u := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hprod := congrArg Polynomial.natDegree hu
      have hq0 : (X ^ 2 + C (example21Beta ^ 0) * X + 1 : Example21F4[X]) ≠ 0 := fun h0 ↦ by
        rw [h0, natDegree_zero] at hdeg2; cases hdeg2
      have hmul := Polynomial.natDegree_mul hq0 u.ne_zero
      rw [hprod, hdeg2, natDegree_X_sub_C, hdeg_u] at hmul
      omega
  have hno_col : ¬ ∃ j : ZMod 5,
      traceTorusColumn (ZMod 2) 3 (algebraMap Example21F4 Example21F16 example21Beta)
        (example21Alpha ^ 3) j = shiftedDBSeq (ZMod 2) 3 example21Beta 0 := by
    have hiff := occurs_shiftedDBSeq_iff_irreducible_quadratic (F := ZMod 2)
      (K := Example21F4) (E := Example21F16) finrank_example21F16
      (by rw [card_example21F4_nat]) isPrimitiveElement_example21Beta
      (by rw [card_example21F4_nat]; exact orderOf_example21Alpha_cube) 0
    rw [show Nat.card Example21F4 + 1 = 5 by rw [card_example21F4_nat]] at hiff
    exact hiff.not.mpr hnot_irr
  have hrep_f : -(((Module.finrank Example21F4 Example21F16 / f.natDegree : ℕ) : Example21F4) *
      f.coeff (f.natDegree - 1)) = 0 := by
    have h2 : (2 : Example21F4) = 0 := CharP.cast_eq_zero Example21F4 2
    rw [finrank_example21F16, hf_deg, Nat.div_one, Nat.cast_ofNat, h2, zero_mul, neg_zero]
  have hno_rep : ¬ ∃ g ∈ factors,
      -(((Module.finrank Example21F4 Example21F16 / g.natDegree : ℕ) : Example21F4) *
        g.coeff (g.natDegree - 1)) = example21Beta ^ 0 := by
    have hiff := occurs_shiftedDBSeq_iff (F := ZMod 2) (K := Example21F4) (E := Example21F16)
      (s := 3) (t := 5) (by rw [card_example21F4_nat]) isPrimitiveElement_example21Beta
      orderOf_example21Alpha_cube 0
    exact hiff.symm.not.mpr hno_col
  refine ⟨⟨isPrimitiveElement_example21Alpha, by rw [card_example21F16_nat], by decide,
      isPrimitiveElement_example21Beta, orderOf_example21Alpha_cube, example21Alpha_pow_five⟩,
    ⟨hf_mem, hf_monic, hf_irr, hf_dvd⟩, hf_coeff, hno_col,
    ⟨hrep_f, by rw [pow_zero]; exact zero_ne_one, hno_rep⟩⟩

/-- Companion multiplicity check for Theorem 3.4 at `r = 0` on `Example21F4 ⊆ Example21F16`:
zero columns match `DB_β^[0]`, whereas `(X - 1).natDegree = 1`. -/
theorem card_traceTorusColumn_example21_zero_eq_zero :
    (Finset.univ.filter fun j : ZMod 5 ↦
      traceTorusColumn (ZMod 2) 3 (algebraMap Example21F4 Example21F16 example21Beta)
        (example21Alpha ^ 3) j = shiftedDBSeq (ZMod 2) 3 example21Beta 0).card = 0 := by
  classical
  have hno := (example21_erratum_thm34_counterexample).2.2.2.1
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _; exact fun hj ↦ hno ⟨j, hj⟩

end Erratum1

/-! ### 2. Erratum 2: Degree-2 Order Typo `2^n + 1` vs `2^m + 1` (Section 3.5, L367, L379) -/

section Erratum2

/-- **Erratum 2 (General Impossibility, Section 3.5, lines 367 & 379)**: No finite field `E` of
cardinality `2 ^ (2 * m)` (`1 ≤ m`) contains an element of multiplicative order `2 ^ (2 * m) + 1`,
since nonzero elements have order dividing `|E| - 1 = 2 ^ (2 * m) - 1`. -/
theorem not_exists_orderOf_two_pow_add_one (E : Type*) [Field E] [Finite E] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Nat.card E = 2 ^ (2 * m)) :
    ¬ ∃ γ : E, orderOf γ = 2 ^ (2 * m) + 1 := by
  classical
  rintro ⟨γ, hγ⟩
  by_cases h0 : γ = 0
  · subst h0; rw [orderOf_zero] at hγ; exact Nat.succ_ne_zero _ hγ.symm
  · have : Fintype E := Fintype.ofFinite E
    have hdvd := orderOf_dvd_card (x := Units.mk0 γ h0)
    rw [← orderOf_units, Units.val_mk0, hγ, Fintype.card_units,
      ← Nat.card_eq_fintype_card (α := E), hcard] at hdvd
    have hpos : 0 < 2 ^ (2 * m) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    have hle := Nat.le_of_dvd hpos hdvd
    omega

/-- **Erratum 2 Witness (`Example21F16`)**: `Example21F16` has `2 ^ (2 * 2) = 16` elements and
no element of order `17` (`2 ^ 4 + 1`), whereas `example21Alpha ^ 3` has order `5 = |F_4| + 1`. -/
theorem example21_erratum_sec35_counterexample :
    Module.finrank Example21F4 Example21F16 = 2 ∧
    Nat.card Example21F16 = 2 ^ (2 * 2) ∧
    (¬ ∃ γ : Example21F16, orderOf γ = 17) ∧
    orderOf (example21Alpha ^ 3) = Nat.card Example21F4 + 1 := by
  have h16 : Nat.card Example21F16 = 2 ^ (2 * 2) := by rw [card_example21F16_nat]; decide
  have h17 : ¬ ∃ γ : Example21F16, orderOf γ = 17 :=
    not_exists_orderOf_two_pow_add_one Example21F16 (m := 2) (by decide) h16
  refine ⟨finrank_example21F16, h16, h17, ?_⟩
  rw [orderOf_example21Alpha_cube, card_example21F4_nat]

end Erratum2

/-! ### 3. Erratum 3: Axis/Generator Swap (Section 4.3, L443--444) -/

section Erratum3

private lemma traceDeBruijnTorus_eq_deBruijnTorus (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {s t : ℕ} (β γ : E) :
    (traceDeBruijnTorus F β γ : ZMod s × ZMod t → F) =
      deBruijnTorus (Algebra.trace F E) β γ :=
  funext fun ij ↦ traceDeBruijnTorus_def F β γ ij

private lemma patternUpdateMatrix_ne_of_ne {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s t : ℕ} {β γ : E} {S : Finset (ZMod s × ZMod t)} (hS : IsBasisPattern F β γ S)
    (hβγ : β ≠ γ) : patternUpdateMatrix hS γ ≠ patternUpdateMatrix hS β := by
  intro heq
  rw [patternUpdateMatrix_def, patternUpdateMatrix_def, localUpdateMatrix_def,
    localUpdateMatrix_def] at heq
  have hlin := (LinearMap.toMatrix hS.basis hS.basis).injective heq
  have h1 := LinearMap.congr_fun hlin 1
  simp only [LinearMap.mulLeft_apply, mul_one] at h1
  exact hβγ h1.symm

/-- **Erratum 3 (Axis/Generator Asymmetry, Section 4.3, lines 443--444)**: Whenever `m ≠ k` on a
rectangular `m × k` Kronecker basis pattern (`m` rows, `k` columns), a horizontal right shift
`(0, 1)` multiplies the pattern basis by `γ` (updating `m` column-boundary entries), whereas a
vertical down shift `(1, 0)` multiplies the pattern basis by `β` (updating `k ≠ m` row-boundary
entries), contradicting the prose swap in lines 443--444. -/
theorem erratum_sec43_axis_asymmetry {F E : Type*} [Field F] [Field E] [Algebra F E]
    {s t m k : ℕ} [NeZero s] [NeZero t] (hm_pos : 0 < m) (hk_pos : 0 < k)
    (hm : m ≤ s) (hk : k ≤ t) (hmk : m ≠ k) {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1)
    (ψ : E →ₗ[F] F) (hS : IsBasisPattern F β γ (kroneckerPattern s t m k))
    (ab : ZMod s × ZMod t) :
    (valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (ab + (0, 1)) =
      (patternUpdateMatrix hS γ)ᵀ *ᵥ
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) ab ∧
      ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = k - 1).card = m) ∧
    (valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) (ab + (1, 0)) =
      (patternUpdateMatrix hS β)ᵀ *ᵥ
        valuePattern (deBruijnTorus ψ β γ) (kroneckerPattern s t m k) ab ∧
      ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = m - 1).card = k) ∧
    ((kroneckerPattern s t m k).filter fun ij ↦ ij.1.val = m - 1).card ≠
      ((kroneckerPattern s t m k).filter fun ij ↦ ij.2.val = k - 1).card := by
  have hrb := card_kroneckerPattern_right_boundary hm hk hk_pos
  have hdb := card_kroneckerPattern_down_boundary hm hk hm_pos
  refine ⟨⟨valuePattern_torusShift_right hβ hγ ψ hS ab, hrb⟩,
    ⟨valuePattern_torusShift_down hβ hγ ψ hS ab, hdb⟩, ?_⟩
  rw [hdb, hrb]; exact hmk.symm

/-- **Erratum 3 Concrete Witness (`s = 3, t = 85, m = 2, k = 4` over `GaloisField 2 8`)**:
In `GF(2^8)` (`2 ^ 8 - 1 = 3 * 85`, `gcd(3, 85) = 1`), the `2 × 4` Kronecker pattern is a
sampling pattern for `traceDeBruijnTorus (ZMod 2) (α ^ 85) (α ^ 3)`, where right shifts
multiply by `γ = α ^ 3` (order `85`, boundary cardinality `2`), down shifts multiply by
`β = α ^ 85` (order `3`, boundary cardinality `4`), the update matrices differ, and `2 ≠ 4`. -/
theorem erratum_sec43_concrete_three_eightyfive :
    ∃ α : GaloisField 2 8, IsPrimitiveElement (GaloisField 2 8) α ∧
      let β : GaloisField 2 8 := α ^ 85
      let γ : GaloisField 2 8 := α ^ 3
      let S := kroneckerPattern 3 85 2 4
      2 ^ 8 - 1 = 3 * 85 ∧ Nat.Coprime 3 85 ∧
      IsSamplingPattern (traceDeBruijnTorus (ZMod 2) β γ) S ∧
      orderOf β = 3 ∧ orderOf γ = 85 ∧
      ∃ hS : IsBasisPattern (ZMod 2) β γ S,
        patternUpdateMatrix hS γ ≠ patternUpdateMatrix hS β ∧
        (∀ ab : ZMod 3 × ZMod 85,
          (valuePattern (traceDeBruijnTorus (ZMod 2) β γ) S (ab + (0, 1)) =
            (patternUpdateMatrix hS γ)ᵀ *ᵥ
              valuePattern (traceDeBruijnTorus (ZMod 2) β γ) S ab ∧
            (S.filter fun ij ↦ ij.2.val = 3).card = 2) ∧
          (valuePattern (traceDeBruijnTorus (ZMod 2) β γ) S (ab + (1, 0)) =
            (patternUpdateMatrix hS β)ᵀ *ᵥ
              valuePattern (traceDeBruijnTorus (ZMod 2) β γ) S ab ∧
            (S.filter fun ij ↦ ij.1.val = 1).card = 4)) ∧
        (S.filter fun ij ↦ ij.1.val = 1).card ≠ (S.filter fun ij ↦ ij.2.val = 3).card := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement (GaloisField 2 8)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 8) = 8 := GaloisField.finrank 2 (by decide)
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_zmod]
  have hcard : Nat.card (GaloisField 2 8) = 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 8), hcard2, hfin]; decide
  have hst : 3 * 85 = Nat.card (GaloisField 2 8) - 1 := by rw [hcard]
  have hS_basis : IsBasisPattern (ZMod 2) (α ^ 85) (α ^ 3) (kroneckerPattern 3 85 2 4) := by
    simpa [hfin] using isBasisPattern_kroneckerPattern (F := ZMod 2) (E := GaloisField 2 8)
      (m := 2) (s := 3) (t := 85) (by decide) (by rw [hfin]; decide)
      (by rw [hcard2]; decide) (by rw [hcard]) (by decide) hα
  have hS_samp : IsSamplingPattern
      (traceDeBruijnTorus (ZMod 2) (α ^ 85) (α ^ 3)) (kroneckerPattern 3 85 2 4) := by
    rw [traceDeBruijnTorus_eq_deBruijnTorus]
    simpa [hfin] using isSamplingPattern_kroneckerPattern (F := ZMod 2) (E := GaloisField 2 8)
      (ψ := Algebra.trace (ZMod 2) (GaloisField 2 8))
      (trace_ne_zero (ZMod 2) (GaloisField 2 8)) (m := 2) (s := 3) (t := 85) (by decide)
      (by rw [hfin]; decide) (by rw [hcard2]; decide) (by rw [hcard]) (by decide) hα
  have hord_β : orderOf (α ^ 85) = 3 := hα.orderOf_pow_right hst
  have hord_γ : orderOf (α ^ 3) = 85 := hα.orderOf_pow_left hst
  have hβγ : α ^ 85 ≠ α ^ 3 := fun h ↦ by
    have := congrArg orderOf h; rw [hord_β, hord_γ] at this; cases this
  have hβ3 : (α ^ 85) ^ 3 = 1 := hα.pow_right_pow_left hst
  have hγ85 : (α ^ 3) ^ 85 = 1 := hα.pow_left_pow_right hst
  refine ⟨α, hα, by decide, by decide, hS_samp, hord_β, hord_γ, hS_basis,
    patternUpdateMatrix_ne_of_ne hS_basis hβγ, fun ab ↦ ?_, ?_⟩
  · have hasym := erratum_sec43_axis_asymmetry (m := 2) (k := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) hβ3 hγ85
      (Algebra.trace (ZMod 2) (GaloisField 2 8)) hS_basis ab
    rw [traceDeBruijnTorus_eq_deBruijnTorus]
    exact ⟨by simpa only [show (4 - 1 : ℕ) = 3 from rfl] using hasym.1,
      by simpa only [show (2 - 1 : ℕ) = 1 from rfl] using hasym.2.1⟩
  · have hasym := erratum_sec43_axis_asymmetry (m := 2) (k := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) hβ3 hγ85
      (Algebra.trace (ZMod 2) (GaloisField 2 8)) hS_basis (0, 0)
    simpa only [show (4 - 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl] using hasym.2.2

end Erratum3

/-! ### 4. Erratum 4: Planar Extension Size `(s + I - 1) × (t + J - 1)` (Section 6.1, L712) -/

section Erratum4

/-- **Erratum 4 Witness (Section 6.1, line 712)**: On the `3 × 5` trace De Bruijn torus
`B := traceDeBruijnTorus (ZMod 2) (example21Alpha ^ 5) (example21Alpha ^ 3)` over `Example21F16`
with `S := kroneckerPattern 3 5 2 2` (`I = 1, J = 1`):
1. `S` is a genuine sampling pattern for `B` (`IsSamplingPattern B S`) with spans `I = 1, J = 1`;
2. Any `(3 + 1 - 1) × (5 + 1 - 1) = 3 × 5` planar array has at most `8` non-wrapping anchors
   and therefore cannot cover all `15` nonzero `2 × 2` blocks without wrapping (instantiating
   `not_planar_sub_one_bijective` on `B` and `S`);
3. The repaired `(3 + 1) × (5 + 1) = 4 × 6` array `planarExtendTorus B 1 1` realizes every
   nonzero `2 × 2` block at a unique non-wrapping anchor `Fin 3 × Fin 5`. -/
theorem erratum_sec61_example21_three_five :
    let B := traceDeBruijnTorus (ZMod 2) (example21Alpha ^ 5) (example21Alpha ^ 3)
    let S := kroneckerPattern 3 5 2 2
    ∃ hS : S.Nonempty, ∃ hbound : ∀ p ∈ S, p.1.val ≤ 1 ∧ p.2.val ≤ 1,
      IsSamplingPattern B S ∧
      rowSpan S hS = 1 ∧ colSpan S hS = 1 ∧
      (nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S).card ≤ 8 ∧
      Fintype.card {v : ↑S → ZMod 2 // v ≠ 0} = 15 ∧
      (∀ B' : Fin (3 + 1 - 1) × Fin (5 + 1 - 1) → ZMod 2,
        ¬ (∀ v : ↑S → ZMod 2, v ≠ 0 →
          ∃ ab : ↑(nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S),
            planarAnchorWindow B' S ab = v)) ∧
      ((∀ ab : Fin 3 × Fin 5, planarWindow (planarExtendTorus B 1 1) S hbound ab ≠ 0) ∧
        Function.Injective (planarWindow (planarExtendTorus B 1 1) S hbound) ∧
        ∀ v : ↑S → ZMod 2, v ≠ 0 →
          ∃! ab : Fin 3 × Fin 5, planarWindow (planarExtendTorus B 1 1) S hbound ab = v) := by
  classical
  intro B S
  have hfin4 : Module.finrank (ZMod 2) Example21F16 = 4 := finrank_example21F16_over_zmod2
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_zmod]
  have hSamp : IsSamplingPattern B S := by
    change IsSamplingPattern (traceDeBruijnTorus (ZMod 2) (example21Alpha ^ 5)
      (example21Alpha ^ 3)) S
    rw [traceDeBruijnTorus_eq_deBruijnTorus]
    simpa [S, hfin4] using isSamplingPattern_kroneckerPattern (F := ZMod 2) (E := Example21F16)
      (ψ := Algebra.trace (ZMod 2) Example21F16) (trace_ne_zero (ZMod 2) Example21F16)
      (m := 2) (s := 3) (t := 5) (by decide) (by rw [hfin4]; decide)
      (by rw [hcard2]; decide) (by rw [card_example21F16_nat]) (by decide)
      isPrimitiveElement_example21Alpha
  have h00 : ((0 : ZMod 3), (0 : ZMod 5)) ∈ S :=
    (mem_kroneckerPattern_iff (by decide) (by decide)).mpr ⟨by decide, by decide⟩
  have h11 : ((1 : ZMod 3), (1 : ZMod 5)) ∈ S :=
    (mem_kroneckerPattern_iff (by decide) (by decide)).mpr ⟨by decide, by decide⟩
  have hS : S.Nonempty := ⟨(0, 0), h00⟩
  have hbound : ∀ p ∈ S, p.1.val ≤ 1 ∧ p.2.val ≤ 1 := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := (mem_kroneckerPattern_iff (by decide) (by decide)).mp hp
    exact ⟨by omega, by omega⟩
  have hrmin : rowMin S hS = 0 := Nat.eq_zero_of_le_zero (rowMin_le hS h00)
  have hcmin : colMin S hS = 0 := Nat.eq_zero_of_le_zero (colMin_le hS h00)
  have hrmax : rowMax S hS = 1 := le_antisymm
    (by rw [rowMax_def, Finset.sup'_le_iff]; exact fun p hp ↦ (hbound p hp).1)
    (le_rowMax hS h11)
  have hcmax : colMax S hS = 1 := le_antisymm
    (by rw [colMax_def, Finset.sup'_le_iff]; exact fun p hp ↦ (hbound p hp).2)
    (le_colMax hS h11)
  have hrspan : rowSpan S hS = 1 := by rw [rowSpan_def, hrmax, hrmin]
  have hcspan : colSpan S hS = 1 := by rw [colSpan_def, hcmax, hcmin]
  have hex := example_planar_sub_one_three_five
  refine ⟨hS, hbound, hSamp, hrspan, hcspan, hex.1, hex.2.1, fun B' ↦ ?_,
    isSamplingPattern_planarWindow hSamp hbound⟩
  exact not_planar_sub_one_bijective (R := 3 + 1 - 1) (C := 5 + 1 - 1) (I := 1) (J := 1)
    le_rfl le_rfl hSamp ⟨(1, 1), h11, by decide⟩ ⟨(1, 1), h11, by decide⟩
    (planarAnchorWindow B' S)

end Erratum4

end Papers.arxiv_2506_19605
